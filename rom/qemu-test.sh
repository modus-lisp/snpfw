#!/bin/sh
# rom/qemu-test.sh KERNEL -- boot KERNEL (a bzImage) from the snpfw ROM under QEMU/KVM.
#
#  1. the measuring ROM prints the SHA-256 of the kernel, initrd and command line fw_cfg serves;
#  2. those go into the boot ROM's hashes table (rom/mktable.py), as QEMU would write them
#     under SEV;
#  3. the boot ROM must reach the test initrd's /init, which prints the command line;
#  4. and it must stop, not boot, when the command line or the initrd differs from the
#     table (code 5), or when the ROM has no table (code 4).
# QEMU_CPUS=N gives the guest N CPUs (default 4); Linux must start them all.
set -e
here=$(cd "$(dirname "$0")" && pwd)
kernel=${1:?usage: rom/qemu-test.sh KERNEL}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
accel=${QEMU_ACCEL:--enable-kvm}
# QEMU_IRQCHIP="-machine kernel-irqchip=split" runs the PIT and the 8259 in QEMU, as every SNP
# launch does; the default is KVM's own, which stopped Linux's ticks in about half the boots
# until the ROM told Linux of the IO-APIC (the ACPI tables, src/linux.fw).
irqchip=${QEMU_IRQCHIP:-}
cpus=${QEMU_CPUS:-4}

# the test initrd
cc -static -O1 -o "$tmp/init" "$here/test-init.c"
mkdir -p "$tmp/root/proc" "$tmp/root/dev"; cp "$tmp/init" "$tmp/root/init"
(cd "$tmp/root" && find . | cpio -o -H newc 2>/dev/null) > "$tmp/initrd"
cp "$tmp/initrd" "$tmp/initrd2"; printf 'x' >> "$tmp/initrd2"

# run ROM INITRD APPEND PATTERN [TABLE]: QEMU until PATTERN shows on the serial port (or 60 s)
run() {
  : > "$tmp/serial"
  tbl=; [ -n "$5" ] && tbl="-device loader,file=$5,addr=0x12000,force-raw=on"
  qemu-system-x86_64 $accel $irqchip -smp "$cpus" -m 512 -display none -no-reboot -serial "file:$tmp/serial" \
    -bios "$1" -kernel "$kernel" -initrd "$2" -append "$3" $tbl $SEV > "$tmp/qemu.log" 2>&1 &
  pid=$!
  n=0
  until grep -q "$4" "$tmp/serial" || [ $n -ge 600 ]; do sleep 0.1; n=$((n + 1)); done
  kill $pid 2>/dev/null; wait $pid 2>/dev/null || true
  grep -q "$4" "$tmp/serial"
}
check() {   # NAME ROM INITRD APPEND PATTERN [TABLE]
  if run "$2" "$3" "$4" "$5" "$6"; then echo "pass: $1"
  else echo "FAIL: $1 (wanted '$5')"; tail -n 5 "$tmp/serial" "$tmp/qemu.log"; exit 1; fi
}

all_cpus() {
  grep -qE "smp: Brought up .* $cpus CPUs?([^0-9]|$)" "$tmp/serial" && echo "      $cpus CPUs up" && return
  echo "FAIL: Linux did not start all $cpus CPUs"; grep "smp:\|smpboot:" "$tmp/serial"; exit 1
}

cmd="console=ttyS0 snpfw=test"
"$here/build.sh" "$tmp/measure.rom" fw_rom_measure
check "measure" "$tmp/measure.rom" "$tmp/initrd" "$cmd" "snpfw: stop"
k=$(sed -n 's/^k=//p' "$tmp/serial"); i=$(sed -n 's/^i=//p' "$tmp/serial"); c=$(sed -n 's/^c=//p' "$tmp/serial")
[ "$i" = "$(sha256sum < "$tmp/initrd" | cut -c1-64)" ] || { echo "FAIL: initrd digest $i"; exit 1; }
[ "$c" = "$(printf '%s\0' "$cmd" | sha256sum | cut -c1-64)" ] || { echo "FAIL: cmdline digest $c"; exit 1; }
echo "      kernel $k (setup ++ kernel, as fw_cfg serves them)"

"$here/build.sh" "$tmp/boot.rom"
python3 -I "$here/mktable.py" "$tmp/table" "$k" "$i" "$c"
T=$tmp/table
check "boot reaches /init" "$tmp/boot.rom" "$tmp/initrd" "$cmd" "snpfw-init: up, cmdline: $cmd" $T
all_cpus
check "other command line stops (5)" "$tmp/boot.rom" "$tmp/initrd" "$cmd x" "snpfw: stop 0x0*5$" $T
check "other initrd stops (5)" "$tmp/boot.rom" "$tmp/initrd2" "$cmd" "snpfw: stop 0x0*5$" $T
check "no table stops (4)" "$tmp/boot.rom" "$tmp/initrd" "$cmd" "snpfw: stop 0x0*4$"
real=$cpus; cpus=65
check "65 CPUs stop (10)" "$tmp/boot.rom" "$tmp/initrd" "$cmd" "snpfw: stop 0x0*a$" $T
cpus=$real

# Under SEV (needs /dev/sev): QEMU builds and measures the table itself, from what it serves.
# The CPU model must show CPUID 0x8000001f (SEV, the C-bit): QEMU's default, qemu64, does not,
# and Linux then runs without finding SEV, silent.  QEMU_SEV_CPU picks another (EPYC-Milan...).
if [ -c /dev/sev ] && [ -r /dev/sev ] && [ -w /dev/sev ]; then
  SEV="-cpu ${QEMU_SEV_CPU:-EPYC} -machine confidential-guest-support=sev0 -object sev-guest,id=sev0,cbitpos=51,reduced-phys-bits=1,kernel-hashes=on"
  check "SEV: boot reaches /init" "$tmp/boot.rom" "$tmp/initrd" "$cmd" "snpfw-init: up, cmdline: $cmd"
  all_cpus
  grep -m1 -i "memory encryption\|SEV" "$tmp/serial" | sed 's/^/      /'
else
  echo "skip: SEV (no usable /dev/sev)"
fi
