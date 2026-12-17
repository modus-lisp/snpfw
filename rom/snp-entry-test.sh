#!/bin/sh
# rom/snp-entry-test.sh -- fw_reset32's SEV-SNP path (lean/Snpfw/Proofs/Snp32.lean) under KVM,
# without SNP.
#
#  * the #GP handler (rom/start.S): a ROM built with -DGP_TEST=MSR reads an MSR KVM faults on
#    and halts: EAX = EDX = 0, ESP back at 0x9000 (M32's rdmsr rule); the same fault at any other
#    address (-DGP_STRAY), as a host can inject one, halts in the handler; and the ROM as built
#    serves fw_reset32's RDMSR and nothing else;
#  * a ROM built with -DEXC_TEST faults in 64-bit mode: the handler stops on its own stack (IST1),
#    and an NMI after that starts at the same top instead of below;
#  * a ROM built with -DSNP_TEST=7 enters fw_reset32 after its RDMSR with EAX = 7 (SEV, ES,
#    SNP; only the read is faked), and a CPUID page is loaded at 0x13000:
#  * leaf 0x8000001F's entry (not the first) with EBX[5:0] = 51 or 47: the tables at
#    0x1000-0x8fff are `entry (2^cpos)` (`ptbytes`) but for the accessed and dirty bits the
#    CPU's walk may set, saved once the run has stopped (the C-bit is not a real one here, so
#    paging faults: QEMU pauses on the triple fault);
#  * a count of 0, a count of 65, no 0x8000001F entry, one with ECX_IN 1 only, EBX[5:0] = 31
#    or 52: halted at the hlt (fw_reset32 + 104; EIP is past it).
set -e
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
(cd "$here/../lean" && lake build ptbytes >/dev/null)
ROM_CPPFLAGS="-DGP_TEST=0xc0012345" "$here/build.sh" "$tmp/gp.rom"
(sleep 2; echo "info registers"; sleep 1; echo quit) |
  qemu-system-x86_64 -enable-kvm -m 64 -display none -no-reboot -bios "$tmp/gp.rom" \
    -monitor stdio 2>&1 | tr -d '\033' > "$tmp/qemu.log" || true
if grep -aq "EAX=00000000 EBX=[0-9a-f]* ECX=c0012345 EDX=00000000" "$tmp/qemu.log" &&
   grep -aq "ESP=00009000" "$tmp/qemu.log" && grep -aq "HLT=1" "$tmp/qemu.log"; then
  echo "pass: #GP on RDMSR: EDX:EAX = 0, the frame popped"
else echo "FAIL: #GP handler"; grep -a "EAX=\|ESP=\|EIP=" "$tmp/qemu.log"; exit 1; fi
ROM_CPPFLAGS="-DGP_TEST=0xc0012345 -DGP_STRAY" "$here/build.sh" "$tmp/gp2.rom"
(sleep 2; echo "info registers"; sleep 1; echo quit) |
  qemu-system-x86_64 -enable-kvm -m 64 -display none -no-reboot -bios "$tmp/gp2.rom" \
    -monitor stdio 2>&1 | tr -d '\033' > "$tmp/qemu.log" || true
if grep -aq "EAX=12345678 EBX=[0-9a-f]* ECX=c0012345 EDX=12345678" "$tmp/qemu.log" &&
   grep -aq "ESP=00008ff0" "$tmp/qemu.log" && grep -aq "HLT=1" "$tmp/qemu.log"; then
  echo "pass: #GP anywhere else: halted, nothing popped"
else echo "FAIL: stray #GP"; grep -a "EAX=\|ESP=\|EIP=" "$tmp/qemu.log"; exit 1; fi
"$here/build.sh" "$tmp/real.rom"
if python3 - "$tmp/real.rom" <<'PY'
import struct, sys
d = open(sys.argv[1], 'rb').read()
e = d.find(bytes.fromhex('b9310101c00f3289c3'))                # fw_reset32
h = d.find(bytes.fromhex('817c2404') + struct.pack('<I', 0xffff0000 + e + 5))  # cmpl $, 4(%esp)
sys.exit(not (e > 0 and h > 0 and d[e + 5:e + 7] == b'\x0f\x32'))
PY
then echo "pass: the ROM's #GP handler serves fw_reset32's RDMSR"
else echo "FAIL: the #GP handler's address"; exit 1; fi
ROM_CPPFLAGS="-DEXC_TEST" "$here/build.sh" "$tmp/exc.rom"
(sleep 2; echo "info registers"; sleep 1; echo nmi; sleep 1; echo "info registers"; sleep 1; echo quit) |
  qemu-system-x86_64 -enable-kvm -m 256 -display none -no-reboot -bios "$tmp/exc.rom" \
    -serial file:"$tmp/serial" -monitor stdio 2>&1 | tr -d '\033' > "$tmp/qemu.log" || true
if grep -aq "exception 0000000000000006" "$tmp/serial" && grep -aq "exception 0000000000000002" "$tmp/serial" &&
   [ "$(grep -ao 'RSP=0000000000070[67][0-9a-f]*' "$tmp/qemu.log" | wc -l)" = 2 ] &&
   [ "$(grep -ao 'RSP=[0-9a-f]*' "$tmp/qemu.log" | sort -u | wc -l)" = 1 ]; then
  echo "pass: 64-bit exceptions: each on the same stack, $(grep -ao 'RSP=[0-9a-f]*' "$tmp/qemu.log" | head -1)"
else echo "FAIL: exception stacks"; cat "$tmp/serial"; grep -a "RSP=" "$tmp/qemu.log"; exit 1; fi
ROM_CPPFLAGS="-DSNP_TEST=7" "$here/build.sh" "$tmp/snp.rom"
# fw_reset32: snpEntry's first bytes, at 0xffff0000 + offset
ent=$(python3 -c "import sys; d=open(sys.argv[1],'rb').read(); i=d.find(bytes.fromhex('b93101' '01c00f3289c3')); assert i>0 and d.find(bytes.fromhex('b9310101c00f3289c3'),i+1)<0; print('%x' % (0xffff0000+i+105))" "$tmp/snp.rom")

# page FILE COUNT [EAX_IN ECX_IN EBX]...: a CPUID page
page() {
  python3 - "$@" <<'PY'
import struct, sys
a = sys.argv[1:]; out = a[0]; cnt = int(a[1], 0); ents = a[2:]
d = struct.pack('<IIQ', cnt, 0, 0)
for k in range(0, len(ents), 3):
    ei, ci, ebx = (int(x, 0) for x in ents[k:k + 3])
    d += struct.pack('<IIQQIIIIQ', ei, ci, 0, 0, 0, ebx, 0, 0, 0)
open(out, 'wb').write(d.ljust(4096, b'\0'))
PY
}
# run PAGE MONITOR-COMMAND
run() {
  (sleep 3; echo "$2"; sleep 1; echo quit) |
    qemu-system-x86_64 -enable-kvm -m 64 -display none -no-reboot -bios "$tmp/snp.rom" \
      -action reboot=shutdown -action shutdown=pause \
      -device loader,file="$1",addr=0x13000,force-raw=on -monitor stdio > "$tmp/qemu.log" 2>&1 || true
}
for cpos in 51 47; do
  page "$tmp/p" 3 1 0 0x11 0x8000001f 1 0x2f 0x8000001f 0 $((0x100 + cpos))
  run "$tmp/p" "pmemsave 0x1000 0x8000 \"$tmp/mem\""
  "$here/../lean/.lake/build/bin/ptbytes" "$cpos" "$tmp/want"
  if python3 -c "import sys; a, b = (bytearray(open(f, 'rb').read()) for f in sys.argv[1:])
for i in range(0, len(a), 8): a[i] &= 0x9f; b[i] &= 0x9f
sys.exit(a != b or len(a) != 0x8000)" "$tmp/mem" "$tmp/want"; then echo "pass: SNP, CPUID page C-bit $cpos: page tables"
  else echo "FAIL: SNP, C-bit $cpos"; cat "$tmp/qemu.log"; cmp "$tmp/mem" "$tmp/want" | head -3; exit 1; fi
done
halt() {
  name=$1; shift
  page "$tmp/p" "$@"
  run "$tmp/p" "info registers"
  if grep -aqi "EIP=0*$ent .*HLT=1" "$tmp/qemu.log"; then echo "pass: SNP, $name: hlt"
  else echo "FAIL: SNP, $name: not at the hlt ($ent)"; grep -i "EIP=" "$tmp/qemu.log"; exit 1; fi
}
halt "count 0" 0 0x8000001f 0 0x33
halt "count 65" 65 0x8000001f 0 0x33
halt "no leaf" 2 1 0 0x33 0x80000000 0 0x33
halt "subleaf 1 only" 1 0x8000001f 1 0x33
halt "C-bit 31" 1 0x8000001f 0 0x1f
halt "C-bit 52" 1 0x8000001f 0 0x34
