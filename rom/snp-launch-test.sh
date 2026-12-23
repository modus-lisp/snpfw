#!/bin/sh
# rom/snp-launch-test.sh KERNEL -- launch the boot ROM as a real SEV-SNP guest's firmware.
#
# Needs /dev/sev (read-write), KVM with kvm_amd sev_snp=Y, and QEMU >= 9.1 ($QEMU).  Without a
# usable /dev/sev it still runs QEMU, as a dry run: QEMU must accept every option and stop only
# at opening the SEV device, so the command line is checked before the hardware is there.
#
# KERNEL is a bzImage, or `stub` for rom/stub-kernel.sh's, which only says it was handed over.
#
# What a run tells (docs/snp.md):
#   launch error    QEMU or the PSP refused the launch (the footer, the metadata, the policy);
#   still running   with nothing on the serial port, the guest sits at a hlt: fw_reset32's entry
#                   refused the CPUID page, or SEV_STATUS was not 7 (Proofs/Snp32.lean);
#   snpfw: stop N   the ROM stopped (Proofs/Halt.lean's table: 1-2 validation, 4-5 hashes...);
#   snpfw: #VC, snpfw: exception
#                   rom/handlers.S met a #VC it does not serve, or another exception;
#   stub's line     the measured boot ran under SEV-SNP and handed over: steps 1-4;
#   guest terminated
#                   the guest asked the hypervisor to end it (GHCB terminate; QEMU logs "SEV
#                   termination (reason set: S code: C)"): set 0xf is rom/handlers.S (code 1 the GHCB
#                   protocol version, 0 any other: a refused GHCB, MSR write), set 0 Linux (an unserved #VC
#                   or a missing CC blob in the decompressor, the serial port tells which);
#   guest shutdown  the guest ended with nothing on the serial port or in QEMU's log;
#   /init reached   the whole boot ran (step 5).
#   report          SNP_REPORT=DIR (a kernel's lib/modules/VERSION, whose sev-guest driver is a
#                   module: Debian's 6.12 cloud kernel): /init (rom/report-init.c) loads it and
#                   asks the PSP for an attestation report; its MEASUREMENT must equal
#                   cl-sev-snp's for this ROM, kernel, initrd and command line (rom/verify.lisp), and its
#                   REPORT_DATA what /init asked for.  With SNP_VCEK=DIR the report's signature
#                   must also verify up to AMD's Milan root key, and rom/verify.lisp checks the
#                   signed report's own measurement, REPORT_DATA, policy ($SNP_POLICY, default
#                   QEMU's 0x30000) and TCB (at least $SNP_MIN_TCB, default this chip's) too
#                   (the VCEK and AMD's certificates are fetched once from AMD's key server into DIR,
#                   AMD's revocation list, which must be current and not have the ASK, every time).
# The kernel must be built with CONFIG_AMD_MEM_ENCRYPT.  SNP_ROM=FILE launches FILE in place of
# the built ROM.  $LISP (default sbcl; modus too) runs verify.lisp.  SNP_CPUS=N gives the guest N CPUs (default 1); Linux must start them all.
set -e
here=$(cd "$(dirname "$0")" && pwd)
kernel=${1:?usage: rom/snp-launch-test.sh KERNEL}
QEMU=${QEMU:-qemu-system-x86_64}
CPU=${SNP_CPU:-EPYC-Milan}
LISP=${LISP:-sbcl}
WAIT=${SNP_WAIT:-20}
cpus=${SNP_CPUS:-1}
tmp=$(mktemp -d)   # SNP_SERIAL=FILE keeps the serial log
trap 'set +e; [ -n "$pid" ] && kill $pid 2>/dev/null; [ -n "$SNP_SERIAL" ] && cp "$tmp/serial" "$SNP_SERIAL"; rm -rf "$tmp"' EXIT
pid=

if [ "$kernel" = stub ]; then sh "$here/stub-kernel.sh" "$tmp/stub"; kernel=$tmp/stub; fi
mkdir -p "$tmp/root/proc" "$tmp/root/dev" "$tmp/root/lib"
if [ -n "$SNP_REPORT" ]; then
  cc -static -O1 -o "$tmp/init" "$here/report-init.c"
  # sev-guest and, in load order, what it needs that may be a module (gcm(aes) for the
  # messages to the PSP, tsm and configfs); those built in are not found, and skipped
  for m in crypto_null gf128mul ghash-generic gcm configfs tsm sev-guest; do
    f=$(find "$SNP_REPORT" -name "$m.ko*" | head -1)
    if [ -z "$f" ]; then
      [ "$m" != sev-guest ] && continue
      echo "FAIL: no sev-guest module under $SNP_REPORT"; exit 1
    fi
    case "$f" in *.xz) xz -dc "$f";; *.zst) zstd -dc "$f";; *) cat "$f";; esac > "$tmp/root/lib/$m.ko"
    echo "/lib/$m.ko" >> "$tmp/root/lib/load-order"
  done
  done_re="snpfw-report: (end|fail)"
else
  cc -static -O1 -o "$tmp/init" "$here/test-init.c"
  done_re="snpfw-init: up"
fi
cp "$tmp/init" "$tmp/root/init"
(cd "$tmp/root" && find . | cpio -o -H newc 2>/dev/null) > "$tmp/initrd"
if [ -n "$SNP_ROM" ]; then cp "$SNP_ROM" "$tmp/boot.rom"   # a given ROM (the controls)
else "$here/build.sh" "$tmp/boot.rom" > /dev/null; fi

dev=/dev/sev; dry=
if ! { [ -c /dev/sev ] && [ -r /dev/sev ] && [ -w /dev/sev ]; }; then
  dry=1; dev=$tmp/no-sev-device
  echo "dry run: no usable /dev/sev; QEMU must stop at opening the SEV device"
fi

cmd="console=ttyS0 snpfw=snp${SNP_APPEND:+ $SNP_APPEND}"   # SNP_APPEND: more, e.g. earlyprintk=serial
"$QEMU" -enable-kvm -cpu "$CPU" -smp "$cpus" -m 512 \
  -machine q35,confidential-guest-support=sev0,memory-backend=ram1 \
  -object memory-backend-memfd,id=ram1,size=512M,share=true,prealloc=false \
  -object "sev-snp-guest,id=sev0,cbitpos=51,reduced-phys-bits=1,kernel-hashes=on,sev-device=$dev" \
  -bios "$tmp/boot.rom" -kernel "$kernel" -initrd "$tmp/initrd" -append "$cmd" \
  -display none -no-reboot -d guest_errors -serial "file:$tmp/serial" > "$tmp/qemu.log" 2>&1 &
pid=$!

n=0
while kill -0 $pid 2>/dev/null && [ $n -lt $((WAIT * 10)) ]; do
  grep -aqE "$done_re|snpfw-stub: handed over|snpfw: (stop|#VC|exception)" "$tmp/serial" \
    2>/dev/null && break
  sleep 0.1; n=$((n + 1))
done
running=; kill -0 $pid 2>/dev/null && running=1
if [ -z "$running" ]; then wait $pid && rc=0 || rc=$?; fi

if [ -n "$dry" ]; then
  [ -z "$running" ] || { echo "FAIL: dry run: QEMU kept running"; exit 1; }
  if grep -q "$dev" "$tmp/qemu.log"; then
    echo "pass: dry run: QEMU ($("$QEMU" --version | head -1 | sed 's/.*version //')) took every option and stopped at the SEV device:"
    sed 's/^/      /' "$tmp/qemu.log"; exit 0
  fi
  echo "FAIL: dry run: QEMU stopped before the SEV device:"; cat "$tmp/qemu.log"; exit 1
fi

show() { [ -s "$tmp/serial" ] && sed 's/^/      serial: /' "$tmp/serial"
         [ -s "$tmp/qemu.log" ] && sed 's/^/      qemu: /' "$tmp/qemu.log"; true; }
if grep -aqE "snpfw-init: up|snpfw-report: measurement" "$tmp/serial" &&
   ! grep -aqE "smp: Brought up .* $cpus CPUs?([^0-9]|$)" "$tmp/serial"; then
  echo "FAIL: SNP: Linux did not start all $cpus CPUs:"
  grep -a "smp:\|smpboot:" "$tmp/serial" | sed 's/^/      /'; exit 1
fi
if [ -n "$SNP_REPORT" ] && grep -aq "snpfw-report: measurement" "$tmp/serial"; then
  got=$(grep -a "snpfw-report: measurement" "$tmp/serial" | head -1 | awk '{print $3}' | tr -d '\r')
  data=$(grep -a "snpfw-report: report_data" "$tmp/serial" | head -1 | awk '{print $3}' | tr -d '\r')
  # cl-sev-snp on $LISP (rom/verify.lisp); its answer is the last line
  want=$(LISP=$LISP "$here/verify.lisp" measure "$tmp/boot.rom" "$kernel" "$tmp/initrd" "$cmd" "$cpus" 2>/dev/null | tail -1)
  [ -n "$want" ] || want="(rom/verify.lisp failed)"
  sent=$(awk 'BEGIN { for (i = 0; i < 64; i++) printf "%02x", i }')
  grep -a "snpfw-report: version" "$tmp/serial" | sed 's/^/      /'
  echo "      measurement in the report: $got"
  echo "      cl-sev-snp on $(basename "$LISP"): $want"
  sig=ok
  if command -v sev-snp-measure > /dev/null; then   # a cross-check, if it is there
    other=$(sev-snp-measure --mode snp --vcpus "$cpus" --vcpu-type "$CPU" --ovmf "$tmp/boot.rom" \
              --kernel "$kernel" --initrd "$tmp/initrd" --append "$cmd") || other="(failed)"
    [ "$other" = "$want" ] && echo "      sev-snp-measure: the same" || { sig=; echo "      sev-snp-measure: $other"; }
  fi
  if [ -n "$SNP_VCEK" ]; then
    grep -a "snpfw-report: report+" "$tmp/serial" | awk '{printf "%s", $3}' | tr -d '\r' | xxd -r -p > "$tmp/report"
    at() { od -An -v -tx1 -j "$1" -N "$2" "$tmp/report" | tr -d ' \n'; }
    spl() { od -An -tu1 -j "$1" -N 1 "$tmp/report" | tr -d ' '; }
    chip=$(at 416 64); vcek=$SNP_VCEK/vcek-$(at 416 8)-$(at 384 8).der; chain=$SNP_VCEK/cert_chain-Milan.pem; crl=$SNP_VCEK/crl-Milan.der
    kds=https://kdsintf.amd.com/vcek/v1/Milan   # what it sends is checked, up to the root key verify.lisp has
    mkdir -p "$SNP_VCEK"
    [ -s "$chain" ] || curl -fsS -o "$chain" "$kds/cert_chain"
    [ -s "$vcek" ] || curl -fsS -o "$vcek" "$kds/$chip?blSPL=$(spl 384)&teeSPL=$(spl 385)&snpSPL=$(spl 390)&ucodeSPL=$(spl 391)"
    # the revocation list changes: fetch it every time.  If that fails, the last one will do while it is current
    # (verify.lisp checks that); with none, the report does not verify.
    if curl -fsS -o "$tmp/crl" "$kds/crl"; then cp "$tmp/crl" "$crl"; fi
    # the lowest TCB accepted: this chip's levels in December 2026; raise it as AMD's security bulletins require
    min_tcb=${SNP_MIN_TCB:-04000000000017d5}
    if LISP=$LISP "$here/verify.lisp" report "$tmp/report" "$chain" "$vcek" "$crl" "$want" "$sent" "$min_tcb" > "$tmp/sig" 2>/dev/null
    then :; else sig=; fi
    echo "      signature: $(tail -1 "$tmp/sig")"
  fi
  if [ "$got" = "$want" ] && [ "$data" = "$sent" ] && [ -n "$sig" ]; then
    echo "pass: SNP: the PSP's attestation report carries the launch measurement computed for this"
    echo "      ROM, kernel, initrd and command line${SNP_VCEK:+, signed by this chip's VCEK}"; exit 0
  fi
  [ "$data" = "$sent" ] || echo "      REPORT_DATA is not what /init sent: $data"
  echo "FAIL: SNP: the attestation report does not match"; exit 1
elif [ -n "$SNP_REPORT" ] && grep -aq "snpfw-report: fail" "$tmp/serial"; then
  echo "FAIL: SNP: /init could not get a report:"; grep -a "snpfw-report: fail" "$tmp/serial" | sed 's/^/      /'
  exit 1
elif grep -q "snpfw-init: up" "$tmp/serial" 2>/dev/null; then
  [ -z "$SNP_REPORT" ] || { echo "FAIL: SNP: /init ran but printed no report:"; show; exit 1; }
  echo "pass: SNP: the measured boot reached /init ($cpus CPUs)"; exit 0
elif grep -q "snpfw-stub: handed over" "$tmp/serial" 2>/dev/null; then
  echo "pass: SNP: the measured boot ran (RAM validated, blobs fetched and verified) and handed"
  echo "      over to the stub kernel:"; grep -a "snpfw-stub" "$tmp/serial" | sed "s/^/      /"; exit 0
elif grep -aqE "snpfw: (stop|#VC|exception)" "$tmp/serial" 2>/dev/null; then
  echo "FAIL: SNP: the ROM stopped:"; show; exit 1
elif [ -n "$running" ]; then
  if [ -s "$tmp/serial" ]; then
    echo "FAIL: SNP: the guest is still running after ${WAIT} s:"; show
  else
    echo "FAIL: SNP: the guest is still running after ${WAIT} s with nothing on the serial port:"
    echo "      fw_reset32's entry stopped at its hlt (CPUID page refused, or SEV_STATUS not 7)"
  fi
  exit 1
elif grep -q "SEV termination" "$tmp/qemu.log" 2>/dev/null; then
  echo "FAIL: SNP: the guest asked to be terminated ($(grep -o 'reason set: [^)]*' "$tmp/qemu.log" | head -1)):"
  show; exit 1
elif [ -s "$tmp/qemu.log" ] && grep -qiE "error|fail|sev" "$tmp/qemu.log"; then
  echo "FAIL: SNP: the launch was refused (exit $rc):"; sed 's/^/      /' "$tmp/qemu.log"; exit 1
else
  echo "FAIL: SNP: the guest shut down (exit $rc); KERNEL=stub tells whether the ROM handed over"
  show; exit 1
fi
