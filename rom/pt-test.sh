#!/bin/sh
# rom/pt-test.sh -- the page tables fw_reset32 builds, byte for byte, are the ones
# lean/Snpfw/Proofs/PageTables.lean proves things about (`entry`).  For each C-bit position,
# a ROM built with -DPT_TEST=CPOS takes that position as CPUID's, builds the tables and
# halts before paging is on; QEMU's monitor saves 0x1000-0x8fff, and `ptbytes` writes what
# `entry` says is there.
set -e
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
accel=${QEMU_ACCEL:--enable-kvm}
(cd "$here/../lean" && lake build ptbytes >/dev/null)
for cpos in 47 51; do
  ROM_CPPFLAGS="-DPT_TEST=$cpos" "$here/build.sh" "$tmp/pt.rom"
  (sleep 3; echo "pmemsave 0x1000 0x8000 \"$tmp/mem\""; sleep 1; echo quit) |
    qemu-system-x86_64 $accel -m 64 -display none -no-reboot -bios "$tmp/pt.rom" \
      -monitor stdio > "$tmp/qemu.log" 2>&1 || true
  "$here/../lean/.lake/build/bin/ptbytes" "$cpos" "$tmp/want"
  if cmp -s "$tmp/mem" "$tmp/want"; then echo "pass: page tables, C-bit $cpos"
  else echo "FAIL: page tables, C-bit $cpos"; cat "$tmp/qemu.log"; cmp "$tmp/mem" "$tmp/want" | head -3; exit 1; fi
done
