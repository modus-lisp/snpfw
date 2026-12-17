#!/bin/sh
# rom/build-gnu.sh OUT.rom [MAIN] -- the same 64 KB as rom/build.sh, put together by GNU as, ld and objcopy: test/rom.sh compares
# the two, and the tests' instrumented ROMs (ROM_CPPFLAGS) are made here.  The ROM that boots is not.  Lean's bytes (start.S, the reset code's 32-bit part,
# handlers.S, the footer and the FWL units), compiled by the
# verified compiler in lean/Snpfw/Fwl (the Deep/ files fwl.lisp exports must be current).
# MAIN is fw_rom_main (measured boot, the default) or fw_rom_measure (print the digests).
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
out=$1; main=${2:-fw_rom_main}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
# the verified compiler (lean/Snpfw/Fwl) on Snpfw.Linked.rom: fwcfg sha256 hashes linux boot rom,
# linked into one file; Snpfw.Linked proves each procedure of exactly this program correct
(cd "$here/lean" && lake build fwlc >/dev/null)
"$here/lean/.lake/build/bin/fwlc" "$tmp/fw.s" --rom-bin $main
as --64 -o "$tmp/fw.o" "$tmp/fw.s"
case "$ROM_CPPFLAGS" in *PT_TEST*) r32=--reset32-pt;; *) r32=--reset32;; esac
"$here/lean/.lake/build/bin/fwlc" "$tmp/r32.s" $r32
as --64 -o "$tmp/r32.o" "$tmp/r32.s"
"$here/lean/.lake/build/bin/fwlc" "$tmp/foot.s" --footer
as --64 -o "$tmp/foot.o" "$tmp/foot.s"
# the exception handlers and the GHCB code: Lean's bytes, made from rom/handlers.S by lean/mkhandlers.py;
# a trace or an exception test build takes the source itself
case "$ROM_CPPFLAGS" in
  *SNP_TRACE*|*EXC_TEST*) cc -c $ROM_CPPFLAGS -o "$tmp/hand.o" "$here/rom/handlers.S" ;;
  *) "$here/lean/.lake/build/bin/fwlc" "$tmp/hand.s" --handlers; as --64 -o "$tmp/hand.o" "$tmp/hand.s" ;;
esac
# the reset vector, the 16-bit start, the 32-bit #GP handler: rom/start.S, the same way; a test build takes the source
case "$ROM_CPPFLAGS" in
  *_TEST*) cc -c $ROM_CPPFLAGS -o "$tmp/start.o" "$here/rom/start.S" ;;
  *) "$here/lean/.lake/build/bin/fwlc" "$tmp/start.s" --start; as --64 -o "$tmp/start.o" "$tmp/start.s" ;;
esac
objs="$tmp/start.o $tmp/fw.o $tmp/r32.o $tmp/foot.o $tmp/hand.o"
ld -nostdlib -T "$here/rom/rom.ld" -o "$tmp/rom.elf" $objs
objcopy -O binary "$tmp/rom.elf" "$out"
size=$(stat -c %s "$out")
[ "$size" = 65536 ] || { echo "rom/build-gnu.sh: $out is $size bytes, not 65536" >&2; exit 1; }
