#!/bin/sh
# rom/build.sh OUT.rom [MAIN] -- the 64 KB ROM, every byte written by Lean (fwlc --image: lean/Snpfw/Fwl/RomFile.lean, proved in
# lean/Snpfw/Proofs/RomFile.lean).  No assembler or linker.
# MAIN is fw_rom_main (measured boot, the default) or fw_rom_measure (print the digests).
# With ROM_CPPFLAGS (the instrumented ROMs of some tests) it is rom/build-gnu.sh's, from the sources.
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
[ -z "$ROM_CPPFLAGS" ] || exec "$here/rom/build-gnu.sh" "$@"
(cd "$here/lean" && lake build fwlc >/dev/null)
"$here/lean/.lake/build/bin/fwlc" "$1" --image "${2:-fw_rom_main}"
