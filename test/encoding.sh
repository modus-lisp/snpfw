#!/bin/sh
# test/encoding.sh -- check lean/Snpfw/Fwl/Encode.lean's bytes against binutils: the ROM's program
# as bytes (fwlc --rom-bin) and as text for GNU as (fwlc --rom), assembled and disassembled by
# objdump, must be the same instructions (branch targets compared as instruction indices).
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
(cd "$here/lean" && lake build fwlc >/dev/null)
"$here/lean/.lake/build/bin/fwlc" "$tmp/txt.s" --rom
"$here/lean/.lake/build/bin/fwlc" "$tmp/bin.s" --rom-bin
as --64 -o "$tmp/txt.o" "$tmp/txt.s"
as --64 -o "$tmp/bin.o" "$tmp/bin.s"
out=$(python3 -I "$here/test/cmpdis.py" "$tmp/txt.o" "$tmp/bin.o")
echo "encoding: $out"
case "$out" in *", 0 differ") ;; *) exit 1 ;; esac
