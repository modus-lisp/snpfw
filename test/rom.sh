#!/bin/sh
# test/rom.sh -- the ROM Lean writes (rom/build.sh) is the one GNU as, ld and objcopy make of the same parts.
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for m in fw_rom_main fw_rom_measure; do
  "$here/rom/build.sh" "$tmp/lean.rom" $m
  "$here/rom/build-gnu.sh" "$tmp/gnu.rom" $m
  cmp "$tmp/lean.rom" "$tmp/gnu.rom"
done
echo "rom: Lean's file = as, ld and objcopy's, both mains"
