#!/bin/sh
# rom/snp-offline.sh -- what an SEV-SNP launch of the ROM depends on, checked without SNP:
#   1. QEMU's OWN parsers (compiled from a QEMU source tree, $QEMU_SRC, verbatim: the OVMF
#      table, the SEV metadata, the SEV-ES reset block) find in the built ROM exactly what
#      lean/Snpfw/Fwl/Footer.lean's footer_qemu says; with one footer byte zeroed they find nothing;
#   2. sev-snp-measure (if installed) can compute the ROM's SNP launch measurement.
# test/qemu-parse.c is modus's test/snp/stage0-qemu-parse.c (snp-stage0), plus the hashes entry.
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
QEMU_SRC=${QEMU_SRC:?set QEMU_SRC to a QEMU source tree}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
ok() { echo "pass: $*"; }
die() { echo "FAIL: $*"; exit 1; }
sh "$here/rom/build.sh" "$tmp/fw.rom"
cd "$tmp"
s=$(grep -n "^sev_es_parse_reset_block" "$QEMU_SRC/target/i386/sev.c" | cut -d: -f1)
e=$(grep -n "^static void seg_to_vmsa" "$QEMU_SRC/target/i386/sev.c" | cut -d: -f1)
sed -n "$((s - 1)),$((e - 1))p" "$QEMU_SRC/target/i386/sev.c" > reset.inc
awk '/^static const int bytes_after_table_footer/,/^void x86_firmware_configure/' \
    "$QEMU_SRC/hw/i386/pc_sysfw_ovmf.c" | sed '$d' > ovmf.inc
awk '/^static OvmfSevMetadata \*ovmf_sev_metadata_table;/,/^static SevAttestationReport/' \
    "$QEMU_SRC/target/i386/sev.c" | sed '$d' > meta.inc
gcc -w -o qemu-parse "$here/test/qemu-parse.c" -I.
./qemu-parse fw.rom > parse.txt || { cat parse.txt; die "QEMU's parsers reject the ROM"; }
sed 's/^/    /' parse.txt
cat > want.txt <<'W'
reset_addr 0xfffffe70
metadata version 1, 7 descriptors
desc 0x00001000 +0x8000 type 1
desc 0x00011000 +0x1000 type 1
desc 0x00012000 +0x1000 type 16
desc 0x00013000 +0x1000 type 3
desc 0x00014000 +0x1000 type 2
desc 0x00020000 +0x10000 type 1
desc 0x00070000 +0x10000 type 1
hashes 0x12000 +0x1000
W
cmp -s parse.txt want.txt && ok "QEMU $(cat "$QEMU_SRC/VERSION")'s parsers: reset block, 7 descriptors, hashes area (= footer_qemu)" \
  || { diff want.txt parse.txt; die "QEMU's parse differs from footer_qemu"; }
[ "$(od -An -tx1 -j $((0xFE70)) -N24 fw.rom | tr -d ' \n')" = "fa66b9300101c066b8060000006631d20f30f30f01d9ebf8" ] && ok "AP hold loop at 0xfffffe70" || die "AP park bytes"
cp fw.rom nofooter.rom
printf '\000' | dd of=nofooter.rom bs=1 seek=$((65536 - 48)) conv=notrunc 2>/dev/null
./qemu-parse nofooter.rom > /dev/null 2>&1 && die "QEMU's parser took a ROM without the footer" \
  || ok "control: one footer byte zeroed, QEMU finds nothing"
if command -v sev-snp-measure > /dev/null; then
  m=$(sev-snp-measure --mode snp --vcpus 1 --vcpu-type EPYC-Milan --ovmf fw.rom) \
    && ok "sev-snp-measure: SNP launch measurement $m" || die "sev-snp-measure failed"
else echo "skip: sev-snp-measure not installed"; fi
