#!/bin/sh
# test/start.sh -- lean/Snpfw/Gen/Start.lean is what rom/start.S assembles to, the ROM has it, with fw_reset32
# where start.S's bytes say it is, and objdump reads each instruction as Lean's decoder does
# (Fwl/Start.lean, decode).
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 -I "$here/lean/mkhandlers.py" "$tmp"
cmp "$tmp/Start.lean" "$here/lean/Snpfw/Gen/Start.lean"
"$here/rom/build.sh" "$tmp/boot.rom"
(cd "$here/lean" && lake env lean ../test/start.lean) > "$tmp/lean.txt"
python3 -I - "$tmp/boot.rom" "$tmp/Start.lean" "$tmp/lean.txt" "$tmp/code.bin" <<'PY'
import re, subprocess, sys
rom = open(sys.argv[1], 'rb').read()
src = open(sys.argv[2]).read()
def lst(a, b): return bytes(int(x, 16) for x in re.findall(r'0x([0-9A-F]{2})\b', src[src.index(a):src.index(b)]))
code, reset = lst('def code', '/-- At the reset'), lst('def reset :', '/-! Every label')
assert rom[0xf000:0xf000 + len(code)] == code and rom[0xfff0:] == reset and len(reset) == 16
ent = bytes.fromhex('b9310101c00f3289c3')                      # fw_reset32
assert rom.find(ent) == 0xf180 + 264 and rom.find(ent, 0xf289) < 0
print(f"start: {len(code)} + 16 bytes, the ROM's = Lean's = rom/start.S's; fw_reset32 at 0xfffff288")

def dis(data, addr, vma, mach):
    open(sys.argv[4], 'wb').write(data)
    dump = subprocess.run(['objdump', '-D', '-w', '-b', 'binary', '-m', mach, '-M', 'intel', f'--adjust-vma={vma:#x}',
                           sys.argv[4]], check=True, capture_output=True, text=True).stdout
    for l in dump.splitlines():
        if m := re.match(r'\s*([0-9a-f]+):\t([0-9a-f ]+)\t(.*)', l):
            t = re.sub(r'\s+', ' ', m[3]).strip()
            yield f'{int(m[1], 16) - vma + addr:#x} {len(m[2].split())} {t}'
s32 = int(re.search(r'def start32 : Nat := (\w+)', src)[1], 0)
theirs = [*dis(reset[:3], 0xfffffff0, 0xfff0, 'i8086'), *dis(code[:s32], 0xfffff000, 0xf000, 'i8086'),
          *dis(code[s32:0x53], 0xfffff000 + s32, 0xfffff000 + s32, 'i386')]
ours = open(sys.argv[3]).read().splitlines()
for a, b in zip(ours, theirs):
    if a != b: sys.exit(f'decode:  {a}\nobjdump: {b}')
assert len(ours) == len(theirs) == 26, (len(ours), len(theirs))
print(f"start: {len(ours)} instructions, objdump's = decode's")
PY
