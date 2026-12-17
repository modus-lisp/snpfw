#!/bin/sh
# test/handlers.sh -- lean/Snpfw/Gen/Handlers.lean is what rom/handlers.S assembles to, the ROM has it, and
# objdump reads each of its instructions as Lean's decoder does (Fwl/Asm.lean, decodeA).
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 -I "$here/lean/mkhandlers.py" "$tmp"
cmp "$tmp/Handlers.lean" "$here/lean/Snpfw/Gen/Handlers.lean"
"$here/rom/build.sh" "$tmp/boot.rom"
(cd "$here/lean" && lake env lean ../test/handlers.lean) > "$tmp/lean.txt"
python3 -I - "$tmp/boot.rom" "$tmp/Handlers.lean" "$tmp/lean.txt" "$tmp/code.bin" <<'PY'
import re, subprocess, sys
rom = open(sys.argv[1], 'rb').read()
src = open(sys.argv[2]).read()
code = bytes(int(x, 16) for x in re.findall(r'0x([0-9A-F]{2})\b', src[src.index('def code'):src.index('def globals')]))
assert rom[0xf400:0xf400 + len(code)] == code
print(f"handlers: {len(code)} bytes, the ROM's = Lean's = rom/handlers.S's")

BASE = 0xfffff400
end = int(re.search(r'def exc_msg : Nat := (\w+)', src)[1], 0)      # the strings follow the code
open(sys.argv[4], 'wb').write(code[:end])
dump = subprocess.run(['objdump', '-D', '-w', '-b', 'binary', '-m', 'i386:x86-64', '-M', 'intel',
                       f'--adjust-vma={BASE:#x}', sys.argv[4]], check=True, capture_output=True, text=True).stdout
R32 = dict(zip('eax ecx edx ebx esp ebp esi edi'.split(), 'rax rcx rdx rbx rsp rbp rsi rdi'.split()))
R32.update({f'r{i}d': f'r{i}' for i in range(8, 16)})
def canon(s):
    """What decodeA does not tell apart, as it has no need to: `mov r32, imm` zero-extends; LEA's address is computed."""
    s = re.sub(r'\s+', ' ', s).strip()
    if m := re.fullmatch(r'lea (\w+),\[rip\+\w+\] # (\w+)', s): return f'lea {m[1]},{m[2]}'
    if m := re.fullmatch(r'(l[gi]dt) \[rip\+\w+\] # (\w+)', s): return f'{m[1]} {m[2]}'
    if m := re.fullmatch(r'invlpg (?:BYTE PTR )?ds:(\w+)', s): return f'invlpg {m[1]}'
    if m := re.fullmatch(r'movabs (\w+),(0x\w+)', s): return f'mov {m[1]},{m[2]}'
    if m := re.fullmatch(r'mov (\w+),(0x\w+)', s): return f'mov {R32.get(m[1], m[1])},{m[2]}'
    if m := re.fullmatch(r'(sh[lr]|rol) (\w+),1', s): return f'{m[1]} {m[2]},0x1'
    return s
theirs = []
for l in dump.splitlines():
    if m := re.match(r'\s*([0-9a-f]+):\t([0-9a-f ]+)\t(.*)', l):
        theirs.append(f'{int(m[1], 16) - BASE} {len(m[2].split())} {canon(m[3])}')
ours = open(sys.argv[3]).read().splitlines()
for a, b in zip(ours, theirs):
    if a != b: sys.exit(f'decodeA: {a}\nobjdump: {b}')
assert len(ours) == len(theirs) > 300, (len(ours), len(theirs))
print(f"handlers: {len(ours)} instructions, objdump's = decodeA's")
PY
