#!/bin/sh
# Differential test: the x86-64 code the verified compiler (lean/Snpfw/Fwl) emits and the
# Lean definitions fwl.lisp exports, run on the same simulated hosts, must print the same
# traces.  (Lean proves this; the test checks the parts it assumes: the printer, the
# assembler, the harness's primitives.)  Usage: test/run.sh [SEEDS]
# Regenerates Gen/, Deep/, Equiv/ and Linked.lean from src/.
set -e
here=$(cd "$(dirname "$0")/.." && pwd)
out=${SNPFW_BUILD:-$here/build}
seeds=${1:-1000}
mkdir -p "$out"
for src in "$here"/src/*.fw; do
  m=$(basename "$src" .fw)
  M=$(echo "$m" | sed 's/^./\U&/')
  sbcl --script "$here/fwl.lisp" lean "$src" "Snpfw.Gen.$M" "$here/lean/Snpfw/Gen/$M.lean"
  sbcl --script "$here/fwl.lisp" deep "$src" "Snpfw.Deep.$M" "$here/lean/Snpfw/Deep/$M.lean"
done
python3 -I "$here/lean/mkequiv.py" Validate Blob Sha256 Hashes Fwcfg Linux Boot Rom
python3 -I "$here/lean/mklinked.py"
# the verified compiler (lean/Snpfw/Fwl): all the units, linked into one file
(cd "$here/lean" && lake build fwlc >/dev/null)
"$here/lean/.lake/build/bin/fwlc" "$out/fw.s" validate blob sha256 hashes fwcfg linux boot rom
objs="$out/fw.s"
cc -O1 -o "$out/harness" "$here/test/harness.c" $objs
(cd "$here/lean" && lake build >/dev/null)
"$out/harness" "$seeds" > "$out/native.txt"
"$here/lean/.lake/build/bin/difftest" "$seeds" > "$out/lean.txt"
if cmp -s "$out/native.txt" "$out/lean.txt"; then
  echo "difftest: $seeds runs, $(wc -l < "$out/native.txt") lines, identical" \
       "($(grep -c '^ok' "$out/native.txt") returned, $(grep -c '^fail' "$out/native.txt") stopped," \
       "$(grep -c '^st ' "$out/native.txt") stores)"
  # and SHA-256 against an implementation that is not ours
  python3 -I - "$out/native.txt" <<'PY'
import hashlib, sys
lines = open(sys.argv[1]).read().split("\n")
n = bad = 0
for i, l in enumerate(lines):
    if l.startswith("msg "):
        msg, dig = bytes.fromhex(l[4:]), lines[i + 1][7:]
        n += 1
        if hashlib.sha256(msg).hexdigest() != dig: bad += 1
print(f"sha256: {n} digests checked against Python's hashlib, {bad} wrong")
sys.exit(1 if bad or not n else 0)
PY
else
  diff "$out/native.txt" "$out/lean.txt" | head -20
  echo "difftest: MISMATCH"; exit 1
fi
