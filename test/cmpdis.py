#!/usr/bin/env python3
"""test/cmpdis.py TXT.o BIN.o -- objdump both; the instructions must agree (see test/encoding.sh)."""
import re, subprocess, sys
def dis(obj):
    out = subprocess.run(['objdump','-dr','-M','intel','--no-show-raw-insn','-j','.text',obj],capture_output=True,text=True).stdout
    ins=[]
    for line in out.splitlines():
        m=re.match(r'\s+([0-9a-f]+): (R_X86_64_\w+)\s+(\S+)',line)
        if m and ins: ins[-1].append(m.group(3)); continue
        m=re.match(r'\s+([0-9a-f]+):\s+(.*)$',line)
        if m:
            ins.append([int(m.group(1),16), m.group(2).strip()])
    return ins
def syms(obj):
    d={}
    for l in subprocess.run(['nm',obj],capture_output=True,text=True).stdout.splitlines():
        p=l.split()
        if len(p)==3: d[p[2]]=int(p[0],16)
    return d
tsym=syms(sys.argv[1])
# the primitives with a routine are labelled in the bin; a call to one is a call to the symbol
bprim={a:n for n,a in syms(sys.argv[2]).items() if n.startswith('fw_prim_')}
t=dis(sys.argv[1]); b=dis(sys.argv[2])
b=b[:len(t)]
ti={a:i for i,(a,*_) in enumerate(t)}; bi={a:i for i,(a,*_) in enumerate(b)}
def norm(x, idx):
    a,txt,*rel=x
    txt=re.sub(r'\s+#.*','',txt)
    txt=re.sub(r'<[^>]*>','',txt).strip()
    m=re.match(r'(j\w+|call)\s+([0-9a-f]+)$',txt)
    if m:
        if rel:
            nm=rel[0].split("-")[0]
            if nm.startswith('fw_prim_'): return f'{m.group(1)} SYM:{nm}'
            return f'{m.group(1)} @{idx.get(tsym[nm])}'
        tgt=int(m.group(2),16)
        if idx is bi and tgt in bprim: return f'{m.group(1)} SYM:{bprim[tgt]}'
        return f'{m.group(1)} @{idx.get(tgt,"?"+m.group(2))}'
    if txt.startswith('lea'): return 'lea rcx,TABLE'
    return txt
bad=0
for i,(x,y) in enumerate(zip(t,b)):
    nx,ny=norm(x,ti),norm(y,bi)
    if nx!=ny:
        bad+=1
        if bad<15: print(i, '|', nx, '|', ny)
print(len(t),'instructions,',bad,'differ')
