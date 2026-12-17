import Snpfw.Fwl.Asm

/-! The handlers' code as `decodeA` reads it, one instruction a line, as objdump would write it (Intel
syntax): test/handlers.sh compares the two. -/

open Snpfw.Fwl.Asm Snpfw.Gen

def hex (v : UInt64) : String := "0x" ++ String.ofList (Nat.toDigits 16 v.toNat)
def r64 (r : Nat) : String :=
  (["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"][r]?).getD s!"r{r}"
def r32 (r : Nat) : String :=
  (["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"][r]?).getD s!"r{r}d"
def r8 (r : Nat) : String := (["al", "cl", "dl", "bl"][r]?).getD "?"
def r16 (r : Nat) : String := (["ax", "cx", "dx", "bx"][r]?).getD "?"
def rw (w : Bool) := if w then r64 else r32

def ea : Ea → String
  | .base r d => if d = 0 then s!"[{r64 r}]" else s!"[{r64 r}+{hex d}]"
  | .abs a => s!"ds:{hex a}"
  | .rip d => s!"[rip+{hex d}]"

def opName : Op → String
  | .add => "add" | .or => "or" | .and => "and" | .sub => "sub" | .xor => "xor" | .cmp => "cmp" | .test => "test"
def shName : Sh → String
  | .shl => "shl" | .shr => "shr" | .rol => "rol"
def ccName : Cc → String
  | .b => "jb" | .ae => "jae" | .e => "je" | .ne => "jne" | .be => "jbe"

def text : I → String
  | .push r => s!"push {r64 r}"
  | .pushI v => s!"push {hex v}"
  | .pop r => s!"pop {r64 r}"
  | .movRR w d s => s!"mov {rw w d},{rw w s}"
  | .movRI d v => s!"mov {r64 d},{hex v}"
  | .load d a => s!"mov {r64 d},QWORD PTR {ea a}"
  | .load8 d a => s!"movzx {r32 d},BYTE PTR {ea a}"
  | .store a s => s!"mov QWORD PTR {ea a},{r64 s}"
  | .storeI a v => s!"mov QWORD PTR {ea a},{hex v}"
  | .movzx m d s => s!"movzx {r32 d},{if m = 0xFF then r8 s else if m = 0xFFFF then r16 s else "?"}"
  | .aluRR op w d s => s!"{opName op} {rw w d},{rw w s}"
  | .aluRI op w d v => s!"{opName op} {rw w d},{hex v}"
  | .cmpMI a v => s!"cmp QWORD PTR {ea a},{hex v}"
  | .addMR a s => s!"add QWORD PTR {ea a},{r64 s}"
  | .cmpAl v => s!"cmp al,{hex v}"
  | .sh op w d n => s!"{shName op} {rw w d},{hex (UInt64.ofNat n)}"
  | .bt set d n => s!"{if set then "bts" else "bt"} {r64 d},{hex (UInt64.ofNat n)}"
  | .cmc => "cmc"
  | .inc d => s!"inc {r64 d}"
  | .dec d => s!"dec {r32 d}"
  | .lea d (.abs a) => s!"lea {r64 d},{hex a}"
  | .lea _ _ => "?"
  | .jcc c t => s!"{ccName c} {hex t}"
  | .jmp t => s!"jmp {hex t}"
  | .call t => s!"call {hex t}"
  | .ret => "ret"
  | .iretq => "iretq"
  | .rdmsr => "rdmsr"
  | .wrmsr => "wrmsr"
  | .vmgexit => "vmgexit"
  | .pvalidate => "pvalidate"
  | .movCr2 d => s!"mov {r64 d},cr2"
  | .repStos => "rep stos QWORD PTR es:[rdi],rax"
  | .lgdt (.abs a) => s!"lgdt {hex a}"
  | .lgdt _ => "?"
  | .lidt (.abs a) => s!"lidt {hex a}"
  | .lidt _ => "?"
  | .ltr r => s!"ltr {if r = 0 then "ax" else "?"}"
  | .invlpg (.abs a) => s!"invlpg {hex a}"
  | .invlpg _ => "?"
  | .outAl => "out dx,al"
  | .cli => "cli"
  | .hlt => "hlt"

def go : Nat → Nat → IO Unit
  | 0, _ => pure ()
  | f + 1, o => if o < Handlers.exc_msg then do
      match fetch (codeBase + UInt64.ofNat o) with
      | some (i, k) => IO.println s!"{o} {k} {text i}"; go f (o + k)
      | none => IO.println s!"{o} cannot decode"
    else pure ()
#eval go 2000 0
