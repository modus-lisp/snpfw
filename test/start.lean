import Snpfw.Fwl.Start

/-! `rom/start.S`'s code as `decode` reads it, one instruction a line, as objdump would write it (Intel
syntax): test/start.sh compares the two. -/

open Snpfw.Fwl.Start Snpfw.Gen

def hex (v : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 v)
def r32 (r : Nat) : String := (["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"][r]?).getD "?"

/-- `n`: the offset after the instruction; jumps wrap at the code segment's width. -/
def text (big : Bool) (n : Nat) : I → String
  | .jmp d => s!"jmp {hex (((n : Int) + d).toNat % (if big then 2 ^ 32 else 65536))}"
  | .jne d => s!"jne {hex (((n : Int) + d).toNat)}"
  | .cli => "cli"
  | .cld => "cld"
  | .hlt => "hlt"
  | .lgdtCs a => s!"lgdtd cs:{hex a}"
  | .lidt a => s!"lidtd ds:{hex a}"
  | .getCr0 => "mov eax,cr0"
  | .setCr0 => "mov cr0,eax"
  | .orEax v => s!"or eax,{hex v.toNat}"
  | .ljmp s o => s!"jmp {hex s}:{hex o}"
  | .movAx v => s!"mov ax,{hex v.toNat}"
  | .movSeg s => s!"mov {(["es", "cs", "ss", "ds", "fs", "gs"][s]?).getD "?"},eax"
  | .movI r v => s!"mov {r32 r},{hex v.toNat}"
  | .cmpSp d v => s!"cmp DWORD PTR [esp+{hex d}],{hex v.toNat}"
  | .addSp v => s!"add esp,{hex v.toNat}"
  | .addM v => s!"add DWORD PTR [esp],{hex v.toNat}"
  | .zero r => s!"xor {r32 r},{r32 r}"
  | .iret => "iret"

/-- The code at linear `a` up to `e`; `b` the segment's base. -/
def go (big : Bool) (b e : Nat) : Nat → Nat → IO Unit
  | 0, _ => pure ()
  | f + 1, a => if a < e then do
      match decode big (romFrom a) with
      | some (i, k) => IO.println s!"{hex a} {k} {text big (a - b + k) i}"; go big b e f (a + k)
      | none => IO.println s!"{hex a} cannot decode"
    else pure ()
#eval do
  go false 0xFFFF0000 (Start.resetAt + 3) 100 Start.resetAt
  go false 0xFFFF0000 (Start.base + Start.start32) 100 Start.base
  go true 0 (Start.base + 0x53) 100 (Start.base + Start.start32)
