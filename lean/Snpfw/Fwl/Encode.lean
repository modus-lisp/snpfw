import Snpfw.Fwl.Link

/-!
# Instructions to bytes

The x86-64 encoding of each instruction the compiler emits, from the AMD64 manual (volume 3).
Every instruction has one fixed encoding: 32-bit displacements, immediates and branch offsets
throughout, so an instruction's size depends only on the instruction, and the byte address of
instruction `k` is the sum of the sizes before it.

The primitives with a routine (`PrimOp.routine`: port I/O, the loads and stores, the hand-over)
and the stop are bytes Lean writes after the code, and a call to one is a call to its byte
address.  A call of a primitive without one (`vmgexit_msr`, `pvalidate`, in `rom/handlers.S`)
takes its four offset bytes as `.rel s 0` to `.rel s 3`: bytes the assembler fills with the
symbol's address minus the address after them (`.long sym - . - 4`), since only the linker
knows where that code is.  So one list element is one byte, and a byte's address is its index.  Everything else, branches and calls between procedures and
the tables' RIP-relative addresses included, is a byte Lean computes.

The image is the code, then the routines, then the tables (8-byte aligned, relative to the image's
start).
-/

namespace Snpfw.Fwl

inductive Piece where
  | byte (b : UInt8)
  /-- byte `i` (0 to 3, little-endian) of `s` minus the address after the four -/
  | rel (s : String) (i : Nat)
  /-- byte `i` (0 to 3, little-endian) of the absolute address of `s` (below 4 GB) -/
  | abs (s : String) (i : Nat)
  deriving DecidableEq, Repr

def relTo (s : String) : List Piece := [.rel s 0, .rel s 1, .rel s 2, .rel s 3]

def Reg.num : Reg → Nat
  | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3 | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- `n` little-endian in `k` bytes (mod `2^(8k)`). -/
def le : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: le k (n / 256)

/-- The low 32 bits of a two's-complement integer, little-endian. -/
def le32 (x : Int) : List UInt8 := le 4 (x % 2 ^ 32).toNat

def bytes (l : List UInt8) : List Piece := l.map .byte

/-- REX.W with the R and B extensions. -/
def rexW (r b : Nat) : UInt8 := UInt8.ofNat (0x48 + 4 * (r / 8) + b / 8)

/-- ModRM: mod, reg, rm (low three bits of each). -/
def modrm (md r m : Nat) : UInt8 := UInt8.ofNat (64 * md + 8 * (r % 8) + m % 8)

def PrimOp.sym : PrimOp → String := PrimOp.asm

def CmpOp.op : CmpOp → UInt8
  | .eq => 0x94 | .ne => 0x95 | .lt => 0x92 | .le => 0x96 | .gt => 0x97 | .ge => 0x93

/-- The machine code of the primitives that have it, as the manual encodes it: arguments in RDI,
RSI, RDX (SysV), the value in RAX, `ret` at the end; RAX, RDX and the flags change.
`Fwl/Prims.lean` proves each does what `Machine.lean` says of its primitive.
* `io_out`: `mov rax, rdx; mov edx, esi; cmp rdi, 1; je 1f; cmp rdi, 2; je 2f; out dx, eax; ret;
  1: out dx, al; ret; 2: out dx, ax; ret`
* `io_in`: `mov edx, esi; xor eax, eax; cmp rdi, 1; je 1f; cmp rdi, 2; je 2f; in eax, dx; ret;
  1: in al, dx; ret; 2: in ax, dx; ret`
* `load8`: `movzx rax, byte [rdi]; ret`, `load64`: `mov rax, [rdi]; ret`,
  `store8`: `mov [rdi], sil; ret`, `store64`: `mov [rdi], rsi; ret`
* `handover`: `cli; jmp rdi` (RSI is already the zero page).  It does not return, so
  `Prims.lean` does not prove it returns: `Proofs/RomMachine.lean` runs it to the kernel. -/
def PrimOp.routine : PrimOp → Option (List UInt8)
  | .ioOut => some [0x48, 0x89, 0xD0, 0x89, 0xF2, 0x48, 0x83, 0xFF, 0x01, 0x0F, 0x84, 12, 0, 0, 0,
      0x48, 0x83, 0xFF, 0x02, 0x0F, 0x84, 4, 0, 0, 0, 0xEF, 0xC3, 0xEE, 0xC3, 0x66, 0xEF, 0xC3]
  | .ioIn => some [0x89, 0xF2, 0x31, 0xC0, 0x48, 0x83, 0xFF, 0x01, 0x0F, 0x84, 12, 0, 0, 0,
      0x48, 0x83, 0xFF, 0x02, 0x0F, 0x84, 4, 0, 0, 0, 0xED, 0xC3, 0xEC, 0xC3, 0x66, 0xED, 0xC3]
  | .load8 => some [0x48, 0x0F, 0xB6, 0x07, 0xC3]
  | .load64 => some [0x48, 0x8B, 0x07, 0xC3]
  | .store8 => some [0x40, 0x88, 0x37, 0xC3]
  | .store64 => some [0x48, 0x89, 0x37, 0xC3]
  | .handover => some [0xFA, 0xFF, 0xE7]
  | _ => none

/-- The routines, in the image's order. -/
def primOrder : List PrimOp := [.ioOut, .ioIn, .load8, .load64, .store8, .store64, .handover]

/-- `fw_prim_fail`, entered by a `call` with the stop code in RDI; it does not return.  On
COM1: `snpfw: stop 0x`, the code's 16 hex digits, a newline; then `cli; hlt`.  Unrolled:
`mov edx, 0x3f8`; per character `mov al, c; out dx, al`; per digit (from the top)
`mov rax, rdi; shr rax, 60-4i; and eax, 15; cmp al, 10; jb 1f; add al, 39; 1: add al, 48;
out dx, al`; `mov al, 10; out dx, al; cli; 2: hlt; jmp 2b`.  `Fwl/Stop.lean` proves it
(`routine_fail`). -/
def failRoutine : List UInt8 := [
    0xBA, 0xF8, 0x03, 0x00, 0x00, 0xB0, 0x73, 0xEE, 0xB0, 0x6E, 0xEE, 0xB0, 0x70, 0xEE, 0xB0, 0x66,
    0xEE, 0xB0, 0x77, 0xEE, 0xB0, 0x3A, 0xEE, 0xB0, 0x20, 0xEE, 0xB0, 0x73, 0xEE, 0xB0, 0x74, 0xEE,
    0xB0, 0x6F, 0xEE, 0xB0, 0x70, 0xEE, 0xB0, 0x20, 0xEE, 0xB0, 0x30, 0xEE, 0xB0, 0x78, 0xEE, 0x48,
    0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x3C, 0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04,
    0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x38, 0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02,
    0x04, 0x27, 0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x34, 0x83, 0xE0, 0x0F, 0x3C,
    0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x30, 0x83,
    0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1,
    0xE8, 0x2C, 0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE, 0x48, 0x89,
    0xF8, 0x48, 0xC1, 0xE8, 0x28, 0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30,
    0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x24, 0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04,
    0x27, 0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x20, 0x83, 0xE0, 0x0F, 0x3C, 0x0A,
    0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x1C, 0x83, 0xE0,
    0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8,
    0x18, 0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8,
    0x48, 0xC1, 0xE8, 0x14, 0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE,
    0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x10, 0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27,
    0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x0C, 0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72,
    0x02, 0x04, 0x27, 0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x08, 0x83, 0xE0, 0x0F,
    0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, 0x04,
    0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE, 0x48, 0x89, 0xF8, 0x48,
    0xC1, 0xE8, 0x00, 0x83, 0xE0, 0x0F, 0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE, 0xB0,
    0x0A, 0xEE, 0xFA, 0xF4, 0xEB, 0xFD]

/-- Where `failRoutine`'s `hlt` is. -/
def failHlt : Nat := 355

/-- The routines, in the image's order: the primitives', then `fw_prim_fail`. -/
def routines : List UInt8 := (primOrder.flatMap fun p => p.routine.getD []) ++ failRoutine

/-- A routine's offset from the first. -/
def primOff : PrimOp → Nat
  | .ioOut => 0 | .ioIn => 32 | .load8 => 63 | .load64 => 68 | .store8 => 72 | .store64 => 76
  | .handover => 80
  | _ => 0

/-- The encoding of `i`, which is at byte `here`; `at_ t` is instruction `t`'s byte address
(`k` is `i`'s index, for the branches' targets), `tab nm` a table's. -/
def Instr.enc (k here : Nat) (at_ : Nat → Nat) (tab : String → Nat) : Instr → List Piece
  | .movImm d n => bytes ([rexW 0 d.num, UInt8.ofNat (0xB8 + d.num % 8)] ++ le 8 n.toNat)
  | .mov d s => bytes [rexW s.num d.num, 0x89, modrm 3 s.num d.num]
  | .load d disp => bytes ([rexW d.num 0, 0x8B, modrm 2 d.num 5] ++ le 4 disp.toNat)
  | .store disp s => bytes ([rexW s.num 0, 0x89, modrm 2 s.num 5] ++ le 4 disp.toNat)
  | .push s => bytes ((if s.num < 8 then [] else [0x41]) ++ [UInt8.ofNat (0x50 + s.num % 8)])
  | .pop d => bytes ((if d.num < 8 then [] else [0x41]) ++ [UInt8.ofNat (0x58 + d.num % 8)])
  | .alu .add => bytes [0x48, 0x01, 0xC8]
  | .alu .sub => bytes [0x48, 0x29, 0xC8]
  | .alu .mul => bytes [0x48, 0x0F, 0xAF, 0xC1]
  | .alu .and => bytes [0x48, 0x21, 0xC8]
  | .alu .or => bytes [0x48, 0x09, 0xC8]
  | .alu .xor => bytes [0x48, 0x31, 0xC8]
  | .alu .shl => bytes [0x48, 0xD3, 0xE0]
  | .alu .shr => bytes [0x48, 0xD3, 0xE8]
  | .subRsp n => bytes ([0x48, 0x81, 0xEC] ++ le 4 n.toNat)
  | .addRsp n => bytes ([0x48, 0x81, 0xC4] ++ le 4 n.toNat)
  | .callPrim p =>
      if p.routine.isSome then bytes ([0xE8] ++ le32 ((tab p.sym : Int) - (here + 5)))
      else .byte 0xE8 :: relTo p.sym
  | .cmp => bytes [0x48, 0x39, 0xC8]
  | .setcc cc => bytes [0x0F, cc.op, 0xC0, 0x0F, 0xB6, 0xC0]
  | .xor1 => bytes [0x83, 0xF0, 0x01]
  | .test => bytes [0x85, 0xC0]
  | .jz off => bytes ([0x0F, 0x84] ++ le32 ((at_ (jumpTo k off) : Int) - (here + 6)))
  | .jnz off => bytes ([0x0F, 0x85] ++ le32 ((at_ (jumpTo k off) : Int) - (here + 6)))
  | .jmp off => bytes ([0xE9] ++ le32 ((at_ (jumpTo k off) : Int) - (here + 5)))
  | .jae off => bytes ([0x0F, 0x83] ++ le32 ((at_ (jumpTo k off) : Int) - (here + 6)))
  | .cmpMem disp => bytes ([0x48, 0x3B, 0x85] ++ le 4 disp.toNat)
  | .incMem disp => bytes ([0x48, 0x83, 0x85] ++ le 4 disp.toNat ++ [0x01])
  | .callProc t => bytes ([0xE8] ++ le32 ((at_ t : Int) - (here + 5)))
  | .ret => bytes [0xC3]
  | .callFail => bytes ([0xE8] ++ le32 ((tab "fw_prim_fail" : Int) - (here + 5)))
  | .cmpImm n => bytes ([0x48, 0x3D] ++ le 4 n.toNat)
  | .loadTab nm _ =>
      bytes ([0x48, 0x8D, 0x0D] ++ le32 ((tab nm : Int) - (here + 7)) ++ [0x48, 0x8B, 0x04, 0xC1])

/-- Its size in bytes (it does not depend on the addresses). -/
def Instr.size : Instr → Nat
  | .movImm _ _ => 10
  | .mov _ _ => 3
  | .load _ _ | .store _ _ | .cmpMem _ => 7
  | .push s | .pop s => if s.num < 8 then 1 else 2
  | .alu .mul => 4
  | .alu _ => 3
  | .subRsp _ | .addRsp _ => 7
  | .callPrim _ | .callFail | .callProc _ | .jmp _ => 5
  | .cmp => 3
  | .setcc _ => 6
  | .xor1 => 3
  | .test => 2
  | .jz _ | .jnz _ | .jae _ | .cmpImm _ => 6
  | .incMem _ => 8
  | .ret => 1
  | .loadTab _ _ => 11

/-- Byte addresses of the instructions (and, last, of the code's end). -/
def offsets (code : List Instr) : List Nat := code.scanl (fun a i => a + i.size) 0

/-- The tables after the code, each 8-byte aligned. -/
def tableLayout (code : List Instr) : List (String × List UInt64 × Nat) :=
  let start := code.foldl (fun a i => a + i.size) 0 + routines.length
  (tables code).foldl (fun (acc : List (String × List UInt64 × Nat) × Nat) (nm, t) =>
    let a := (acc.2 + 7) / 8 * 8
    (acc.1 ++ [(nm, t, a)], a + 8 * t.length)) ([], start) |>.1

/-- Instruction `t`'s byte address. -/
def codeAt (code : List Instr) (t : Nat) : Nat := (offsets code).getD t 0

/-- Table `nm`'s byte address. -/
def tabAt (code : List Instr) (nm : String) : Nat :=
  match primOrder.find? (·.sym == nm) with
  | some p => code.foldl (fun a i => a + i.size) 0 + primOff p
  | none =>
    if nm = "fw_prim_fail" then code.foldl (fun a i => a + i.size) 0 + 83
    else (((tableLayout code).find? (·.1 == nm)).map (·.2.2)).getD 0

/-- The code's bytes, instruction `k` at `codeAt code k`. -/
def encFrom (code : List Instr) : List Instr → Nat → Nat → List Piece
  | [], _, _ => []
  | i :: l, k, a => i.enc k a (codeAt code) (tabAt code) ++ encFrom code l (k + 1) (a + i.size)

/-- The tables' bytes, from byte `pos` on: zeros up to each table's address, then its words. -/
def tableBytes : List (String × List UInt64 × Nat) → Nat → List Piece
  | [], _ => []
  | (_, t, a) :: r, pos =>
    bytes (List.replicate (a - pos) 0) ++ t.flatMap (fun w => bytes (le 8 w.toNat)) ++
      tableBytes r (a + 8 * t.length)

/-- The image: the code's bytes, then the tables. -/
def image (code : List Instr) : List Piece :=
  encFrom code code 0 0 ++ bytes routines ++
    tableBytes (tableLayout code) (code.foldl (fun a i => a + i.size) 0 + routines.length)

/-- The ROM's entry, after the procedures: the stack (RSP = 0x80000), a call of `main`, then
the stop with what it returns.  `fw_reset32` (`Fwl/Reset32.lean`) jumps here (`fw_entry`). -/
def entryCode (main : Nat) : List Instr :=
  [.movImm .rsp 0x80000, .callProc main, .mov .rdi .rax, .callFail]

/-- The ROM's code: the procedures, then the entry calling `main`. -/
def Program.romCode (ps : List Proc) (main : String) : List Instr :=
  Program.code ps ++ entryCode (addrOf (layout ps 0) main)

/-- The image of `code` for GNU as: `.byte`s, `.long`s for the `fw_prim_*` relocations, and a
global label at each of `starts`' byte offsets. -/
def binOf (code : List Instr) (starts : List (Nat × String)) : String := Id.run do
  let starts := starts ++
    (primOrder.map fun p => (code.foldl (fun a i => a + i.size) 0 + primOff p, p.sym)) ++
    [(code.foldl (fun a i => a + i.size) 0 + 83, "fw_prim_fail")]
  let mut out := "# GENERATED by the verified FWL compiler (lean/Snpfw/Fwl/Encode.lean).  Do not edit.\n" ++
    "        .text\n        .p2align 3\n"
  let mut pos := 0
  for p in image code do
    for (a, nm) in starts do
      if a == pos then out := out ++ s!"        .globl {nm}\n{nm}:\n"
    match p with
    | .byte b => out := out ++ s!"        .byte {b.toNat}\n"
    | .rel s 0 => out := out ++ s!"        .long {s} - . - 4\n"
    | .rel _ _ => pure ()
    | .abs s 0 => out := out ++ s!"        .long {s}\n"
    | .abs _ _ => pure ()
    pos := pos + 1
  out := out ++ "        .section .note.GNU-stack,\"\",@progbits\n"
  return out

/-- The procedures' image, each procedure's label at its first byte. -/
def Program.bin (ps : List Proc) : String :=
  let code := Program.code ps
  binOf code ((layout ps 0).map fun (nm, k) => ((offsets code).getD k 0, nm))

/-- The ROM's image (`romCode`): the procedures' labels and `fw_entry`. -/
def Program.romBin (ps : List Proc) (main : String) : String :=
  let code := Program.romCode ps main
  binOf code ((layout ps 0).map (fun (nm, k) => ((offsets code).getD k 0, nm)) ++
    [((offsets code).getD (Program.code ps).length 0, "fw_entry")])

end Snpfw.Fwl
