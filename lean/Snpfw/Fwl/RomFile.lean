import Snpfw.Fwl.Encode
import Snpfw.Fwl.Reset32
import Snpfw.Fwl.Footer
import Snpfw.Gen.Handlers
import Snpfw.Gen.Start
import Snpfw.Linked

/-!
# The ROM file

The 65,536 bytes `fwlc --image` writes, and QEMU maps at 4 GB - 64 KB: `rom`.  Lean puts the parts where they go (`parts`)
and fills in the addresses the parts have of each other (`Piece.byteAt`); no assembler, linker or object file
comes between the proofs and the file.

`Proofs/RomFile.lean`: every part is there, at the address the machine that runs it has, and each address filled in is the right one.
-/

namespace Snpfw.Fwl.RomFile
open Snpfw Snpfw.Fwl Snpfw.Gen

/-- The ROM's first address. -/
def romAddr : Nat := 0xFFFF0000

/-- The address of a label of `rom/handlers.S`: the only names the other parts have (`names_ok`). -/
def symAt (n : String) : Nat := Handlers.base + (Handlers.labels.lookup n).getD 0

/-- The byte a piece is at the address `a`. -/
def byteAt (a : Nat) : Piece → UInt8
  | .byte b => b
  | .rel s i => (Fwl.le32 ((symAt s : Int) - ((a - i + 4 : Nat) : Int))).getD i 0
  | .abs s i => (le 4 (symAt s)).getD i 0

/-- The bytes of pieces from the address `a` on. -/
def resolve : Nat → List Piece → List UInt8
  | _, [] => []
  | a, p :: l => byteAt a p :: resolve (a + 1) l

/-- Each part at its address, from `pos` on, zeros between. -/
def fill : Nat → List (Nat × List UInt8) → List UInt8
  | _, [] => []
  | pos, (a, l) :: r => List.replicate (a - pos) 0 ++ l ++ fill (a + l.length) r

/-- The ROM's parts: the compiled program, whose entry calls `main`; `rom/start.S`; `fw_reset32`; `rom/handlers.S`; what
QEMU reads; the reset vector. -/
def parts (main : String) : List (Nat × List UInt8) :=
  [(romAddr, resolve romAddr (image (Program.romCode Linked.rom main))),
   (Start.base, Start.code),
   (reset32At, resolve reset32At reset32),
   (Handlers.base, Handlers.code),
   (romAddr + footerOff, footer),
   (Start.resetAt, Start.reset)]

/-- The file. -/
def romOf (main : String) : List UInt8 := fill romAddr (parts main)

/-- The boot ROM. -/
def rom : List UInt8 := romOf "fw_rom_main"

/-- What the CPU reads at the address `x`, the file mapped at `romAddr`. -/
def romByte (x : Nat) : UInt8 := rom.getD (x - romAddr) 0

end Snpfw.Fwl.RomFile
