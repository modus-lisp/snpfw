import Snpfw.Fwl.EncodeOk
import Snpfw.Linked

/-!
# The ROM's bytes

`image romCode` (the procedures, then the entry) is the first part of the ROM file (`Fwl/RomFile.lean`).  Here: at every instruction's byte address in that image are the
machine instructions it stands for, as the AMD manual's tables decode them (`Fwl/Decode.lean`),
with every branch and call to the byte address of the instruction the compiler meant and
every table load from the table's; and at each table's address are its words
(`rom_table_bytes`).  The calls of `rom/handlers.S`'s two primitives are by name here; `Proofs/RomFile.lean`'s
`call_lands` says where they go in the file.
-/

namespace Snpfw.Bytes
open Snpfw.Fwl

/-- The ROM's code: the procedures, then the entry calling `fw_rom_main`. -/
abbrev romCode : List Instr := Program.romCode Linked.rom "fw_rom_main"

theorem rom_encOk : encOk romCode = true := by decide +kernel

theorem rom_image_decode (k : Nat) (hk : k < romCode.length) :
    decodeN (codeAt romCode k)
      ((image romCode).drop (codeAt romCode k))
      (romCode[k].mach k (codeAt romCode)
        (tabAt romCode)).length =
      some (romCode[k].mach k (codeAt romCode)
        (tabAt romCode)) :=
  image_decode _ rom_encOk k hk

theorem rom_tabOk : tabOk romCode = true := by decide +kernel

/-- At table `nm`'s address in the ROM image are the words of the table every
`loadTab nm t` in the code means. -/
theorem rom_table_bytes (k : Nat) (hk : k < romCode.length) (nm : String)
    (t : List UInt64) (hi : romCode[k] = .loadTab nm t) (j : Nat)
    (hj : j < t.length) :
    rd64 ((image romCode).drop
      (tabAt romCode nm + 8 * j)) = some t[j].toNat :=
  table_bytes _ rom_tabOk k hk nm t hi j hj

end Snpfw.Bytes
