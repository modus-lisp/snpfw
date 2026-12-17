import Snpfw.Fwl.Link
import Snpfw.Deep.Validate
import Snpfw.Deep.Blob
import Snpfw.Deep.Sha256
import Snpfw.Deep.Hashes
import Snpfw.Deep.Fwcfg
import Snpfw.Deep.Linux
import Snpfw.Deep.Boot
import Snpfw.Deep.Rom
import Snpfw.Linked
import Snpfw.Fwl.Reset32
import Snpfw.Fwl.Footer
import Snpfw.Gen.Handlers
import Snpfw.Gen.Start
import Snpfw.Fwl.Encode
import Snpfw.Fwl.RomFile

open Snpfw.Fwl

def units : List (String × List Proc) :=
  [("validate", Snpfw.Deep.Validate.procs), ("blob", Snpfw.Deep.Blob.procs),
   ("sha256", Snpfw.Deep.Sha256.procs), ("hashes", Snpfw.Deep.Hashes.procs),
   ("fwcfg", Snpfw.Deep.Fwcfg.procs), ("linux", Snpfw.Deep.Linux.procs),
   ("boot", Snpfw.Deep.Boot.procs), ("rom", Snpfw.Deep.Rom.procs)]

/-- `rom/handlers.S`'s bytes and labels, for GNU as. -/
def handlersAsm : String := Id.run do
  let mut out := "# GENERATED from lean/Snpfw/Gen/Handlers.lean.  Do not edit.\n        .section .handlers, \"ax\"\n"
  let mut pos := 0
  for b in Snpfw.Gen.Handlers.code do
    for (n, a) in Snpfw.Gen.Handlers.labels do
      if a == pos then out := out ++ s!"        .globl {n}\n{n}:\n"
    out := out ++ s!"        .byte {b.toNat}\n"
    pos := pos + 1
  return out ++ "        .section .note.GNU-stack,\"\",@progbits\n"

/-- `rom/start.S`'s two pieces, for GNU as. -/
def startAsm : String :=
  let sec (n : String) (bs : List UInt8) :=
    s!"        .section {n}, \"ax\"\n" ++ String.join (bs.map fun b => s!"        .byte {b.toNat}\n")
  "# GENERATED from lean/Snpfw/Gen/Start.lean.  Do not edit.\n" ++ sec ".start" Snpfw.Gen.Start.code ++
    sec ".reset" Snpfw.Gen.Start.reset ++ "        .section .note.GNU-stack,\"\",@progbits\n"

/-- `fwlc OUT.rom --image [MAIN]`: the ROM, 65,536 bytes (`RomFile.romOf`; `RomFile.rom`, the one the theorems are about, when MAIN
is fw_rom_main, the default).  The other forms write text for GNU as, for tests: `rom/build-gnu.sh`, `test/`.
`fwlc OUT.s UNIT...`: the units' procedures, linked into one file.
`fwlc OUT.s --rom-bin [MAIN]`: the ROM's bytes (`Program.romCode`, the entry calling MAIN,
fw_rom_main by default).  `fwlc OUT.s --reset32`: the reset code's 32-bit part (`Fwl/Reset32.lean`); `--reset32-pt`:
the same up to the tables, then `hlt` (for `rom/pt-test.sh`).  `--footer`: the 480 bytes
QEMU reads at the end of the ROM (`Fwl/Footer.lean`).
`--handlers`: the exception handlers and the primitives' GHCB and PVALIDATE code (`Gen/Handlers.lean`).
`--start`: the reset vector, the 16-bit start and the 32-bit #GP handler (`Gen/Start.lean`).
`fwlc OUT.s --rom`: the ROM's program as text, `Snpfw.Linked.rom`, the one the theorems there are about. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [out, "--image"] =>
    IO.FS.writeBinFile out ⟨RomFile.rom.toArray⟩
    return 0
  | [out, "--image", main] =>
    IO.FS.writeBinFile out ⟨(RomFile.romOf main).toArray⟩
    return 0
  | [out, "--rom-bin"] =>
    IO.FS.writeFile out (Program.romBin Snpfw.Linked.rom "fw_rom_main")
    return 0
  | [out, "--rom-bin", main] =>
    IO.FS.writeFile out (Program.romBin Snpfw.Linked.rom main)
    return 0
  | [out, "--reset32"] =>
    IO.FS.writeFile out (Snpfw.Fwl.reset32Asm)
    return 0
  | [out, "--footer"] =>
    IO.FS.writeFile out Snpfw.Fwl.footerAsm
    return 0
  | [out, "--handlers"] =>
    IO.FS.writeFile out handlersAsm
    return 0
  | [out, "--start"] =>
    IO.FS.writeFile out startAsm
    return 0
  | [out, "--reset32-pt"] =>
    IO.FS.writeFile out (Snpfw.Fwl.reset32Asm Snpfw.Fwl.reset32Pt 0)
    return 0
  | [out, "--rom"] =>
    IO.FS.writeFile out (Program.asm Snpfw.Linked.rom)
    return 0
  | out :: us@(_ :: _) =>
    let mut ps : List Proc := []
    for u in us do
      match units.lookup u with
      | some p => ps := ps ++ p
      | none => IO.eprintln s!"fwlc: no unit {u}"; return 1
    IO.FS.writeFile out (Program.asm ps)
    return 0
  | _ => IO.eprintln "usage: fwlc OUT.s UNIT..."; return 1
