import Snpfw.Proofs.PageTables

open Snpfw.Proofs.PageTables

/-- `ptbytes CPOS OUT`: the 32 KB at 0x1000 `fw_reset32`'s tables should be (`entry`), with the
C-bit at `CPOS`, for `rom/pt-test.sh` to compare with QEMU's memory. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [c, out] =>
    let cpos := c.toNat!
    let mut b : ByteArray := .empty
    for i in [0:0x1000] do
      let e := entry (2 ^ cpos) (0x1000 + 8 * i)
      for j in [0:8] do
        b := b.push (UInt8.ofNat (e / 2 ^ (8 * j) % 256))
    IO.FS.writeBinFile out b
    return 0
  | _ => IO.eprintln "usage: ptbytes CPOS OUT"; return 1
