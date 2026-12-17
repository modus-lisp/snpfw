import Snpfw.Spec.Sha256
/-!
# The SEV hashes table, and when a blob matches it

Written from QEMU (`target/i386/sev.c`: `SevHashTable`, `SevHashTableEntry`, the four
`UUID_LE` GUIDs), not from the FWL code.

The table is a GUID, a little-endian u16 length (of the whole table, header included), then
entries: a GUID, a u16 length (of the whole entry), and data.  A blob is accepted when the first
entry carrying its GUID is 50 bytes long (16 + 2 + a SHA-256 digest) and holds the blob's
SHA-256.  Stated here so that a reviewer sees it:

* no entry for the GUID means **refuse**;
* an entry shorter than 18 bytes, or running past the table, means **refuse**.
-/

namespace Snpfw.Spec.SevHashes

/-- An EFI GUID as it sits in memory: the first three fields little-endian, the last eight
bytes as written.  `guid 0x9438d606 0x4f22 0x4cc9 [0xb4, ...]` is QEMU's
`UUID_LE(0x9438d606, 0x4f22, 0x4cc9, 0xb4, ...)`. -/
def guid (d1 d2 d3 : Nat) (d4 : List UInt8) : List UInt8 :=
  [d1, d1 / 2^8, d1 / 2^16, d1 / 2^24, d2, d2 / 2^8, d3, d3 / 2^8].map UInt8.ofNat ++ d4

def tableGuid   := guid 0x9438d606 0x4f22 0x4cc9 [0xb4, 0x79, 0xa7, 0x93, 0xd4, 0x11, 0xfd, 0x21]
def kernelGuid  := guid 0x4de79437 0xabd2 0x427f [0xb8, 0x35, 0xd5, 0xb1, 0x72, 0xd2, 0x04, 0x5b]
def initrdGuid  := guid 0x44baf731 0x3a2f 0x4bd7 [0x9a, 0xf1, 0x41, 0xe2, 0x91, 0x69, 0x78, 0x1d]
def cmdlineGuid := guid 0x97d02dd8 0xbd20 0x4c94 [0xaa, 0x78, 0xe7, 0x71, 0x4d, 0x36, 0xab, 0x2a]

/-- `n` bytes of `t` from `i`. -/
def slice (t : List UInt8) (i n : Nat) : List UInt8 := (t.drop i).take n

/-- The little-endian u16 at `i`. -/
def u16 (t : List UInt8) (i : Nat) : Nat := (t.getD i 0).toNat + 256 * (t.getD (i + 1) 0).toNat

/-- Walk the entries of a table `tlen` bytes long from offset `off`; the offset of the digest
in the first entry for `g`, if that entry is well formed. -/
def find (t : List UInt8) (tlen : Nat) (g : List UInt8) (off : Nat) : Option Nat :=
  if tlen < off + 18 then none
  else
    let elen := u16 t (off + 16)
    if elen < 18 ∨ tlen - off < elen then none
    else if slice t off 16 = g then (if elen = 50 then some (off + 18) else none)
    else find t tlen g (off + elen)
termination_by tlen - off

/-- The offset of the digest the table in `area` holds for `g`: `area` is the memory the
firmware image sets aside for the table, and the table must start with its GUID and fit. -/
def digestAt (area : List UInt8) (g : List UInt8) : Option Nat :=
  if slice area 0 16 = tableGuid then
    let tlen := u16 area 16
    if tlen < 18 ∨ area.length < tlen then none else find area tlen g 18
  else none

/-- **The acceptance rule.** -/
def accepts (area : List UInt8) (g : List UInt8) (blob : List UInt8) : Prop :=
  ∃ h, digestAt area g = some h ∧ slice area h 32 = Sha256.sha256 blob

instance (area g blob) : Decidable (accepts area g blob) :=
  match hd : digestAt area g with
  | some h =>
    if hs : slice area h 32 = Sha256.sha256 blob then isTrue ⟨h, hd, hs⟩
    else isFalse fun ⟨h', hd', hs'⟩ => by rw [hd] at hd'; cases hd'; exact hs hs'
  | none => isFalse fun ⟨_, hd', _⟩ => by rw [hd] at hd'; cases hd'

/-! QEMU's table, built as `sev_add_kernel_loader_hashes` builds it: command line, initrd,
kernel, each entry 50 bytes, the table 168, padded to 176 with zeros. -/

def le16 (n : Nat) : List UInt8 := [UInt8.ofNat n, UInt8.ofNat (n / 256)]
def entry (g : List UInt8) (blob : List UInt8) : List UInt8 := g ++ le16 50 ++ Sha256.sha256 blob
def qemuTable (kernel initrd cmdline : List UInt8) : List UInt8 :=
  tableGuid ++ le16 168 ++ entry cmdlineGuid cmdline ++ entry initrdGuid initrd ++
    entry kernelGuid kernel ++ List.replicate 8 0

private def k := "kernel".toUTF8.toList
private def i := "initrd".toUTF8.toList
private def c := "console=ttyS0\x00".toUTF8.toList
#guard tableGuid = [0x06, 0xd6, 0x38, 0x94, 0x22, 0x4f, 0xc9, 0x4c,
                    0xb4, 0x79, 0xa7, 0x93, 0xd4, 0x11, 0xfd, 0x21]
#guard (qemuTable k i c).length = 176
#guard decide (accepts (qemuTable k i c) kernelGuid k)
#guard decide (accepts (qemuTable k i c) initrdGuid i)
#guard decide (accepts (qemuTable k i c) cmdlineGuid c)
#guard !decide (accepts (qemuTable k i c) kernelGuid i)
#guard !decide (accepts (qemuTable k i c) kernelGuid (k ++ [0]))
#guard decide (accepts (qemuTable k i c ++ List.replicate 64 0) kernelGuid k)  -- a larger area
#guard !decide (accepts ((qemuTable k i c).set 16 0) kernelGuid k)       -- length below 18
#guard !decide (accepts ((qemuTable k i c).take 100) kernelGuid k)       -- longer than the area
#guard !decide (accepts (tableGuid ++ le16 118 ++ entry cmdlineGuid c ++ entry initrdGuid i)
                  kernelGuid k)                                          -- no kernel entry

end Snpfw.Spec.SevHashes
