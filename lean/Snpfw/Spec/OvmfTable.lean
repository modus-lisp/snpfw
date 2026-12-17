import Snpfw.Spec.SevHashes

/-!
# What QEMU reads from the end of the ROM

Written from QEMU 11.1.3's source, not from our footer:

* `hw/i386/pc_sysfw_ovmf.c`, `pc_system_parse_ovmf_flash` and `pc_system_ovmf_table_find`:
  the GUIDed table that ends 32 bytes before the end of the image (the footer GUID
  `96b582de-…` at size − 48, its u16 total length just before), entries read backwards, each
  "data, u16 length of the whole entry, GUID";
* `target/i386/sev.c`, `pc_system_parse_sev_metadata`: the entry `dc886566-…` holds a u32,
  the offset from the end of the image of the `ASEV` metadata (signature, u32 length, u32
  version, u32 count, then 12-byte descriptors: u32 base, u32 length, u32 type); the length
  must be at least 16 and fit in the image;
* `sev_es_find_reset_vector` / `sev_es_parse_reset_block`: the entry `00f771de-…` holds the
  APs' reset address, which must not be 0 (QEMU refuses an SEV-ES or SNP guest without it);
* `sev_add_kernel_loader_hashes`: the entry `7255371f-…` holds the hashes table area, u32 base
  and u32 size, base non-zero and size at least 176 (`sizeof (PaddedSevHashTable)`).

The image is `get : Nat → UInt8` of `size` bytes.  QEMU's fallback for a reset block outside
the table (OVMF's old layout) and its descriptor-count field beyond the copied length are not
modelled: `sevMeta` asks that all descriptors lie inside the metadata's length.
-/

namespace Snpfw.Spec.OvmfTable
open Snpfw.Spec.SevHashes (guid)

def footerGuid := guid 0x96b582de 0x1fb2 0x45f7 [0xba, 0xea, 0xa3, 0x66, 0xc5, 0x5a, 0x08, 0x2d]
def metaGuid   := guid 0xdc886566 0x984a 0x4798 [0xa7, 0x5e, 0x55, 0x85, 0xa7, 0xbf, 0x67, 0xcc]
def infoGuid   := guid 0x00f771de 0x1a7e 0x4fcb [0x89, 0x0e, 0x68, 0xc7, 0x7e, 0x2f, 0xb4, 0x4e]
def hashGuid   := guid 0x7255371f 0x3a3b 0x4b04 [0x92, 0x7b, 0x1d, 0xa6, 0xef, 0xa8, 0xd4, 0x54]

def u16 (get : Nat → UInt8) (i : Nat) : Nat := (get i).toNat + 256 * (get (i + 1)).toNat
def u32 (get : Nat → UInt8) (i : Nat) : Nat := u16 get i + 65536 * u16 get (i + 2)

def bytesAt (get : Nat → UInt8) (i n : Nat) : List UInt8 := (List.range n).map fun k => get (i + k)

/-- `pc_system_parse_ovmf_flash`: the index just past the table's last entry, and the table's
length without the footer entry. -/
def table (get : Nat → UInt8) (size : Nat) : Option (Nat × Nat) :=
  if size < 4096 then none else
  let p := size - 48
  if bytesAt get p 16 ≠ footerGuid then none else
  let p := p - 2
  let tot := u16 get p
  if tot < 18 then none else
  let tot := tot - 18
  if tot > p then none else
  if tot = 0 then none else some (p, tot)

/-- `pc_system_ovmf_table_find`'s loop from the foot `p` with `tot` bytes left: the index of
the entry's data and its length. -/
def findFrom (get : Nat → UInt8) (g : List UInt8) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, p, tot =>
    if tot < 18 then none else
    let len := u16 get (p - 18)
    if len < 18 then none else
    if len > tot then none else
    if bytesAt get (p - 16) 16 = g then some (p - len, len - 18)
    else findFrom get g fuel (p - len) (tot - len)

def find (get : Nat → UInt8) (size : Nat) (g : List UInt8) : Option (Nat × Nat) :=
  (table get size).bind fun (p, tot) => findFrom get g tot p tot

/-- The SEV-ES reset block: the APs' reset address. -/
def resetAddr (get : Nat → UInt8) (size : Nat) : Option Nat :=
  (find get size infoGuid).bind fun (d, _) =>
    let a := u32 get d
    if a = 0 then none else some a

/-- The SEV metadata's descriptors, `(base, length, type)` each. -/
def sevMeta (get : Nat → UInt8) (size : Nat) : Option (List (Nat × Nat × Nat)) :=
  (find get size metaGuid).bind fun (d, _) =>
    let off := u32 get d
    if off > size then none else
    let m := size - off
    if bytesAt get m 4 ≠ [0x41, 0x53, 0x45, 0x56] then none else  -- "ASEV"
    let len := u32 get (m + 4)
    if len < 16 ∨ len > off then none else
    let n := u32 get (m + 12)
    if 16 + 12 * n > len then none else
    some ((List.range n).map fun k => (u32 get (m + 16 + 12 * k), u32 get (m + 20 + 12 * k),
      u32 get (m + 24 + 12 * k)))

/-- The SEV hashes table area: base and size. -/
def hashArea (get : Nat → UInt8) (size : Nat) : Option (Nat × Nat) :=
  (find get size hashGuid).bind fun (d, _) =>
    let base := u32 get d
    let sz := u32 get (d + 4)
    if base = 0 ∨ sz < 176 then none else some (base, sz)

/-- Descriptor types (`include/hw/i386/pc.h`). -/
def secMem := 1
def secrets := 2
def cpuid := 3
def kernelHashes := 0x10

#guard footerGuid = [0xde, 0x82, 0xb5, 0x96, 0xb2, 0x1f, 0xf7, 0x45,
  0xba, 0xea, 0xa3, 0x66, 0xc5, 0x5a, 0x08, 0x2d]

end Snpfw.Spec.OvmfTable
