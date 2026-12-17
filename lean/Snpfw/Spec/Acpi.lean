/-!
# The ACPI tables, from the ACPI specification

What `acpi-tables` (src/linux.fw) must write, built from the specification (ACPI 6.5: 5.2.5.3 the
RSDP, 5.2.6 the header of every table, 5.2.8 the XSDT, 5.2.12 the MADT and its entries) and not
from the code: an RSDP at `base`, then an XSDT that names one table, then that table, a MADT.

The MADT says what the machine is (QEMU's q35 and pc): local APICs at 0xfee00000, an IO-APIC at
0xfec00000 whose pin 2 gets ISA IRQ 0, NMI on every local APIC's LINT1, and `slots` CPUs of which
the first `n` are there, CPU `k` with APIC id `k`.
-/

namespace Snpfw.Spec.Acpi

/-- `v` in `w` bytes, little-endian. -/
def le : Nat → Nat → List UInt8
  | 0, _ => []
  | w + 1, v => UInt8.ofNat v :: le w (v / 256)

def ascii (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat

/-- The byte that makes `t` and itself add up to 0 mod 256. -/
def checksum (t : List UInt8) : UInt8 := 0 - t.foldl (· + ·) 0

/-- 5.2.6: signature, length, revision, checksum, OEM id, OEM table id, OEM revision, creator
id, creator revision; then the table's own fields. -/
def table (sig : String) (rev : Nat) (body : List UInt8) : List UInt8 :=
  let a := ascii sig ++ le 4 (36 + body.length) ++ le 1 rev
  let b := ascii "SNPFW " ++ ascii "SNPFWTBL" ++ le 4 1 ++ ascii "SNPF" ++ le 4 1 ++ body
  a ++ [checksum (a ++ b)] ++ b

/-- 5.2.5.3, revision 2: "RSD PTR ", checksum of the first 20 bytes, OEM id, revision, the RSDT
(none), length, the XSDT, checksum of all 36 bytes, reserved. -/
def rsdp (xsdt : Nat) : List UInt8 :=
  let b := ascii "SNPFW " ++ le 1 2 ++ le 4 0
  let first := ascii "RSD PTR " ++ [checksum (ascii "RSD PTR " ++ b)] ++ b
  let rest := le 4 36 ++ le 8 xsdt
  first ++ rest ++ [checksum (first ++ rest)] ++ le 3 0

/-- 5.2.12.3: the IO-APIC `id` at `addr`, its first interrupt GSI 0. -/
def ioApic (id addr : Nat) : List UInt8 := le 1 1 ++ le 1 12 ++ le 1 id ++ le 1 0 ++ le 4 addr ++ le 4 0
/-- 5.2.12.5: ISA IRQ `irq` is GSI `gsi`, polarity and trigger as the bus has them. -/
def isaOverride (irq gsi : Nat) : List UInt8 := le 1 2 ++ le 1 10 ++ le 1 0 ++ le 1 irq ++ le 4 gsi ++ le 2 0
/-- 5.2.12.7: NMI on LINT `l` of every (0xff) processor. -/
def localNmi (l : Nat) : List UInt8 := le 1 4 ++ le 1 6 ++ le 1 0xff ++ le 2 0 ++ le 1 l
/-- 5.2.12.2: processor `k`, with APIC id `id`, enabled or not. -/
def localApic (k id : Nat) (enabled : Bool) : List UInt8 :=
  le 1 0 ++ le 1 8 ++ le 1 k ++ le 1 id ++ le 4 (if enabled then 1 else 0)

/-- CPU slots: the length of the MADT does not depend on how many CPUs there are. -/
def slots : Nat := 64

/-- The slots: CPU `k < n` is enabled with APIC id `k`; one that is not there is not enabled and
has the id 0xff, no CPU's. -/
def cpus (n : Nat) : List UInt8 :=
  (List.range slots).flatMap fun k => localApic k (if k < n then k else 0xff) (decide (k < n))

/-- 5.2.12: the local APICs' address, the flag that there are two 8259s, the entries. -/
def madt (n : Nat) : List UInt8 :=
  table "APIC" 4 (le 4 0xfee00000 ++ le 4 1 ++ ioApic 0 0xfec00000 ++ isaOverride 0 2 ++ localNmi 1 ++
    cpus n)

/-- The three tables at `base`, for `n` CPUs. -/
def tables (base n : Nat) : List UInt8 :=
  rsdp (base + 36) ++ table "XSDT" 1 (le 8 (base + 80)) ++ madt n

end Snpfw.Spec.Acpi
