import Snpfw.Proofs.Boot
import Snpfw.Spec.Acpi

/-!
# What the zero page says

`linux_zero_page_spec`: after `linux-zero-page`, the 4 KB at `zp` are what the Linux x86 boot
protocol (Documentation/arch/x86/boot.rst, zero-page.rst) asks a 64-bit boot loader to hand
over: the kernel's own setup header, the loader type, where the initrd is and how big, where
the command line is, the e820 map, and zero everywhere else.  `ZeroPageOK` is that list,
written field by field from the documents.
-/

set_option maxRecDepth 100000

namespace Snpfw.Proofs.ZeroPage
open Snpfw Snpfw.Gen.Linux Snpfw.Proofs.Hashes Snpfw.Proofs.Boot
-- `if_pos`/`if_neg` are deprecated in this toolchain; their replacements take other arguments.
set_option linter.deprecated false

/-- `for k below n: v ← load8 (src + k); store8 (dst + k) v`, with the source private and
apart from the destination: each destination byte ends up the source byte as it was. -/
theorem forRange_copy (src dst : UInt64) (g : UInt64 → M Unit)
    (hg : ∀ k, g k = (do let v ← Prim.load8 (src + k); let _ ← Prim.store8 (dst + k) v; Pure.pure ())) :
    ∀ (n i : Nat) (s s' : St), i + n < 2^64 →
      (∀ j, i ≤ j → j < i + n → s.shared (src + UInt64.ofNat j) = false) →
      (∀ j j', i ≤ j → j < i + n → i ≤ j' → j' < i + n → src + UInt64.ofNat j ≠ dst + UInt64.ofNat j') →
      forRange.loop g n (UInt64.ofNat i) s = .ok () s' →
        (∀ j, i ≤ j → j < i + n → s'.mem (dst + UInt64.ofNat j) = s.mem (src + UInt64.ofNat j)) ∧
        (∀ x, (∀ j, i ≤ j → j < i + n → x ≠ dst + UInt64.ofNat j) → s'.mem x = s.mem x) ∧
        s'.shared = s.shared := by
  intro n
  induction n with
  | zero =>
    intro i s s' _ _ _ e
    cases e
    exact ⟨fun j h1 h2 => by omega, fun x _ => rfl, rfl⟩
  | succ n ih =>
    intro i s s' hb hpriv hdisj e
    simp only [forRange.loop] at e
    obtain ⟨_, s1, e1, e2⟩ := bind_ok_inv e
    rw [hg] at e1
    obtain ⟨v, sa, ea, eb⟩ := bind_ok_inv e1
    cases ea
    obtain ⟨_, sb, eb1, eb2⟩ := bind_ok_inv eb
    cases eb1
    cases eb2
    have e' : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by rw [UInt64.ofNat_add]; rfl
    rw [e'] at e2
    have hsrc : ∀ j, i + 1 ≤ j → j < i + 1 + n →
        src + UInt64.ofNat j ≠ dst + UInt64.ofNat i := fun j h1 h2 =>
      hdisj j i (by omega) (by omega) (by omega) (by omega)
    obtain ⟨hset, hkeep, hsh⟩ := ih (i + 1) _ s' (by omega)
      (fun j h1 h2 => by simpa using hpriv j (by omega) (by omega))
      (fun j j' h1 h2 h3 h4 => hdisj j j' (by omega) (by omega) (by omega) (by omega)) e2
    refine ⟨fun j h1 h2 => ?_, fun x hx => ?_, by rw [hsh]⟩
    · by_cases hj : j = i
      · subst hj
        rw [hkeep _ fun j' h1' h2' ex => ofNat_ne_of_lt (by omega) (by omega) (by omega : j ≠ j')
          ((UInt64.add_right_inj dst).mp ex)]
        simp [Prim.byteSeen, hpriv j (by omega) (by omega)]
      · rw [hset j (by omega) (by omega)]
        simp only
        rw [if_neg (by simpa using hsrc j (by omega) (by omega))]
    · rw [hkeep x fun j h1 h2 => hx j (by omega) (by omega)]
      simp only
      rw [if_neg (by simpa using hx i (by omega) (by omega))]

/-! ## Each step, as "byte `k` of the page is now ..." -/

/-- Byte `k` of the page at `zp`. -/
abbrev pg (s : St) (zp : UInt64) (k : Nat) : UInt8 := s.mem (zp + UInt64.ofNat k)

/-- Byte `j` of `v`, little-endian, as `store-le` computes it. -/
def byteAt (v : UInt64) (j : Nat) : UInt8 := (v >>> (UInt64.ofNat j * 8)).toUInt8

theorem zp_ne {zp : UInt64} {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : a ≠ b) :
    zp + UInt64.ofNat a ≠ zp + UInt64.ofNat b :=
  fun e => ofNat_ne_of_lt ha hb h ((UInt64.add_right_inj zp).mp e)

theorem store8_at (zp v : UInt64) (c : Nat) (hc : c < 4096) {s s' : St} {u : Unit}
    (e : Prim.store8 (zp + UInt64.ofNat c) v s = .ok u s') :
    (∀ k, k < 4096 → pg s' zp k = if k = c then v.toUInt8 else pg s zp k) ∧
    s'.shared = s.shared := by
  cases e
  refine ⟨fun k hk => ?_, rfl⟩
  by_cases h : k = c
  · subst h; simp [pg]
  · simp only [pg, h, ↓reduceIte]
    rw [if_neg (by simpa using zp_ne (zp := zp) (by omega) (by omega) h)]

theorem store_le_at (zp v : UInt64) (c n : Nat) (hc : c + n ≤ 4096) {s s' : St} {u : Unit}
    (e : store_le (zp + UInt64.ofNat c) v (UInt64.ofNat n) s = .ok u s') :
    (∀ k, k < 4096 → pg s' zp k = if c ≤ k ∧ k < c + n then byteAt v (k - c) else pg s zp k) ∧
    s'.shared = s.shared := by
  unfold store_le forRange at e
  obtain ⟨_, s1, e1, e2⟩ := bind_ok_inv e
  cases e2
  rw [UInt64.toNat_zero, Nat.sub_zero, toNat_ofNat_small (by omega),
    show (0 : UInt64) = UInt64.ofNat 0 from rfl] at e1
  obtain ⟨s2, h, hset, hkeep, -, hsh⟩ := forRange_store8 (zp + UInt64.ofNat c)
    (fun i => v >>> (i * 8)) (store_le.loop1 (zp + UInt64.ofNat c) v (UInt64.ofNat n))
    (fun k => rfl) n 0 s (by omega)
  rw [h] at e1
  cases e1
  refine ⟨fun k hk => ?_, hsh⟩
  by_cases hr : c ≤ k ∧ k < c + n
  · simp only [hr, and_self, ↓reduceIte]
    have := hset (k - c) (by omega) (by omega)
    rw [UInt64.add_assoc, ofNat_add', Nat.add_sub_cancel' hr.1] at this
    exact this
  · simp only [hr, ↓reduceIte, pg]
    refine hkeep _ fun j h1 h2 ex => ?_
    rw [UInt64.add_assoc, ofNat_add'] at ex
    exact zp_ne (zp := zp) (by omega) (by omega) (by omega : k ≠ c + j) ex

theorem e820_entry_at (zp i addr size type : UInt64) (c : Nat) (hc : c + 20 ≤ 4096)
    (hi : (e820_table + i * 0x14).toNat = c) {s s' : St} {u : Unit}
    (e : e820_entry zp i addr size type s = .ok u s') :
    (∀ k, k < 4096 → pg s' zp k =
      if c + 16 ≤ k ∧ k < c + 16 + 4 then byteAt type (k - (c + 16))
      else if c + 8 ≤ k ∧ k < c + 8 + 8 then byteAt size (k - (c + 8))
      else if c ≤ k ∧ k < c + 8 then byteAt addr (k - c)
      else pg s zp k) ∧ s'.shared = s.shared := by
  unfold e820_entry at e
  have hp : zp + (e820_table + i * 0x14) = zp + UInt64.ofNat c := by
    rw [← hi, UInt64.ofNat_toNat]
  rw [hp] at e
  obtain ⟨_, s1, e1, e⟩ := bind_ok_inv e
  obtain ⟨_, s2, e2, e⟩ := bind_ok_inv e
  obtain ⟨_, s3, e3, e⟩ := bind_ok_inv e
  cases e
  rw [UInt64.add_assoc, show UInt64.ofNat c + 8 = UInt64.ofNat (c + 8) by rw [← ofNat_add']; rfl]
    at e2
  rw [UInt64.add_assoc, show UInt64.ofNat c + 16 = UInt64.ofNat (c + 16) by rw [← ofNat_add']; rfl]
    at e3
  obtain ⟨h1, sh1⟩ := store_le_at zp addr c 8 (by omega) e1
  obtain ⟨h2, sh2⟩ := store_le_at zp size (c + 8) 8 (by omega) e2
  obtain ⟨h3, sh3⟩ := store_le_at zp type (c + 16) 4 (by omega) e3
  exact ⟨fun k hk => by rw [h3 k hk, h2 k hk, h1 k hk], by rw [sh3, sh2, sh1]⟩

theorem byteAt_toNat (v : UInt64) (j : Nat) (hj : j < 8) :
    (byteAt v j).toNat = v.toNat / 2 ^ (8 * j) % 256 := by
  unfold byteAt
  have h8 : (UInt64.ofNat j * 8).toNat = 8 * j := by
    rw [UInt64.toNat_mul, toNat_ofNat_small (by omega)]; simp only [UInt64.reduceToNat]; omega
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h8,
    Nat.mod_eq_of_lt (by omega : 8 * j < 64), Nat.shiftRight_eq_div_pow]

/-! ## The specification -/

/-- `n` bytes of `z` from `off`, little-endian, as a number. -/
def le (z : Nat → UInt8) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (z off).toNat + 256 * le z (off + 1) n

theorem le_bytes (z : Nat → UInt8) (v : Nat) : ∀ n off j0,
    (∀ j, j < n → (z (off + j)).toNat = v / 2 ^ (8 * (j0 + j)) % 256) →
    le z off n = v / 2 ^ (8 * j0) % 2 ^ (8 * n)
  | 0, _, _, _ => by simp [le, Nat.mod_one]
  | n + 1, off, j0, h => by
    have h0 := h 0 (by omega)
    have ih := le_bytes z v n (off + 1) (j0 + 1) fun j hj => by
      have := h (j + 1) (by omega)
      rw [show off + (j + 1) = off + 1 + j by omega, show j0 + (j + 1) = j0 + 1 + j by omega] at this
      exact this
    simp only [le, Nat.add_zero] at h0 ⊢
    rw [h0, ih, show 8 * (j0 + 1) = 8 * j0 + 8 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add, Nat.mod_mul]

theorem le_of_bytes (z : Nat → UInt8) (v : UInt64) (n off : Nat) (hn : n ≤ 8)
    (h : ∀ j, j < n → z (off + j) = byteAt v j) : le z off n = v.toNat % 2 ^ (8 * n) := by
  have := le_bytes z v.toNat n off 0 fun j hj => by
    rw [h j hj, byteAt_toNat v j (by omega)]; simp
  simpa using this

/-- The bytes a boot loader fills in itself (boot.rst, zero-page.rst): `acpi_rsdp_addr` (0x70),
`e820_entries` (0x1e8),
`type_of_loader` (0x210), `ramdisk_image` and `ramdisk_size` (0x218), `cmd_line_ptr` (0x228),
`setup_data` (0x250), and the e820 table (0x2d0, here four 20-byte entries). -/
def loaderField (i : Nat) : Prop :=
  (0x70 ≤ i ∧ i < 0x78) ∨ i = 0x1e8 ∨ i = 0x210 ∨ (0x218 ≤ i ∧ i < 0x220) ∨ (0x228 ≤ i ∧ i < 0x22c) ∨
    (0x250 ≤ i ∧ i < 0x258) ∨ (0x2d0 ≤ i ∧ i < 0x320)

/-- What the Linux x86 boot protocol asks of the zero page `z`, for a kernel whose image
starts with the bytes `hdr`, an initrd at `ibuf` of `isize` bytes, the command line at
`cbuf`, `ram` bytes of RAM below 4 GB, and the setup_data list at `sd` (0: none). -/
structure ZeroPageOK (z hdr : Nat → UInt8) (ibuf isize cbuf ram sd : UInt64) : Prop where
  /-- the setup header, from 0x1f1 to 0x202 plus the byte at 0x201, is the kernel's own, but
  for the fields the loader fills in -/
  header : ∀ i, 0x1f1 ≤ i → i < 0x202 + (hdr 0x201).toNat → ¬ loaderField i → z i = hdr i
  /-- 0xff: a boot loader with no assigned id -/
  type_of_loader : z 0x210 = 0xff
  ramdisk_image : le z 0x218 4 = ibuf.toNat % 2^32
  ramdisk_size : le z 0x21c 4 = isize.toNat % 2^32
  cmd_line_ptr : le z 0x228 4 = cbuf.toNat % 2^32
  setup_data : le z 0x250 8 = sd.toNat
  /-- the RSDP of the ACPI tables -/
  acpi_rsdp_addr : le z 0x70 8 = 0x9fc00
  e820_entries : z 0x1e8 = 4
  /-- ACPI tables (type 3), not RAM: the page of the CC blob, [0x11000, 0x12000) -/
  e820_cc : le z 0x2d0 8 = 0x11000 ∧ le z 0x2d8 8 = 0x1000 ∧ le z 0x2e0 4 = 3
  /-- usable RAM [0x40000, 0x9fc00): below it are the firmware's own pages, some shared -/
  e820_low : le z 0x2e4 8 = 0x40000 ∧ le z 0x2ec 8 = 0x5fc00 ∧ le z 0x2f4 4 = 1
  /-- ACPI tables (type 3): `acpi-tables`' own, [0x9fc00, 0xa0000) -/
  e820_acpi : le z 0x2f8 8 = 0x9fc00 ∧ le z 0x300 8 = 0x400 ∧ le z 0x308 4 = 3
  /-- usable RAM [1 MB, ram) -/
  e820_high : le z 0x30c 8 = 0x100000 ∧ le z 0x314 8 = (ram - 0x100000).toNat ∧ le z 0x31c 4 = 1
  /-- every other byte of the 4 KB is zero -/
  rest_zero : ∀ i, i < 4096 → ¬ (0x1f1 ≤ i ∧ i < 0x202 + (hdr 0x201).toNat) → ¬ loaderField i →
    z i = 0

/-! ## The theorem -/

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem linux_zero_page_spec (zp kbuf ibuf isize cbuf ram sd : UInt64) (hdr : Nat → UInt8)
    {s s' : St} {u : Unit}
    (hpriv : ∀ j, 0x1f1 ≤ j → j < 0x302 → s.shared (kbuf + UInt64.ofNat j) = false)
    (hdisj : ∀ j k, 0x1f1 ≤ j → j < 0x302 → k < 4096 → kbuf + UInt64.ofNat j ≠ zp + UInt64.ofNat k)
    (hh : ∀ j, 0x1f1 ≤ j → j < 0x302 → hdr j = s.mem (kbuf + UInt64.ofNat j))
    (e : linux_zero_page zp kbuf ibuf isize cbuf ram sd s = .ok u s') :
    ZeroPageOK (pg s' zp) hdr ibuf isize cbuf ram sd := by
  unfold linux_zero_page at e
  -- zero the page
  obtain ⟨_, s1, e1, e⟩ := bind_ok_inv e
  unfold forRange at e1
  rw [show zp_size.toNat - (0 : UInt64).toNat = 4096 from rfl,
    show (0 : UInt64) = UInt64.ofNat 0 from rfl] at e1
  obtain ⟨s1', h1, hset1, hkeep1, -, hsh1⟩ := forRange_store8 zp (fun _ => 0)
    (linux_zero_page.loop1 zp kbuf ibuf isize cbuf ram sd) (fun k => rfl) 4096 0 s (by omega)
  rw [h1] at e1
  cases e1
  have z1 : ∀ k, k < 4096 → pg s1 zp k = 0 := fun k hk => by
    simpa using hset1 k (by omega) (by omega)
  have k1 : ∀ j, 0x1f1 ≤ j → j < 0x302 → s1.mem (kbuf + UInt64.ofNat j) = s.mem (kbuf + UInt64.ofNat j) :=
    fun j h1 h2 => hkeep1 _ fun k _ hk => hdisj j k h1 h2 (by omega)
  -- the header's length byte
  obtain ⟨t, s2, e2, e⟩ := bind_ok_inv e
  cases e2
  have hb : (Prim.byteSeen s1 (kbuf + 0x201)).toUInt64 = (s.mem (kbuf + UInt64.ofNat 0x201)).toUInt64 := by
    have := k1 0x201 (by omega) (by omega)
    rw [show (kbuf + 0x201 : UInt64) = kbuf + UInt64.ofNat 0x201 from rfl]
    simp only [Prim.byteSeen, hsh1, hpriv 0x201 (by omega) (by omega)]
    exact congrArg UInt8.toUInt64 this
  rw [hb] at e
  generalize hB : s.mem (kbuf + UInt64.ofNat 0x201) = B at e
  -- copy the header
  obtain ⟨_, s3, e3, e⟩ := bind_ok_inv e
  unfold forRange at e3
  have hBl := B.toNat_lt
  have hx : ((0x202 : UInt64) + B.toUInt64).toNat = 0x202 + B.toNat := by
    rw [UInt64.toNat_add, UInt8.toNat_toUInt64]; exact Nat.mod_eq_of_lt (by simp; omega)
  have hn : ((0x202 : UInt64) + B.toUInt64).toNat - hdr_start.toNat = 0x11 + B.toNat := by
    rw [hx, show hdr_start.toNat = 0x1f1 from rfl]; omega
  rw [hn, show hdr_start = UInt64.ofNat 0x1f1 from rfl] at e3
  obtain ⟨hset3, hkeep3, hsh3⟩ := forRange_copy kbuf zp _ (fun k => rfl) (0x11 + B.toNat) 0x1f1
    _ s3 (by omega) (fun j h1 h2 => by
      simp only [hsh1]; have := B.toNat_lt; exact hpriv j h1 (by omega))
    (fun j j' h1 h2 h3 h4 => by have := B.toNat_lt; exact hdisj j j' h1 (by omega) (by omega)) e3
  have c3 : ∀ k, k < 4096 → pg s3 zp k =
      if 0x1f1 ≤ k ∧ k < 0x202 + B.toNat then s.mem (kbuf + UInt64.ofNat k) else 0 := by
    intro k hk
    have := B.toNat_lt
    by_cases hr : 0x1f1 ≤ k ∧ k < 0x202 + B.toNat
    · simp only [hr, and_self, ↓reduceIte, pg]
      rw [hset3 k hr.1 (by omega)]; exact k1 k hr.1 (by omega)
    · simp only [hr, ↓reduceIte, pg]
      rw [hkeep3 _ fun j h1 h2 ex => zp_ne (zp := zp) (by omega) (by omega) (by omega : k ≠ j) ex]
      exact z1 k hk
  -- the fields
  obtain ⟨_, s4, e4, e⟩ := bind_ok_inv e
  obtain ⟨c4, -⟩ := store8_at zp 0xff 0x210 (by omega) e4
  obtain ⟨_, s5, e5, e⟩ := bind_ok_inv e
  obtain ⟨c5, -⟩ := store_le_at zp ibuf 0x218 4 (by omega) e5
  obtain ⟨_, s6, e6, e⟩ := bind_ok_inv e
  obtain ⟨c6, -⟩ := store_le_at zp isize 0x21c 4 (by omega) e6
  obtain ⟨_, s7, e7, e⟩ := bind_ok_inv e
  obtain ⟨c7, -⟩ := store_le_at zp cbuf 0x228 4 (by omega) e7
  obtain ⟨_, s7', e7', e⟩ := bind_ok_inv e
  obtain ⟨cS, -⟩ := store_le_at zp sd 0x250 8 (by omega) e7'
  obtain ⟨_, s7a, e7a, e⟩ := bind_ok_inv e
  obtain ⟨cA, -⟩ := store_le_at zp acpi_base 0x70 8 (by omega) e7a
  obtain ⟨_, s8, e8, e⟩ := bind_ok_inv e
  obtain ⟨c8, -⟩ := store8_at zp 4 0x1e8 (by omega) e8
  obtain ⟨_, s9, e9, e⟩ := bind_ok_inv e
  obtain ⟨c9, -⟩ := e820_entry_at zp 0 0x11000 0x1000 e820_acpi 0x2d0 (by omega) (by decide) e9
  obtain ⟨_, s10, e10, e⟩ := bind_ok_inv e
  obtain ⟨c10, -⟩ := e820_entry_at zp 1 0x40000 0x5fc00 e820_ram 0x2e4 (by omega) (by decide) e10
  obtain ⟨_, s11, e11, e⟩ := bind_ok_inv e
  obtain ⟨c11, -⟩ := e820_entry_at zp 2 acpi_base 0x400 e820_acpi 0x2f8 (by omega) (by decide) e11
  obtain ⟨_, s12, e12, e⟩ := bind_ok_inv e
  obtain ⟨c12, -⟩ := e820_entry_at zp 3 0x100000 (ram - 0x100000) e820_ram 0x30c (by omega)
    (by decide) e12
  cases e
  have hB0 : hdr 0x201 = B := (hh 0x201 (by omega) (by omega)).trans hB
  constructor
  · intro i h1 h2 hl
    simp only [hB0] at h2
    simp only [loaderField] at hl
    rw [hh i h1 (by have := B.toNat_lt; omega)]
    simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]
  · simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]; rfl
  · rw [le_of_bytes _ ibuf 4 0x218 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]
  · rw [le_of_bytes _ isize 4 0x21c (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]
  · rw [le_of_bytes _ cbuf 4 0x228 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]
  · rw [le_of_bytes _ sd 8 0x250 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]
    exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)
  · rw [le_of_bytes _ acpi_base 8 0x70 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
  · simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]; rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [le_of_bytes _ 0x11000 8 0x2d0 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
    · rw [le_of_bytes _ 0x1000 8 0x2d8 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
    · rw [le_of_bytes _ e820_acpi 4 0x2e0 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [le_of_bytes _ 0x40000 8 0x2e4 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
    · rw [le_of_bytes _ 0x5fc00 8 0x2ec (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
    · rw [le_of_bytes _ e820_ram 4 0x2f4 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [le_of_bytes _ acpi_base 8 0x2f8 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
    · rw [le_of_bytes _ 0x400 8 0x300 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
    · rw [le_of_bytes _ e820_acpi 4 0x308 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [le_of_bytes _ 0x100000 8 0x30c (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
    · rw [le_of_bytes _ (ram - 0x100000) 8 0x314 (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]
      exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)
    · rw [le_of_bytes _ e820_ram 4 0x31c (by omega) fun j hj => by simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]]; rfl
  · intro i hi h2 hl
    simp only [hB0] at h2
    simp only [loaderField] at hl
    simp (disch := omega) only [c12, c11, c10, c9, c8, cA, cS, c7, c6, c5, c4, c3, if_pos, if_neg, Nat.add_sub_cancel_left, ↓reduceIte]

/-! ## The CC blob (SEV-SNP)

`cc-blob` (src/linux.fw) writes, at `p`, a `struct setup_data` of type 7 (`SETUP_CC_BLOB`)
whose payload is the address of the `struct cc_blob_sev_info` it writes at `p + 0x20`
(Linux's `arch/x86/include/asm/sev.h`, `find_cc_blob_setup_data`). -/

/-- What Linux reads at `p`, as 8-byte little-endian words: the setup_data header and payload,
then the blob: magic "AMDE" with version and reserved 0, the secrets page and its length, the
CPUID page and its length (each length word's high half is the reserved field after it). -/
structure CcBlobOK (z : Nat → UInt8) (blob cpuid secrets : UInt64) : Prop where
  next : le z 0 8 = 0
  type_len : le z 8 8 = 0x400000007
  address : le z 0x10 8 = blob.toNat
  magic : le z 0x20 8 = 0x45444d41
  secrets_phys : le z 0x28 8 = secrets.toNat
  secrets_len : le z 0x30 8 = 0x1000
  cpuid_phys : le z 0x38 8 = cpuid.toNat
  cpuid_len : le z 0x40 8 = 0x1000

set_option maxHeartbeats 1000000 in
theorem cc_blob_spec (p cpuid secrets : UInt64) {s s' : St} {u : Unit}
    (e : cc_blob p cpuid secrets s = .ok u s') : CcBlobOK (pg s' p) (p + 0x20) cpuid secrets := by
  unfold cc_blob at e
  obtain ⟨_, s1, e1, e⟩ := bind_ok_inv e
  rw [show p = p + UInt64.ofNat 0 by simp] at e1
  obtain ⟨c1, -⟩ := store_le_at p 0 0 8 (by omega) e1
  obtain ⟨_, s2, e2, e⟩ := bind_ok_inv e
  obtain ⟨c2, -⟩ := store_le_at p _ 8 8 (by omega) e2
  obtain ⟨_, s3, e3, e⟩ := bind_ok_inv e
  obtain ⟨c3, -⟩ := store_le_at p _ 0x10 8 (by omega) e3
  obtain ⟨_, s4, e4, e⟩ := bind_ok_inv e
  obtain ⟨c4, -⟩ := store_le_at p _ 0x20 8 (by omega) e4
  obtain ⟨_, s5, e5, e⟩ := bind_ok_inv e
  obtain ⟨c5, -⟩ := store_le_at p _ 0x28 8 (by omega) e5
  obtain ⟨_, s6, e6, e⟩ := bind_ok_inv e
  obtain ⟨c6, -⟩ := store_le_at p _ 0x30 8 (by omega) e6
  obtain ⟨_, s7, e7, e⟩ := bind_ok_inv e
  obtain ⟨c7, -⟩ := store_le_at p _ 0x38 8 (by omega) e7
  obtain ⟨_, s8, e8, e⟩ := bind_ok_inv e
  obtain ⟨c8, -⟩ := store_le_at p _ 0x40 8 (by omega) e8
  cases e
  constructor
  · rw [le_of_bytes _ 0 8 0 (by omega) fun j hj => by
      simp (disch := omega) only [c8, c7, c6, c5, c4, c3, c2, c1, if_pos, if_neg,
        Nat.add_sub_cancel_left, ↓reduceIte]]
    rfl
  · rw [le_of_bytes _ setup_cc_blob 8 8 (by omega) fun j hj => by
      simp (disch := omega) only [c8, c7, c6, c5, c4, c3, c2, c1, if_pos, if_neg,
        Nat.add_sub_cancel_left, ↓reduceIte]]
    rfl
  · rw [le_of_bytes _ (p + 0x20) 8 0x10 (by omega) fun j hj => by
      simp (disch := omega) only [c8, c7, c6, c5, c4, c3, c2, c1, if_pos, if_neg,
        Nat.add_sub_cancel_left, ↓reduceIte]]
    exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)
  · rw [le_of_bytes _ cc_blob_magic 8 0x20 (by omega) fun j hj => by
      simp (disch := omega) only [c8, c7, c6, c5, c4, c3, c2, c1, if_pos, if_neg,
        Nat.add_sub_cancel_left, ↓reduceIte]]
    rfl
  · rw [le_of_bytes _ secrets 8 0x28 (by omega) fun j hj => by
      simp (disch := omega) only [c8, c7, c6, c5, c4, c3, c2, c1, if_pos, if_neg,
        Nat.add_sub_cancel_left, ↓reduceIte]]
    exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)
  · rw [le_of_bytes _ 0x1000 8 0x30 (by omega) fun j hj => by
      simp (disch := omega) only [c8, c7, c6, c5, c4, c3, c2, c1, if_pos, if_neg,
        Nat.add_sub_cancel_left, ↓reduceIte]]
    rfl
  · rw [le_of_bytes _ cpuid 8 0x38 (by omega) fun j hj => by
      simp (disch := omega) only [c8, c7, c6, c5, c4, c3, c2, c1, if_pos, if_neg,
        Nat.add_sub_cancel_left, ↓reduceIte]]
    exact Nat.mod_eq_of_lt (UInt64.toNat_lt _)
  · rw [le_of_bytes _ 0x1000 8 0x40 (by omega) fun j hj => by
      simp (disch := omega) only [c8, c7, c6, c5, c4, c3, c2, c1, if_pos, if_neg,
        Nat.add_sub_cancel_left, ↓reduceIte]]
    rfl

/-! ## The ACPI tables -/

/-- The 664 bytes at `acpi_base` (0x9fc00) are the ACPI tables of `Spec/Acpi.lean` for `n` CPUs. -/
def AcpiOK (s : St) (n : Nat) : Prop :=
  ∀ k, k < 664 → s.mem (acpi_base + UInt64.ofNat k) = (Spec.Acpi.tables 0x9fc00 n).getD k 0

set_option maxRecDepth 100000 in
/-- `acpi-byte` computes the specification's bytes, for 0 to 64 CPUs. -/
theorem acpi_byte_spec : ∀ n, n < 65 → (List.range 664).map (fun k =>
    (acpi_byte (UInt64.ofNat n) (UInt64.ofNat k)).toUInt8) = Spec.Acpi.tables 0x9fc00 n := by
  decide +kernel

theorem acpi_tables_spec {n : UInt64} (hn : n.toNat ≤ 64) {s s' : St} {u : Unit}
    (e : acpi_tables n s = .ok u s') : AcpiOK s' n.toNat := by
  unfold acpi_tables at e
  obtain ⟨_, s1, e1, e⟩ := bind_ok_inv e
  cases e
  unfold forRange at e1
  rw [show acpi_size.toNat - (0 : UInt64).toNat = 664 from rfl,
    show (0 : UInt64) = UInt64.ofNat 0 from rfl] at e1
  obtain ⟨s1', h1, hset1, -, -, -⟩ := forRange_store8 acpi_base (acpi_byte n)
    (acpi_tables.loop1 n) (fun k => rfl) 664 0 s (by omega)
  rw [h1] at e1
  cases e1
  intro k hk
  rw [hset1 k (by omega) (by omega), ← acpi_byte_spec n.toNat (by omega), UInt64.ofNat_toNat]
  simp [List.getD_eq_getElem?_getD, hk]

end Snpfw.Proofs.ZeroPage
