import Snpfw.Proofs.Boot
import Snpfw.Proofs.Rom
import Snpfw.Gen.Rom

/-!
# The page tables the reset code builds

`entry cb a` is the 8-byte word `fw_reset32` leaves at physical address `a` of its tables
(PML4 at 0x1000, PDPT at 0x2000, four PDs at 0x3000, a page table at 0x8000), with `cb` the
C-bit (`2^cpos`, `cpos` from CPUID 0x8000001F EBX[5:0]) or 0 without SEV.  `walk` is the
CPU's 4-level walk (AMD APM vol. 2, 5.3), the C-bit at bit `cpos` and the physical address
below it.  `walk_ok`: with SEV, every address below 4 GB maps to itself, encrypted except the
fw_cfg DMA descriptor page and the bounce buffer, and once the 64-bit set-up has run under
SEV-SNP (`ghcbOpen`) the GHCB page.  So `hsh`, the shared pages the ROM theorems
assume, follows from the tables (`hsh_of_tables`).

That the reset code's loops (`fw_reset32`, Lean's bytes) write `entry` is
`Proofs/Reset32.lean`'s `reset32_ok`; `rom/pt-test.sh` also checks it byte for byte under QEMU.
TRUSTED: that the model's `St.shared` is the walk's "not encrypted".
-/

namespace Snpfw.Proofs.PageTables
open Snpfw Snpfw.Proofs.Boot

/-- The pages `fw_reset32` leaves shared (no C-bit), by page number. -/
def sharedPage (k : Nat) : Bool := k == 0x10 || (0x30 ≤ k && k < 0x40)

/-- The table word at `a` (8-aligned) after `fw_reset32`; `cb` the C-bit or 0. -/
def entry (cb a : Nat) : Nat :=
  if a = 0x1000 then 0x2003 + cb
  else if 0x2000 ≤ a ∧ a < 0x2020 then 0x3003 + 0x1000 * ((a - 0x2000) / 8) + cb
  else if a = 0x3000 then 0x8003 + cb
  else if 0x3000 < a ∧ a < 0x7000 then 0x83 + 0x200000 * ((a - 0x3000) / 8) + cb
  else if 0x8000 ≤ a ∧ a < 0x9000 then
    3 + 0x1000 * ((a - 0x8000) / 8) + (if sharedPage ((a - 0x8000) / 8) then 0 else cb)
  else 0

/-- `entry` for any choice of shared pages below 2 MB. -/
def entryS (sh : Nat → Bool) (cb a : Nat) : Nat :=
  if a = 0x1000 then 0x2003 + cb
  else if 0x2000 ≤ a ∧ a < 0x2020 then 0x3003 + 0x1000 * ((a - 0x2000) / 8) + cb
  else if a = 0x3000 then 0x8003 + cb
  else if 0x3000 < a ∧ a < 0x7000 then 0x83 + 0x200000 * ((a - 0x3000) / 8) + cb
  else if 0x8000 ≤ a ∧ a < 0x9000 then
    3 + 0x1000 * ((a - 0x8000) / 8) + (if sh ((a - 0x8000) / 8) then 0 else cb)
  else 0

/-- The shared pages once the GHCB page is one. -/
def sharedPageG (k : Nat) : Bool := sharedPage k || k == 0x15

/-- What `rom/handlers.S`'s `fw_setup` makes of the tables under SEV-SNP: the GHCB page's entry (0x8000 + 8 * 0x15)
without the C-bit. -/
def ghcbOpen (M : Nat → Nat) (a : Nat) : Nat := if a = 0x80A8 then 0x15003 else M a

theorem ghcbOpen_entry {P : Nat} {M : Nat → Nat} (hM : ∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 → M a = entry P a) :
    ∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 → ghcbOpen M a = entryS sharedPageG P a := by
  intro a h1 h2 h3
  unfold ghcbOpen
  by_cases h : a = 0x80A8
  · subst h; simp [entryS, sharedPageG]
  · rw [if_neg h, hM a h1 h2 h3]
    unfold entry entryS
    by_cases h5 : 0x8000 ≤ a ∧ a < 0x9000
    · have : sharedPageG ((a - 0x8000) / 8) = sharedPage ((a - 0x8000) / 8) := by
        have : ((a - 0x8000) / 8 == 0x15) = false := by rw [beq_eq_false_iff_ne]; omega
        simp only [sharedPageG, this, Bool.or_false]
      rw [this]
    · simp only [h5, if_false]

/-- The physical address in an entry: bits 12 up to the C-bit. -/
def addrOfE (cpos e : Nat) : Nat := e % 2 ^ cpos / 4096 * 4096

/-- The entry's C-bit. -/
def cOf (cpos e : Nat) : Bool := e / 2 ^ cpos % 2 == 1

/-- The 4-level walk from CR3 of `va`: the physical address and whether it is encrypted, or
`none` for a not-present entry. -/
def walk (cpos : Nat) (mem : Nat → Nat) (cr3 va : Nat) : Option (Nat × Bool) :=
  let e4 := mem (cr3 / 4096 * 4096 + 8 * (va / 2 ^ 39 % 512))
  if e4 % 2 = 0 then none else
  let e3 := mem (addrOfE cpos e4 + 8 * (va / 2 ^ 30 % 512))
  if e3 % 2 = 0 then none else
  if e3 / 128 % 2 = 1 then some (addrOfE cpos e3 / 2 ^ 30 * 2 ^ 30 + va % 2 ^ 30, cOf cpos e3) else
  let e2 := mem (addrOfE cpos e3 + 8 * (va / 2 ^ 21 % 512))
  if e2 % 2 = 0 then none else
  if e2 / 128 % 2 = 1 then some (addrOfE cpos e2 / 2 ^ 21 * 2 ^ 21 + va % 2 ^ 21, cOf cpos e2) else
  let e1 := mem (addrOfE cpos e2 + 8 * (va / 4096 % 512))
  if e1 % 2 = 0 then none else some (addrOfE cpos e1 + va % 4096, cOf cpos e1)

/-! With `P = 2^cpos`, `cpos ≥ 32`, written `2^32 * Q`: an entry is `x + P` or `x`, `x < 2^32`. -/

theorem P_eq {cpos : Nat} (hc : 32 ≤ cpos) : 2 ^ cpos = 2 ^ 32 * 2 ^ (cpos - 32) := by
  rw [← Nat.pow_add]; congr 1; omega

theorem modP {P x : Nat} (hx : x < P) : (x + P) % P = x := by
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem divP {P x : Nat} (hx : x < P) : (x + P) / P % 2 = 1 := by
  rw [Nat.add_div_right _ (by omega), Nat.div_eq_of_lt hx]

theorem divP0 {P x : Nat} (hx : x < P) : x / P % 2 = 0 := by
  rw [Nat.div_eq_of_lt hx]

set_option maxRecDepth 100000 in
/-- The walk, `2^cpos` as any `P = 2^32 * Q`. -/
theorem walk_P (sh : Nat → Bool) (hsh : ∀ k, 0x200 ≤ k → sh k = false) (P Q : Nat) (hP : P = 4294967296 * Q) (hQ : 1 ≤ Q) (va : Nat) (hva : va < 4294967296)
    (M : Nat → Nat) (hM : ∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 → M a = entryS sh P a) :
    (let e4 := M (0x1000 / 4096 * 4096 + 8 * (va / 549755813888 % 512))
    if e4 % 2 = 0 then none else
    let e3 := M (e4 % P / 4096 * 4096 + 8 * (va / 1073741824 % 512))
    if e3 % 2 = 0 then none else
    if e3 / 128 % 2 = 1 then some (e3 % P / 4096 * 4096 / 1073741824 * 1073741824 + va % 1073741824,
      e3 / P % 2 == 1) else
    let e2 := M (e3 % P / 4096 * 4096 + 8 * (va / 2097152 % 512))
    if e2 % 2 = 0 then none else
    if e2 / 128 % 2 = 1 then some (e2 % P / 4096 * 4096 / 2097152 * 2097152 + va % 2097152,
      e2 / P % 2 == 1) else
    let e1 := M (e2 % P / 4096 * 4096 + 8 * (va / 4096 % 512))
    if e1 % 2 = 0 then none else some (e1 % P / 4096 * 4096 + va % 4096, e1 / P % 2 == 1)) =
    some (va, !sh (va / 4096)) := by
  have a4 : 0x1000 / 4096 * 4096 + 8 * (va / 549755813888 % 512) = 0x1000 := by omega
  have e4 : entryS sh P 0x1000 = 0x2003 + P := by simp [entryS]
  simp only [a4]
  rw [hM 0x1000 (by omega) (by omega) (by omega), e4]
  rw [if_neg (by omega), modP (by omega)]
  have e3 : entryS sh P (0x2003 / 4096 * 4096 + 8 * (va / 1073741824 % 512)) =
      (0x3003 + 0x1000 * (va / 1073741824)) + P := by
    unfold entryS; rw [if_neg (by omega), if_pos (by omega)]; omega
  rw [hM (0x2003 / 4096 * 4096 + 8 * (va / 1073741824 % 512)) (by omega) (by omega) (by omega), e3,
    if_neg (by omega), if_neg (by omega), modP (by omega)]
  have a2 : (0x3003 + 0x1000 * (va / 1073741824)) / 4096 * 4096 + 8 * (va / 2097152 % 512) =
      0x3000 + 8 * (va / 2097152) := by omega
  rw [a2]
  by_cases hlo : va < 2097152
  · -- the first 2 MB: 4 KB pages
    have e2 : entryS sh P (0x3000 + 8 * (va / 2097152)) = 0x8003 + P := by
      rw [show va / 2097152 = 0 by omega]; simp [entryS]
    rw [hM (0x3000 + 8 * (va / 2097152)) (by omega) (by omega) (by omega), e2, if_neg (by omega),
      if_neg (by omega), modP (by omega)]
    have e1 : entryS sh P (0x8003 / 4096 * 4096 + 8 * (va / 4096 % 512)) =
        3 + 0x1000 * (va / 4096) + (if sh (va / 4096) then 0 else P) := by
      unfold entryS
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [show (0x8003 / 4096 * 4096 + 8 * (va / 4096 % 512) - 0x8000) / 8 = va / 4096 by omega]
    rw [hM (0x8003 / 4096 * 4096 + 8 * (va / 4096 % 512)) (by omega) (by omega) (by omega), e1]
    by_cases hs : sh (va / 4096) = true
    · rw [if_pos hs, hs, Nat.add_zero]
      rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega), divP0 (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]; constructor
      · omega
      · rfl
    · rw [if_neg hs, Bool.eq_false_iff.mpr hs]
      rw [if_neg (by omega), modP (by omega), divP (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq, Bool.not_false]; constructor
      · omega
      · rfl
  · -- 2 MB pages
    have e2 : entryS sh P (0x3000 + 8 * (va / 2097152)) = (0x83 + 0x200000 * (va / 2097152)) + P := by
      unfold entryS
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 2; omega
    rw [hM (0x3000 + 8 * (va / 2097152)) (by omega) (by omega) (by omega), e2, if_neg (by omega),
      if_pos (by omega), modP (by omega), divP (by omega)]
    have hs : sh (va / 4096) = false := hsh _ (by omega)
    rw [hs]
    simp only [Option.some.injEq, Prod.mk.injEq, Bool.not_false]
    exact ⟨by omega, rfl⟩

theorem sharedPage_hi (k : Nat) (hk : 0x200 ≤ k) : sharedPage k = false := by
  unfold sharedPage; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, Nat.not_lt]; omega

theorem walk_okS (sh : Nat → Bool) (hsh : ∀ k, 0x200 ≤ k → sh k = false) (cpos : Nat) (hc : 32 ≤ cpos) (va : Nat)
    (hva : va < 2 ^ 32) (M : Nat → Nat)
    (hM : ∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 → M a = entryS sh (2 ^ cpos) a) :
    walk cpos M 0x1000 va = some (va, !sh (va / 4096)) := by
  have hP := P_eq hc
  have hQ1 : 1 ≤ 2 ^ (cpos - 32) := Nat.one_le_two_pow
  unfold walk addrOfE cOf
  simp only [show (2 : Nat) ^ 39 = 549755813888 from rfl, show (2 : Nat) ^ 30 = 1073741824 from rfl,
    show (2 : Nat) ^ 21 = 2097152 from rfl]
  exact walk_P sh hsh (2 ^ cpos) (2 ^ (cpos - 32)) hP hQ1 va hva M hM

/-- **The walk over the reset code's tables**, with SEV, in any memory `M` that holds them: identity
below 4 GB, encrypted except the shared pages. -/
theorem walk_ok_mem (cpos : Nat) (hc : 32 ≤ cpos) (va : Nat) (hva : va < 2 ^ 32) (M : Nat → Nat)
    (hM : ∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 → M a = entry (2 ^ cpos) a) :
    walk cpos M 0x1000 va = some (va, !sharedPage (va / 4096)) :=
  walk_okS sharedPage sharedPage_hi cpos hc va hva M hM

/-- The same once the GHCB page is shared. -/
theorem walk_ok_ghcb (cpos : Nat) (hc : 32 ≤ cpos) (va : Nat) (hva : va < 2 ^ 32) (M : Nat → Nat)
    (hM : ∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 → M a = entry (2 ^ cpos) a) :
    walk cpos (ghcbOpen M) 0x1000 va = some (va, !sharedPageG (va / 4096)) :=
  walk_okS sharedPageG (fun k hk => by
    have : (k == 0x15) = false := by rw [beq_eq_false_iff_ne]; omega
    simp only [sharedPageG, sharedPage_hi k hk, this, Bool.or_false]) cpos hc va hva _ (ghcbOpen_entry hM)

/-- **The walk over `entry`**, with SEV: identity below 4 GB, encrypted except the shared pages. -/
theorem walk_ok (cpos : Nat) (hc : 32 ≤ cpos) (va : Nat) (hva : va < 2 ^ 32) :
    walk cpos (entry (2 ^ cpos)) 0x1000 va = some (va, !sharedPage (va / 4096)) :=
  walk_ok_mem cpos hc va hva _ fun _ _ _ _ => rfl

/-- **The shared pages are the descriptor page, the bounce buffer and, once it is open, the GHCB page.**  If
every shared byte is one the walk over a memory `M` holding the tables (`entry` at each table word), or
over `ghcbOpen M`, leaves unencrypted, then `hsh` (the hypothesis of `rom_main_handover` and the ROM
theorems) holds. -/
theorem hsh_of_mem (cpos : Nat) (hc : 32 ≤ cpos) (M M' : Nat → Nat)
    (hM : ∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 → M a = entry (2 ^ cpos) a) (hM' : M' = M ∨ M' = ghcbOpen M) (s : St)
    (hpt : ∀ x : UInt64, s.shared x = true →
      x.toNat < 2 ^ 32 ∧ ∃ pa, walk cpos M' 0x1000 x.toNat = some (pa, false)) :
    ∀ x, s.shared x = true → Region Gen.Rom.desc 4096 x ∨ Region Gen.Rom.bounce 0x10000 x ∨
      Region Rom.ghcb_page 4096 x := by
  intro x hx
  obtain ⟨hlt, pa, hw⟩ := hpt x hx
  have hs : sharedPageG (x.toNat / 4096) = true := by
    rcases hM' with rfl | rfl
    · rw [walk_ok_mem cpos hc _ hlt _ hM] at hw
      simp only [Option.some.injEq, Prod.mk.injEq, Bool.not_eq_false'] at hw
      simp only [sharedPageG, hw.2, Bool.true_or]
    · rw [walk_ok_ghcb cpos hc _ hlt _ hM] at hw
      simp only [Option.some.injEq, Prod.mk.injEq, Bool.not_eq_false'] at hw
      exact hw.2
  have mk : ∀ (b : UInt64) (n : Nat), b.toNat ≤ x.toNat → x.toNat < b.toNat + n → Region b n x := fun b n h1 h2 =>
    ⟨x.toNat - b.toNat, by omega, UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']
      have := x.toNat_lt; omega)⟩
  unfold sharedPageG sharedPage at hs
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with (h | ⟨h1, h2⟩) | h
  · exact .inl (mk _ _ (by rw [show Gen.Rom.desc.toNat = 65536 from rfl]; omega) (by rw [show Gen.Rom.desc.toNat = 65536 from rfl]; omega))
  · exact .inr (.inl (mk _ _ (by rw [show Gen.Rom.bounce.toNat = 196608 from rfl]; omega) (by rw [show Gen.Rom.bounce.toNat = 196608 from rfl]; omega)))
  · exact .inr (.inr (mk _ _ (by rw [show Rom.ghcb_page.toNat = 86016 from rfl]; omega) (by rw [show Rom.ghcb_page.toNat = 86016 from rfl]; omega)))

/-- `hsh_of_mem` with the memory `entry` itself. -/
theorem hsh_of_tables (cpos : Nat) (hc : 32 ≤ cpos) (s : St)
    (hpt : ∀ x : UInt64, s.shared x = true →
      x.toNat < 2 ^ 32 ∧ ∃ pa, walk cpos (entry (2 ^ cpos)) 0x1000 x.toNat = some (pa, false)) :
    ∀ x, s.shared x = true → Region Gen.Rom.desc 4096 x ∨ Region Gen.Rom.bounce 0x10000 x ∨
      Region Rom.ghcb_page 4096 x :=
  hsh_of_mem cpos hc _ _ (fun _ _ _ _ => rfl) (.inl rfl) s hpt

end Snpfw.Proofs.PageTables
