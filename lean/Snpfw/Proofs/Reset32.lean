import Snpfw.Fwl.Reset32
import Snpfw.Proofs.PageTables

/-!
# What the reset code's 32-bit part does

`reset32_ok`: every run of the 32-bit machine (`Fwl/M32.lean`) through `reset32`'s bytes,
whatever CPUID and RDMSR answer, whatever the registers and memory were, reaches its
`ljmp 0x10:fw_entry` with CR3 = 0x1000, CR4.PAE, EFER.LME and CR0.PG set (other bits kept), ESI the SEV C-bit mask `sevMask` and the 32 KB at 0x1000 holding the
page tables `PageTables.entry` describes, with the C-bit `2^32 * ESI` (so `2^cpos` under SEV,
`cpos` from CPUID 0x8000001F EBX[5:0]: `sevMask_sev`; 0 without SEV: `sevMask_nosev`), and no
other byte of memory changed.
-/

namespace Snpfw.Proofs.Reset32
open Snpfw Snpfw.Fwl Snpfw.Proofs.PageTables

set_option linter.deprecated false

/-- What `sevDetect` leaves in ESI: the C-bit as a mask on the high dword when CPUID says SEV is
supported (leaf 0x8000001F EAX bit 1) and SEV_STATUS says it is on (bit 0), else 0.  `c0` is ECX
at the first CPUID. -/
def sevMask (cpu : Cpu) (c0 : UInt32) : UInt32 :=
  let r0 := cpu.cpuid 0x80000000 c0
  if r0.1 < 0x8000001f then 0 else
  let r1 := cpu.cpuid 0x8000001f r0.2.2.1
  if !((r1.1 >>> 1) &&& 1 == 1) then 0 else
  if !((cpu.status.toUInt32 >>> 0) &&& 1 == 1) then 0 else
  1 <<< (((r1.2.1 &&& 63) - 32) &&& 31)

set_option maxRecDepth 20000 in
theorem reset32_length : reset32.length = 371 := rfl

theorem drop32 {img rest : List Piece} {b A : Nat} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (k : Nat) (hk : k ≤ 371) :
    img.drop (A + k - b) = reset32.drop k ++ rest := by
  rw [show A + k - b = (A - b) + k by omega, ← List.drop_drop, himg,
    List.drop_append_of_le_length (by rw [reset32_length]; exact hk)]

set_option hygiene false in
/-- One step at offset `k` of the code: decode, then `ex`. -/
macro "st32" k:term "," ex:term : tactic => `(tactic|
  (refine Reaches32.at (r := A + $k) (by first | assumption | rfl | omega | (simp only; omega)) (by omega)
    (by rw [drop32 hb himg $k (by decide)]; rfl) ⟨_, $ex⟩ fun m hx => ?_; cases hx <;> try contradiction))

set_option hygiene false in
/-- `st32` at a CPUID, which is not reached under SEV-SNP (`hns`). -/
macro "st32c" k:term "," ex:term : tactic => `(tactic|
  (refine Reaches32.at (r := A + $k) (by first | assumption | rfl | omega | (simp only; omega)) (by omega)
    (by rw [drop32 hb himg $k (by decide)]; rfl) ⟨_, $ex⟩ (fun m hx => ?_) (hc := fun _ => hns); cases hx <;> try contradiction))

/-- A conditional jump: either way. -/
theorem br {img : List Piece} {b : Nat} {cpu : Cpu} {P : S32 → Prop} {m : S32} {c : Bool}
    {t : Int} {a n : Nat} (ht : t.toNat = a)
    (hT : c = true → Reaches32 img b cpu P { m with eip := a })
    (hF : c = false → Reaches32 img b cpu P { m with eip := n }) :
    Reaches32 img b cpu P { m with eip := if c = true then t.toNat else n } := by
  cases c
  · exact hF rfl
  · rw [ht]; exact hT rfl

set_option maxRecDepth 20000 in
/-- **SEV detection**, by CPUID: not under SEV-SNP (`hns`), where a CPUID is a #VC. -/
theorem detect_ok {img rest : List Piece} {b A : Nat} {cpu : Cpu} {P : S32 → Prop} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (hns : ¬ cpu.Snp) (s : S32) (hs : s.eip = A)
    (h : ∀ m : S32, m.eip = A + 59 → m.reg 6 = sevMask cpu (s.reg 1) →
      (∀ x, ¬ (0x8ff0 ≤ x ∧ x < 0x9000) → m.mem x = s.mem x) →
      m.ctl = s.ctl → Reaches32 img b cpu P m) :
    Reaches32 img b cpu P s := by
  have hs0 : s.eip = A + 0 := by simpa using hs
  st32 0, .xorRR (zf := false) (cf := false)
  st32 2, .movImm
  st32c 7, .cpuid
  st32 9, .cmp
  st32 14, .jcc
  refine br (a := A + 59) (by simp [sxI8]; omega) (fun hc => h _ rfl ?_ (fun _ _ => rfl) rfl) (fun hc => ?_)
  · simp [Cc32.holds, upd32] at hc
    simp [sevMask, upd32, hc]
  simp [Cc32.holds, upd32] at hc
  st32 16, .movImm
  st32c 21, .cpuid
  st32 23, .btImm
  st32 27, .jcc
  refine br (a := A + 59) (by simp [sxI8]; omega) (fun hc1 => h _ rfl ?_ (fun _ _ => rfl) rfl) (fun hc1 => ?_)
  · simp [Cc32.holds, upd32] at hc1
    simp [sevMask, upd32, hc, hc1]
  simp [Cc32.holds, upd32] at hc1
  st32 29, .movRR
  st32 31, .movImm
  st32 36, .rdmsr (fun _ _ _ => rfl) (fun _ => rfl)
  rename_i mem' hA hB
  have hwin : ∀ x, ¬ (0x8ff0 ≤ x ∧ x < 0x9000) → mem' x = s.mem x := by
    intro x hx
    by_cases hf : (UInt32.ofNat 3221291313 = 3221291313 ∧ cpu.statusFaults = true)
    · exact hA hf x hx
    · rw [hB hf]
  st32 38, .btImm
  st32 42, .jcc
  refine br (a := A + 59) (by simp [sxI8]; omega) (fun hc2 => h _ rfl ?_ hwin rfl) (fun hc2 => ?_)
  · simp [Cc32.holds, upd32] at hc2
    simp [sevMask, upd32, hc, hc1, hc2]
  simp [Cc32.holds, upd32] at hc2
  st32 44, .movRR
  st32 46, .alu (zf := false) (cf := false) (by decide)
  st32 49, .alu (zf := false) (cf := false) (by decide)
  st32 52, .movImm
  st32 57, .shlCl (zf := false) (cf := false)
  refine h _ rfl ?_ hwin rfl
  have hc' := UInt32.not_lt.mpr hc
  simp [sevMask, upd32, hc', hc1, hc2, Alu32.val, sx8]

/-! ## The tables' memory: dwords in 0x1000-0x8fff, the rest as it was -/

/-- Memory that is `m0` outside 0x1000-0x8fff and holds the dword `F d` at each `d ≡ 0 mod 4`
inside. -/
def tabMem (m0 : Nat → UInt8) (F : Nat → UInt32) : Nat → UInt8 := fun x =>
  if 0x1000 ≤ x ∧ x < 0x9000 then (F (x / 4 * 4) >>> UInt32.ofNat (8 * (x % 4))).toUInt8 else m0 x

/-- The 8-byte little-endian word at `a`. -/
def word (m : Nat → UInt8) (a : Nat) : Nat :=
  (m a).toNat + 256 * (m (a + 1)).toNat + 65536 * (m (a + 2)).toNat + 16777216 * (m (a + 3)).toNat +
  4294967296 * ((m (a + 4)).toNat + 256 * (m (a + 5)).toNat + 65536 * (m (a + 6)).toNat +
    16777216 * (m (a + 7)).toNat)

theorem byte_nat (v : UInt32) (j : Nat) (hj : j < 4) :
    (v >>> UInt32.ofNat (8 * j)).toUInt8.toNat = v.toNat / 2 ^ (8 * j) % 256 := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 8 * j < 32),
    Nat.shiftRight_eq_div_pow]

theorem stos_tab (m : Nat → UInt8) : stos m 0x1000 0 0x2000 = tabMem m (fun _ => 0) := by
  funext x
  simp only [stos, tabMem]
  by_cases hx : 0x1000 ≤ x ∧ x < 0x9000
  · rw [if_pos (by omega), if_pos hx]; simp
  · rw [if_neg (by omega), if_neg hx]

theorem tab_mem (m m' : Nat → UInt8) (F : Nat → UInt32)
    (h : ∀ x, ¬ (0x8ff0 ≤ x ∧ x < 0x9000) → m x = m' x) : tabMem m F = tabMem m' F := by
  funext x; simp only [tabMem]
  split
  · rfl
  · exact h x (by omega)

theorem write_tab (m0 : Nat → UInt8) (F : Nat → UInt32) (a : Nat) (v : UInt32) (ha : 0x1000 ≤ a)
    (ha' : a + 4 ≤ 0x9000) (h4 : a % 4 = 0) :
    write32 (tabMem m0 F) a v = tabMem m0 (upd32 F a v) := by
  funext x
  simp only [write32, tabMem, upd32]
  by_cases hx : a ≤ x ∧ x < a + 4
  · rw [if_pos hx, if_pos (by omega), if_pos (by omega)]
    congr 3; omega
  · rw [if_neg hx]
    split
    · rw [if_neg (by omega)]
    · rfl

theorem tab_congr (m0 : Nat → UInt8) {F G : Nat → UInt32}
    (h : ∀ d, 0x1000 ≤ d → d < 0x9000 → d % 4 = 0 → F d = G d) : tabMem m0 F = tabMem m0 G := by
  funext x
  simp only [tabMem]
  split
  · rw [h _ (by omega) (by omega) (by omega)]
  · rfl

theorem word_tab (m0 : Nat → UInt8) (F : Nat → UInt32) (a : Nat) (ha : 0x1000 ≤ a)
    (ha' : a + 8 ≤ 0x9000) (h8 : a % 8 = 0) :
    word (tabMem m0 F) a = (F a).toNat + 4294967296 * (F (a + 4)).toNat := by
  have e : ∀ j, j < 8 → tabMem m0 F (a + j) =
      ((if j < 4 then F a else F (a + 4)) >>> UInt32.ofNat (8 * (j % 4))).toUInt8 := by
    intro j hj
    simp only [tabMem]
    rw [if_pos (by omega)]
    split <;> (congr 3 <;> omega)
  have w := fun j hj => congrArg UInt8.toNat (e j hj)
  rw [word, show a = a + 0 from rfl, w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide),
    w 4 (by decide), w 5 (by decide), w 6 (by decide), w 7 (by decide)]
  simp only [Nat.add_zero, show (0 : Nat) < 4 from by decide, show (1 : Nat) < 4 from by decide,
    show (2 : Nat) < 4 from by decide, show (3 : Nat) < 4 from by decide, show ¬ (4 : Nat) < 4 from by decide,
    show ¬ (5 : Nat) < 4 from by decide, show ¬ (6 : Nat) < 4 from by decide,
    show ¬ (7 : Nat) < 4 from by decide, if_true, if_false]
  rw [byte_nat _ _ (by decide), byte_nat _ _ (by decide), byte_nat _ _ (by decide), byte_nat _ _ (by decide),
    byte_nat _ _ (by decide), byte_nat _ _ (by decide), byte_nat _ _ (by decide), byte_nat _ _ (by decide)]
  have h1 := (F a).toNat_lt
  have h2 := (F (a + 4)).toNat_lt
  simp only [Nat.reduceMod, Nat.reduceMul, Nat.reducePow, Nat.div_one] at *
  omega

/-! ## The loops -/

/-- After `i` rounds of a fill loop: from `base`, entry `k` is `e0 + K * k` with high dword `E`. -/
def fill (F : Nat → UInt32) (base e0 K : Nat) (E : UInt32) (i : Nat) : Nat → UInt32 := fun d =>
  if base ≤ d ∧ d < base + 8 * i then
    (if (d - base) % 8 = 0 then UInt32.ofNat (e0 + K * ((d - base) / 8)) else E)
  else F d

theorem ofNat_toNat32 (n : Nat) (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem addr_add (x k : Nat) (h : x + k < 2 ^ 32) : (UInt32.ofNat x + UInt32.ofNat k).toNat = x + k := by
  rw [← UInt32.ofNat_add, ofNat_toNat32 _ h]

theorem sub1 (n : Nat) (h1 : 1 ≤ n) (h : n < 2 ^ 32) : UInt32.ofNat n - 1 = UInt32.ofNat (n - 1) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, ofNat_toNat32 _ h]; simp; omega),
    ofNat_toNat32 _ h, ofNat_toNat32 _ (by omega)]
  rfl

theorem fill_step (m0 : Nat → UInt8) (F : Nat → UInt32) (base e0 K : Nat) (E : UInt32) (i : Nat)
    (hbase : 0x1000 ≤ base) (hend : base + 8 * (i + 1) ≤ 0x9000) (h8 : base % 8 = 0) :
    write32 (write32 (tabMem m0 (fill F base e0 K E i)) (base + 8 * i) (UInt32.ofNat (e0 + K * i)))
      (base + 8 * i + 4) E = tabMem m0 (fill F base e0 K E (i + 1)) := by
  rw [write_tab _ _ _ _ (by omega) (by omega) (by omega), write_tab _ _ _ _ (by omega) (by omega) (by omega)]
  apply tab_congr
  intro d h1 h2 h4
  simp only [upd32, fill]
  by_cases e1 : d = base + 8 * i + 4
  · rw [if_pos e1, if_pos (show base ≤ d ∧ d < base + 8 * (i + 1) by omega),
      if_neg (show ¬ (d - base) % 8 = 0 by omega)]
  · rw [if_neg e1]
    by_cases e2 : d = base + 8 * i
    · rw [if_pos e2, if_pos (show base ≤ d ∧ d < base + 8 * (i + 1) by omega),
        if_pos (show (d - base) % 8 = 0 by omega)]
      congr 3; omega
    · rw [if_neg e2]
      by_cases e3 : base ≤ d ∧ d < base + 8 * i
      · rw [if_pos e3, if_pos (show base ≤ d ∧ d < base + 8 * (i + 1) by omega)]
      · rw [if_neg e3, if_neg (show ¬ (base ≤ d ∧ d < base + 8 * (i + 1)) by omega)]

/-- A fill loop at `H`: `mov [edi], eax; mov [edi+4], esi; add eax, K; add edi, 8; loop H`, `n`
rounds. -/
theorem fill_ok {img : List Piece} {b : Nat} {cpu : Cpu} {P : S32 → Prop} {k0 : Ctl} (H : Nat) (hbH : b ≤ H)
    (K : Nat) (hK : K < 2 ^ 32) {t : Int} (ht : t.toNat = H)
    (hd0 : decode32 H (img.drop (H - b)) = some (.movMemR 7 0 0, 2))
    (hd1 : decode32 (H + 2) (img.drop (H + 2 - b)) = some (.movMemR 7 (sx8 4) 6, 3))
    (hd2 : decode32 (H + 5) (img.drop (H + 5 - b)) = some (.alu .add 0 (UInt32.ofNat K), 5))
    (hd3 : decode32 (H + 10) (img.drop (H + 10 - b)) = some (.alu .add 7 (sx8 8), 3))
    (hd4 : decode32 (H + 13) (img.drop (H + 13 - b)) = some (.loop t, 2))
    (m0 : Nat → UInt8) (F : Nat → UInt32) (E : UInt32) (base e0 n : Nat)
    (hbase : 0x1000 ≤ base) (hend : base + 8 * n ≤ 0x9000) (h8 : base % 8 = 0)
    (hcont : ∀ m : S32, m.eip = H + 15 → m.reg 6 = E → m.mem = tabMem m0 (fill F base e0 K E n) →
      m.ctl = k0 → Reaches32 img b cpu P m) :
    ∀ j i (s : S32), i + j = n → 0 < j → s.eip = H → s.reg 0 = UInt32.ofNat (e0 + K * i) →
      s.reg 7 = UInt32.ofNat (base + 8 * i) → s.reg 1 = UInt32.ofNat (n - i) → s.reg 6 = E →
      s.mem = tabMem m0 (fill F base e0 K E i) → s.ctl = k0 → Reaches32 img b cpu P s := by
  intro j
  induction j with
  | zero => intro _ _ _ hj; omega
  | succ j ih =>
    intro i s hij _ hs h0 h7 h1 h6 hm hk
    have ha0 : (UInt32.ofNat (base + 8 * i) + 0).toNat = base + 8 * i := by
      rw [show (0 : UInt32) = UInt32.ofNat 0 from rfl, addr_add _ _ (by omega)]; rfl
    have ha4 : (UInt32.ofNat (base + 8 * i) + sx8 4).toNat = base + 8 * i + 4 := by
      rw [show sx8 4 = UInt32.ofNat 4 from rfl, addr_add _ _ (by omega)]
    refine Reaches32.at hs hbH hd0 ⟨_, .movMemR (by simp only [h7, ha0]; omega)⟩ fun m hx => ?_
    cases hx
    refine Reaches32.at (r := H + 2) rfl (by omega) hd1 ⟨_, .movMemR (by simp only [h7, ha4]; omega)⟩ fun m hx => ?_
    cases hx
    refine Reaches32.at (r := H + 5) rfl (by omega) hd2
      ⟨_, .alu (zf := false) (cf := false) (by decide)⟩ fun m hx => ?_
    cases hx <;> try contradiction
    refine Reaches32.at (r := H + 10) rfl (by omega) hd3
      ⟨_, .alu (zf := false) (cf := false) (by decide)⟩ fun m hx => ?_
    cases hx <;> try contradiction
    refine Reaches32.at (r := H + 13) rfl (by omega) hd4 ⟨_, .loop⟩ fun m hx => ?_
    cases hx
    have hmem := fill_step m0 F base e0 K E i hbase (by omega) h8
    simp only [upd32, Alu32.val, show (6 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 0 by decide,
      show (1 : Nat) ≠ 7 by decide, show (6 : Nat) ≠ 7 by decide, show (0 : Nat) ≠ 7 by decide,
      show (7 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 1 by decide,
      show (6 : Nat) ≠ 1 by decide, if_true, if_false, ha0, ha4, hm, h0, h1, h6, h7]
    rw [hmem, sub1 _ (by omega) (by omega)]
    have hr0 : UInt32.ofNat (e0 + K * i) + UInt32.ofNat K = UInt32.ofNat (e0 + K * (i + 1)) := by
      rw [← UInt32.ofNat_add, Nat.mul_succ, Nat.add_assoc]
    have hr7 : UInt32.ofNat (base + 8 * i) + sx8 8 = UInt32.ofNat (base + 8 * (i + 1)) := by
      rw [show sx8 8 = UInt32.ofNat 8 from rfl, ← UInt32.ofNat_add]; congr 1
    by_cases hj : j = 0
    · subst hj
      have hz : (UInt32.ofNat (n - i - 1) != 0) = false := by
        rw [show n - i - 1 = 0 by omega]; rfl
      rw [hz]
      exact hcont _ (by simp) (by simp [upd32, h6]) (by simp only; rw [show n = i + 1 by omega]) hk
    · have hz : (UInt32.ofNat (n - i - 1) != 0) = true := by
        rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, ofNat_toNat32 _ (by omega)]; simp; omega
      rw [hz]
      refine ih (i + 1) _ (by omega) (by omega) (by simp [ht]) ?_ ?_ ?_ ?_ rfl hk
      · simp only [upd32, Nat.reduceEqDiff, ↓reduceIte]; exact hr0
      · simp only [upd32, Nat.reduceEqDiff, ↓reduceIte]; exact hr7
      · simp only [upd32, Nat.reduceEqDiff, ↓reduceIte]; congr 1
      · simp [upd32, h6]

/-- After `i` rounds of the page-table loop: 4 KB page `k` at 0x8000 + 8k, high dword `E`, or 0
for a shared page. -/
def pt (F : Nat → UInt32) (E : UInt32) (i : Nat) : Nat → UInt32 := fun d =>
  if 0x8000 ≤ d ∧ d < 0x8000 + 8 * i then
    (if (d - 0x8000) % 8 = 0 then UInt32.ofNat (3 + 0x1000 * ((d - 0x8000) / 8))
     else if sharedPage ((d - 0x8000) / 8) then 0 else E)
  else F d

theorem pt_step (m0 : Nat → UInt8) (F : Nat → UInt32) (E : UInt32) (i : Nat) (hi : i < 512) :
    tabMem m0 (upd32 (upd32 (pt F E i) (0x8000 + 8 * i) (UInt32.ofNat (3 + 0x1000 * i))) (0x8000 + 8 * i + 4)
      (if sharedPage i then 0 else E)) = tabMem m0 (pt F E (i + 1)) := by
  apply tab_congr
  intro d h1 h2 h4
  simp only [upd32, pt]
  by_cases e1 : d = 0x8000 + 8 * i + 4
  · rw [if_pos e1, if_pos (show 0x8000 ≤ d ∧ d < 0x8000 + 8 * (i + 1) by omega),
      if_neg (show ¬ (d - 0x8000) % 8 = 0 by omega), show (d - 0x8000) / 8 = i by omega]
  · rw [if_neg e1]
    by_cases e2 : d = 0x8000 + 8 * i
    · rw [if_pos e2, if_pos (show 0x8000 ≤ d ∧ d < 0x8000 + 8 * (i + 1) by omega),
        if_pos (show (d - 0x8000) % 8 = 0 by omega), show (d - 0x8000) / 8 = i by omega]
    · rw [if_neg e2]
      by_cases e3 : 0x8000 ≤ d ∧ d < 0x8000 + 8 * i
      · rw [if_pos e3, if_pos (show 0x8000 ≤ d ∧ d < 0x8000 + 8 * (i + 1) by omega)]
      · rw [if_neg e3, if_neg (show ¬ (0x8000 ≤ d ∧ d < 0x8000 + 8 * (i + 1)) by omega)]

theorem write2 (m : Nat → UInt8) (a : Nat) (v w : UInt32) :
    write32 (write32 m a v) a w = write32 m a w := by
  funext x; simp only [write32]; split <;> rfl

theorem beq32 (i j : Nat) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) :
    (UInt32.ofNat i == UInt32.ofNat j) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · have : UInt32.ofNat i ≠ UInt32.ofNat j := fun e => h (by
      have := congrArg UInt32.toNat e; rwa [ofNat_toNat32 _ hi, ofNat_toNat32 _ hj] at this)
    simp [h, this]

theorem lt32 (i j : Nat) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) :
    decide (UInt32.ofNat i < UInt32.ofNat j) = decide (i < j) := by
  rw [decide_eq_decide, UInt32.lt_iff_toNat_lt, ofNat_toNat32 _ hi, ofNat_toNat32 _ hj]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The page-table loop at 171: 512 4 KB pages from 0x8000. -/
theorem pt_ok {img rest : List Piece} {b A : Nat} {cpu : Cpu} {P : S32 → Prop} {k0 : Ctl} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (m0 : Nat → UInt8) (F : Nat → UInt32) (E : UInt32)
    (hcont : ∀ m : S32, m.eip = A + 215 → m.reg 6 = E → m.mem = tabMem m0 (pt F E 512) →
      m.ctl = k0 → Reaches32 img b cpu P m) :
    ∀ j i (s : S32), i + j = 512 → 0 < j → s.eip = A + 171 → s.reg 0 = UInt32.ofNat (3 + 0x1000 * i) →
      s.reg 7 = UInt32.ofNat (0x8000 + 8 * i) → s.reg 3 = UInt32.ofNat i → s.reg 6 = E →
      s.mem = tabMem m0 (pt F E i) → s.ctl = k0 → Reaches32 img b cpu P s := by
  intro j
  induction j with
  | zero => intro _ _ _ hj; omega
  | succ j ih =>
    intro i s hij _ hs h0 h7 h3 h6 hm hk
    have ha0 : (UInt32.ofNat (0x8000 + 8 * i) + 0).toNat = 0x8000 + 8 * i := by
      rw [show (0 : UInt32) = UInt32.ofNat 0 from rfl, addr_add _ _ (by omega)]; rfl
    have ha4 : (UInt32.ofNat (0x8000 + 8 * i) + sx8 4).toNat = 0x8000 + 8 * i + 4 := by
      rw [show sx8 4 = UInt32.ofNat 4 from rfl, addr_add _ _ (by omega)]
    -- from 198 on, both ways
    have tail : ∀ m : S32, m.eip = A + 198 → m.reg 0 = UInt32.ofNat (3 + 0x1000 * i) →
        m.reg 7 = UInt32.ofNat (0x8000 + 8 * i) → m.reg 3 = UInt32.ofNat i → m.reg 6 = E →
        m.mem = tabMem m0 (pt F E (i + 1)) → m.ctl = k0 → Reaches32 img b cpu P m := by
      intro m hm0 g0 g7 g3 g6 gm gk
      st32 198, .alu (zf := false) (cf := false) (by decide)
      st32 203, .alu (zf := false) (cf := false) (by decide)
      st32 206, .inc (zf := false)
      st32 207, .cmp
      st32 213, .jcc
      have e3 : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by rw [UInt32.ofNat_add]; rfl
      refine br (a := A + 171) (by simp [sxI8]; omega) (fun hc => ?_) (fun hc => ?_)
      · simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds] at hc
        simp only [g3, e3] at hc
        rw [lt32 _ _ (by omega) (by decide)] at hc
        simp only [decide_eq_true_eq] at hc
        refine ih (i + 1) _ (by omega) (by omega) rfl ?_ ?_ ?_ ?_ gm gk
        · simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds, g0, Alu32.val]
          rw [← UInt32.ofNat_add, Nat.mul_succ, Nat.add_assoc]
        · simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds, g7, Alu32.val]
          rw [show sx8 8 = UInt32.ofNat 8 from rfl, ← UInt32.ofNat_add]; congr 1
        · simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds, g3, e3]
        · simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds, g6]
      · simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds] at hc
        simp only [g3, e3] at hc
        rw [lt32 _ _ (by omega) (by decide)] at hc
        simp only [decide_eq_false_iff_not] at hc
        refine hcont _ rfl (by simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds, g6]) ?_ gk
        rw [gm, show i + 1 = 512 by omega]
    have hs0 : s.eip = A + 171 := hs
    st32 171, .movMemR (by show (s.reg 7 + _).toNat + 4 ≤ _; rw [h7]; first | (rw [ha0]; omega) | (rw [show sx8 (UInt8.toNat 4) = sx8 4 from rfl, ha4]; omega))
    st32 173, .movMemR (by show (s.reg 7 + _).toNat + 4 ≤ _; rw [h7]; first | (rw [ha0]; omega) | (rw [show sx8 (UInt8.toNat 4) = sx8 4 from rfl, ha4]; omega))
    st32 176, .cmp
    st32 179, .jcc
    have hm1 : write32 (write32 s.mem (s.reg 7 + 0).toNat (s.reg 0)) (s.reg 7 + sx8 4).toNat (s.reg 6) =
        tabMem m0 (upd32 (upd32 (pt F E i) (0x8000 + 8 * i) (UInt32.ofNat (3 + 0x1000 * i)))
          (0x8000 + 8 * i + 4) E) := by
      rw [hm, h7, h0, h6, ha0, ha4, write_tab _ _ _ _ (by omega) (by omega) (by omega),
        write_tab _ _ _ _ (by omega) (by omega) (by omega)]
    have hsh : ∀ m : S32, m.eip = A + 191 → m.reg 0 = s.reg 0 → m.reg 7 = s.reg 7 → m.reg 3 = s.reg 3 →
        m.reg 6 = s.reg 6 → m.mem = tabMem m0 (upd32 (upd32 (pt F E i) (0x8000 + 8 * i)
          (UInt32.ofNat (3 + 0x1000 * i))) (0x8000 + 8 * i + 4) E) → sharedPage i = true →
        m.ctl = k0 → Reaches32 img b cpu P m := by
      intro m g eq0 eq7 eq3 eq6 gm hshr gk
      have hs0 : m.eip = A + 191 := g
      st32 191, .movMemImm (by show (m.reg 7 + _).toNat + 4 ≤ _; rw [eq7, h7]; first | (rw [ha0]; omega) | (rw [show sx8 (UInt8.toNat 4) = sx8 4 from rfl, ha4]; omega))
      refine tail _ rfl (by rw [eq0, h0]) (by rw [eq7, h7]) (by rw [eq3, h3]) (by rw [eq6, h6]) ?_ gk
      simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds]
      rw [gm, eq7, h7, ha4, write_tab _ _ _ _ (by omega) (by omega) (by omega), ← pt_step m0 F E i (by omega)]
      congr 1
      funext d; simp only [upd32, hshr, if_true]
      split <;> rfl
    have hns : ∀ m : S32, m.eip = A + 198 → m.reg 0 = s.reg 0 → m.reg 7 = s.reg 7 → m.reg 3 = s.reg 3 →
        m.reg 6 = s.reg 6 → m.mem = tabMem m0 (upd32 (upd32 (pt F E i) (0x8000 + 8 * i)
          (UInt32.ofNat (3 + 0x1000 * i))) (0x8000 + 8 * i + 4) E) → sharedPage i = false →
        m.ctl = k0 → Reaches32 img b cpu P m := by
      intro m g eq0 eq7 eq3 eq6 gm hshr gk
      refine tail _ g (by rw [eq0, h0]) (by rw [eq7, h7]) (by rw [eq3, h3]) (by rw [eq6, h6]) ?_ gk
      rw [gm, ← pt_step m0 F E i (by omega), hshr]; rfl
    refine br (a := A + 191) (by simp [sxI8]; omega) (fun hc => ?_) (fun hc => ?_)
    · simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds] at hc
      simp only [h3] at hc
      rw [show sx8 16 = UInt32.ofNat 16 from rfl, beq32 _ _ (by omega) (by decide)] at hc
      simp only [decide_eq_true_eq] at hc
      exact hsh _ rfl rfl rfl rfl rfl hm1 (by simp [sharedPage, hc]) hk
    simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds] at hc
    simp only [h3] at hc
    rw [show sx8 16 = UInt32.ofNat 16 from rfl, beq32 _ _ (by omega) (by decide)] at hc
    simp only [decide_eq_false_iff_not] at hc
    st32 181, .cmp
    st32 184, .jcc
    refine br (a := A + 198) (by simp [sxI8]; omega) (fun hc1 => ?_) (fun hc1 => ?_)
    · simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds] at hc1
      simp only [h3] at hc1
      rw [show sx8 48 = UInt32.ofNat 48 from rfl, lt32 _ _ (by omega) (by decide)] at hc1
      simp only [decide_eq_true_eq] at hc1
      exact hns _ rfl rfl rfl rfl rfl hm1 (by simp [sharedPage]; omega) hk
    simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds] at hc1
    simp only [h3] at hc1
    rw [show sx8 48 = UInt32.ofNat 48 from rfl, lt32 _ _ (by omega) (by decide)] at hc1
    simp only [decide_eq_false_iff_not] at hc1
    st32 186, .cmp
    st32 189, .jcc
    refine br (a := A + 198) (by simp [sxI8]; omega) (fun hc2 => ?_) (fun hc2 => ?_)
    · simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds] at hc2
      simp only [h3] at hc2
      rw [show sx8 64 = UInt32.ofNat 64 from rfl, lt32 _ _ (by omega) (by decide)] at hc2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc2
      exact hns _ rfl rfl rfl rfl rfl hm1 (by simp [sharedPage]; omega) hk
    simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, upd32, Cc32.holds] at hc2
    simp only [h3] at hc2
    rw [show sx8 64 = UInt32.ofNat 64 from rfl, lt32 _ _ (by omega) (by decide)] at hc2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc2
    exact hsh _ rfl rfl rfl rfl rfl hm1 (by simp [sharedPage]; omega) hk

/-- The dwords of the tables at the end, `E` the high dword of an encrypted entry. -/
def tables (E : UInt32) : Nat → UInt32 :=
  pt (upd32 (fill (fill (upd32 (upd32 (fun _ => 0) 0x1000 0x2003) 0x1004 E) 0x2000 0x3003 0x1000 E 4)
    0x3000 0x83 0x200000 E 2048) 0x3000 0x8003) E 512

set_option maxRecDepth 20000 in
theorem tables_ok (E : UInt32) (a : Nat) (h1 : 0x1000 ≤ a) (h2 : a < 0x9000) (h8 : a % 8 = 0) :
    (tables E a).toNat + 4294967296 * (tables E (a + 4)).toNat = entry (E.toNat * 4294967296) a := by
  have hE := E.toNat_lt
  by_cases r5 : 0x8000 ≤ a
  · have hk : (a + 4 - 0x8000) / 8 = (a - 0x8000) / 8 := by omega
    simp only [tables, pt, fill, upd32, entry, hk]
    repeat' (split <;> try omega)
    all_goals first | (simp only [UInt32.toNat_ofNat', UInt32.reduceToNat]; omega) | simp
  · simp only [tables, pt, fill, upd32, entry]
    repeat' (split <;> try omega)
    all_goals first | (simp only [UInt32.toNat_ofNat', UInt32.reduceToNat]; omega) | simp

theorem fill_zero (F : Nat → UInt32) (base e0 K : Nat) (E : UInt32) : fill F base e0 K E 0 = F := by
  funext d; simp only [fill]; rw [if_neg (by omega)]

theorem pt_zero (F : Nat → UInt32) (E : UInt32) : pt F E 0 = F := by
  funext d; simp only [pt]; rw [if_neg (by omega)]

theorem drop32' {img rest : List Piece} {b A : Nat} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (n : Nat) (h1 : A ≤ n) (h2 : n - A ≤ 371) :
    img.drop (n - b) = reset32.drop (n - A) ++ rest := by
  rw [show n = A + (n - A) by omega, drop32 hb himg _ h2, Nat.add_sub_cancel_left]

set_option hygiene false in
macro "hdx" k:num : tactic => `(tactic|
  (rw [drop32' hb himg _ (by omega) (by omega), show _ - A = $k by omega]; rfl))

set_option hygiene false in
macro "nrm" : tactic => `(tactic|
  simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceEqDiff, ↓reduceIte, upd32])

theorem efer_or (x : UInt64) :
    ((x >>> 32).toUInt32.toUInt64 <<< 32) ||| (x.toUInt32 ||| 0x100).toUInt64 = x ||| 0x100 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_or,
    UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
  have hx := x.toNat_lt
  generalize x.toNat = n at hx ⊢
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    UInt64.reduceToNat, UInt32.reduceToNat, Nat.reduceMod]
  by_cases h1 : i < 32
  · simp [h1]; intros; omega
  · by_cases h2 : i < 64
    · simp [h1, h2, show 32 + (i - 32) = i by omega, show 32 ≤ i by omega, show i - 32 < 32 by omega]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2, this]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The tables and long mode.**  From offset 59 (`fw_pt32`) with ESI = `E` and memory that is
`s`'s outside the #GP handler's frame, every run gets to the `ljmp` at 257 with paging set up,
ESI still `E`, the tables for `E` in memory, the rest of memory `s`'s. -/
theorem tail_run {img rest : List Piece} {b A : Nat} {cpu : Cpu} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (s : S32) (E : UInt32) (m : S32) (hm : m.eip = A + 59)
    (hm6 : m.reg 6 = E) (hmm : ∀ x, ¬ (0x8ff0 ≤ x ∧ x < 0x9000) → m.mem x = s.mem x)
    (hmk : m.ctl = s.ctl) :
    Reaches32 img b cpu (fun m => m.eip = A + 257 ∧ m.reg 6 = E ∧
      m.mem = tabMem s.mem (tables E) ∧
      m.cr0 = s.cr0 ||| 0x80000000 ∧ m.cr3 = 0x1000 ∧ m.cr4 = s.cr4 ||| 0x20 ∧
      m.efer = s.efer ||| 0x100) m := by
  st32 59, .movImm
  st32 64, .xorRR (zf := false) (cf := false)
  st32 66, .movImm
  st32 71, .repStosd (by simp [upd32])
  st32 73, .movAbsImm (by decide)
  st32 83, .movAbsR (by decide)
  st32 89, .movImm
  st32 94, .movImm
  st32 99, .movImm
  refine fill_ok (A + 104) (by omega) 0x1000 (by decide) (t := ((A + 104 + 13 : Nat) : Int) + 2 + sxI8 (UInt8.toNat 0xF1)) ?ht1 (by hdx 104) (by hdx 106) (by hdx 109)
    (by hdx 114) ?hd1 s.mem (upd32 (upd32 (fun _ => 0) 0x1000 0x2003) 0x1004 E) E 0x2000 0x3003 4 (by decide) (by decide) (by decide)
    ?k1 4 0 _ rfl (by decide) (by simp only <;> omega) (by nrm <;> rfl) (by nrm <;> rfl) (by nrm <;> rfl)
    (by nrm; exact hm6) ?m1 hmk
  case hd1 => hdx 117
  case ht1 => simp [sxI8]; omega
  case m1 =>
    nrm
    rw [fill_zero, UInt32.xor_self, show (UInt32.ofNat 4096).toNat = 0x1000 from rfl,
      show (UInt32.ofNat 8192).toNat = 0x2000 from rfl, stos_tab,
      write_tab _ _ _ _ (by omega) (by omega) (by omega), write_tab _ _ _ _ (by omega) (by omega) (by omega),
      tab_mem _ s.mem _ hmm]
    rw [hm6]; rfl
  case k1 =>
  intro m he h6 hmf hmk
  st32 119, .movImm
  st32 124, .movImm
  st32 129, .movImm
  refine fill_ok (A + 134) (by omega) 0x200000 (by decide) (t := ((A + 134 + 13 : Nat) : Int) + 2 + sxI8 (UInt8.toNat 0xF1)) ?ht2 (by hdx 134) (by hdx 136) (by hdx 139)
    (by hdx 144) ?hd2 s.mem (fill (upd32 (upd32 (fun _ => 0) 0x1000 0x2003) 0x1004 E) 0x2000 0x3003 0x1000 E 4) E 0x3000 0x83 2048 (by decide) (by decide) (by decide)
    ?k2 2048 0 _ rfl (by decide) (by simp only <;> omega) (by nrm <;> rfl) (by nrm <;> rfl) (by nrm <;> rfl)
    (by nrm; exact h6) (by nrm; rw [fill_zero]; exact hmf) hmk
  case hd2 => hdx 147
  case ht2 => simp [sxI8]; omega
  case k2 =>
  intro m he h6 hmf hmk
  st32 149, .movAbsImm (by decide)
  st32 159, .movImm
  st32 164, .movImm
  st32 169, .xorRR (zf := false) (cf := false)
  refine pt_ok (k0 := s.ctl) hb himg s.mem
    (upd32 (fill (fill (upd32 (upd32 (fun _ => 0) 0x1000 0x2003) 0x1004 E) 0x2000 0x3003
      0x1000 E 4) 0x3000 0x83 0x200000 E 2048) 0x3000 0x8003)
    E ?fin
    512 0 _ rfl (by decide) (by simp only <;> omega) (by nrm <;> rfl) (by nrm <;> rfl) (by nrm <;> rw [UInt32.xor_self] <;> rfl)
    (by nrm; exact h6) ?mem hmk
  case mem =>
    nrm
    rw [pt_zero, hmf, write_tab _ _ _ _ (by omega) (by omega) (by omega)]
    rfl
  case fin =>
  intro m he h6 hmf hk
  have hc0 : m.cr0 = s.cr0 := congrArg (fun c : Ctl => c.1) hk
  have hc4 : m.cr4 = s.cr4 := congrArg (fun c : Ctl => c.2.2.1) hk
  have hef : m.efer = s.efer := congrArg (fun c : Ctl => c.2.2.2) hk
  have hs0 : m.eip = A + 215 := he
  st32 215, .movFromCr
  st32 218, .alu (zf := false) (cf := false) (by decide)
  st32 221, .movToCr
  st32 224, .movImm
  st32 229, .movToCr
  st32 232, .movImm
  st32 237, .rdmsr (fun _ _ _ => rfl) (fun _ => rfl)
  rename_i mem' hA hB
  have hm' := hB (by intro h; have h1 := h.1; revert h1; nrm; decide)
  subst hm'
  st32 239, .alu (zf := false) (cf := false) (by decide)
  st32 244, .wrmsr (by nrm <;> rfl)
  st32 246, .movFromCr
  st32 249, .alu (zf := false) (cf := false) (by decide)
  st32 254, .movToCr
  refine .done ⟨by simp only <;> omega, by nrm; exact h6, hmf, ?_, ?_, ?_, ?_⟩
  · nrm; simp only [S32.cr, Alu32.val, ↓reduceIte, hc0]; rfl
  · nrm; rfl
  · nrm; simp only [S32.cr, Alu32.val, ↓reduceIte, hc4]; rfl
  · nrm; simp only [Alu32.val, hef]
    rw [if_pos (show UInt32.ofNat 3221225600 = 3221225600 from rfl), show (UInt32.ofNat 256) = 0x100 from rfl, efer_or]

/-- **The 32-bit code.**  From its first byte, every run gets to the `ljmp` at 257 with paging
set up, ESI the C-bit's high dword (`sevMask`) and the tables in memory, the rest of memory as it was. -/
theorem reset32_run {img rest : List Piece} {b A : Nat} {cpu : Cpu} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (hns : ¬ cpu.Snp) (s : S32) (hs : s.eip = A) :
    Reaches32 img b cpu (fun m => m.eip = A + 257 ∧ m.reg 6 = sevMask cpu (s.reg 1) ∧
      m.mem = tabMem s.mem (tables (sevMask cpu (s.reg 1))) ∧
      m.cr0 = s.cr0 ||| 0x80000000 ∧ m.cr3 = 0x1000 ∧ m.cr4 = s.cr4 ||| 0x20 ∧
      m.efer = s.efer ||| 0x100) s :=
  detect_ok hb himg hns s hs fun m hm hm6 hmm hmk => tail_run hb himg s _ m hm hm6 hmm hmk

set_option maxRecDepth 20000 in
/-- **The 32-bit code, proved.**  From its first byte, every run of `fw_reset32` gets to its
`ljmp 0x10:fw_entry` with ESI the C-bit's high dword, each table word in 0x1000-0x8fff the
`PageTables.entry` for that C-bit, memory outside the tables as it was, CR3 = 0x1000, and
CR4.PAE, EFER.LME and CR0.PG set with their other bits as they were. -/
theorem reset32_ok {img rest : List Piece} {b A : Nat} {cpu : Cpu} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (hns : ¬ cpu.Snp) (s : S32) (hs : s.eip = A) :
    Reaches32 img b cpu (fun m => m.eip = A + 257 ∧
      decode32 m.eip (img.drop (m.eip - b)) = some (.ljmp 0x10 "fw_snp_entry", 7) ∧
      m.reg 6 = sevMask cpu (s.reg 1) ∧
      (∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 →
        word m.mem a = entry ((sevMask cpu (s.reg 1)).toNat * 4294967296) a) ∧
      (∀ x, x < 0x1000 ∨ 0x9000 ≤ x → m.mem x = s.mem x) ∧
      m.cr3 = 0x1000 ∧ m.cr4 = s.cr4 ||| 0x20 ∧ m.efer = s.efer ||| 0x100 ∧
      m.cr0 = s.cr0 ||| 0x80000000) s := by
  refine (reset32_run hb himg hns s hs).mono fun m ⟨he, h6, hm, hc0, hc3, hc4, hef⟩ =>
    ⟨he, ?_, h6, fun a h1 h2 h8 => ?_, fun x hx => ?_, hc3, hc4, hef, hc0⟩
  · rw [he, drop32 hb himg 257 (by decide)]; rfl
  · rw [hm, word_tab _ _ _ h1 (by omega) h8]; exact tables_ok _ a h1 h2 h8
  · rw [hm]; simp only [tabMem]; rw [if_neg (by omega)]

/-- The C-bit `sevMask` makes: bit `cpos` of the 64-bit entry, for `32 ≤ cpos < 64`. -/
theorem cbit_high (y : UInt32) (h1 : 32 ≤ y.toNat) (h2 : y.toNat < 64) :
    (1 <<< ((y - 32) &&& 31) : UInt32).toNat * 4294967296 = 2 ^ y.toNat := by
  have key : ∀ k, k < 64 → 32 ≤ k →
      (1 <<< ((UInt32.ofNat k - 32) &&& 31) : UInt32).toNat * 4294967296 = 2 ^ k := by decide
  have := key y.toNat h2 h1
  rwa [UInt32.ofNat_toNat] at this

/-- With SEV on (all three checks pass) and the C-bit at or above bit 32, the tables are
`entry (2 ^ cpos)`, the ones `PageTables.walk_ok` walks. -/
theorem sevMask_sev (cpu : Cpu) (c0 : UInt32)
    (h0 : ¬ (cpu.cpuid 0x80000000 c0).1 < 0x8000001f)
    (h1 : ((cpu.cpuid 0x8000001f (cpu.cpuid 0x80000000 c0).2.2.1).1 >>> 1) &&& 1 == 1)
    (h2 : (cpu.status.toUInt32 >>> 0) &&& 1 == 1)
    (hc : 32 ≤ ((cpu.cpuid 0x8000001f (cpu.cpuid 0x80000000 c0).2.2.1).2.1 &&& 63).toNat) :
    (sevMask cpu c0).toNat * 4294967296 =
      2 ^ ((cpu.cpuid 0x8000001f (cpu.cpuid 0x80000000 c0).2.2.1).2.1 &&& 63).toNat := by
  simp only [sevMask, h0, h1, h2, if_false, Bool.not_true]
  exact cbit_high _ hc (by rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

/-- Without SEV the mask is 0: the tables have no C-bit. -/
theorem sevMask_nosev (cpu : Cpu) (c0 : UInt32) (h0 : (cpu.cpuid 0x80000000 c0).1 < 0x8000001f) :
    sevMask cpu c0 = 0 := by
  simp [sevMask, h0]

end Snpfw.Proofs.Reset32