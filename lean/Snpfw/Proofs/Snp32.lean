import Snpfw.Proofs.Reset32

/-!
# The entry: SEV_STATUS first, the C-bit from the CPUID page under SNP

`entry_ok`: every run of the 32-bit machine from `fw_reset32` (offset 264 of `reset32`,
`snpEntry`), whatever SEV_STATUS reads (or whether reading it faults), whatever the registers
and memory, either stops at the `hlt` at 368, only when `entryMask` is `none`, or reaches the
`ljmp` at 257 with ESI = `E` where `entryMask` is `some E`, the tables for `E` at 0x1000 and
the rest of memory as it was.  `entryMask`:

* SEV_STATUS[2:0] < 2 (SEV off, or SEV alone): `sevDetect`'s `sevMask`, CPUID's C-bit;
* SEV_STATUS[2:0] = 7 (SEV, SEV-ES, SEV-SNP): `snpMask`, the C-bit the CPUID page at 0x13000
  gives for leaf 0x8000001F (the first entry with EAX_IN = 0x8000001F, ECX_IN = 0), if the
  page's count is 1-64 and the position is 32-51;
* otherwise none.

`snpMask_cbit`: a mask `snpMask` gives is `2^cpos` as a high dword, `32 ≤ cpos < 52`.
-/

namespace Snpfw.Proofs.Snp32
open Snpfw Snpfw.Fwl Snpfw.Proofs.PageTables Snpfw.Proofs.Reset32

set_option linter.deprecated false

/-- The first of `n` CPUID-page entries from entry `i` for leaf 0x8000001F, subleaf 0: its EBX. -/
def snpFind (mem : Nat → UInt8) : Nat → Nat → Option UInt32
  | 0, _ => none
  | n + 1, i =>
    if read32 mem (0x13010 + 48 * i) = 0x8000001F ∧ read32 mem (0x13010 + 48 * i + 4) = 0 then
      some (read32 mem (0x13010 + 48 * i + 28))
    else snpFind mem n (i + 1)

/-- EBX[5:0] as a mask on an entry's high dword, for a position 32-51. -/
def cbitMask (e : UInt32) : Option UInt32 :=
  if e &&& 63 < 32 ∨ ¬ (e &&& 63 < 52) then none else some (1 <<< (((e &&& 63) - 32) &&& 31))

/-- The C-bit mask the CPUID page at 0x13000 gives (count at 0x13000, entries from 0x13010). -/
def snpMask (mem : Nat → UInt8) : Option UInt32 :=
  if ¬ read32 mem 0x13000 < 65 ∨ read32 mem 0x13000 = 0 then none
  else (snpFind mem (read32 mem 0x13000).toNat 0).bind cbitMask

/-- What the entry leaves in ESI for the tables, or `none` where it stops. -/
def entryMask (cpu : Cpu) (mem : Nat → UInt8) : Option UInt32 :=
  if cpu.status.toUInt32 &&& 7 < 2 then some (sevMask cpu 0xC0010131)
  else if cpu.status.toUInt32 &&& 7 = 7 then snpMask mem else none

/-- `nrm` on hypotheses. -/
macro "nrm'" h:ident : tactic => `(tactic|
  simp only [UInt8.reduceToNat, Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceEqDiff, ↓reduceIte, upd32] at $h:ident)

theorem toNat_lt64 (x : UInt32) (h : x < 65) : x.toNat < 65 := by
  rw [UInt32.lt_iff_toNat_lt] at h; exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- The scan over the CPUID page's entries (312-337). -/
theorem scan_ok {img rest : List Piece} {b A : Nat} {cpu : Cpu} {P : S32 → Prop} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (M : Nat → UInt8) (k0 : Ctl) (R : Option UInt32)
    (hf : ∀ m : S32, m.eip = A + 338 → m.mem = M → m.ctl = k0 → R = some (m.reg 0) →
      Reaches32 img b cpu P m)
    (hh : ∀ m : S32, m.eip = A + 368 → R = none → Reaches32 img b cpu P m) :
    ∀ n i (m : S32), m.eip = A + 312 → m.mem = M → m.ctl = k0 →
      m.reg 7 = UInt32.ofNat (0x13010 + 48 * i) → m.reg 1 = UInt32.ofNat n → 1 ≤ n → i + n ≤ 64 →
      snpFind M n i = R → Reaches32 img b cpu P m := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; exact absurd h (by decide)
  | succ n ih =>
  intro i m he hm hk h7 h1 _ hin hR
  have ha : ∀ d, d < 48 → (m.reg 7 + UInt32.ofNat d).toNat = 0x13010 + 48 * i + d := by
    intro d hd; rw [h7]; exact addr_add _ _ (by omega)
  have ha0 : (m.reg 7 + 0).toNat = 0x13010 + 48 * i := by
    simpa using ha 0 (by decide)
  -- 331: the next entry, or the end
  have hnext : ∀ m' : S32, m'.eip = A + 331 → m'.mem = M → m'.ctl = k0 →
      m'.reg 7 = UInt32.ofNat (0x13010 + 48 * i) → m'.reg 1 = UInt32.ofNat (n + 1) →
      snpFind M n (i + 1) = R → Reaches32 img b cpu P m' := by
    intro m' he' hm' hk' h7' h1' hR'
    st32 331, .alu (zf := false) (cf := false) (by decide)
    st32 334, .loop
    have hr7 : UInt32.ofNat (0x13010 + 48 * i) + sx8 48 = UInt32.ofNat (0x13010 + 48 * (i + 1)) := by
      rw [show sx8 48 = UInt32.ofNat 48 from rfl, ← UInt32.ofNat_add]; congr 1
    simp only [UInt8.reduceToNat, Nat.reduceMod, upd32, Nat.reduceEqDiff, ↓reduceIte, Alu32.val, h1', h7', hr7]
    rw [sub1 _ (by omega) (by omega), show n + 1 - 1 = n by omega]
    by_cases hn : n = 0
    · subst hn
      rw [show (UInt32.ofNat 0 != 0) = false from rfl]
      st32 336, .jmp
      exact hh _ (by simp [sxI8]; omega) (by rw [← hR']; rfl)
    · have hz : (UInt32.ofNat n != 0) = true := by
        rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, ofNat_toNat32 _ (by omega)]; simp; omega
      rw [hz]
      refine ih (i + 1) _ (by simp [sxI8]; omega) hm' hk' (by simp [upd32]) (by simp [upd32]) (by omega) (by omega) hR'
  st32 312, .cmpMem
  st32 318, .jcc
  refine br (a := A + 331) (by simp [sxI8]; omega) (fun hc => ?_) (fun hc => ?_)
  · nrm' hc
    simp only [Cc32.holds, ha0, hm, Bool.not_eq_true', beq_eq_false_iff_ne] at hc
    refine hnext _ rfl hm hk h7 h1 ?_
    rw [← hR]; simp only [snpFind]; rw [if_neg (fun h => hc h.1)]
  nrm' hc
  simp only [Cc32.holds, ha0, hm, Bool.not_eq_false', beq_iff_eq] at hc
  st32 320, .cmpMem
  st32 324, .jcc
  have ha4 : (m.reg 7 + sx8 4).toNat = 0x13010 + 48 * i + 4 := ha 4 (by decide)
  refine br (a := A + 331) (by simp [sxI8]; omega) (fun hc4 => ?_) (fun hc4 => ?_)
  · nrm' hc4
    simp only [Cc32.holds, ha4, hm, Bool.not_eq_true', beq_eq_false_iff_ne] at hc4
    refine hnext _ rfl hm hk h7 h1 ?_
    rw [← hR]; simp only [snpFind]; rw [if_neg (fun h => hc4 (by rw [h.2]; rfl))]
  nrm' hc4
  simp only [Cc32.holds, ha4, hm, Bool.not_eq_false', beq_iff_eq] at hc4
  st32 326, .movRMem
  st32 329, .jmp
  refine hf _ (by simp [sxI8]; omega) hm hk ?_
  rw [← hR]; simp only [snpFind]; nrm
  have ha28 : (m.reg 7 + sx8 28).toNat = 0x13010 + 48 * i + 28 := ha 28 (by decide)
  rw [if_pos ⟨hc, by rw [hc4]; rfl⟩, ha28, hm]

theorem status_val (cpu : Cpu) (e : UInt64) :
    (if (UInt32.ofNat 3221291313 : UInt32) = 3221225600 then e
      else if (UInt32.ofNat 3221291313 : UInt32) = 3221291313 then cpu.status
      else cpu.msr (UInt32.ofNat 3221291313)) = cpu.status := by
  rw [if_neg (by decide), if_pos (by decide)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- **The entry.**  From `fw_reset32` (offset 264), every run either stops at the `hlt` at 368,
only where `entryMask` is `none`, or gets to the `ljmp` at 257 with ESI the `entryMask`, the
tables for it at 0x1000-0x8fff and the rest of memory as it was, CR3 = 0x1000 and CR4.PAE,
EFER.LME and CR0.PG set. -/
theorem entry_ok {img rest : List Piece} {b A : Nat} {cpu : Cpu} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (s : S32) (hs : s.eip = A + 264) :
    Reaches32 img b cpu (fun m => (m.eip = A + 368 ∧ entryMask cpu s.mem = none) ∨
      ∃ E, entryMask cpu s.mem = some E ∧ m.eip = A + 257 ∧ m.reg 6 = E ∧
        m.mem = tabMem s.mem (tables E) ∧
        m.cr0 = s.cr0 ||| 0x80000000 ∧ m.cr3 = 0x1000 ∧ m.cr4 = s.cr4 ||| 0x20 ∧
        m.efer = s.efer ||| 0x100) s := by
  st32 264, .movImm
  st32 269, .rdmsr (fun _ _ _ => rfl) (fun _ => rfl)
  rename_i mem' hA hB
  have hwin : ∀ x, ¬ (0x8ff0 ≤ x ∧ x < 0x9000) → mem' x = s.mem x := by
    intro x hx
    by_cases hf : (UInt32.ofNat 3221291313 = 3221291313 ∧ cpu.statusFaults = true)
    · exact hA hf x hx
    · rw [hB hf]
  st32 271, .movRR
  st32 273, .alu (zf := false) (cf := false) (by decide)
  st32 276, .cmp
  st32 279, .jcc
  refine br (a := A + 286) (by simp [sxI8]; omega) (fun hc => ?_) (fun hc => ?_)
  · nrm' hc
    simp only [Cc32.holds, status_val, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, Bool.not_eq_true',
      decide_eq_false_iff_not] at hc
    have hlt : ¬ (cpu.status.toUInt32 &&& 7 < 2) := hc
    st32 286, .cmp
    st32 289, .jcc
    refine br (a := A + 368) (by simp [sxI8]; omega) (fun hc2 => ?_) (fun hc2 => ?_)
    · nrm' hc2
      simp only [Cc32.holds, status_val, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hc2
      exact .done (Or.inl ⟨rfl, by rw [entryMask, if_neg hlt, if_neg (by exact hc2)]⟩)
    nrm' hc2
    simp only [Cc32.holds, status_val, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, Bool.not_eq_false',
      beq_iff_eq] at hc2
    have h7 : cpu.status.toUInt32 &&& 7 = 7 := hc2
    have hnf : cpu.statusFaults = false := by
      cases hf : cpu.statusFaults
      · rfl
      · simp [Cpu.status, hf] at h7
    have hm' : mem' = s.mem := hB (fun h => by rw [hnf] at h; exact absurd h.2 (by decide))
    subst hm'
    st32 291, .movRAbs
    st32 297, .cmp
    st32 300, .jcc
    have hsnp : entryMask cpu s.mem = snpMask s.mem := by rw [entryMask, if_neg hlt, if_pos h7]
    refine br (a := A + 368) (by simp [sxI8]; omega) (fun hc3 => ?_) (fun hc3 => ?_)
    · nrm' hc3
      simp only [Cc32.holds, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, Bool.not_eq_true',
        decide_eq_false_iff_not] at hc3
      exact .done (Or.inl ⟨rfl, by rw [hsnp, snpMask, if_pos (Or.inl (by exact hc3))]⟩)
    nrm' hc3
    simp only [Cc32.holds, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, Bool.not_eq_false',
      decide_eq_true_eq] at hc3
    st32 302, .cmp
    st32 305, .jcc
    refine br (a := A + 368) (by simp [sxI8]; omega) (fun hc4 => ?_) (fun hc4 => ?_)
    · nrm' hc4
      simp only [Cc32.holds, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, beq_iff_eq] at hc4
      exact .done (Or.inl ⟨rfl, by rw [hsnp, snpMask, if_pos (Or.inr (by exact hc4))]⟩)
    nrm' hc4
    simp only [Cc32.holds, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, beq_eq_false_iff_ne] at hc4
    have hcnt : ¬ (¬ read32 s.mem 0x13000 < 65 ∨ read32 s.mem 0x13000 = 0) := by
      rintro (h | h)
      · exact h (by exact hc3)
      · exact hc4 (by exact h)
    have hc65 := toNat_lt64 _ hc3
    have hc0 : (read32 s.mem 0x13000).toNat ≠ 0 := by
      intro h; apply hc4; apply UInt32.toNat_inj.mp; rw [h]; rfl
    st32 307, .movImm
    refine scan_ok hb himg s.mem s.ctl _ (fun m he hm hk hR => ?_) (fun m he hR => ?_)
      (read32 s.mem 0x13000).toNat 0 _ (by first | rfl | omega | (simp only; omega)) rfl rfl
      (by simp [upd32]) (by simp [upd32]) (by omega) (by omega) rfl
    · have hfind : snpMask s.mem = cbitMask (m.reg 0) := by
        rw [snpMask, if_neg hcnt, hR]; rfl
      st32 338, .alu (zf := false) (cf := false) (by decide)
      st32 341, .cmp
      st32 344, .jcc
      refine br (a := A + 368) (by simp [sxI8]; omega) (fun hc5 => ?_) (fun hc5 => ?_)
      · nrm' hc5
        simp only [Cc32.holds, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, decide_eq_true_eq] at hc5
        exact .done (Or.inl ⟨rfl, by rw [hsnp, hfind, cbitMask, if_pos (Or.inl (by exact hc5))]⟩)
      nrm' hc5
      simp only [Cc32.holds, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, decide_eq_false_iff_not] at hc5
      st32 346, .cmp
      st32 349, .jcc
      refine br (a := A + 368) (by simp [sxI8]; omega) (fun hc6 => ?_) (fun hc6 => ?_)
      · nrm' hc6
        simp only [Cc32.holds, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, Bool.not_eq_true',
          decide_eq_false_iff_not] at hc6
        exact .done (Or.inl ⟨rfl, by rw [hsnp, hfind, cbitMask, if_pos (Or.inr (by exact hc6))]⟩)
      nrm' hc6
      simp only [Cc32.holds, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, Bool.not_eq_false',
        decide_eq_true_eq] at hc6
      st32 351, .movRR
      st32 353, .alu (zf := false) (cf := false) (by decide)
      st32 356, .movImm
      st32 361, .shlCl (zf := false) (cf := false)
      st32 363, .jmp
      refine Reaches32.mono (tail_run hb himg s _ _ ?e rfl (fun x _ => congrFun hm x) hk)
        fun m' h => Or.inr ⟨_, ?_, h⟩
      case e => simp [sextI]; omega
      nrm
      simp only [Alu32.val, sx8, Nat.reduceLT, ↓reduceIte]
      rw [hsnp, hfind, cbitMask, if_neg (fun h => h.elim (fun h => hc5 h) (fun h => h hc6))]
      rfl
    · exact .done (Or.inl ⟨he, by rw [hsnp, snpMask, if_neg hcnt, hR]; rfl⟩)
  · nrm' hc
    simp only [Cc32.holds, status_val, Alu32.val, sx8, Nat.reduceLT, ↓reduceIte, Bool.not_eq_false',
      decide_eq_true_eq] at hc
    st32 281, .jmp
    refine detect_ok hb himg (fun h => by unfold Cpu.Snp at h; have hc' : cpu.status.toUInt32 &&& 7 < 2 := hc; rw [h] at hc'; exact absurd hc' (by decide)) _
      (by simp [sextI]; omega) fun m hm hm6 hmm hmk => ?_
    refine (tail_run hb himg s _ m hm hm6 (fun x hx => (hmm x hx).trans (hwin x hx)) hmk).mono
      fun m' h => Or.inr ⟨_, ?_, h⟩
    rw [entryMask, if_pos (by exact hc)]
    rfl

/-- A mask `cbitMask` gives is the C-bit `2^cpos` as a high dword, `32 ≤ cpos < 52`. -/
theorem cbitMask_pow {e E : UInt32} (h : cbitMask e = some E) :
    32 ≤ (e &&& 63).toNat ∧ (e &&& 63).toNat < 52 ∧ E.toNat * 4294967296 = 2 ^ (e &&& 63).toNat := by
  unfold cbitMask at h
  split at h
  · cases h
  · rename_i hc
    cases h
    have h1 : 32 ≤ (e &&& 63).toNat := by
      have := fun h => hc (Or.inl h)
      rw [UInt32.lt_iff_toNat_lt] at this; simp at this ⊢; omega
    have h2 : (e &&& 63).toNat < 52 := by
      have := fun h => hc (Or.inr h)
      rw [UInt32.lt_iff_toNat_lt] at this; simp at this ⊢; omega
    exact ⟨h1, h2, cbit_high _ h1 (by omega)⟩

/-- Under SNP the mask is the CPUID page's C-bit, `2^cpos` with `32 ≤ cpos < 52`. -/
theorem snpMask_cbit {mem : Nat → UInt8} {E : UInt32} (h : snpMask mem = some E) :
    ∃ cpos, 32 ≤ cpos ∧ cpos < 52 ∧ E.toNat * 4294967296 = 2 ^ cpos := by
  unfold snpMask at h
  split at h
  · cases h
  · obtain ⟨e, _, he⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, cbitMask_pow he⟩

/-- Under SEV-SNP (SEV_STATUS[2:0] = 7) the entry's mask is the CPUID page's. -/
theorem entryMask_snp (cpu : Cpu) (mem : Nat → UInt8) (h : cpu.status.toUInt32 &&& 7 = 7) :
    entryMask cpu mem = snpMask mem := by
  rw [entryMask, if_neg (by rw [h]; decide), if_pos h]

/-- With SEV off or SEV alone, it is `sevDetect`'s. -/
theorem entryMask_sev (cpu : Cpu) (mem : Nat → UInt8) (h : cpu.status.toUInt32 &&& 7 < 2) :
    entryMask cpu mem = some (sevMask cpu 0xC0010131) := by
  rw [entryMask, if_pos h]

set_option maxRecDepth 20000 in
/-- **The entry, proved**, in `reset32_ok`'s terms: every run from `fw_reset32` stops at the
`hlt` (only where `entryMask` is `none`) or gets to the `ljmp 0x10:fw_entry` with each table word
in 0x1000-0x8fff the `PageTables.entry` for the mask's C-bit, memory outside the tables as it was,
CR3 = 0x1000, and CR4.PAE, EFER.LME and CR0.PG set with their other bits as they were. -/
theorem entry_full {img rest : List Piece} {b A : Nat} {cpu : Cpu} (hb : b ≤ A)
    (himg : img.drop (A - b) = reset32 ++ rest) (s : S32) (hs : s.eip = A + 264) :
    Reaches32 img b cpu (fun m => (m.eip = A + 368 ∧ entryMask cpu s.mem = none) ∨
      ∃ E, entryMask cpu s.mem = some E ∧ m.eip = A + 257 ∧
      decode32 m.eip (img.drop (m.eip - b)) = some (.ljmp 0x10 "fw_snp_entry", 7) ∧
      m.reg 6 = E ∧
      (∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 → word m.mem a = entry (E.toNat * 4294967296) a) ∧
      (∀ x, x < 0x1000 ∨ 0x9000 ≤ x → m.mem x = s.mem x) ∧
      m.cr3 = 0x1000 ∧ m.cr4 = s.cr4 ||| 0x20 ∧ m.efer = s.efer ||| 0x100 ∧
      m.cr0 = s.cr0 ||| 0x80000000) s := by
  refine (entry_ok hb himg s hs).mono fun m h => ?_
  rcases h with h | ⟨E, hE, he, h6, hm, hc0, hc3, hc4, hef⟩
  · exact Or.inl h
  refine Or.inr ⟨E, hE, he, ?_, h6, fun a h1 h2 h8 => ?_, fun x hx => ?_, hc3, hc4, hef, hc0⟩
  · rw [he, drop32 hb himg 257 (by decide)]; rfl
  · rw [hm, word_tab _ _ _ h1 (by omega) h8]; exact tables_ok _ a h1 h2 h8
  · rw [hm]; simp only [tabMem]; rw [if_neg (by omega)]

end Snpfw.Proofs.Snp32
