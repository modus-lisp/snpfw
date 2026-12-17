import Snpfw.Lib
import Snpfw.Gen.Validate

/-!
# Proofs about `validate.fw`

The statements a reviewer signs off on are `validate_pages_spec` and
`validate_pages_never_twice` at the bottom; everything above them is lemmas.  They hold for
every host behaviour (`St.host` is arbitrary) and every starting RMP.
-/

-- omega needs headroom for 2^64 bounds
set_option maxRecDepth 100000

namespace Snpfw.Proofs.Validate
open Snpfw Snpfw.Gen.Validate

/-- The addresses the firmware PVALIDATEd, in order. -/
def pvals : List Ev → List UInt64
  | [] => []
  | .pvalidate g _ _ :: t => g :: pvals t
  | .msr _ :: t => pvals t
  | .store _ _ :: t => pvals t
  | .ioOut _ _ _ :: t => pvals t
  | .ioIn _ _ :: t => pvals t
  | .handover _ _ :: t => pvals t

@[simp] theorem pvals_append (a b : List Ev) : pvals (a ++ b) = pvals a ++ pvals b := by
  induction a with
  | nil => rfl
  | cons e t ih => cases e <;> simp [pvals, ih]

/-- The pages `base + j * 4 KB` for loop indices `j = i, i+1, ...`, `m` of them. -/
def pageRun (base : UInt64) : UInt64 → Nat → List UInt64
  | _, 0 => []
  | i, m+1 => (base + i * 0x1000) :: pageRun base (i + 1) m

/-! ## A page-state change does not PVALIDATE and does not touch the RMP -/

theorem psc_spec (gpa op : UInt64) (s : St) :
    (stateOf (psc gpa op s)).rmp = s.rmp ∧
    ∃ t, (stateOf (psc gpa op s)).trace = s.trace ++ t ∧ pvals t = [] := by
  simp only [psc, ghcb_msr, Prim.vmgexitMsr, Prim.fail, bind, EStateM.bind, pure, EStateM.pure,
    throw, throwThe, MonadExceptOf.throw, EStateM.throw]
  split <;> split <;> simp [stateOf, pvals, EStateM.bind, EStateM.throw, EStateM.pure]

/-! ## PVALIDATE of a 4 KB page: one event, the RMP only gains, answer 0 means now valid -/

theorem pvalidate_spec (gpa : UInt64) (s : St) :
    ∃ rc s', Prim.pvalidate gpa 0 1 s = .ok rc s' ∧
      s'.trace = s.trace ++ [.pvalidate gpa 0 1] ∧
      (∀ g, s.rmp g = true → s'.rmp g = true) ∧
      (rc = 0 → s'.rmp gpa = true) := by
  simp only [Prim.pvalidate]
  split
  · exact ⟨_, _, rfl, rfl, fun g h => h, by simp⟩
  · split
    · exact ⟨_, _, rfl, rfl, fun g h => h, by simp⟩
    · refine ⟨_, _, rfl, rfl, ?_, by simp⟩
      intro g hg
      simp only
      split <;> simp_all

/-! ## One iteration: at most one PVALIDATE, of this iteration's page -/

theorem loop1_spec (base n i : UInt64) (s : St) :
    let r := validate_pages.loop1 base n i s
    (∀ g, s.rmp g = true → (stateOf r).rmp g = true) ∧
    ∃ m t, m ≤ 1 ∧ (stateOf r).trace = s.trace ++ t ∧ pvals t = pageRun base i m ∧
      (isOk r = true → m = 1 ∧ (stateOf r).rmp (base + i * 0x1000) = true) := by
  intro r
  have hp := psc_spec (base + i * page_size) psc_op_private s
  simp only [r, validate_pages.loop1]
  cases h : psc (base + i * page_size) psc_op_private s with
  | error e s1 =>
    rw [bind_err h]
    simp only [stateOf, h] at hp
    obtain ⟨hr, t, ht, hpt⟩ := hp
    refine ⟨by simp [stateOf, hr], 0, t, by omega, by simp [stateOf, ht], by simp [hpt, pageRun],
      by simp [isOk]⟩
  | ok a s1 =>
    rw [bind_ok h]
    simp only [stateOf, h] at hp
    obtain ⟨hr, t, ht, hpt⟩ := hp
    obtain ⟨rc, s2, hpv, htr, hmono, hrc⟩ := pvalidate_spec (base + i * page_size) s1
    rw [bind_ok hpv]
    have hpvals : pvals (t ++ [.pvalidate (base + i * page_size) 0 1]) = pageRun base i 1 := by
      simp [hpt, pvals, pageRun, page_size]
    have htrace : s2.trace = s.trace ++ (t ++ [.pvalidate (base + i * page_size) 0 1]) := by
      rw [htr, ht, List.append_assoc]
    have hmono' : ∀ g, s.rmp g = true → s2.rmp g = true := fun g hg => hmono g (hr ▸ hg)
    by_cases h0 : rc = 0
    · subst h0
      simp only [bind, EStateM.bind, pure, EStateM.pure, bne_self_eq_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.not_false]
      exact ⟨hmono', 1, _, by omega, htrace, hpvals, fun _ => ⟨rfl, by simpa [page_size, stateOf] using hrc rfl⟩⟩
    · have : (!(rc == 0)) = true := by simp [h0]
      simp only [bind, EStateM.bind, this, ↓reduceIte, Prim.fail, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw]
      exact ⟨hmono', 1, _, by omega, htrace, hpvals, by simp [isOk]⟩

/-! ## The loop: the PVALIDATEs are exactly the run of pages, a prefix of it if it stopped -/

theorem loop_spec (base n : UInt64) : ∀ (k : Nat) (i : UInt64) (s : St),
    let r := forRange.loop (validate_pages.loop1 base n) k i s
    (∀ g, s.rmp g = true → (stateOf r).rmp g = true) ∧
    ∃ m t, m ≤ k ∧ (stateOf r).trace = s.trace ++ t ∧ pvals t = pageRun base i m ∧
      (isOk r = true → m = k ∧ ∀ g ∈ pageRun base i m, (stateOf r).rmp g = true) := by
  intro k
  induction k with
  | zero =>
    intro i s
    simp only [forRange.loop, pure, EStateM.pure, stateOf]
    exact ⟨fun g h => h, 0, [], by omega, by simp, by simp [pvals, pageRun],
      fun _ => ⟨rfl, by simp [pageRun]⟩⟩
  | succ k ih =>
    intro i s
    have hb := loop1_spec base n i s
    simp only [forRange.loop]
    cases h : validate_pages.loop1 base n i s with
    | error e s1 =>
      rw [bind_err h]
      simp only [h, stateOf, isOk] at hb
      obtain ⟨hmono, m, t, hm, ht, hpt, -⟩ := hb
      exact ⟨hmono, m, t, by omega, ht, hpt, by simp [isOk]⟩
    | ok a s1 =>
      rw [bind_ok h]
      simp only [h, stateOf, isOk] at hb
      obtain ⟨hmono, m, t, hm, ht, hpt, hok⟩ := hb
      obtain ⟨hm1, hpage⟩ := hok (by simp)
      subst hm1
      obtain ⟨hmono2, m2, t2, hm2, ht2, hpt2, hok2⟩ := ih (i + 1) s1
      refine ⟨fun g hg => hmono2 g (hmono g hg), m2 + 1, t ++ t2, by omega, ?_, ?_, ?_⟩
      · rw [ht2, ht, List.append_assoc]
      · simp [hpt, hpt2, pageRun]
      · intro hr
        obtain ⟨hk, hall⟩ := hok2 hr
        refine ⟨by omega, ?_⟩
        intro g hg
        simp only [pageRun, List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact hmono2 _ hpage
        · exact hall g hg

/-! ## No wrap-around: the run of pages has no repeats -/

/-- `(i + 1).toNat = i.toNat + 1` when it does not wrap. -/
theorem toNat_succ (i : UInt64) (h : i.toNat + 1 < 2^64) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add]
  show (i.toNat + 1) % 2^64 = _
  exact Nat.mod_eq_of_lt h

/-- The page of loop index `i`, as a number, when it does not wrap. -/
theorem page_toNat (base i : UInt64) (h : base.toNat + (i.toNat + 1) * 4096 ≤ 2^64) :
    (base + i * 0x1000).toNat = base.toNat + i.toNat * 4096 := by
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  show (base.toNat + (i.toNat * 4096) % 2^64) % 2^64 = _
  have h1 : i.toNat * 4096 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

theorem pageRun_mem (base : UInt64) : ∀ (m : Nat) (i g : UInt64),
    base.toNat + (i.toNat + m) * 4096 ≤ 2^64 → g ∈ pageRun base i m →
    ∃ j, j < m ∧ g.toNat = base.toNat + (i.toNat + j) * 4096 := by
  intro m
  induction m with
  | zero => intro i g _ hg; simp [pageRun] at hg
  | succ m ih =>
    intro i g hb hg
    simp only [pageRun, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨0, by omega, by rw [page_toNat base i (by omega)]; omega⟩
    · have hi := toNat_succ i (by omega)
      obtain ⟨j, hj, hg⟩ := ih (i + 1) g (by rw [hi]; omega) hg
      exact ⟨j + 1, by omega, by rw [hg, hi]; omega⟩

theorem pageRun_nodup (base : UInt64) : ∀ (m : Nat) (i : UInt64),
    base.toNat + (i.toNat + m) * 4096 ≤ 2^64 → (pageRun base i m).Nodup := by
  intro m
  induction m with
  | zero => intro i _; simp [pageRun]
  | succ m ih =>
    intro i hb
    have hi := toNat_succ i (by omega)
    simp only [pageRun, List.nodup_cons]
    refine ⟨?_, ih (i + 1) (by rw [hi]; omega)⟩
    intro hmem
    obtain ⟨j, hj, hg⟩ := pageRun_mem base m (i + 1) _ (by rw [hi]; omega) hmem
    rw [page_toNat base i (by omega), hi] at hg
    omega

/-! ## The statements to review -/

/-- For every host and every starting RMP: the PVALIDATEs `validate_pages base n` issues are
exactly the pages `base, base + 4 KB, ...` in order -- all `n` of them if it returns, a prefix
if it stops -- every page that was valid stays valid, and if it returns, all `n` pages are
valid. -/
theorem validate_pages_spec (base n : UInt64) (s : St) :
    let r := validate_pages base n s
    (∀ g, s.rmp g = true → (stateOf r).rmp g = true) ∧
    ∃ m t, m ≤ n.toNat ∧ (stateOf r).trace = s.trace ++ t ∧ pvals t = pageRun base 0 m ∧
      (isOk r = true → m = n.toNat ∧ ∀ g ∈ pageRun base 0 m, (stateOf r).rmp g = true) := by
  intro r
  have hl := loop_spec base n (n.toNat - (0 : UInt64).toNat) 0 s
  simp only [r, validate_pages, forRange]
  cases h : forRange.loop (validate_pages.loop1 base n) (n.toNat - (0 : UInt64).toNat) 0 s with
  | error e s1 =>
    rw [bind_err h]
    simp only [h, stateOf, isOk] at hl
    obtain ⟨hmono, m, t, hm, ht, hpt, -⟩ := hl
    exact ⟨hmono, m, t, by simpa using hm, ht, hpt, by simp [isOk]⟩
  | ok a s1 =>
    rw [bind_ok h]
    simp only [h, stateOf, isOk] at hl
    obtain ⟨hmono, m, t, hm, ht, hpt, hok⟩ := hl
    obtain ⟨hmk, hall⟩ := hok (by simp)
    exact ⟨hmono, m, t, by simpa using hm, ht, hpt, fun _ => ⟨by simpa using hmk, hall⟩⟩

/-- **No page is PVALIDATEd twice**, whatever the host does, as long as the run does not wrap
past the top of the address space. -/
theorem validate_pages_never_twice (base n : UInt64) (s : St)
    (hfit : base.toNat + n.toNat * 4096 ≤ 2^64) :
    ∃ t, (stateOf (validate_pages base n s)).trace = s.trace ++ t ∧ (pvals t).Nodup := by
  obtain ⟨-, m, t, hm, ht, hpt, -⟩ := validate_pages_spec base n s
  refine ⟨t, ht, ?_⟩
  rw [hpt]
  apply pageRun_nodup
  simp only [UInt64.reduceToNat]
  omega

end Snpfw.Proofs.Validate
