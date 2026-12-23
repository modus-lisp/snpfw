import Snpfw.Proofs.EventStep

/-!
# The two primitives the image calls: `fw_prim_vmgexit_msr` and `fw_prim_pvalidate`

`Fwl/Machine.lean`'s rule for a call of a primitive without a routine (`MExec.callSym`) says what
`rom/handlers.S`'s two do.  Here their bytes are run: `call_vmgexit`, `call_pvalidate`: from a `call` of one, the
CPU comes back after it in a state `callSym` gives, having done the one exchange with the host, or the one
PVALIDATE, with the arguments in RDI, RSI and RDX.

What is left to assume is the instruction's: PVALIDATE's answer (`PvalHw`).  Without SEV-SNP nothing is done, and
the answer is one the model allows.

`prim_event`: an event the host injects at any of their instructions ends in the handlers, for good.
-/

namespace Snpfw.Fwl.Asm
open Snpfw Snpfw.Fwl Snpfw.Gen

set_option linter.deprecated false

theorem msr_check : primCheck Handlers.fw_prim_vmgexit_msr msrEnd = true := by decide +kernel
theorem pv_check : primCheck Handlers.fw_prim_pvalidate pvEnd = true := by decide +kernel

/-- The stack pointer at the first instruction: aligned, in the stack's 64 KB above the handlers' page, with room. -/
def StackOk (sp : UInt64) : Prop := sp % 8 = 0 ∧ 0x71040 ≤ sp ∧ sp < 0x80000

def primVal (E : Env) (a : A) : Val :=
  { E, base := a.reg 4, n0 := a.n, l0 := a.log,
    ρ := fun i => if i < 16 then a.reg i else if i = 17 then E.status else if i = 18 then a.cell 0x1000
      else if i = 20 then (if a.zf then 1 else 0) else if i = 21 then (if a.cf then 1 else 0)
      else if i = 25 then a.cell (a.reg 4) else 0 }

theorem primOff_nat {sp o : UInt64} (h : StackOk sp) (ho : primOff o = true) :
    (sp + o).toNat % 8 = 0 ∧ 0x71000 ≤ (sp + o).toNat ∧ (sp + o).toNat ≤ sp.toNat := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [primOff, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho
  obtain ⟨o1, o2⟩ := ho
  rw [UInt64.le_iff_toNat_le] at h2 o2; rw [UInt64.lt_iff_toNat_lt] at h3
  rw [← UInt64.toNat_inj] at h1 o1
  simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat] at h1 h2 h3 o1 o2 ⊢
  have := o.toNat_lt
  omega

theorem prim_ctx {E : Env} {a : A} (h : StackOk (a.reg 4)) : primCtx.Ok (primVal E a) := by
  refine ⟨fun o ho => ?_, fun p hp => (nomatch hp), rfl, fun h => (nomatch h)⟩
  obtain ⟨h1, h2, h3⟩ := primOff_nat h ho
  obtain ⟨-, -, hs⟩ := h
  rw [UInt64.lt_iff_toNat_lt] at hs
  show (a.reg 4 + o) % 8 = 0 ∧ ¬ inRom (a.reg 4 + o) ∧ ¬ inGhcb (a.reg 4 + o) ∧ a.reg 4 + o ≠ 0x1000
  generalize a.reg 4 + o = x at h1 h2 h3 ⊢
  simp only [UInt64.reduceToNat] at hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← UInt64.toNat_inj]; simpa using h1
  · simp only [inRom, UInt64.le_iff_toNat_le, UInt64.reduceToNat]; omega
  · simp only [inGhcb, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; omega
  · rintro rfl; simp only [UInt64.reduceToNat] at h2; omega

/-- Only the stack from `sp` down has changed. -/
def Below (sp : UInt64) (a a' : A) : Prop :=
  ∀ x, (sp < x ∨ x < 0x71000) → a'.cell x = a.cell x

theorem prim_run_to {E : Env} {a : A} (h : StackOk (a.reg 4)) {p : Nat} (hp : a.rip = codeBase + UInt64.ofNat p) {f : S → Bool}
    {stops : List UInt64} (hc : primCheckTo stops p f = true) :
    ∃ s a', StepsP E (fun x => Below (a.reg 4) a x ∧ Live x) a a' ∧ Below (a.reg 4) a a' ∧ Rep (primVal E a) s a' ∧ f s = true := by
  have r0 : Rep (primVal E a) (primStart p) a := by
    refine ⟨hp, rfl, fun r hr => ?_, (bit0_if a.zf).symm, (bit0_if a.cf).symm, fun o t ht => ?_, rfl, (List.append_nil _).symm, rfl, fun _ h => (nomatch h)⟩
    · by_cases h4 : r = 4
      · subst h4; show a.reg 4 = a.reg 4 + 0; simp
      · have : (primStart p).get r = .v r := by
          unfold S.get primStart
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun e => h4 e.symm), ← List.getD_eq_getElem?_getD, regs0_get r hr]
        rw [this]
        have : r < 32 := by omega
        simp only [T.ev, primVal, this, hr, ↓reduceIte]
    · simp only [primStart, find] at ht
      split at ht
      · rename_i e; subst e; cases ht
        show a.cell (a.reg 4 + 0) = a.cell (a.reg 4); simp
      · cases ht
  unfold primCheckTo at hc
  split at hc
  · rename_i r hr
    obtain ⟨s, hs, a', stp, g, sm⟩ := srun_sound (C := { primCtx with stops := stops }) ⟨(prim_ctx h).stk, (prim_ctx h).rom, (prim_ctx h).status, (prim_ctx h).base0⟩ 100 _ a r r0 hr
    have below : ∀ {y}, SameC { primCtx with stops := stops } (primVal E a) a y → Below (a.reg 4) a y := fun sm x hx => sm x fun o ho e => ?_
    · exact ⟨s, a', stp.mono fun y hy => ⟨below hy.1, hy.2⟩, below sm, g, List.all_eq_true.mp hc s hs⟩
    have e : x = a.reg 4 + o := e
    obtain ⟨-, h2, h3⟩ := primOff_nat h ho
    rw [← e] at h2 h3
    rcases hx with hx | hx
    · rw [UInt64.lt_iff_toNat_lt] at hx; omega
    · rw [UInt64.lt_iff_toNat_lt] at hx; simp only [UInt64.reduceToNat] at hx; omega
  · cases hc

theorem prim_run {E : Env} {a : A} (h : StackOk (a.reg 4)) {p : Nat} (hp : a.rip = codeBase + UInt64.ofNat p) {f : S → Bool}
    (hc : primCheck p f = true) :
    ∃ s a', StepsP E (fun x => Below (a.reg 4) a x ∧ Live x) a a' ∧ Below (a.reg 4) a a' ∧ Rep (primVal E a) s a' ∧ f s = true := prim_run_to h hp hc

/-- SEV-SNP, as `snp_active` finds it: a C-bit in PML4[0], and SEV_STATUS's bit 2. -/
def Snp (E : Env) (a : A) : Prop := (a.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0 ∧ E.status &&& 4 = 4

/-- Back at the caller. -/
structure Ret (a a' : A) : Prop where
  rip : a'.rip = a.cell (a.reg 4)
  sp : a'.reg 4 = a.reg 4 + 8
  saved : ∀ r, r = 3 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 → a'.reg r = a.reg r
  mem : Below (a.reg 4) a a'

variable {E : Env}

theorem knew {ν : Val} {a' : A} {s : S} (g : Rep ν s a') {b : B} {v : Bool} (h : s.knew b v = true) : b.ev ν = v :=
  g.conds _ (List.contains_iff_mem.mp h)

theorem never_false {a a' : A} {s : S} (g : Rep (primVal E a) s a') : s.never = false := by
  cases h : s.never
  · rfl
  · obtain ⟨p, hp, hc⟩ := List.any_eq_true.mp h
    have h1 := g.conds p hp
    have h2 := g.conds _ (List.contains_iff_mem.mp hc)
    simp only at h2
    rw [h1] at h2
    cases hv : p.2 <;> rw [hv] at h2 <;> cases h2

theorem ret_of {a a' : A} {s : S} (g : Rep (primVal E a) s a') (hb : Below (a.reg 4) a a') (h : primRet s = true) : Ret a a' := by
  simp only [primRet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by rw [g.rip, h1]; rfl, by rw [g.reg 4 (by decide), h2]; rfl, fun r hr => ?_, hb⟩
  have hm : r ∈ [3, 5, 12, 13, 14, 15] := by simpa using hr
  have h16 : r < 16 := by omega
  have h32 : r < 32 := by omega
  rw [g.reg r h16, h3 r hm]
  simp only [T.ev, primVal, h32, h16, ↓reduceIte]

theorem shr2_zero {x : UInt64} : ((x &&& 0xFFFFFFFF) >>> (2 : UInt64)) &&& 1 = (x &&& 4) >>> (2 : UInt64) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have c1 : ∀ i < 64, (1 : UInt64).toBitVec.getLsbD i = decide (i = 0) := by decide
  have c4 : ∀ i < 64, (4 : UInt64).toBitVec.getLsbD (2 + i) = decide (i = 0) := by decide
  have s2 : ((2 : UInt64).toBitVec % 64).toNat = 2 := by decide
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, BitVec.getLsbD_and, BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, s2, c1 i hi, c4 i hi]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [h0]

theorem and4 (x : UInt64) : x &&& 4 = 4 ∨ x &&& 4 = 0 := by
  have c4 : ∀ i < 64, (4 : UInt64).toBitVec.getLsbD i = decide (i = 2) := by decide
  cases h : x.toBitVec.getLsbD 2
  · right
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, c4 i hi]
    by_cases e : i = 2
    · subst e; rw [h]; rfl
    · simp [e]
  · left
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, c4 i hi]
    by_cases e : i = 2
    · subst e; simp [h]
    · simp [e]

theorem snp_of' {ν : Val} {a' : A} {s : S} {w : UInt64} (e17 : ν.ρ 17 = E.status) (e18 : ν.ρ 18 = w) (g : Rep ν s a') (h : s.snp = true) :
    (w >>> 32) &&& 0xFFFFF ≠ 0 ∧ E.status &&& 4 = 4 := by
  simp only [S.snp, Bool.and_eq_true] at h
  have h1 := knew g h.1
  have h2 := knew g h.2
  have h1' : ((ν.ρ 18 >>> 32) &&& 0xFFFFF == 0) = false := h1
  have h2' : (((ν.ρ 17 &&& 0xFFFFFFFF) >>> 2) &&& 1 == 0) = false := h2
  rw [e18] at h1'; rw [e17] at h2'
  refine ⟨by simpa using h1', ?_⟩
  by_cases h4 : E.status &&& 4 = 4
  · exact h4
  · exfalso
    have : E.status &&& 4 = 0 := (and4 E.status).resolve_left h4
    rw [shr2_zero, this] at h2'; exact absurd h2' (by decide)

theorem noSnp_of' {ν : Val} {a' : A} {s : S} {w : UInt64} (e17 : ν.ρ 17 = E.status) (e18 : ν.ρ 18 = w) (g : Rep ν s a') (h : s.noSnp = true) :
    ¬ ((w >>> 32) &&& 0xFFFFF ≠ 0 ∧ E.status &&& 4 = 4) := by
  rintro ⟨hc, h4⟩
  simp only [S.noSnp, Bool.or_eq_true] at h
  rcases h with h | h
  · have h1 : ((ν.ρ 18 >>> 32) &&& 0xFFFFF == 0) = true := knew g h
    rw [e18] at h1; exact hc (by simpa using h1)
  · have h2 : (((ν.ρ 17 &&& 0xFFFFFFFF) >>> 2) &&& 1 == 0) = true := knew g h
    rw [e17, shr2_zero, h4] at h2; exact absurd h2 (by decide)

theorem snp_of {a a' : A} {s : S} (g : Rep (primVal E a) s a') (h : s.snp = true) : Snp E a := snp_of' rfl rfl g h
theorem noSnp_of {a a' : A} {s : S} (g : Rep (primVal E a) s a') (h : s.noSnp = true) : ¬ Snp E a := noSnp_of' rfl rfl g h

theorem halves (x : UInt64) : ((x >>> (32 : UInt64)) &&& 0xFFFFFFFF) <<< (32 : UInt64) ||| (x &&& 0xFFFFFFFF) = x := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cf : ∀ j < 64, (0xFFFFFFFF : UInt64).toBitVec.getLsbD j = decide (j < 32) := by decide
  have s2 : ((32 : UInt64).toBitVec % 64).toNat = 32 := by decide
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, s2, cf i hi]
  by_cases h : i < 32
  · simp [h]
  · rw [cf (i - 32) (by omega), show 32 + (i - 32) = i by omega]
    have : i - 32 < 32 := by omega
    simp [h, this, hi]

theorem halves' (x : UInt64) : (x &&& 0xFFFFFFFF) ||| ((x >>> (32 : UInt64)) <<< (32 : UInt64)) = x := by
  have e : x >>> (32 : UInt64) = (x >>> (32 : UInt64)) &&& 0xFFFFFFFF := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight,
      show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
    have := x.toNat_lt
    omega
  rw [UInt64.or_comm, e]; exact halves x

/-- **`fw_prim_vmgexit_msr`**: under SEV-SNP one exchange, the request RDI, the answer whatever the host
gives; else nothing is done and the answer is 0x015. -/
theorem msr_prim {a : A} (h : StackOk (a.reg 4)) (hp : a.rip = codeBase + UInt64.ofNat Handlers.fw_prim_vmgexit_msr) :
    ∃ a', StepsP E (fun x => Below (a.reg 4) a x ∧ Live x) a a' ∧ Ret a a' ∧
      ((Snp E a ∧ a'.log = a.log ++ [.wrmsr 0xC0010130 (a.reg 7), .vmgexit] ∧ a'.reg 0 = E.any a.n) ∨
       (¬ Snp E a ∧ a'.log = a.log ∧ a'.reg 0 = 0x15)) := by
  obtain ⟨s, a', st, hb, g, hf⟩ := prim_run (E := E) h hp msr_check
  simp only [msrEnd, never_false g, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
  obtain ⟨hr, ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩⟩ := hf
  · refine ⟨a', st, ret_of g hb hr, .inl ⟨snp_of g h1, ?_, ?_⟩⟩
    · have e : (msrLog (vReg 7)).map (·.ev (primVal E a)) = [.wrmsr 0xC0010130 (a.reg 7), .vmgexit] := by
        have e7 : (vReg 7).ev (primVal E a) = a.reg 7 := rfl
        simp only [msrLog, lowOf, List.map_cons, List.map_nil, TEx.ev, T.ev, Bop.f, e7, halves]
      rw [g.log, h2, e]; rfl
    · rw [g.reg 0 (by decide), h3]
      have e : (vAny 0).ev (primVal E a) = E.any a.n := any_ev 0
      simp only [msrAns, lowOf, T.ev, Bop.f, e, halves']
  · refine ⟨a', st, ret_of g hb hr, .inr ⟨noSnp_of g h1, ?_, ?_⟩⟩
    · rw [g.log, h2]; exact List.append_nil _
    · rw [g.reg 0 (by decide), h3]; rfl

/-- What PVALIDATE answered at step `n`: EAX, and CF as the code 0x100 for "nothing changed". -/
def pvAns (E : Env) (n : Nat) : UInt64 :=
  if E.any n &&& 0xFFFFFFFF = 0 ∧ E.any (n + 1) &&& 1 = 1 then 0x100 else E.any n &&& 0xFFFFFFFF

/-- **`fw_prim_pvalidate`**: under SEV-SNP one PVALIDATE, of RDI, ESI, EDX; else nothing is done, and the answer is 1 for an
address or a size that is not a 4 KB page's, 0 otherwise. -/
theorem pv_prim {a : A} (h : StackOk (a.reg 4)) (hp : a.rip = codeBase + UInt64.ofNat Handlers.fw_prim_pvalidate) :
    ∃ a', StepsP E (fun x => Below (a.reg 4) a x ∧ Live x) a a' ∧ Ret a a' ∧
      ((Snp E a ∧ a'.log = a.log ++ [.pvalidate (a.reg 7) (a.reg 6 &&& 0xFFFFFFFF) (a.reg 2 &&& 0xFFFFFFFF)] ∧ a'.reg 0 = pvAns E a.n) ∨
       (¬ Snp E a ∧ a'.log = a.log ∧ a'.reg 0 = if a.reg 7 &&& 0xFFF ≠ 0 ∨ a.reg 6 ≠ 0 then 1 else 0)) := by
  obtain ⟨s, a', st, hb, g, hf⟩ := prim_run (E := E) h hp pv_check
  have e0 : (vAny 0).ev (primVal E a) = E.any a.n := any_ev 0
  have e1 : (vAny 1).ev (primVal E a) = E.any (a.n + 1) := any_ev 1
  have c1 : pvChanged.ev (primVal E a) = !(E.any (a.n + 1) &&& 1 == 1) := by
    show (!(((vAny 1).ev (primVal E a) >>> 0) &&& 1 == 1)) = _; rw [e1, UInt64.shiftRight_zero]
  have c2 : pvErr.ev (primVal E a) = !(E.any a.n &&& 0xFFFFFFFF == 0) := by
    show (!((vAny 0).ev (primVal E a) &&& 0xFFFFFFFF == 0)) = _; rw [e0]
  have c3 : badPage.ev (primVal E a) = !(a.reg 7 &&& 0xFFF == 0) := rfl
  have c4 : badSize.ev (primVal E a) = !(a.reg 6 == 0) := rfl
  simp only [pvEnd, never_false g, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
  obtain ⟨hr, ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩⟩ := hf
  · refine ⟨a', st, ret_of g hb hr, .inl ⟨snp_of g h1, by rw [g.log, h2]; rfl, ?_⟩⟩
    rw [g.reg 0 (by decide)]
    unfold pvAns
    rcases h3 with ⟨h3, h4⟩ | ⟨⟨h3, h4⟩, h5⟩
    · have e : (lowOf (vAny 0)).ev (primVal E a) = E.any a.n &&& 0xFFFFFFFF := by
        show (vAny 0).ev (primVal E a) &&& 0xFFFFFFFF = _; rw [e0]
      rw [h3, e, ite_eq_right]
      rintro ⟨x, y⟩
      rcases h4 with h4 | h4
      · have := c1.symm.trans (knew g h4); simp [y] at this
      · have := c2.symm.trans (knew g h4); simp [x] at this
    · rw [h3, ite_eq_left]
      · rfl
      · have k1 := c1.symm.trans (knew g h4)
        have k2 := c2.symm.trans (knew g h5)
        exact ⟨by simpa using k2, by simpa using k1⟩
  · refine ⟨a', st, ret_of g hb hr, .inr ⟨noSnp_of g h1, by rw [g.log, h2]; exact List.append_nil _, ?_⟩⟩
    rw [g.reg 0 (by decide)]
    rcases h3 with ⟨h3, h4⟩ | ⟨⟨h3, h4⟩, h5⟩
    · rw [h3, ite_eq_left]
      · rfl
      · rcases h4 with h4 | h4
        · have := c3.symm.trans (knew g h4); exact .inl (by simpa using this)
        · have := c4.symm.trans (knew g h4); exact .inr (by simpa using this)
    · rw [h3, ite_eq_right]
      · rfl
      · have k1 := c3.symm.trans (knew g h4)
        have k2 := c4.symm.trans (knew g h5)
        rintro (x | x)
        · exact x (by simpa using k1)
        · exact x (by simpa using k2)


/-! ## As `MExec.callSym` -/

/-- The model calls a primitive only with room on the stack (`IStep.callPrim`, `MExec.callSym`): that is `StackOk` in it. -/
theorem stack_ok {sp : UInt64} (h : Room 1 sp) : StackOk (sp - 8) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : (sp - 8).toNat = sp.toNat - 8 := UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; show 8 ≤ _; omega)
  refine ⟨UInt64.toNat_inj.mp ?_, UInt64.le_iff_toNat_le.mpr ?_, UInt64.lt_iff_toNat_lt.mpr ?_⟩
  · rw [UInt64.toNat_mod, e]; show _ % 8 = 0; omega
  · rw [e]; show 0x71040 ≤ _; omega
  · rw [e]; show _ < 0x80000; omega

/-- A `call` at `a`, whose next instruction is at `next`, of the code at `p`. -/
def called (a : A) (next p : Nat) : A :=
  { a with rip := codeBase + UInt64.ofNat p, reg := (a.set 4 (a.reg 4 - 8)).reg,
           cell := fun x => if x = a.reg 4 - 8 then UInt64.ofNat next else a.cell x }

/-- The caller's state after it, as the model has it; `st` is the firmware's. -/
def after (m : MX) (a' : A) (next : Nat) (st : St) : MX :=
  { rip := next, reg := a'.reg, zf := a'.zf, cf := a'.cf, stk := fun x => if okCell x then m.stk x else a'.cell x, st }

theorem after_ok {m : MX} {a a' : A} (s : Sees m a) (hs : StackOk (a.reg 4 - 8)) {next p : Nat} (r : Ret (called a next p) a') (st : St) :
    Sees (after m a' next st) a' ∧ (∀ r : Reg, r.calleeSaved = true → a'.reg r.num = m.reg r.num) ∧
    ∀ x, (m.reg 4).toNat ≤ x.toNat → (after m a' next st).stk x = m.stk x := by
  have h4 : (called a next p).reg 4 = a.reg 4 - 8 := by simp [called, A.set]
  have hrip : a'.rip = UInt64.ofNat next := by rw [r.rip, h4]; simp [called]
  have hsp : a'.reg 4 = a.reg 4 := by rw [r.sp, h4, UInt64.sub_add_cancel]
  refine ⟨⟨hrip, fun _ _ => rfl, rfl, rfl, fun x hx => ?_⟩, fun q hq => ?_, fun x hx => ?_⟩
  · simp only [after, hx, Bool.false_eq_true, ↓reduceIte]
  · have sv : ∀ n, n = 3 ∨ n = 5 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 → a'.reg n = m.reg n := fun n hn => by
      have h1 : (called a next p).reg n = a.reg n := by
        have : ¬ n = 4 := by omega
        simp only [called, A.set, this, ↓reduceIte]
      rw [r.saved n hn, h1, s.reg n (by omega)]
    cases q <;> first
      | exact absurd hq (by decide)
      | exact sv _ (by decide)
      | exact hsp.trans (s.reg 4 (by decide))
  · simp only [after]
    split
    · rfl
    · rename_i hok
      have hok : okCell x = false := by simpa using hok
      have hlt : (a.reg 4 - 8).toNat < x.toNat := by
        obtain ⟨-, h2, h3⟩ := hs
        rw [← s.reg 4 (by decide)] at hx
        rw [UInt64.le_iff_toNat_le] at h2; rw [UInt64.lt_iff_toNat_lt] at h3
        simp only [UInt64.toNat_sub, UInt64.reduceToNat] at h2 h3 ⊢
        have := (a.reg 4).toNat_lt
        omega
      have hb := r.mem x (.inl (by rw [h4, UInt64.lt_iff_toNat_lt]; exact hlt))
      rw [hb, ← s.stk x hok]
      have : ¬ x = a.reg 4 - 8 := by rintro rfl; omega
      simp only [called, this, ↓reduceIte]

/-- During a call at `a`, and after it, of the memory only the stack below RSP has changed (and, by an event, the handlers' page). -/
def KeptC (a x : A) : Prop := ∀ y, okCell y = false → (a.reg 4 ≤ y ∨ y < 0x71000) → x.cell y = a.cell y

theorem kept_called {a x : A} {next p : Nat} (hs : StackOk (a.reg 4 - 8)) (h : Below ((called a next p).reg 4) (called a next p) x) : KeptC a x := by
  intro y _ hy
  have h4 : (called a next p).reg 4 = a.reg 4 - 8 := by simp [called, A.set]
  rw [h4] at h
  obtain ⟨-, h2, h3⟩ := hs
  rw [UInt64.le_iff_toNat_le] at h2; rw [UInt64.lt_iff_toNat_lt] at h3
  simp only [UInt64.toNat_sub, UInt64.reduceToNat] at h2 h3
  have hl := (a.reg 4).toNat_lt
  have e : (a.reg 4 - 8).toNat = (a.reg 4).toNat - 8 := by
    simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have hne : ¬ y = a.reg 4 - 8 := by
    rintro rfl
    rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, e] at hy
    simp only [UInt64.reduceToNat] at hy; omega
  rw [h y (hy.imp (fun hy => by rw [UInt64.le_iff_toNat_le] at hy; rw [UInt64.lt_iff_toNat_lt, e]; omega) id)]
  simp only [called, hne, ↓reduceIte]

/-- **A call of `fw_prim_vmgexit_msr`** is a step of the model, its host stream answering as the host does here
(0x015 without SEV-SNP). -/
theorem call_vmgexit {m : MX} {a : A} (s : Sees m a) (room : Room 1 (m.reg 4)) (img : List Piece) (b next : Nat) :
    ∃ a', StepsP E (fun x => KeptC a x ∧ Live x) (called a next Handlers.fw_prim_vmgexit_msr) a' ∧ KeptC a a' ∧
      ((Snp E a ∧ a'.log = a.log ++ [.wrmsr 0xC0010130 (m.reg 7), .vmgexit] ∧ a'.reg 0 = E.any a.n) ∨ (¬ Snp E a ∧ a'.log = a.log ∧ a'.reg 0 = 0x15)) ∧
      (m.st.host m.st.nexit = a'.reg 0 →
        ∃ m', MExec img b next (.callSym "fw_prim_vmgexit_msr") m m' ∧ Sees m' a') := by
  have hs : StackOk (a.reg 4 - 8) := by rw [s.reg 4 (by decide)]; exact stack_ok room
  have h4 : (called a next Handlers.fw_prim_vmgexit_msr).reg 4 = a.reg 4 - 8 := by simp [called, A.set]
  obtain ⟨a', st, r, c⟩ := msr_prim (E := E) (a := called a next Handlers.fw_prim_vmgexit_msr) (by rw [h4]; exact hs) rfl
  have hpml : (called a next Handlers.fw_prim_vmgexit_msr).cell 0x1000 = a.cell 0x1000 := by
    have : ¬ (0x1000 : UInt64) = a.reg 4 - 8 := fun e => by
      have := hs.2.1; rw [← e] at this; exact absurd this (by decide)
    simp only [called, this, ↓reduceIte]
  have h7 : (called a next Handlers.fw_prim_vmgexit_msr).reg 7 = m.reg 7 := by rw [← s.reg 7 (by decide)]; simp [called, A.set]
  simp only [Snp, hpml, h7] at c
  refine ⟨a', st.mono fun x hx => ⟨kept_called hs hx.1, hx.2⟩, kept_called hs r.mem, c, fun hh => ?_⟩
  let st' : St := { m.st with nexit := m.st.nexit + 1, trace := m.st.trace ++ [.msr (m.reg 7)] }
  obtain ⟨h1, h2, h3⟩ := after_ok s hs r st'
  exact ⟨_, .callSym (p := .vmgexitMsr) (v := a'.reg 0) rfl rfl room (by rw [← hh]; rfl) h2 (fun _ => rfl) h3, h1⟩

/-- ASSUMED (AMD APM vol. 3, PVALIDATE): the answer to a request to validate the 4 KB page at `page`: FAIL_INPUT (1) if it
is misaligned; else 0, with CF set if the page was validated already. -/
def PvalHw (E : Env) (n : Nat) (rmp : UInt64 → Bool) (page : UInt64) : Prop :=
  (page &&& 0xFFF ≠ 0 → E.any n &&& 0xFFFFFFFF = 1) ∧
  (page &&& 0xFFF = 0 → E.any n &&& 0xFFFFFFFF = 0 ∧ (E.any (n + 1) &&& 1 = 1 ↔ rmp page = true))

/-- **A call of `fw_prim_pvalidate`** as the firmware makes it, size 0 and "validate" (`ValidatesOnce`: no other is made), is a
step of the model.  Without SEV-SNP it is one if the model has the page not validated yet (no page is validated
twice: `ValidatesOnce` again). -/
theorem call_pvalidate {m : MX} {a : A} (s : Sees m a) (room : Room 1 (m.reg 4)) (img : List Piece) (b next : Nat)
    (hsize : m.reg 6 = 0) (hval : m.reg 2 = 1) (hw : Snp E a → PvalHw E a.n m.st.rmp (m.reg 7))
    (hno : ¬ Snp E a → m.st.rmp (m.reg 7) = false) :
    ∃ a', StepsP E (fun x => KeptC a x ∧ Live x) (called a next Handlers.fw_prim_pvalidate) a' ∧ KeptC a a' ∧
      ((Snp E a ∧ a'.log = a.log ++ [.pvalidate (m.reg 7) 0 1]) ∨ (¬ Snp E a ∧ a'.log = a.log)) ∧
      ∃ m', MExec img b next (.callSym "fw_prim_pvalidate") m m' ∧ Sees m' a' := by
  have hs : StackOk (a.reg 4 - 8) := by rw [s.reg 4 (by decide)]; exact stack_ok room
  have h4 : (called a next Handlers.fw_prim_pvalidate).reg 4 = a.reg 4 - 8 := by simp [called, A.set]
  obtain ⟨a', st, r, c⟩ := pv_prim (E := E) (a := called a next Handlers.fw_prim_pvalidate) (by rw [h4]; exact hs) rfl
  have hpml : (called a next Handlers.fw_prim_pvalidate).cell 0x1000 = a.cell 0x1000 := by
    have : ¬ (0x1000 : UInt64) = a.reg 4 - 8 := fun e => by
      have := hs.2.1; rw [← e] at this; exact absurd this (by decide)
    simp only [called, this, ↓reduceIte]
  have hreg : ∀ q < 16, q ≠ 4 → (called a next Handlers.fw_prim_pvalidate).reg q = m.reg q := fun q hq h => by
    rw [← s.reg q hq]; simp only [called, A.set, h, ↓reduceIte]
  simp only [Snp, hpml, hreg 7 (by decide) (by decide), hreg 6 (by decide) (by decide), hreg 2 (by decide) (by decide), hsize, hval] at c
  -- the answer is the model's
  have hv : ∃ s', Prim.pvalidate (m.reg 7) (m.reg 6) (m.reg 2) m.st = .ok (a'.reg 0) s' := by
    rw [hsize, hval]
    unfold Prim.pvalidate
    dsimp only
    by_cases hp : m.reg 7 &&& 0xFFF = 0
    · have e1 : (m.reg 7 &&& 0xFFF != 0 || (0 : UInt64) != 0) = false := by simp [hp]
      simp only [e1, Bool.false_eq_true, ↓reduceIte]
      rcases c with ⟨hsnp, -, c⟩ | ⟨hsnp, -, c⟩
      · obtain ⟨z, f⟩ := (hw hsnp).2 hp
        have e : a'.reg 0 = if E.any (a.n + 1) &&& 1 = 1 then 0x100 else 0 := by
          rw [c]; show pvAns E a.n = _
          unfold pvAns; simp only [z, true_and]
        cases hr : m.st.rmp (m.reg 7) with
        | true =>
          rw [ite_eq_left (f.mpr hr)] at e
          rw [e]; simp
        | false =>
          rw [ite_eq_right (fun x => by have := f.mp x; rw [hr] at this; cases this)] at e
          rw [e]; simp
      · have e : a'.reg 0 = 0 := by rw [c]; simp [hp]
        rw [e]; simp [hno hsnp]
    · have e1 : (m.reg 7 &&& 0xFFF != 0 || (0 : UInt64) != 0) = true := by simp [hp]
      simp only [e1, ↓reduceIte]
      have e : a'.reg 0 = 1 := by
        rcases c with ⟨hsnp, -, c⟩ | ⟨hsnp, -, c⟩
        · have z := (hw hsnp).1 hp
          rw [c]; show pvAns E a.n = _
          unfold pvAns; rw [z]; simp
        · rw [c]; simp [hp]
      rw [e]; exact ⟨_, rfl⟩
  obtain ⟨s', hv⟩ := hv
  obtain ⟨h1, h2, h3⟩ := after_ok s hs r s'
  refine ⟨a', st.mono fun x hx => ⟨kept_called hs hx.1, hx.2⟩, kept_called hs r.mem, ?_, _, .callSym (p := .pvalidate) (v := a'.reg 0) rfl rfl room hv h2 (fun _ => rfl) h3, h1⟩
  rcases c with ⟨x, y, -⟩ | ⟨x, y, -⟩
  · exact .inl ⟨x, y⟩
  · exact .inr ⟨x, y⟩

/-! ## Events inside the primitives -/

/-- The instructions the primitives run: `snp_active`, the two themselves, `msr_proto`, which follow one another in
`rom/handlers.S`. -/
def primAt : List Nat := starts 100 Handlers.snp_active Handlers.make_shared

theorem primAt_ok : Handlers.snp_active ∈ primAt ∧ Handlers.fw_prim_vmgexit_msr ∈ primAt ∧
    Handlers.fw_prim_pvalidate ∈ primAt ∧ Handlers.msr_proto ∈ primAt := by decide +kernel

/-- No port instruction begins at any of them. -/
def noPort (l : List Nat) : Bool := l.all fun o => match codeByte (codeBase + UInt64.ofNat o) with
  | some b => !portByte b | none => false

theorem primAt_np : noPort primAt = true := by decide +kernel

/-- An event at such an instruction ends in the handlers for ever, the stack and the page tables as they were. -/
theorem event_gone (ok : E.Ok) {a : A} (hpt : (a.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) {l : List Nat} (hl : noPort l = true)
    {o : Nat} (ho : o ∈ l) (hr : a.rip = codeBase + UInt64.ofNat o) {v : Nat} (hv : v < 32) (err : Option UInt64) :
    ∃ a1, deliver E a v err = some a1 ∧ Same a a1 ∧ Gone E a1 := by
  have hn : V.np.sat E a.rip := by
    have h := List.all_eq_true.mp hl o ho
    rw [← hr] at h
    cases hc : codeByte a.rip with
    | none => rw [hc] at h; cases h
    | some b =>
      rw [hc] at h
      exact ⟨(codeByte_rom hc).1, (codeByte_rom hc).2, by rw [ok.rom _ _ hc]; simpa using h⟩
  obtain ⟨a1, e, s, g⟩ : ∃ m', deliver E a v err = some m' ∧ Same a m' ∧ Held E false m' := by
    by_cases h29 : v = 29
    · subst h29; exact held_vc hpt hn err
    · exact held_exc hpt hv h29 err
  exact ⟨a1, e, s, gone_of_held ok g⟩

/-- **An event at an instruction of the primitives** ends in the handlers for ever, the stack and the page tables as
they were: none of them is a port instruction, also for a #VC that says so. -/
theorem prim_event (ok : E.Ok) {a : A} (hpt : (a.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) {o : Nat} (ho : o ∈ primAt)
    (hr : a.rip = codeBase + UInt64.ofNat o) {v : Nat} (hv : v < 32) (err : Option UInt64) :
    ∃ a1, deliver E a v err = some a1 ∧ Same a a1 ∧ Gone E a1 := event_gone ok hpt primAt_np ho hr hv err

end Snpfw.Fwl.Asm
