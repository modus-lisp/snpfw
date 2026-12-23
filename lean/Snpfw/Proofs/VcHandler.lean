import Snpfw.Proofs.Handlers
import Snpfw.Proofs.AsmSym
import Snpfw.Fwl.Inject

/-!
# The program's own #VC: `vc_handler` does the port access

`vc_port`: after a #VC for port I/O at one of the six port instructions, the handler sends the host one
request, which is made of the port, the width and (OUT) the bytes written, and nothing else of the program;
then either it returns past the instruction, the registers and the two flags as they were but for IN's RAX, which is
`Machine.lean`'s `inVal` of the host's answer; or, if the host reports an error or gives no answer to an IN, the
CPU is in `rom/handlers.S` for ever (`held_runs`).
-/

namespace Snpfw.Fwl.Asm
open Snpfw.Gen

/-- The six runs, checked by the kernel. -/
theorem vc_checks : ∀ p ∈ [((0xEE : UInt64), false, 1), (0xEF, false, 4), (0xEC, true, 1), (0xED, true, 4)],
    vcCheck [(vRip, .c p.1)] p.2.1 p.2.2 1 = true := by decide +kernel
theorem vc_checks2 : ∀ p ∈ [((0xED : UInt64), true), (0xEF, false)],
    vcCheck [(vRip, .c 0x66), (.bin .add vRip (.c 1), .c p.1)] p.2 2 2 = true := by decide +kernel

/-- The request, as the host sees it: a GHCB with exit code 0x7B (IOIO), the instruction's description and the port,
and the value (0 for IN). -/
def portReq (i : Bool) (w : Nat) (port value : UInt64) : List Ex :=
  [.ghcb 0x15390 0x7B, .ghcb 0x15398 (infoK i w ||| ((port &&& 0xFFFF) <<< (16 : UInt64))), .ghcb 0x153A0 0,
   .ghcb 0x151F8 (if i then 0 else value &&& portMask w),
   .ghcb 0x153F0 0x8000000000000000, .ghcb 0x153F8 0x1C000000000000, .ghcb 0x15FF8 0x20000,
   .wrmsr 0xC0010130 0x15000, .vmgexit]

/-- What the variables of `vcStart` stand for, for a #VC at `m`. -/
def vcVal (E : Env) (m : A) (err : UInt64) : Val :=
  { E, base := 0, n0 := m.n, l0 := m.log,
    ρ := fun i => if i < 16 then m.reg i else if i = 16 then m.rip else if i = 17 then E.status
      else if i = 18 then m.cell 0x1000 else if i = 19 then flagsWord m (E.any (m.n + 1))
      else if i = 20 then (if m.zf then 1 else 0) else if i = 21 then (if m.cf then 1 else 0)
      else if i = 22 then (E.rom (m.rip + 1)).toUInt64 else if i = 23 then err else if i = 24 then (E.rom m.rip).toUInt64 else 0 }

theorem vc_ctx {E : Env} {m : A} {err : UInt64} {l : List (T × T)}
    (h : ∀ p ∈ l, inRom (p.1.ev (vcVal E m err)) ∧ (E.rom (p.1.ev (vcVal E m err))).toUInt64 = p.2.ev (vcVal E m err)) : (vcCtx l).Ok (vcVal E m err) := by
  refine ⟨fun o ho => ?_, h, rfl, fun h => (nomatch h)⟩
  have e : (vcVal E m err).base + o = o := by simp [vcVal]
  have ho' : okCell o = true := ho
  obtain ⟨c1, c2⟩ := okCell_class ho'
  rw [e]
  refine ⟨((okCell_iff o).mp ho').2.2, fun h => c1 (.inr h), c2, ?_⟩
  rintro rfl; exact absurd ho' (by decide)

theorem same_of_sameC {E : Env} {m a b : A} {err : UInt64} {l : List (T × T)} (h : SameC (vcCtx l) (vcVal E m err) a b) : Same a b := by
  intro x hx
  refine h x fun o ho e => ?_
  have e' : (vcVal E m err).base + o = o := by simp [vcVal]
  rw [e'] at e; subst e
  have : okCell x = true := ho
  rw [hx] at this; cases this

theorem regs0_get : ∀ r < 16, regs0.getD r (.c 0) = .v r := by decide

theorem bit0_if (b : Bool) : (((if b then (1 : UInt64) else 0) >>> 0) &&& 1 == 1) = b := by cases b <;> decide

/-- Delivery leaves `vcStart`. -/
theorem vc_rep {E : Env} {m : A} {err : UInt64} {l : List (T × T)} {t : T} (ht : err = t.ev (vcVal E m err)) (ok : (vcCtx l).Ok (vcVal E m err)) :
    ∃ m', deliver E m 29 (some err) = some m' ∧ Same m m' ∧ Rep (vcVal E m err) (vcStart t) m' := by
  have r0 : Rep (vcVal E m err) { rip := vRip, reg := regs0, n := 3, zf := zf0, cf := cf0 } { m with n := m.n + 3 } := by
    refine ⟨rfl, rfl, fun r hr => ?_, ?_, ?_, fun _ _ h => (nomatch h), rfl, ?_, rfl, fun _ h => (nomatch h)⟩
    · show m.reg r = (regs0.getD r (.c 0)).ev _
      rw [regs0_get r hr]
      have : r < 32 := by omega
      simp only [T.ev, vcVal, this, hr, ↓reduceIte]
    · exact (bit0_if m.zf).symm
    · exact (bit0_if m.cf).symm
    · exact (List.append_nil _).symm
  have r1 := r0.set 4 (t := .sp 0x71000) (y := 0x71000) (by simp [T.ev, vcVal])
  have sp : ∀ {s s' : S} {a : A} {v : T} {y : UInt64}, Rep (vcVal E m err) s a → y = v.ev (vcVal E m err) → spush (vcCtx l) s v = some s' →
      ∃ m', push a y = some m' ∧ Rep (vcVal E m err) s' m' ∧ Same a m' := fun g hy h => by
    obtain ⟨m', e, g', s, -⟩ := spush_sound ok g hy h
    exact ⟨m', e, g', same_of_sameC s⟩
  obtain ⟨m1, e1, g1, s1⟩ := sp (v := vAny 0) (y := E.any m.n) r1 (any_ev (ν := vcVal E m err) 0).symm rfl
  obtain ⟨m2, e2, g2, s2⟩ := sp (v := vReg 4) (y := m.reg 4) g1 rfl rfl
  obtain ⟨m3, e3, g3, s3⟩ := sp (v := vFlags) (y := flagsWord m (E.any (m.n + 1))) g2 rfl rfl
  obtain ⟨m4, e4, g4, s4⟩ := sp (v := vAny 2) (y := E.any (m.n + 2)) g3 (any_ev (ν := vcVal E m err) 2).symm rfl
  obtain ⟨m5, e5, g5, s5⟩ := sp (v := vRip) (y := m.rip) g4 rfl rfl
  obtain ⟨m6, e6, g6, s6⟩ := sp (v := t) (y := err) g5 ht rfl
  refine ⟨{ m6 with rip := (gate 29).1 }, ?_, ?_, g6.jump (t := .c (gate 29).1) rfl⟩
  · unfold deliver
    dsimp only
    rw [gate_ist 29 (by decide)]
    simp only [istTop, ↓reduceIte, e1, Option.bind_some, e2, e3, e4, e5, e6, Option.map_some]
  · intro x hx
    exact (s6 x hx).trans ((s5 x hx).trans ((s4 x hx).trans ((s3 x hx).trans ((s2 x hx).trans (s1 x hx)))))

theorem or_and (x y z : UInt64) : (x ||| y) &&& z = (x &&& z) ||| (y &&& z) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or]; exact BitVec.and_or_distrib_right

theorem shr6 (x : UInt64) : (x >>> (6 : UInt64)) &&& 1 = (x &&& 64) >>> (6 : UInt64) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have c1 : ∀ i < 64, (1 : UInt64).toBitVec.getLsbD i = decide (i = 0) := by decide
  have c4 : ∀ i < 64, (64 : UInt64).toBitVec.getLsbD (6 + i) = decide (i = 0) := by decide
  have s2 : ((6 : UInt64).toBitVec % 64).toNat = 6 := by decide
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, BitVec.getLsbD_and, BitVec.ushiftRight_eq',
    BitVec.getLsbD_ushiftRight, s2, c1 i hi, c4 i hi]

theorem flags_zf (m : A) (x : UInt64) : ((flagsWord m x >>> 6) &&& 1 == 1) = m.zf := by
  rw [shr6]; unfold flagsWord
  have e : ∀ a b : UInt64, ((x &&& 0xFFFFFFFFFFFFFFBE) ||| a ||| b) &&& 64 = (a ||| b) &&& 64 := fun a b => by
    rw [UInt64.or_assoc, or_and, UInt64.and_assoc, show (0xFFFFFFFFFFFFFFBE : UInt64) &&& 64 = 0 from by decide]
    simp
  rw [e]
  cases m.zf <;> cases m.cf <;> decide
theorem flags_cf (m : A) (x : UInt64) : ((flagsWord m x >>> 0) &&& 1 == 1) = m.cf := by
  unfold flagsWord
  have e : ∀ a b : UInt64, (((x &&& 0xFFFFFFFFFFFFFFBE) ||| a ||| b) >>> 0) &&& 1 = (a ||| b) &&& 1 := fun a b => by
    rw [UInt64.shiftRight_zero, UInt64.or_assoc, or_and, UInt64.and_assoc, show (0xFFFFFFFFFFFFFFBE : UInt64) &&& 1 = 0 from by decide]
    simp
  rw [e]
  cases m.zf <;> cases m.cf <;> decide

theorem shl16_low (x : UInt64) : ((x &&& 0xFFFF) <<< (16 : UInt64)) &&& 0xFFFFFFFF = (x &&& 0xFFFF) <<< (16 : UInt64) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
    show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq]
  omega

/-- The host did it, and (IN) says that it gave an answer. -/
def Served (E : Env) (m : A) (i : Bool) : Prop :=
  E.any (m.n + 3) &&& 0xFFFFFFFF = 0 ∧ (i = true → (E.any (m.n + 4) >>> 63) &&& 1 = 1)

/-- The program's state after the port access, the host's answer `h`; only the handlers' stack page differs otherwise. -/
structure Back (m m' : A) (i : Bool) (w len : Nat) (h : UInt64) : Prop where
  rip : m'.rip = m.rip + UInt64.ofNat len
  rax : m'.reg 0 = if i then inVal w (m.reg 0) h else m.reg 0
  reg : ∀ r < 16, r ≠ 0 → m'.reg r = m.reg r
  zf : m'.zf = m.zf
  cf : m'.cf = m.cf

theorem vc_of_check {E : Env} {m : A} {l : List (T × T)} (ok : (vcCtx l).Ok (vcVal E m 0x7B))
    (hp : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) {i : Bool} {w len : Nat} (hw : w = 1 ∨ w = 2 ∨ w = 4)
    (hc : vcCheck l i w len = true) :
    ∃ m1 m2, deliver E m 29 (some 0x7B) = some m1 ∧ StepsP E (fun x => Same m x ∧ Live x) m1 m2 ∧ Same m m2 ∧
      m2.log = m.log ++ portReq i w (m.reg 2) (m.reg 0) ∧
      ((Served E m i ∧ Back m m2 i w len (E.any (m.n + 5))) ∨ (¬ Served E m i ∧ Held E false m2)) := by
  obtain ⟨m1, e1, s1, g1⟩ := vc_rep (t := .c 0x7B) rfl ok
  unfold vcCheck at hc
  split at hc
  · rename_i r hr
    obtain ⟨s, hs, m2, stp, g, sm⟩ := srun_sound ok 200 (vcStart (.c 0x7B)) m1 r g1 hr
    have st : StepsP E (fun x => Same m x ∧ Live x) m1 m2 := stp.mono fun x hx => ⟨s1.trans (same_of_sameC hx.1), hx.2⟩
    have hs := List.all_eq_true.mp hc s hs
    have same : Same m m2 := s1.trans (same_of_sameC sm)
    have hlog : s.log = vcLog i w → m2.log = m.log ++ portReq i w (m.reg 2) (m.reg 0) := fun e => by
      have hm : maskOf w = portMask w := by rcases hw with rfl | rfl | rfl <;> rfl
      have e0 : (vReg 0).ev (vcVal E m 0x7B) = m.reg 0 := rfl
      have e2 : (vReg 2).ev (vcVal E m 0x7B) = m.reg 2 := rfl
      have el : (vcLog i w).map (·.ev (vcVal E m 0x7B)) = portReq i w (m.reg 2) (m.reg 0) := by
        simp only [vcLog, List.map_cons, List.map_nil, TEx.ev, portReq]
        cases i <;> simp only [T.ev, Bop.f, shl16_low, ↓reduceIte, hm, e0, e2, Bool.false_eq_true]
      rw [g.log, e, el]; rfl
    have cond : ∀ {b v}, s.conds.contains (b, v) = true → b.ev (vcVal E m 0x7B) = v := fun h =>
      g.conds _ (List.contains_iff_mem.mp h)
    have eErr : vcErr.ev (vcVal E m 0x7B) = !(E.any (m.n + 3) &&& 0xFFFFFFFF == 0) := by
      show (!((vAny 3).ev (vcVal E m 0x7B) &&& 0xFFFFFFFF == 0)) = _; rw [any_ev]; rfl
    have eNone : vcNone.ev (vcVal E m 0x7B) = !((E.any (m.n + 4) >>> 63) &&& 1 == 1) := by
      show (!(((vAny 4).ev (vcVal E m 0x7B) >>> 63) &&& 1 == 1)) = _; rw [any_ev]; rfl
    rw [Bool.or_eq_true] at hs
    rcases hs with hs | hs
    · simp only [vcBack, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hs
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hs
      refine ⟨m1, m2, e1, st, same, hlog h5, .inl ⟨⟨?_, fun hi => ?_⟩, ?_, ?_, fun r hr h0 => ?_, ?_, ?_⟩⟩
      · have := eErr.symm.trans (cond h6); simpa using this
      · rcases h7 with h7 | h7
        · rw [hi] at h7; cases h7
        · have := eNone.symm.trans (cond h7); simpa using this
      · rw [g.rip, h1]; rfl
      · rw [g.reg 0 (by decide)]
        have : s.get 0 = vcRax i w := by unfold S.get; rw [h2]; rfl
        rw [this]
        unfold vcRax
        cases i
        · rfl
        · rcases hw with rfl | rfl | rfl <;> simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, T.ev, any_ev, Bop.f, maskOf, inVal]
          · rw [UInt64.or_comm]; rfl
          · rw [UInt64.or_comm]; rfl
          · rfl
      · rw [g.reg r hr]
        have : s.get r = .v r := by
          unfold S.get; rw [h2, List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun e => h0 e.symm), ← List.getD_eq_getElem?_getD, regs0_get r hr]
        rw [this]
        have : r < 32 := by omega
        simp only [T.ev, vcVal, this, hr, ↓reduceIte]
      · rw [g.zf, h3]; exact flags_zf m _
      · rw [g.cf, h4]; exact flags_cf m _
    · simp only [vcDead, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hs
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
      refine ⟨m1, m2, e1, st, same, hlog h3, .inr ⟨fun ⟨a, b⟩ => ?_, ?_⟩⟩
      · rcases h4 with h4 | ⟨hi, h4⟩
        · have := eErr.symm.trans (cond h4); simp [a] at this
        · have := eNone.symm.trans (cond h4); simp [b hi] at this
      · refine held_entry (a := aFatal) (avc_mem (.inr (.inr (.inr rfl)))) ⟨by rw [g.rip, h1]; rfl, ?_, True.intro, True.intro, True.intro,
          fun _ e => (nomatch e), fun _ => True.intro, ?_⟩
        · rw [g.reg 4 (by decide), h2]; simp [T.ev, vcVal, aFatal]
        · rw [same 0x1000 (by decide)]; exact hp
  · cases hc

/-- **The program's own #VC.** -/
theorem vc_port {E : Env} {m : A} (hp : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) (h0 : inRom m.rip) (h1 : inRom (m.rip + 1))
    {i : Bool} {w len : Nat} (h : portOf (E.rom m.rip).toUInt64 (E.rom (m.rip + 1)).toUInt64 = some (i, w, len)) :
    ∃ m1 m2, deliver E m 29 (some 0x7B) = some m1 ∧ StepsP E (fun x => Same m x ∧ Live x) m1 m2 ∧ Same m m2 ∧
      m2.log = m.log ++ portReq i w (m.reg 2) (m.reg 0) ∧
      ((Served E m i ∧ Back m m2 i w len (E.any (m.n + 5))) ∨ (¬ Served E m i ∧ Held E false m2)) := by
  generalize hb0 : (E.rom m.rip).toUInt64 = b0 at h
  generalize hb1 : (E.rom (m.rip + 1)).toUInt64 = b1 at h
  have one : ∀ b, b0 = b → (vcCtx [(vRip, .c b)]).Ok (vcVal E m 0x7B) := fun b e => vc_ctx fun p hp => by
    cases List.mem_singleton.mp hp; exact ⟨h0, hb0.trans e⟩
  have two : ∀ b, b0 = 0x66 → b1 = b → (vcCtx [(vRip, .c 0x66), (.bin .add vRip (.c 1), .c b)]).Ok (vcVal E m 0x7B) := fun b e e' =>
    vc_ctx fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨h0, hb0.trans e⟩
      · cases List.mem_singleton.mp hp; exact ⟨h1, hb1.trans e'⟩
  unfold portOf at h
  split at h
  · rename_i e0
    split at h
    · rename_i e1; cases h
      exact vc_of_check (two _ e0 e1) hp (by decide) (vc_checks2 (0xED, true) (by decide))
    split at h
    · rename_i e1; cases h
      exact vc_of_check (two _ e0 e1) hp (by decide) (vc_checks2 (0xEF, false) (by decide))
    · cases h
  split at h
  · rename_i e; cases h; exact vc_of_check (one _ e) hp (by decide) (vc_checks (0xEC, true, 1) (by decide))
  split at h
  · rename_i e; cases h; exact vc_of_check (one _ e) hp (by decide) (vc_checks (0xEE, false, 1) (by decide))
  split at h
  · rename_i e; cases h; exact vc_of_check (one _ e) hp (by decide) (vc_checks (0xED, true, 4) (by decide))
  split at h
  · rename_i e; cases h; exact vc_of_check (one _ e) hp (by decide) (vc_checks (0xEF, false, 4) (by decide))
  · cases h

theorem vc_check_else : vcCheckElse = true := by decide +kernel

/-- **Any other #VC** with an error code, at a port instruction or not, ends in the handlers. -/
theorem vc_else {E : Env} {m : A} (hp : (m.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) (h0 : inRom m.rip) (h1 : inRom (m.rip + 1))
    {err : UInt64} (h : err ≠ 0x7B ∨ portOf (E.rom m.rip).toUInt64 (E.rom (m.rip + 1)).toUInt64 = none) :
    ∃ m1 m2, deliver E m 29 (some err) = some m1 ∧ StepsP E (fun x => Same m x ∧ Live x) m1 m2 ∧ Same m m2 ∧ Held E false m2 := by
  have ok : (vcCtx [(vRip, vB0), (.bin .add vRip (.c 1), vB1)]).Ok (vcVal E m err) := vc_ctx fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨h0, rfl⟩
    · cases List.mem_singleton.mp hp; exact ⟨h1, rfl⟩
  obtain ⟨m1, e1, s1, g1⟩ := vc_rep (t := vErr) rfl ok
  have hc := vc_check_else
  unfold vcCheckElse at hc
  split at hc
  · rename_i r hr
    obtain ⟨s, hs, m2, stp, g, sm⟩ := srun_sound ok 200 (vcStart vErr) m1 r g1 hr
    have st : StepsP E (fun x => Same m x ∧ Live x) m1 m2 := stp.mono fun x hx => ⟨s1.trans (same_of_sameC hx.1), hx.2⟩
    have hs := List.all_eq_true.mp hc s hs
    have same : Same m m2 := s1.trans (same_of_sameC sm)
    refine ⟨m1, m2, e1, st, same, ?_⟩
    have fd : ∀ {t k}, s.found t k = true → t.ev (vcVal E m err) = k := fun {t k} h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · have := g.conds _ (List.contains_iff_mem.mp h); simpa [B.ev] using this
      · have := g.conds _ (List.contains_iff_mem.mp h); simpa [B.ev] using this
    have small : ∀ b : UInt8, b.toUInt64 &&& 0xFF = b.toUInt64 := fun b => and_ff (by
      have := b.toNat_lt
      rw [UInt64.lt_iff_toNat_lt]; simpa using this)
    have f0 : ∀ {k}, s.found b0T k = true → (E.rom m.rip).toUInt64 = k := fun h => (small _).symm.trans (fd h)
    have f1 : ∀ {k}, s.found b1T k = true → (E.rom (m.rip + 1)).toUInt64 = k := fun h => (small _).symm.trans (fd h)
    unfold vcElse at hs
    rcases Bool.or_eq_true_iff.mp hs with hs | hs
    · simp only [vcStop, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨h2, h3⟩ := hs
      refine held_entry (a := aFatal) (avc_mem (.inr (.inr (.inr rfl)))) ⟨by rw [g.rip, h2]; rfl, ?_, True.intro, True.intro, True.intro,
          fun _ e => (nomatch e), fun _ => True.intro, ?_⟩
      · rw [g.reg 4 (by decide), h3]; simp [T.ev, vcVal, aFatal]
      · rw [same 0x1000 (by decide)]; exact hp
    · exfalso
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
      obtain ⟨he, hs⟩ := hs
      rcases h with h | h
      · exact h (fd he)
      · rcases hs with ⟨a, b | b⟩ | ((a | a) | a) | a
        · rw [f0 a, f1 b] at h; cases h
        · rw [f0 a, f1 b] at h; cases h
        all_goals rw [f0 a] at h; cases h
  · cases hc

end Snpfw.Fwl.Asm
