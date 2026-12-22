import Snpfw.Fwl.Prims
import Snpfw.Fwl.Cut

/-!
# The machine runs the model

`instr_sim`: one model instruction, run by the byte-level machine of `Fwl/Machine.lean` from the
image's bytes, ends in a state that agrees with the model's.  A primitive with a routine is a
`call` into the routine's bytes, which `Fwl/Prims.lean` proves return as the primitive says.
`simulate` carries this to whole runs.
-/

namespace Snpfw.Fwl

set_option linter.deprecated false

set_option maxHeartbeats 4000000 in
/-- **One instruction**: from a machine state that agrees with `x`, every run of the machine
reaches a state that agrees with a model step from `x`. -/
theorem instr_sim (code : List Instr) (b : Nat) (henc : encOk code = true) (htab : tabOk code = true)
    (htgt : targetsOk code = true) (hb : b + (image code).length < 2 ^ 64)
    {x : X} {m : MX} (hR : Rel code b x m) (hpc : x.pc < code.length)
    (hnh : code[x.pc] ≠ .callPrim .handover) {y0 : X}
    (h0 : @IStep (byteMap code b) code[x.pc] x y0) :
    MReaches (image code) b (fun m' => ∃ y, @IStep (byteMap code b) code[x.pc] x y ∧ Rel code b y m') m := by
  letI := byteMap code b
  have hsz := sizes_le_image code
  have hrip : m.rip = b + codeAt code x.pc := by rw [hR.rip, bpos, if_pos (by omega)]
  have hb' : b ≤ m.rip := by omega
  have hdec := image_decodeL code henc b x.pc hpc
  rw [show codeAt code x.pc = m.rip - b by omega, show b + (m.rip - b) = m.rip by omega] at hdec
  have hn : m.rip + code[x.pc].size = bpos code b (x.pc + 1) := by
    rw [bpos, if_pos (by omega), codeAt_succ code _ hpc, hrip]; omega
  have hpos : ∀ t, t ≤ code.length → bpos code b t = b + codeAt code t := fun t ht => by
    rw [bpos, if_pos ht]
  have hlt : ∀ t, b + codeAt code t < 2 ^ 64 := fun t => by have := codeAt_le code t; omega
  have ht := by
    have := targetsGo_at code.length code 0 htgt x.pc hpc
    rw [Nat.zero_add] at this
    exact this
  have hr0 : m.reg 0 = x.reg .rax := hR.reg .rax
  have hr1 : m.reg 1 = x.reg .rcx := hR.reg .rcx
  have hr4 : m.reg 4 = x.reg .rsp := hR.reg .rsp
  have hr5 : m.reg 5 = x.reg .rbp := hR.reg .rbp
  have hdrop : ∀ k, ((image code).drop (m.rip - b)).drop k = (image code).drop (m.rip + k - b) := by
    intro k; rw [List.drop_drop]; congr 1; omega
  have htb := table_bytes code htab x.pc hpc
  generalize hi : code[x.pc] = i at h0 hdec hn ht htb hnh ⊢
  cases h0 with
  | movImm =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .movabs⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .movImm, hn, updN_agree hR.reg _ rfl, hR.zf, hR.cf, hR.stk, hR.st⟩
  | mov =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .movRR⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .mov, hn, updN_agree hR.reg _ (hR.reg _), hR.zf, hR.cf, hR.stk, hR.st⟩
  | load hk =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .movLoad (by rw [hr5]; exact hk)⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .load hk, hn, updN_agree hR.reg _ (by rw [hR.stk, hr5]), hR.zf, hR.cf,
      hR.stk, hR.st⟩
  | store hk =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .movStore (by rw [hr5]; exact hk)⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .store hk, hn, hR.reg, hR.zf, hR.cf, by simp only; rw [hR.stk, hr5, hR.reg],
      hR.st⟩
  | push hs hk =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .push (by rw [hr4]; exact hk)⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .push hs hk, hn, updN_agree hR.reg .rsp (by rw [hr4]), hR.zf, hR.cf,
      by simp only; rw [hR.stk, hr4, hR.reg], hR.st⟩
  | pop hd hk =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .pop (by rw [hr4]; exact hk)⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .pop hd hk, hn, updN_agree (updN_agree hR.reg .rsp (by rw [hr4])) _
      (by rw [hR.stk, hr4]), hR.zf, hR.cf, hR.stk, hR.st⟩
  | alu =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .alu (zf := false) (cf := false)⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .alu, hn, updN_agree hR.reg .rax (by rw [aluVal_eval, hr0, hr1]), rfl, rfl,
      hR.stk, hR.st⟩
  | subRsp =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .subRsp (zf := false) (cf := false)⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .subRsp, hn, updN_agree hR.reg .rsp (by rw [hr4]), rfl, rfl, hR.stk, hR.st⟩
  | addRsp =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .addRsp (zf := false) (cf := false)⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .addRsp, hn, updN_agree hR.reg .rsp (by rw [hr4]), rfl, rfl, hR.stk, hR.st⟩
  | @callPrim _ p v s' reg' stk' zf cf h8 hrun _ _ _ =>
    have ha : (argRegs.map fun r => m.reg r.num) = argRegs.map x.reg := by
      congr 1; funext r; exact hR.reg r
    cases hp : p.routine.isSome
    · -- in `rom/prims.S`
      have hp' : p.routine = none := by simpa using hp
      simp only [Instr.mach, hp, Bool.false_eq_true, if_false] at hdec
      refine MReaches.one hb' (decodeL_one hdec) ⟨_, .callSym (p := p) (reg' := updN m.reg 0 v)
        (stk' := m.stk) (zf := false) (cf := false) rfl hp' (by rw [hr4]; exact h8) (by rw [ha, hR.st]; exact hrun)
        (fun r hr => by cases r <;> simp_all [updN, Reg.num, Reg.calleeSaved]) (fun _ => by simp [updN])
        (fun _ _ => rfl)⟩ fun m' hx => ?_
      cases hx with
      | @callSym _ _ _ v2 s2 R stk2 zf2 cf2 hs _ _ hrun' hc hv hk =>
        cases PrimOp.sym_inj hs
        refine .done ⟨_, .callPrim (reg' := fun r => R r.num) h8 (by rw [← ha, ← hR.st]; exact hrun')
          (fun r hr => by rw [hc r hr]; exact hR.reg r) (fun h => hv h)
          (fun a ha' => by rw [hk a (by rw [hr4]; exact ha'), hR.stk]), hn, fun _ => rfl, rfl, rfl, rfl, rfl⟩
    · -- a routine in the image: `call` it
      simp only [Instr.mach, hp, if_true] at hdec
      have hT := routine_end code p hp
      have hil : sizes code + routines.length ≤ (image code).length := by
        simp [image, encFrom_length, bytes]
      have hn5 : m.rip + 5 = bpos code b (x.pc + 1) := by simpa [Instr.size] using hn
      have hnl : m.rip + 5 < 2 ^ 64 := by rw [hn5, hpos _ (by omega)]; exact hlt _
      have hs8 : InStk (m.reg 4 - 8) := by
        rw [hr4]; unfold Room at h8
        have e : (x.reg .rsp - 8).toNat = (x.reg .rsp).toNat - 8 :=
          UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; show 8 ≤ _; omega)
        unfold InStk; rw [e]; omega
      refine MReaches.one hb' (decodeL_one hdec) ⟨_, .call hs8⟩ fun m1 hx => ?_
      cases hx
      obtain ⟨rest, hrest⟩ := routine_at code p hp
      have hr1 : ripOf ((b + tabAt code p.sym : Nat) : Int) = b + tabAt code p.sym := ripOf_nat _ (by omega)
      simp only [Instr.size]
      refine MReaches.trans (routine_ok p hp (fun e => hnh (by rw [e])) (rest := rest) ?_ (by simpa [updN] using hs8) ?_ ?_) ?_
      · simp only [hr1]; omega
      · simp only [hr1]; omega
      · simp only [hr1, Nat.add_sub_cancel_left]; exact hrest
      rintro m2 ⟨v2, s2, hrun2, hst, hv, hregs, h4, hrip2, hstk⟩
      simp only at hrun2 h4 hrip2 hstk
      have ha1 : (argRegs.map fun r => updN m.reg 4 (m.reg 4 - 8) r.num) = argRegs.map x.reg := by
        rw [← ha]; simp [argRegs, updN, Reg.num]
      have h8' : (x.reg .rsp - 8).toNat = (x.reg .rsp).toNat - 8 :=
        UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; show 8 ≤ _; omega)
      refine .done ⟨⟨x.pc + 1, fun r => m2.reg r.num, m2.zf, m2.cf, m2.stk, s2⟩,
        .callPrim h8 (by rw [← ha1, ← hR.st]; exact hrun2) (fun r hr => ?_) hv (fun a ha' => ?_),
        ?_, fun _ => rfl, rfl, rfl, rfl, hst⟩
      · by_cases h4r : r = .rsp
        · subst h4r; show m2.reg 4 = _; rw [h4]; simp [updN, hr4]
        · have h0 : r ≠ .rax := by rintro rfl; simp [Reg.calleeSaved] at hr
          have h2 : r ≠ .rdx := by rintro rfl; simp [Reg.calleeSaved] at hr
          have hn4 : r.num ≠ 4 := fun e => h4r (Reg.num_inj (q := .rsp) e)
          rw [hregs r h0 h2 h4r]; simp only [updN, hn4, if_false]; exact hR.reg r
      · rw [hstk]; simp only [updS]
        rw [if_neg (fun e => by rw [e, hr4, h8'] at ha'; omega), hR.stk]
      · show m2.rip = _
        rw [hrip2]; simp only [updN, updS, if_true]
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnl, hn5]
  | cmp =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .cmpRC⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .cmp, hn, hR.reg, by simp only; rw [hr0, hr1], by simp only; rw [hr0, hr1],
      hR.stk, hR.st⟩
  | setcc =>
    obtain ⟨hd1, hd2⟩ := decodeL_cons hdec
    refine MReaches.one hb' hd1 ⟨_, .setcc⟩ fun m1 hx1 => ?_
    cases hx1
    rw [hdrop] at hd2
    refine MReaches.one (by simp only; omega) (decodeL_one hd2) ⟨_, .movzx⟩ fun m2 hx2 => ?_
    cases hx2
    refine .done ⟨_, .setcc, by simp only [Instr.size] at hn ⊢; omega, updN_agree2 hR.reg .rax ?_,
      hR.zf, hR.cf, hR.stk, hR.st⟩
    simp only [updN, ↓reduceIte]; rw [setcc_movzx, hR.zf, hR.cf]
  | xor1 =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .xorEax1 (zf := false) (cf := false)⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .xor1, hn, updN_agree hR.reg .rax (by rw [hr0]), rfl, rfl, hR.stk, hR.st⟩
  | test =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .testEax⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .test, hn, hR.reg, by simp only; rw [hr0], rfl, hR.stk, hR.st⟩
  | @jz _ off =>
    simp only [tgtOk, decide_eq_true_eq] at ht
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .jcc⟩ fun m' hx => ?_
    cases hx
    refine .done ⟨_, .jz, ?_, hR.reg, hR.zf, hR.cf, hR.stk, hR.st⟩
    simp only [Jcc.holds]; rw [hR.zf]
    cases x.zf
    · exact hn
    · simp only [↓reduceIte]; rw [ripOf_nat _ (hlt _), hpos _ ht]
  | @jnz _ off =>
    simp only [tgtOk, decide_eq_true_eq] at ht
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .jcc⟩ fun m' hx => ?_
    cases hx
    refine .done ⟨_, .jnz, ?_, hR.reg, hR.zf, hR.cf, hR.stk, hR.st⟩
    simp only [Jcc.holds]; rw [hR.zf]
    cases x.zf
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]; rw [ripOf_nat _ (hlt _), hpos _ ht]
    · exact hn
  | @jae _ off =>
    simp only [tgtOk, decide_eq_true_eq] at ht
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .jcc⟩ fun m' hx => ?_
    cases hx
    refine .done ⟨_, .jae, ?_, hR.reg, hR.zf, hR.cf, hR.stk, hR.st⟩
    simp only [Jcc.holds]; rw [hR.cf]
    cases x.cf
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]; rw [ripOf_nat _ (hlt _), hpos _ ht]
    · exact hn
  | @jmp _ off =>
    simp only [tgtOk, decide_eq_true_eq] at ht
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .jmp⟩ fun m' hx => ?_
    cases hx
    exact .done ⟨_, .jmp, by simp only; rw [ripOf_nat _ (hlt _), hpos _ ht], hR.reg, hR.zf, hR.cf,
      hR.stk, hR.st⟩
  | cmpMem hk =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .cmpMem (by rw [hr5]; exact hk)⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .cmpMem hk, hn, hR.reg, by simp only; rw [hr0, hr5, hR.stk],
      by simp only; rw [hr0, hr5, hR.stk], hR.stk, hR.st⟩
  | incMem hk =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .addMem1 (zf := false) (cf := false) (by rw [hr5]; exact hk)⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .incMem hk, hn, hR.reg, rfl, rfl, by simp only; rw [hr5, hR.stk], hR.st⟩
  | @callProc _ t hk =>
    simp only [tgtOk, decide_eq_true_eq] at ht
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .call (by rw [hr4]; exact hk)⟩ fun m' hx => ?_
    cases hx
    exact .done ⟨_, .callProc hk, by simp only; rw [ripOf_nat _ (hlt _), hpos _ ht],
      updN_agree hR.reg .rsp (by rw [hr4]), hR.zf, hR.cf,
      by simp only; rw [hR.stk, hr4]; congr 1; exact congrArg UInt64.ofNat hn, hR.st⟩
  | ret hk =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .ret (by rw [hr4]; exact hk)⟩ fun m' hx => ?_
    cases hx
    exact .done ⟨_, .ret hk, by simp only; rw [show (AddrMap.dec (x.stk (x.reg .rsp)) : Nat) =
      bdec code b (x.stk (x.reg .rsp)) from rfl, bpos_bdec, hR.stk, hr4],
      updN_agree hR.reg .rsp (by rw [hr4]), hR.zf, hR.cf, hR.stk, hR.st⟩
  | cmpImm =>
    refine MReaches.one hb' (decodeL_one hdec) ⟨_, .cmpImm⟩ fun m' hx => ?_
    cases hx; exact .done ⟨_, .cmpImm, hn, hR.reg, by simp only; rw [hr0], by simp only; rw [hr0],
      hR.stk, hR.st⟩
  | @loadTab _ nm t _ hr =>
    have hw := htb nm t rfl _ hr
    have hl := rd64_length hw
    simp only [List.length_drop] at hl
    have hlt8 : b + tabAt code nm + 8 * (x.reg .rax).toNat < 2 ^ 64 := by omega
    obtain ⟨hd1, hd2⟩ := decodeL_cons hdec
    refine MReaches.one hb' hd1 ⟨_, .leaRip⟩ fun m1 hx1 => ?_
    cases hx1
    rw [hdrop] at hd2
    have haddr : (UInt64.ofInt ((b + tabAt code nm : Nat) : Int) + m.reg 0 * 8).toNat =
        b + tabAt code nm + 8 * (x.reg .rax).toNat := by rw [addr_toNat _ _ (by rw [hr0]; exact hlt8), hr0]
    have hw' : rd64 ((image code).drop ((UInt64.ofInt ((b + tabAt code nm : Nat) : Int) + m.reg 0 * 8).toNat - b)) =
        some t[(x.reg .rax).toNat].toNat := by
      rw [haddr, show b + tabAt code nm + 8 * (x.reg .rax).toNat - b = tabAt code nm + 8 * (x.reg .rax).toNat by omega]
      exact hw
    refine MReaches.one (by simp only; omega) (decodeL_one hd2)
      ⟨_, .loadIdx (w := t[(x.reg .rax).toNat].toNat)
        (by show b ≤ (UInt64.ofInt ((b + tabAt code nm : Nat) : Int) + m.reg 0 * 8).toNat; rw [haddr]; omega)
        hw'⟩ fun m2 hx2 => ?_
    cases hx2 with
    | loadIdx _ hw2 =>
      change rd64 ((image code).drop ((UInt64.ofInt ((b + tabAt code nm : Nat) : Int) + m.reg 0 * 8).toNat - b))
        = some _ at hw2
      rw [hw'] at hw2; cases hw2
      refine .done ⟨_, .loadTab (w := UInt64.ofInt ((b + tabAt code nm : Nat) : Int)) hr,
        by simp only [Instr.size] at hn ⊢; omega, ?_, hR.zf, hR.cf, hR.stk, hR.st⟩
      refine updN_agree (updN_agree hR.reg .rcx rfl) .rax ?_
      rw [UInt64.ofNat_toNat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]

/-- **The machine runs the model.**  If every run of the model from `x`, cut at the hand-over,
reaches `P`, with return addresses the instructions' byte addresses (`byteMap`), then every
run of the machine from a state that agrees with `x` reaches a state that agrees with one
satisfying `P`. -/
theorem simulate (code : List Instr) (b : Nat) (henc : encOk code = true) (htab : tabOk code = true)
    (htgt : targetsOk code = true) (hb : b + (image code).length < 2 ^ 64) {P : X → Prop} {x : X}
    (h : @ReachesH (byteMap code b) code.toArray P x) :
    ∀ m, Rel code b x m → MReaches (image code) b (fun m' => ∃ z, Rel code b z m' ∧ P z) m := by
  letI := byteMap code b
  induction h with
  | done hp => exact fun m hR => .done ⟨_, hR, hp⟩
  | @step x hnh hex _ ih =>
    intro m hR
    obtain ⟨y0, i, hc, h0⟩ := hex
    have hpc : x.pc < code.length := by
      have := (Array.getElem?_eq_some_iff.mp hc).1; simpa using this
    have hi : code[x.pc] = i := by
      have := hc; rw [List.getElem?_toArray, List.getElem?_eq_getElem hpc] at this
      exact Option.some.inj this
    rw [← hi] at h0
    have hnh' : code[x.pc] ≠ .callPrim .handover := fun e => hnh (by
      show code.toArray[x.pc]? = _; rw [hc, ← hi, e])
    refine (instr_sim code b henc htab htgt hb hR hpc hnh' h0).trans fun m' ⟨y, hy, hR'⟩ => ?_
    exact ih y ⟨i, hc, hi ▸ hy⟩ m' hR'

end Snpfw.Fwl
