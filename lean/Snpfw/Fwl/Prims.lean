import Snpfw.Fwl.Machine

/-!
# The primitives' routines do what `Machine.lean` says

`PrimOp.routine` (in `Fwl/Encode.lean`) is the machine code of each primitive with one: port I/O
and the loads and stores, which used to be `rom/prims.S`.  `routine_ok`: entered by a `call`
(the return address at RSP), every run of the machine through the routine's bytes returns to
the caller with the primitive's value in RAX and the firmware state `Machine.lean`'s primitive
gives, having changed no register but RAX and RDX, nor the stack.
-/

namespace Snpfw.Fwl

set_option linter.deprecated false

/-- The routine entered at `m0` has returned as the primitive `p` says. -/
def PrimDone (p : PrimOp) (m0 m : MX) : Prop :=
  ∃ v s', p.run (argRegs.map fun r => m0.reg r.num) m0.st = .ok v s' ∧ m.st = s' ∧
    (p.hasValue = true → m.reg 0 = v) ∧
    (∀ r : Reg, r ≠ .rax → r ≠ .rdx → r ≠ .rsp → m.reg r.num = m0.reg r.num) ∧
    m.reg 4 = m0.reg 4 + 8 ∧ m.rip = (m0.stk (m0.reg 4)).toNat ∧ m.stk = m0.stk

/-- One instruction at `r`. -/
theorem MReaches.at {img : List Piece} {b : Nat} {P : MX → Prop} {m : MX} {r : Nat} {mi : MInstr}
    {len : Nat} (hrip : m.rip = r) (hb : b ≤ r) (hd : decode r (img.drop (r - b)) = some (mi, len))
    (hex : ∃ m', MExec img b (r + len) mi m m')
    (h : ∀ m', MExec img b (r + len) mi m m' → MReaches img b P m') : MReaches img b P m := by
  subst hrip; exact MReaches.one hb hd hex h

/-- The routine's last `ret`. -/
theorem ret_done {img : List Piece} {b : Nat} {p : PrimOp} {m0 m : MX} {r : Nat} {v : UInt64} {s' : St}
    (hs : InStk (m0.reg 4)) (hrip : m.rip = r) (hb : b ≤ r) (hd : decode r (img.drop (r - b)) = some (.ret, 1))
    (hrun : p.run (argRegs.map fun r => m0.reg r.num) m0.st = .ok v s') (hst : m.st = s')
    (hv : p.hasValue = true → m.reg 0 = v)
    (hr : ∀ r : Reg, r ≠ .rax → r ≠ .rdx → r ≠ .rsp → m.reg r.num = m0.reg r.num)
    (h4 : m.reg 4 = m0.reg 4) (hstk : m.stk = m0.stk) : MReaches img b (PrimDone p m0) m :=
  MReaches.at hrip hb hd ⟨_, .ret (by rw [h4]; exact hs)⟩ fun m' h => by
    cases h
    exact .done ⟨v, s', hrun, hst, hv, fun q h0 h2 h4' => by
      have : q.num ≠ 4 := fun e => h4' (Reg.num_inj (q := .rsp) e)
      simp only [updN, this, ↓reduceIte]; exact hr q h0 h2 h4', by simp [updN, h4],
      by simp [h4, hstk], hstk⟩

theorem and_ffffffff_ffff (x : UInt64) : (x &&& 0xFFFFFFFF) &&& 0xFFFF = x &&& 0xFFFF := by
  apply UInt64.eq_of_toBitVec_eq; simp [BitVec.and_assoc]

macro "dec_at" : tactic => `(tactic| simp [PrimOp.routine, Option.getD_some, decode, decodeRexW, decode0F, rd32, isByte, bytes, sext8, sextI])

/-- The routine's bytes from byte `k` on. -/
theorem drop_at {img rest : List Piece} {b A : Nat} {R : List UInt8} (hb : b ≤ A)
    (himg : img.drop (A - b) = bytes R ++ rest) (r k : Nat) (hr : r = A + k) :
    img.drop (r - b) = (bytes R ++ rest).drop k := by
  rw [← himg, List.drop_drop]; congr 1; omega

theorem routine_load8 {img rest : List Piece} {b : Nat} {m0 : MX} (hb : b ≤ m0.rip) (hs : InStk (m0.reg 4))
    (himg : img.drop (m0.rip - b) = bytes ((PrimOp.load8).routine.getD []) ++ rest) :
    MReaches img b (PrimDone .load8 m0) m0 := by
  have at_ := drop_at hb himg
  obtain ⟨v, s', hrun⟩ : ∃ v s', Prim.load8 (m0.reg 7) m0.st = .ok v s' := ⟨_, _, rfl⟩
  refine MReaches.at (len := 4) rfl hb (by rw [himg]; dec_at) ⟨_, .loadZx8 hrun⟩ fun m1 h1 => ?_
  cases h1 with | loadZx8 h' => ?_
  rw [hrun] at h'; cases h'
  refine ret_done (r := m0.rip + 4) hs rfl (by omega) (by rw [at_ _ 4 rfl]; dec_at) (v := v) (s' := s')
    (by simpa [PrimOp.run, argRegs, Reg.num] using hrun) rfl (fun _ => by simp [updN])
    (fun q h0 _ _ => ?_) (by simp [updN]) rfl
  have : q.num ≠ 0 := fun e => h0 (Reg.num_inj (q := .rax) e)
  simp [updN, this]


theorem routine_load64 {img rest : List Piece} {b : Nat} {m0 : MX} (hb : b ≤ m0.rip) (hs : InStk (m0.reg 4))
    (himg : img.drop (m0.rip - b) = bytes ((PrimOp.load64).routine.getD []) ++ rest) :
    MReaches img b (PrimDone .load64 m0) m0 := by
  have at_ := drop_at hb himg
  obtain ⟨v, s', hrun⟩ : ∃ v s', Prim.load64 (m0.reg 7) m0.st = .ok v s' := ⟨_, _, rfl⟩
  refine MReaches.at (len := 3) rfl hb (by rw [himg]; dec_at) ⟨_, .loadRdi hrun⟩ fun m1 h1 => ?_
  cases h1 with | loadRdi h' => ?_
  rw [hrun] at h'; cases h'
  refine ret_done (r := m0.rip + 3) hs rfl (by omega) (by rw [at_ _ 3 rfl]; dec_at) (v := v) (s' := s')
    (by simpa [PrimOp.run, argRegs, Reg.num] using hrun) rfl (fun _ => by simp [updN])
    (fun q h0 _ _ => ?_) (by simp [updN]) rfl
  have : q.num ≠ 0 := fun e => h0 (Reg.num_inj (q := .rax) e)
  simp [updN, this]

theorem routine_store8 {img rest : List Piece} {b : Nat} {m0 : MX} (hb : b ≤ m0.rip) (hs : InStk (m0.reg 4))
    (himg : img.drop (m0.rip - b) = bytes ((PrimOp.store8).routine.getD []) ++ rest) :
    MReaches img b (PrimDone .store8 m0) m0 := by
  have at_ := drop_at hb himg
  obtain ⟨s', hrun⟩ : ∃ s', Prim.store8 (m0.reg 7) (m0.reg 6) m0.st = .ok () s' := ⟨_, rfl⟩
  refine MReaches.at (len := 3) rfl hb (by rw [himg]; dec_at) ⟨_, .store8Rdi hrun⟩ fun m1 h1 => ?_
  cases h1 with | store8Rdi h' => ?_
  rw [hrun] at h'; cases h'
  refine ret_done (r := m0.rip + 3) hs rfl (by omega) (by rw [at_ _ 3 rfl]; dec_at) (v := 0) (s' := s')
    (by simp only [PrimOp.run, argRegs, Reg.num, List.map, List.getD_cons_succ, List.getD_cons_zero]
        show EStateM.bind _ (fun _ => pure 0) _ = _
        simp only [EStateM.bind, hrun]; rfl) rfl (fun h => by simp [PrimOp.hasValue] at h)
    (fun q _ _ _ => rfl) rfl rfl


theorem routine_store64 {img rest : List Piece} {b : Nat} {m0 : MX} (hb : b ≤ m0.rip) (hs : InStk (m0.reg 4))
    (himg : img.drop (m0.rip - b) = bytes ((PrimOp.store64).routine.getD []) ++ rest) :
    MReaches img b (PrimDone .store64 m0) m0 := by
  have at_ := drop_at hb himg
  obtain ⟨s', hrun⟩ : ∃ s', Prim.store64 (m0.reg 7) (m0.reg 6) m0.st = .ok () s' := ⟨_, rfl⟩
  refine MReaches.at (len := 3) rfl hb (by rw [himg]; dec_at) ⟨_, .storeRdi hrun⟩ fun m1 h1 => ?_
  cases h1 with | storeRdi h' => ?_
  rw [hrun] at h'; cases h'
  refine ret_done (r := m0.rip + 3) hs rfl (by omega) (by rw [at_ _ 3 rfl]; dec_at) (v := 0) (s' := s')
    (by simp only [PrimOp.run, argRegs, Reg.num, List.map, List.getD_cons_succ, List.getD_cons_zero]
        show EStateM.bind _ (fun _ => pure 0) _ = _
        simp only [EStateM.bind, hrun]; rfl) rfl (fun h => by simp [PrimOp.hasValue] at h)
    (fun q _ _ _ => rfl) rfl rfl

set_option hygiene false in
/-- One instruction of a routine at byte `k` of it, `len` long, done by `ex`. -/
macro "stp" k:term "," len:term "," mi:term "," ex:term : tactic =>
  `(tactic| (
    refine MReaches.at (r := A + $k) (len := $len) (mi := $mi) (by first | omega | (dsimp only <;> omega)) (by omega)
      (by rw [at_ _ $k rfl]; dec_at) ⟨_, $ex⟩ fun _ h => ?_
    cases h
    try dsimp only))

set_option hygiene false in
/-- A `je` at byte `k`, to byte `t`. -/
macro "jcc_at" k:term "," t:term : tactic =>
  `(tactic| (
    refine MReaches.at (r := A + $k) (len := 6) (mi := .jcc .z ((A : Int) + $t))
      (by first | omega | (dsimp only <;> omega)) (by omega) (by rw [at_ _ $k rfl]; dec_at <;> omega) ⟨_, .jcc⟩ fun _ h => ?_
    cases h
    try dsimp only))

set_option hygiene false in
/-- The `ret` at byte `k`: the run and the registers left to prove. -/
macro "ret_at" k:term "," v:term : tactic =>
  `(tactic| (
    refine ret_done (r := A + $k) (v := $v) hs (by first | omega | (dsimp only <;> omega)) (by omega)
      (by rw [at_ _ $k rfl]; dec_at) ?_ rfl ?_ ?_ (by simp [updN]) rfl))

/-- No register but RAX and RDX changed. -/
macro "regs_ok" : tactic =>
  `(tactic| (
    intro q h0 h2 _
    have a : q.num ≠ 0 := fun e => h0 (Reg.num_inj (q := .rax) e)
    have c : q.num ≠ 2 := fun e => h2 (Reg.num_inj (q := .rdx) e)
    simp [updN, a, c]))

/-- A primitive without a value: `do p; pure 0`. -/
theorem run_unit {m : M Unit} {s s' : St} (h : m s = .ok () s') :
    (do m; pure 0 : M UInt64) s = .ok 0 s' := by
  show EStateM.bind _ (fun _ => pure 0) _ = _
  simp only [EStateM.bind, h]; rfl

theorem routine_ioOut {img rest : List Piece} {b : Nat} {m0 : MX} (hb : b ≤ m0.rip) (hs : InStk (m0.reg 4))
    (hA : m0.rip + 32 ≤ 2 ^ 64)
    (himg : img.drop (m0.rip - b) = bytes ((PrimOp.ioOut).routine.getD []) ++ rest) :
    MReaches img b (PrimDone .ioOut m0) m0 := by
  have at_ := drop_at hb himg
  generalize hA' : m0.rip = A at hb hA at_
  stp 0, 3, .movRR 0 2, .movRR
  stp 3, 2, .movR32 2 6, .movR32
  stp 5, 4, .cmpImm8 7 1, .cmpImm8
  jcc_at 9, 27
  by_cases h1 : m0.reg 7 = 1
  · simp only [updN, Jcc.holds, ripOf, h1, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 0 by decide,
      if_false, beq_self_eq_true, if_true]
    stp 27, 1, .outP 1, .outP
    ret_at 28, 0
    · simp only [PrimOp.run, argRegs, Reg.num, List.map, List.getD_cons_succ, List.getD_cons_zero]
      refine run_unit ?_
      simp [Prim.ioOut, Prim.ioWidth, Prim.ioMask, h1, portMask, updN, and_ffffffff_ffff]
    · intro h; simp [PrimOp.hasValue] at h
    · regs_ok
  · simp only [updN, Jcc.holds, ripOf, h1, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 0 by decide,
      if_false, beq_iff_eq]
    stp 15, 4, .cmpImm8 7 2, .cmpImm8
    jcc_at 19, 29
    by_cases h2 : m0.reg 7 = 2
    · simp only [updN, Jcc.holds, ripOf, h2, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 0 by decide,
        if_false, beq_self_eq_true, if_true]
      stp 29, 2, .outP 2, .outP
      ret_at 31, 0
      · simp only [PrimOp.run, argRegs, Reg.num, List.map, List.getD_cons_succ, List.getD_cons_zero]
        refine run_unit ?_
        simp [Prim.ioOut, Prim.ioWidth, Prim.ioMask, h2, portMask, updN, and_ffffffff_ffff]
      · intro h; simp [PrimOp.hasValue] at h
      · regs_ok
    · simp only [updN, Jcc.holds, ripOf, h2, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 0 by decide,
        if_false, beq_iff_eq]
      stp 25, 1, .outP 4, .outP
      ret_at 26, 0
      · simp only [PrimOp.run, argRegs, Reg.num, List.map, List.getD_cons_succ, List.getD_cons_zero]
        refine run_unit ?_
        simp [Prim.ioOut, Prim.ioWidth, Prim.ioMask, h1, h2, portMask, updN, and_ffffffff_ffff]
      · intro h; simp [PrimOp.hasValue] at h
      · regs_ok


theorem routine_ioIn {img rest : List Piece} {b : Nat} {m0 : MX} (hb : b ≤ m0.rip) (hs : InStk (m0.reg 4))
    (hA : m0.rip + 31 ≤ 2 ^ 64)
    (himg : img.drop (m0.rip - b) = bytes ((PrimOp.ioIn).routine.getD []) ++ rest) :
    MReaches img b (PrimDone .ioIn m0) m0 := by
  have at_ := drop_at hb himg
  generalize hA' : m0.rip = A at hb hA at_
  stp 0, 2, .movR32 2 6, .movR32
  stp 2, 2, .xorEaxEax, .xorEaxEax
  stp 4, 4, .cmpImm8 7 1, .cmpImm8
  jcc_at 8, 26
  by_cases h1 : m0.reg 7 = 1
  · simp only [updN, Jcc.holds, ripOf, h1, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 0 by decide,
      if_false, beq_self_eq_true, if_true]
    stp 26, 1, .inP 1, .inP
    ret_at 27, m0.st.host m0.st.nexit &&& 0xFF
    · simp [PrimOp.run, argRegs, Reg.num, Prim.ioIn, Prim.ioWidth, Prim.ioMask, h1, updN, and_ffffffff_ffff]
    · intro _; simp [updN, inVal]
    · regs_ok
  · simp only [updN, Jcc.holds, ripOf, h1, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 0 by decide,
      if_false, beq_iff_eq]
    stp 14, 4, .cmpImm8 7 2, .cmpImm8
    jcc_at 18, 28
    by_cases h2 : m0.reg 7 = 2
    · simp only [updN, Jcc.holds, ripOf, h2, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 0 by decide,
        if_false, beq_self_eq_true, if_true]
      stp 28, 2, .inP 2, .inP
      ret_at 30, m0.st.host m0.st.nexit &&& 0xFFFF
      · simp [PrimOp.run, argRegs, Reg.num, Prim.ioIn, Prim.ioWidth, Prim.ioMask, h2, updN, and_ffffffff_ffff]
      · intro _; simp [updN, inVal]
      · regs_ok
    · simp only [updN, Jcc.holds, ripOf, h2, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 0 by decide,
        if_false, beq_iff_eq]
      stp 24, 1, .inP 4, .inP
      ret_at 25, m0.st.host m0.st.nexit &&& 0xFFFFFFFF
      · simp [PrimOp.run, argRegs, Reg.num, Prim.ioIn, Prim.ioWidth, Prim.ioMask, h1, h2, updN, and_ffffffff_ffff]
      · intro _; simp [updN, inVal]
      · regs_ok


/-- **Each routine returns as its primitive says**, wherever it sits (below `2^64 - 32`); all
but the hand-over's, which does not return. -/
theorem routine_ok (p : PrimOp) (hp : p.routine.isSome = true) (hh : p ≠ .handover)
    {img rest : List Piece} {b : Nat}
    {m0 : MX} (hb : b ≤ m0.rip) (hs : InStk (m0.reg 4)) (hA : m0.rip + (p.routine.getD []).length ≤ 2 ^ 64)
    (himg : img.drop (m0.rip - b) = bytes (p.routine.getD []) ++ rest) :
    MReaches img b (PrimDone p m0) m0 := by
  cases p
  all_goals first
    | (simp [PrimOp.routine] at hp; done)
    | exact routine_ioOut hb hs (by simpa [PrimOp.routine] using hA) himg
    | exact routine_ioIn hb hs (by simpa [PrimOp.routine] using hA) himg
    | exact routine_load8 hb hs himg
    | exact routine_load64 hb hs himg
    | exact routine_store8 hb hs himg
    | exact routine_store64 hb hs himg
    | exact absurd rfl hh

/-- The routine of `p` is at `tabAt code p.sym` in the image. -/
theorem routine_at (code : List Instr) (p : PrimOp) (hp : p.routine.isSome = true) :
    ∃ rest, (image code).drop (tabAt code p.sym) = bytes (p.routine.getD []) ++ rest := by
  have hf : primOrder.find? (·.sym == p.sym) = some p := by
    cases p <;> first | (simp [PrimOp.routine] at hp; done) | rfl
  have hr : ∃ r, (bytes routines).drop (primOff p) = bytes (p.routine.getD []) ++ r := by
    cases p <;> first | (simp [PrimOp.routine] at hp; done) | exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := hr
  refine ⟨r ++ tableBytes (tableLayout code) (code.foldl (fun a i => a + i.size) 0 + routines.length), ?_⟩
  have hel : (encFrom code code 0 0).length = code.foldl (fun a i => a + i.size) 0 := by
    rw [encFrom_length, foldl_size, Nat.zero_add]
  simp only [tabAt, hf]
  rw [image, List.append_assoc, ← hel, List.drop_append, List.drop_eq_nil_of_le (by omega),
    List.nil_append, Nat.add_sub_cancel_left, List.drop_append_of_le_length, hr, List.append_assoc]
  have := primOff_le p
  simp [bytes]; exact this

/-- A routine's end is below the tables. -/
theorem routine_end (code : List Instr) (p : PrimOp) (hp : p.routine.isSome = true) :
    tabAt code p.sym + (p.routine.getD []).length ≤ sizes code + routines.length := by
  have hf : primOrder.find? (·.sym == p.sym) = some p := by
    cases p <;> first | (simp [PrimOp.routine] at hp; done) | rfl
  simp only [tabAt, hf, foldl_size, Nat.zero_add, routines_length]
  cases p <;> first | (simp [PrimOp.routine] at hp; done) | simp [primOff, PrimOp.routine]

end Snpfw.Fwl
