import Snpfw.Fwl.Whole
import Snpfw.Fwl.OneMem
import Snpfw.Proofs.Events

/-!
# One memory: the stack is in it

`Fwl/Machine.lean`'s machine, on which the compiled program is proved, keeps the stack apart from the
firmware's memory (`MX.stk`).  The CPU has one memory (`Fwl/OneMem.lean`'s `RX`).  Here the two are joined,
for the ROM's program from `fw_entry`:

* the compiled code's stack accesses are to words of the stack's pages, 0x71000-0x7ffff (`InStk`, by the
  compiler's proof, `Fwl/Correct.lean`), and the firmware's own loads and stores never touch the pages
  0x70000-0x7ffff, nor the GHCB page, which the #VC handler writes (`TouchOK`, `rom_main_touches`);
* so a state of the one-memory machine is the two-memory machine's (`Sim`), the stack's words being the
  memory's bytes there, and the rest of the memory the same but on those pages, and every step of the one
  is a step of the other (`sim_exec`);
* what the kernel is handed does not depend on those pages (`handedOver_off`), so the one-memory machine's
  hand-over is `Entered`'s too (`entered_sim`).

`one_memory`: every state the one-memory machine comes to from the program's entry is `Sim` to one that
the two-memory machine comes to, with the events; and its stack's pages stay private (`stack_private`),
so its reads of the stack (`Priv`) see memory.
-/

namespace Snpfw.Proofs.OneMemory
open Snpfw Snpfw.Fwl Snpfw.Fwl.Whole Snpfw.Proofs.Rom Snpfw.Proofs.RomMachine Snpfw.Proofs.Events

set_option linter.deprecated false
set_option autoImplicit false

/-! ## The stack's pages, as bytes -/

/-- A byte of the stack's pages, 0x70000-0x7ffff. -/
abbrev InS (x : UInt64) : Prop := 0x70000 ≤ x.toNat ∧ x.toNat < 0x80000

/-- A byte where the two machines' memories may differ: the stack's pages, and the GHCB page, which the #VC handler
writes when it serves a port instruction. -/
abbrev InD (x : UInt64) : Prop := InS x ∨ (0x15000 ≤ x.toNat ∧ x.toNat < 0x16000)

theorem region_ghcb {x : UInt64} (h : 0x15000 ≤ x.toNat ∧ x.toNat < 0x16000) : Boot.Region ghcb_page 4096 x := by
  refine ⟨x.toNat - 0x15000, by omega, ?_⟩
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', show ghcb_page.toNat = 0x15000 from rfl]
  omega

theorem region_inS {x : UInt64} (h : InS x) : Boot.Region stack_pages 0x10000 x := by
  refine ⟨x.toNat - 0x70000, by omega, ?_⟩
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', show stack_pages.toNat = 0x70000 from rfl]
  omega

theorem add_sub_left (a b : UInt64) : a + b - a = b := by
  apply UInt64.toNat_inj.mp
  have := a.toNat_lt; have := b.toNat_lt
  rw [UInt64.toNat_sub, UInt64.toNat_add]
  omega

theorem sub_lt_8 {x a : UInt64} (h : (x - a).toNat < 8) (ha : a.toNat + 8 ≤ 2 ^ 64) :
    x.toNat = a.toNat + (x - a).toNat := by
  have := x.toNat_lt
  rw [UInt64.toNat_sub] at h ⊢
  omega

theorem add_sub_nat (a : UInt64) (k : Nat) (hk : k < 8) : (a + UInt64.ofNat k - a).toNat = k := by
  rw [add_sub_left, UInt64.toNat_ofNat']; omega

/-- A byte a store of a stack word writes is in the stack's pages. -/
theorem wrW_off {mem : UInt64 → UInt8} {a v x : UInt64} (ha : InStk a) (hx : ¬ InS x) : wrW mem a v x = mem x := by
  unfold wrW
  rw [if_neg]
  intro h
  have := sub_lt_8 h (by omega)
  exact hx ⟨by omega, by omega⟩

theorem rdW_congr {mem mem' : UInt64 → UInt8} {a : UInt64} (h : ∀ x, (x - a).toNat < 8 → mem x = mem' x) :
    rdW mem a = rdW mem' a := by
  have e : ∀ k, k < 8 → mem (a + UInt64.ofNat k) = mem' (a + UInt64.ofNat k) := fun k hk =>
    h _ (by rw [add_sub_nat a k hk]; exact hk)
  have e0 : mem a = mem' a := h a (by simp)
  unfold rdW
  rw [e0, show a + 1 = a + UInt64.ofNat 1 from rfl, show a + 2 = a + UInt64.ofNat 2 from rfl,
    show a + 3 = a + UInt64.ofNat 3 from rfl, show a + 4 = a + UInt64.ofNat 4 from rfl,
    show a + 5 = a + UInt64.ofNat 5 from rfl, show a + 6 = a + UInt64.ofNat 6 from rfl,
    show a + 7 = a + UInt64.ofNat 7 from rfl, e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
    e 5 (by decide), e 6 (by decide), e 7 (by decide)]

theorem byte_nat (v : UInt64) (j : Nat) (hj : j < 8) :
    (v >>> (8 * UInt64.ofNat j)).toUInt8.toNat = v.toNat / 2 ^ (8 * j) % 256 := by
  have e : (8 * UInt64.ofNat j).toNat = 8 * j := by
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat']
    show 8 * (j % 2 ^ 64) % 2 ^ 64 = 8 * j
    omega
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt (by omega : 8 * j < 64), Nat.shiftRight_eq_div_pow]

theorem rdW_wrW (mem : UInt64 → UInt8) (a v : UInt64) : rdW (wrW mem a v) a = v := by
  have b : ∀ k, k < 8 → (wrW mem a v (a + UInt64.ofNat k)).toNat = v.toNat / 2 ^ (8 * k) % 256 := fun k hk => by
    unfold wrW
    rw [if_pos (by rw [add_sub_nat a k hk]; exact hk), add_sub_left]
    exact byte_nat v k hk
  have b0 : (wrW mem a v a).toNat = v.toNat % 256 := by
    have := b 0 (by decide); simpa using this
  unfold rdW
  rw [b0, show a + 1 = a + UInt64.ofNat 1 from rfl, show a + 2 = a + UInt64.ofNat 2 from rfl,
    show a + 3 = a + UInt64.ofNat 3 from rfl, show a + 4 = a + UInt64.ofNat 4 from rfl,
    show a + 5 = a + UInt64.ofNat 5 from rfl, show a + 6 = a + UInt64.ofNat 6 from rfl,
    show a + 7 = a + UInt64.ofNat 7 from rfl, b 1 (by decide), b 2 (by decide), b 3 (by decide), b 4 (by decide),
    b 5 (by decide), b 6 (by decide), b 7 (by decide)]
  apply UInt64.toNat_inj.mp
  have hv := v.toNat_lt
  rw [UInt64.toNat_ofNat']
  generalize v.toNat = n at hv
  simp only [Nat.reducePow, Nat.reduceMul]
  omega

/-- Two words of the stack are apart. -/
theorem rdW_wrW_other (mem : UInt64 → UInt8) {a a' : UInt64} (v : UInt64) (ha : InStk a) (ha' : InStk a')
    (hne : a' ≠ a) : rdW (wrW mem a v) a' = rdW mem a' := by
  refine rdW_congr fun x hx => ?_
  have e := sub_lt_8 hx (by omega)
  unfold wrW
  rw [if_neg]
  intro h
  have e' := sub_lt_8 h (by omega)
  have : a'.toNat = a.toNat := by omega
  exact hne (UInt64.toNat_inj.mp this)

/-- A store of a stack word, for the separate stack's words. -/
theorem rdW_upd {mem : UInt64 → UInt8} {stk : UInt64 → UInt64} {a v : UInt64} (ha : InStk a)
    (hS : ∀ a', InStk a' → stk a' = rdW mem a') : ∀ a', InStk a' → updS stk a v a' = rdW (wrW mem a v) a' := by
  intro a' ha'
  unfold updS
  by_cases e : a' = a
  · subst e; rw [if_pos rfl, rdW_wrW]
  · rw [if_neg e, rdW_wrW_other mem v ha ha' e]; exact hS a' ha'

/-- Bytes off the stack's pages are not a stack word's. -/
theorem rdW_off {mem mem' : UInt64 → UInt8} {a : UInt64} (ha : InStk a) (h : ∀ x, InS x → mem x = mem' x) :
    rdW mem a = rdW mem' a :=
  rdW_congr fun x hx => h x (by have := sub_lt_8 hx (by omega); omega)

theorem add_sub_self (a x : UInt64) : a + (x - a) = x := by
  apply UInt64.toNat_inj.mp
  have := a.toNat_lt; have := x.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_sub]
  omega

/-- A byte within eight of `a` is one of `a`'s eight. -/
theorem near {x a : UInt64} (h : (x - a).toNat < 8) : ∃ k, k < 8 ∧ x = a + UInt64.ofNat k :=
  ⟨(x - a).toNat, h, by rw [UInt64.ofNat_toNat, add_sub_self]⟩

/-! ## The two machines agree -/

/-- The one-memory state `c` is the two-memory state `m`: the same RIP, registers, flags and firmware state, but
for the memory, which differs only in the stack's pages, and whose words there are the stack's. -/
def Sim (c : RX) (m : MX) : Prop :=
  ∃ M : UInt64 → UInt8, c = ⟨m.rip, m.reg, m.zf, m.cf, { m.st with mem := M }⟩ ∧
    (∀ x, ¬ InD x → M x = m.st.mem x) ∧ ∀ a, InStk a → m.stk a = rdW M a

/-- The bytes touched from `s` to `s'` are off the stack's pages. -/
def Off (s s' : St) : Prop := ∀ l, s'.seen = s.seen ++ l → ∀ a ∈ l, ¬ InD a.addr

theorem off_touch {s s' : St} {w : Bool} {a : UInt64} {n : Nat} (h : Off s s')
    (e : s'.seen = s.seen ++ Prim.touch s w a n) {i : Nat} (hi : i < n) : ¬ InD (a + UInt64.ofNat i) :=
  h _ e _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

theorem byteSeen_off {s : St} {M : UInt64 → UInt8} (hM : ∀ x, ¬ InD x → M x = s.mem x) {x : UInt64} (hx : ¬ InD x) :
    Prim.byteSeen { s with mem := M } x = Prim.byteSeen s x := by
  unfold Prim.byteSeen
  split
  · rfl
  · exact hM x hx

/-- One byte of `load64`'s answer. -/
def ldb (g : UInt64 → UInt8) (a : UInt64) (i : Nat) : UInt64 := (g (a + UInt64.ofNat i)).toUInt64 <<< (UInt64.ofNat (8 * i))

theorem load64_eq (a : UInt64) (s : St) : Prim.load64 a s =
    .ok (ldb (Prim.byteSeen s) a 0 ||| ldb (Prim.byteSeen s) a 1 ||| ldb (Prim.byteSeen s) a 2 ||| ldb (Prim.byteSeen s) a 3 |||
      ldb (Prim.byteSeen s) a 4 ||| ldb (Prim.byteSeen s) a 5 ||| ldb (Prim.byteSeen s) a 6 ||| ldb (Prim.byteSeen s) a 7)
      { s with nload := s.nload + 1, seen := s.seen ++ Prim.touch s false a 8 } := rfl

/-- The primitives without a routine leave the memory alone, and do not read it. -/
theorem prim_none {p : PrimOp} (hr : p.routine = none) {a : List UInt64} {s s' : St} {M : UInt64 → UInt8} {v : UInt64}
    (h : p.run a { s with mem := M } = .ok v s') :
    ∃ s2, p.run a s = .ok v s2 ∧ s' = { s2 with mem := M } ∧ s2.mem = s.mem ∧ s2.shared = s.shared := by
  cases p <;> simp only [PrimOp.routine, reduceCtorEq] at hr
  · cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩
  · revert h
    simp only [PrimOp.run, Prim.pvalidate]
    by_cases h1 : ((a.getD 0 0 &&& 0xFFF != 0) || (a.getD 1 0 != 0)) = true
    · simp only [h1, if_true]; intro h; cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩
    · simp only [h1, Bool.false_eq_true, if_false]
      by_cases h2 : (s.rmp (a.getD 0 0) == (a.getD 2 0 != 0)) = true
      · simp only [h2, if_true]; intro h; cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩
      · simp only [h2, Bool.false_eq_true, if_false]; intro h; cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem handler_d {x : UInt64} (h : ¬ InD x) : ¬ HandlerByte x := fun hb => h (by
  rcases hb with hb | hb
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr hb)

/-- The #VC handler's bytes are no word of the stack. -/
theorem handler_stk {M M' : UInt64 → UInt8} {stk : UInt64 → UInt64} (hh : ∀ x, ¬ HandlerByte x → M' x = M x)
    (hS : ∀ a, InStk a → stk a = rdW M a) : ∀ a, InStk a → stk a = rdW M' a := fun a ha => by
  rw [hS a ha]
  refine rdW_congr fun x hx => (hh x fun hb => ?_).symm
  have := sub_lt_8 hx (by omega)
  unfold HandlerByte at hb
  omega

/-- **Every step of the one-memory machine is a step of the two-memory one**, from a state that agrees, to one
that agrees, if the step's loads and stores are off the stack's pages. -/
theorem sim_exec {img : List Piece} {b next : Nat} {mi : MInstr} {c c' : RX} {m : MX} (h : Sim c m)
    (hx : RExec img b next mi c c') : ∃ m', MExec img b next mi m m' ∧ (Off m.st m'.st → Sim c' m') := by
  obtain ⟨M, rfl, hM, hS⟩ := h
  cases hx with
  | movLoad hs _ => exact ⟨_, .movLoad hs, fun _ => ⟨M, by rw [hS _ hs], hM, hS⟩⟩
  | movStore hs => exact ⟨_, .movStore hs, fun _ => ⟨_, rfl, fun x hx => (wrW_off hs fun h => hx (.inl h)).trans (hM x hx), rdW_upd hs hS⟩⟩
  | push hs => exact ⟨_, .push hs, fun _ => ⟨_, rfl, fun x hx => (wrW_off hs fun h => hx (.inl h)).trans (hM x hx), rdW_upd hs hS⟩⟩
  | pop hs _ => exact ⟨_, .pop hs, fun _ => ⟨M, by rw [hS _ hs], hM, hS⟩⟩
  | call hs => exact ⟨_, .call hs, fun _ => ⟨_, rfl, fun x hx => (wrW_off hs fun h => hx (.inl h)).trans (hM x hx), rdW_upd hs hS⟩⟩
  | cmpMem hs _ => exact ⟨_, .cmpMem hs, fun _ => ⟨M, by rw [hS _ hs], hM, hS⟩⟩
  | ret hs _ => exact ⟨_, .ret hs, fun _ => ⟨M, by rw [hS _ hs], hM, hS⟩⟩
  | addMem1 hs hp =>
    rename_i zf cf
    refine ⟨_, .addMem1 (zf := zf) (cf := cf) hs, fun _ => ?_⟩
    rw [hS _ hs]
    exact ⟨_, rfl, fun x hx => (wrW_off hs fun h => hx (.inl h)).trans (hM x hx), rdW_upd hs hS⟩
  | @callSym _ _ p v s' reg' mem' zf cf hsym hr hroom hrun hcs hv hmem =>
    obtain ⟨s2, hrun2, rfl, hm2, -⟩ := prim_none hr hrun
    have hr4 : (m.reg 4).toNat ≤ 0x80000 := hroom.2.2
    refine ⟨{ rip := next, reg := reg', zf := zf, cf := cf, st := s2,
              stk := fun a => if InStk a then rdW mem' a else m.stk a },
      .callSym hsym hr hroom hrun2 hcs hv fun a ha => ?_, fun _ => ⟨mem', rfl, fun x hx => ?_, fun a ha => ?_⟩⟩
    · show (if InStk a then rdW mem' a else m.stk a) = m.stk a
      split
      · rename_i hs
        rw [hS a hs]
        refine rdW_congr fun x hx => ?_
        have e := sub_lt_8 hx (by omega)
        have ha' : (m.reg 4).toNat ≤ a.toNat := ha
        exact hmem x (show ¬ (_ ∧ x.toNat < (m.reg 4).toNat) by omega)
      · rfl
    · rw [hmem x (show ¬ (_ ∧ x.toNat < (m.reg 4).toNat) from fun h => hx (.inl ⟨h.1, by omega⟩))]
      show M x = s2.mem x
      rw [hm2]; exact hM x hx
    · show (if InStk a then rdW mem' a else m.stk a) = rdW mem' a
      rw [if_pos ha]
  | loadZx8 h =>
    cases h
    refine ⟨_, .loadZx8 rfl, fun hoff => ⟨M, ?_, hM, hS⟩⟩
    have := off_touch (i := 0) hoff rfl (by decide)
    rw [show m.reg 7 + UInt64.ofNat 0 = m.reg 7 by simp] at this
    dsimp only
    rw [byteSeen_off hM this]
    rfl
  | loadRdi h =>
    rw [load64_eq] at h
    cases h
    refine ⟨_, .loadRdi (load64_eq _ _), fun hoff => ⟨M, ?_, hM, hS⟩⟩
    have e : ∀ i, i < 8 → ldb (Prim.byteSeen { m.st with mem := M }) (m.reg 7) i = ldb (Prim.byteSeen m.st) (m.reg 7) i :=
      fun i hi => by unfold ldb; rw [byteSeen_off hM (off_touch hoff rfl hi)]
    dsimp only
    rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide),
      e 6 (by decide), e 7 (by decide)]
    rfl
  | store8Rdi h =>
    cases h
    refine ⟨_, .store8Rdi rfl, fun hoff => ⟨_, rfl, fun x hx => ?_, fun a ha => ?_⟩⟩
    · show (if x == m.reg 7 then _ else M x) = (if x == m.reg 7 then _ else m.st.mem x)
      split
      · rfl
      · exact hM x hx
    · have := off_touch (i := 0) hoff rfl (by decide)
      rw [show m.reg 7 + UInt64.ofNat 0 = m.reg 7 by simp] at this
      rw [hS a ha]
      refine rdW_off ha fun x hx => ?_
      show M x = if x == m.reg 7 then _ else M x
      rw [if_neg]
      intro e
      rw [beq_iff_eq] at e
      exact this (e ▸ .inl hx)
  | storeRdi h =>
    cases h
    refine ⟨_, .storeRdi rfl, fun hoff => ⟨_, rfl, fun x hx => ?_, fun a ha => ?_⟩⟩
    · show (if (x - m.reg 7).toNat < 8 then _ else M x) = (if (x - m.reg 7).toNat < 8 then _ else m.st.mem x)
      split
      · rfl
      · exact hM x hx
    · rw [hS a ha]
      refine rdW_off ha fun x hx => ?_
      show M x = if (x - m.reg 7).toNat < 8 then _ else M x
      rw [if_neg]
      intro e
      obtain ⟨k, hk, rfl⟩ := near e
      exact off_touch hoff rfl hk (.inl hx)
  | outP hh => exact ⟨_, .outP, fun _ => ⟨_, rfl, fun x hx => (hh x (handler_d hx)).trans (hM x hx), handler_stk hh hS⟩⟩
  | inP hh => exact ⟨_, .inP, fun _ => ⟨_, rfl, fun x hx => (hh x (handler_d hx)).trans (hM x hx), handler_stk hh hS⟩⟩
  | loadIdx h1 h2 => exact ⟨_, .loadIdx h1 h2, fun _ => ⟨M, rfl, hM, hS⟩⟩
  | alu => rename_i zf cf; exact ⟨_, .alu (zf := zf) (cf := cf), fun _ => ⟨M, rfl, hM, hS⟩⟩
  | subRsp => rename_i zf cf; exact ⟨_, .subRsp (zf := zf) (cf := cf), fun _ => ⟨M, rfl, hM, hS⟩⟩
  | addRsp => rename_i zf cf; exact ⟨_, .addRsp (zf := zf) (cf := cf), fun _ => ⟨M, rfl, hM, hS⟩⟩
  | xorEax1 => rename_i zf cf; exact ⟨_, .xorEax1 (zf := zf) (cf := cf), fun _ => ⟨M, rfl, hM, hS⟩⟩
  | shrImm => rename_i zf cf; exact ⟨_, .shrImm (zf := zf) (cf := cf), fun _ => ⟨M, rfl, hM, hS⟩⟩
  | andEaxImm8 => rename_i zf cf; exact ⟨_, .andEaxImm8 (zf := zf) (cf := cf), fun _ => ⟨M, rfl, hM, hS⟩⟩
  | addAlImm => rename_i zf cf; exact ⟨_, .addAlImm (zf := zf) (cf := cf), fun _ => ⟨M, rfl, hM, hS⟩⟩
  | _ => exact ⟨_, by constructor, fun _ => by exact ⟨M, rfl, hM, hS⟩⟩

/-! ## What the kernel is handed does not depend on the stack's pages -/

open Snpfw.Gen.Rom Snpfw.Proofs.ZeroPage Snpfw.Proofs.Boot in
theorem zeroPage_congr {z z' hdr hdr' : Nat → UInt8} {ibuf isize cbuf ram sd : UInt64}
    (h : ZeroPageOK z hdr ibuf isize cbuf ram sd) (hz : ∀ k, k < 4096 → z' k = z k)
    (hh : ∀ j, j < 0x302 → hdr' j = hdr j) : ZeroPageOK z' hdr' ibuf isize cbuf ram sd := by
  have e1 : hdr' 0x201 = hdr 0x201 := hh _ (by decide)
  have hl := (hdr 0x201).toNat_lt
  have l : ∀ off n, off + n ≤ 4096 → le z' off n = le z off n := fun off n h =>
    le_congr z z' n off fun j hj => hz _ (by omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, h13⟩ := h
  refine ⟨fun i i1 i2 i3 => ?_, by rw [hz _ (by decide)]; exact h2, by rw [l _ _ (by decide)]; exact h3,
    by rw [l _ _ (by decide)]; exact h4, by rw [l _ _ (by decide)]; exact h5, by rw [l _ _ (by decide)]; exact h6,
    by rw [l _ _ (by decide)]; exact h7, by rw [hz _ (by decide)]; exact h8,
    ⟨by rw [l _ _ (by decide)]; exact a1, by rw [l _ _ (by decide)]; exact a2, by rw [l _ _ (by decide)]; exact a3⟩,
    ⟨by rw [l _ _ (by decide)]; exact b1, by rw [l _ _ (by decide)]; exact b2, by rw [l _ _ (by decide)]; exact b3⟩,
    ⟨by rw [l _ _ (by decide)]; exact c1, by rw [l _ _ (by decide)]; exact c2, by rw [l _ _ (by decide)]; exact c3⟩,
    ⟨by rw [l _ _ (by decide)]; exact d1, by rw [l _ _ (by decide)]; exact d2, by rw [l _ _ (by decide)]; exact d3⟩,
    fun i i1 i2 i3 => ?_⟩
  · rw [e1] at i2
    rw [hz _ (by omega), hh _ (by omega)]; exact h1 i i1 i2 i3
  · rw [e1] at i2
    rw [hz _ i1]; exact h13 i i1 i2 i3

theorem off_at (base : UInt64) (j : Nat) (h : base.toNat + j < 2 ^ 64)
    (h2 : 0x80000 ≤ base.toNat ∨ (base.toNat + j < 0x70000 ∧ (base.toNat + j < 0x15000 ∨ 0x16000 ≤ base.toNat))) :
    ¬ InD (base + UInt64.ofNat j) := by
  show ¬ ((_ ∧ _) ∨ (_ ∧ _))
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt h]
  omega

open Snpfw.Gen.Rom Snpfw.Gen.Linux Snpfw.Proofs.ZeroPage Snpfw.Proofs.Boot in
/-- What `HandsOverVerified` says of the memory is off the stack's pages. -/
theorem handsOver_off {s s1 s2 : St} (h : HandsOverVerified s s1) (ht : s2.trace = s1.trace) (hr : s2.rmp = s1.rmp)
    (hm : ∀ x, ¬ InD x → s2.mem x = s1.mem x) : HandsOverVerified s s2 := by
  have bytes_eq : ∀ (base : UInt64) (len : Nat), base.toNat + len < 2 ^ 64 →
      (0x80000 ≤ base.toNat ∨ (base.toNat + len ≤ 0x70000 ∧ 0x16000 ≤ base.toNat)) → bytes s2 base len = bytes s1 base len :=
    fun base len h1 h2 => List.map_congr_left fun j hj => by
      have := List.mem_range.mp hj
      exact hm _ (off_at base j (by omega) (by omega))
  obtain ⟨a, b, c, d, pre, h0, h1, h2, h3, hk, hi, hc, ⟨n, n1, n2, hac⟩, sd, hsd, ram, hz, hram⟩ := h
  have ek : kbuf.toNat = 0x1000000 := rfl
  have ei : ibuf.toNat = 0x8000000 := rfl
  have ec : cbuf.toNat = 0x20000 := rfl
  have ek' : kcap.toNat = 0x4000000 := rfl
  have ei' : icap.toNat = 0x8000000 := rfl
  have ec' : ccap.toNat = 0x10000 := rfl
  refine ⟨a, b, c, d, pre, by rw [ht]; exact h0, h1, h2, h3,
    by rw [bytes_eq _ _ (by omega) (by omega)]; exact hk, by rw [bytes_eq _ _ (by omega) (by omega)]; exact hi,
    by rw [bytes_eq _ _ (by omega) (by omega)]; exact hc, ⟨n, n1, n2, fun k hk => ?_⟩, sd, ?_, ram, ?_, ?_⟩
  · rw [hm _ (off_at acpi_base k (by simp [acpi_base]; omega) (.inl (by decide)))]; exact hac k hk
  · rcases hsd with e | ⟨e, hb⟩
    · exact .inl e
    · exact .inr ⟨e, ccBlobOK_congr hb fun k hk => hm _ (off_at cc_page k (by simp [cc_page]; omega)
        (.inr (by simp [cc_page]; omega)))⟩
  · exact zeroPage_congr hz (fun k hk => hm _ (off_at zp k (by simp [zp]; omega) (.inr (by simp [zp]; omega))))
      fun j hj => hm _ (off_at kbuf j (by omega) (.inl (by omega)))
  · intro hL
    have := hram hL
    unfold RamValidated at this ⊢
    rw [hr]; exact this

theorem handedOver_off {s s1 s2 : St} (h : HandedOver s s1) (ht : s2.trace = s1.trace) (hr : s2.rmp = s1.rmp)
    (hm : ∀ x, ¬ InD x → s2.mem x = s1.mem x) (hs : s2.seen = s1.seen) : HandedOver s s2 := by
  obtain ⟨h1, ⟨t, e, hv⟩, ⟨l, el, hl⟩⟩ := h
  exact ⟨handsOver_off h1 ht hr hm, ⟨t, by rw [ht]; exact e, hv⟩, ⟨l, by rw [hs]; exact el, hl⟩⟩

/-! ## Runs -/

theorem prog_fits : romBase + prog.length < 2 ^ 32 := by
  have : prog.length = 23520 := by decide +kernel
  rw [this]; decide

theorem iruns_snoc {img : List Piece} {b : Nat} {m0 : MX} {t : IState} (r : IRuns img b m0 t) :
    ∀ {m m'}, t = .run m → MStep img b m m' → IRuns img b m0 (.run m') := by
  induction r with
  | refl => intro m m' e h; cases e; exact .step h .refl
  | stop => intro m m' e; cases e
  | step h1 _ ih => intro m m' e h; exact .step h1 (ih e h)
  | port hb hp hx _ ih => intro m m' e h; exact .port hb hp hx (ih e h)

/-- The kernel's entry is in its buffer, not in the ROM. -/
theorem entered_out {s : St} {p : MX} (h : Entered s p) : p.rip < romBase := by
  obtain ⟨e, hr, ⟨ssz, ksz, _, _, pre, ht, hk, _⟩, _⟩ := h
  have he : [Ev.handover e (p.reg 6)] = [Ev.handover (Snpfw.Gen.Rom.kbuf + (ssz + 0x200)) Snpfw.Gen.Rom.zp] :=
    (List.append_inj' (s₁ := p.st.trace) (s₂ := pre) ht (by simp only [List.length_singleton])).2
  simp only [List.cons.injEq, Ev.handover.injEq, and_true] at he
  rw [hr, he.1]
  simp only [Snpfw.Gen.Rom.kcap, UInt64.reduceToNat] at hk
  simp only [Snpfw.Gen.Rom.kbuf, UInt64.toNat_add, UInt64.reduceToNat]
  unfold romBase; omega

theorem prim_none_shared {p : PrimOp} (hr : p.routine = none) {a : List UInt64} {s s' : St} {v : UInt64}
    (h : p.run a s = .ok v s') : s'.shared = s.shared := by
  obtain ⟨s2, h2, rfl, -, e⟩ := prim_none (M := s.mem) hr h
  exact e

theorem mexec_shared {img : List Piece} {b next : Nat} {mi : MInstr} {m m' : MX} (h : MExec img b next mi m m') :
    m'.st.shared = m.st.shared := by
  cases h with
  | callSym _ hr _ hrun _ _ _ => exact prim_none_shared hr hrun
  | loadZx8 h => cases h; rfl
  | loadRdi h => rw [load64_eq] at h; cases h; rfl
  | store8Rdi h => cases h; rfl
  | storeRdi h => cases h; rfl
  | _ => rfl

/-- What is shared stays as the page tables made it. -/
theorem runs_shared {img : List Piece} {b : Nat} {m m' : MX} (h : Runs img b m m') : m'.st.shared = m.st.shared := by
  induction h with
  | refl => rfl
  | step h1 _ ih => obtain ⟨_, _, _, _, hx⟩ := h1; exact ih.trans (mexec_shared hx)

/-- The bytes touched by a step of a run from `m0` that touches only what it may are off the stack's pages. -/
theorem off_of {img : List Piece} {b : Nat} {m0 m m' : MX} (hr : Runs img b m0 m) (h1 : MStep img b m m')
    (ht : TouchesOK m0.st m'.st) : Off m.st m'.st := by
  intro l el a ha
  obtain ⟨⟨-, ⟨l0, e0⟩⟩, -⟩ := hr.ext
  obtain ⟨L, eL, hL⟩ := ht
  rw [el, ← e0, List.append_assoc] at eL
  have := List.append_cancel_left eL
  obtain ⟨-, hs, hg, -⟩ := hL a (by rw [← this]; exact List.mem_append_right _ ha)
  rintro (hx | hx)
  · exact hs (region_inS hx)
  · exact hg (region_ghcb hx)

/-- The program's entry, on the two-memory machine. -/
structure At (m0 : MX) : Prop where
  rip : m0.rip = romBase + codeAt RomCode.romCode (Program.code Linked.rom).length
  shared : ∀ x, m0.st.shared x = true → Boot.Region Snpfw.Gen.Rom.desc 4096 x ∨ Boot.Region Snpfw.Gen.Rom.bounce 0x10000 x ∨
    Boot.Region ghcb_page 4096 x

/-- **One step of the one-memory machine**, from a state that agrees with one the two-memory machine comes to from the
program's entry, with events, comes to a state that agrees with one it comes to. -/
theorem sim_step {m0 m : MX} (h0 : At m0) (i : IRuns prog romBase m0 (.run m)) {c c' : RX} (h : Sim c m)
    (st : RStep prog romBase c c') : ∃ m', MStep prog romBase m m' ∧ IRuns prog romBase m0 (.run m') ∧ Sim c' m' := by
  obtain ⟨mi, len, hb', hd, hx⟩ := st
  have hrip : c.rip = m.rip := by obtain ⟨M, rfl, -⟩ := h; rfl
  obtain ⟨m', hmx, hsim⟩ := sim_exec h hx
  have hstep : MStep prog romBase m m' := ⟨mi, len, hrip ▸ hb', hrip ▸ hd, hrip ▸ hmx⟩
  have i' := iruns_snoc i rfl hstep
  refine ⟨m', hstep, i', hsim ?_⟩
  obtain ⟨m1, r1, e1⟩ := i.runs
  have e : m1 = m := by
    rcases e1 with e | e <;> cases e
    rfl
  subst e
  have hb : romBase + (image RomCode.romCode).length < 2 ^ 64 := by
    have := prog_fits
    unfold prog at this; omega
  refine off_of r1 hstep ?_
  rcases rom_entry_events romBase hb m0 h0.shared h0.rip i' with ⟨p, hp, -, ip⟩ | ⟨hw, -⟩
  · have hout := entered_out hp
    cases ip with
    | refl => obtain ⟨_, -, -, -, ht⟩ := hp; exact ht
    | step h1 _ => exact absurd h1.inside.1 (Nat.not_le.mpr hout)
    | port hb' _ _ _ => exact absurd hb' (Nat.not_le.mpr hout)
  · obtain ⟨_, _, _, _, ht⟩ := hw; exact ht

/-- The one-memory state as a two-memory one: the stack's words are the memory's. -/
def _root_.Snpfw.Fwl.RX.mx (c : RX) : MX := ⟨c.rip, c.reg, c.zf, c.cf, rdW c.st.mem, c.st⟩

theorem sim_mx (c : RX) : Sim c c.mx := ⟨c.st.mem, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Where the one-memory machine can be, from the program's entry `c0`. -/
inductive RRuns (c0 : RX) : RX → Prop where
  | refl : RRuns c0 c0
  | step {c c'} : RRuns c0 c → RStep prog romBase c c' → RRuns c0 c'

/-- **One memory.**  Every state the one-memory machine comes to from the program's entry agrees with one the
two-memory machine, on which the program is proved, comes to from there, with events. -/
theorem one_memory {c0 c : RX} (h0 : At c0.mx) (r : RRuns c0 c) : ∃ m, IRuns prog romBase c0.mx (.run m) ∧ Sim c m := by
  induction r with
  | refl => exact ⟨_, .refl, sim_mx _⟩
  | step _ st ih =>
    obtain ⟨m, i, h⟩ := ih
    obtain ⟨m', -, i', h'⟩ := sim_step h0 i h st
    exact ⟨m', i', h'⟩

/-- **The stack's pages stay private**, so a read of the stack (`Priv`) sees the memory. -/
theorem stack_private {c0 c : RX} (h0 : At c0.mx) (r : RRuns c0 c) {a : UInt64} (ha : InStk a) : Priv c.st a := by
  obtain ⟨m, i, M, rfl, -⟩ := one_memory h0 r
  obtain ⟨m1, r1, e1⟩ := i.runs
  have e : m1 = m := by
    rcases e1 with e | e <;> cases e
    rfl
  subst e
  intro k hk
  show m1.st.shared _ = false
  rw [runs_shared r1]
  have hx : InS (a + UInt64.ofNat k) := by
    show _ ∧ _
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  have := region_inS hx
  exact private_of h0.shared _ (by apart) (by apart) (by apart)

/-- The kernel entered, as `Entered` says, by the one-memory machine. -/
def REntered (s0 : St) (c : RX) : Prop :=
  ∃ e : UInt64, c.rip = e.toNat ∧ HandedOver s0 { c.st with trace := c.st.trace ++ [.handover e (c.reg 6)] }

theorem entered_sim {s0 : St} {c : RX} {m : MX} (h : Sim c m) (he : Entered s0 m) : REntered s0 c := by
  obtain ⟨M, rfl, hM, -⟩ := h
  obtain ⟨e, hr, ho⟩ := he
  exact ⟨e, hr, handedOver_off ho rfl rfl hM rfl⟩

end Snpfw.Proofs.OneMemory
