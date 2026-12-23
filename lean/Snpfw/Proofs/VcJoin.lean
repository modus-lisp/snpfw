import Snpfw.Fwl.Whole
import Snpfw.Proofs.OneMemory
import Snpfw.Proofs.PrimCalls
import Snpfw.Proofs.CallSym

/-!
# Out of the program into `rom/handlers.S`, and back

`Fwl/Whole.lean` runs `rom/handlers.S`'s bytes for an event in the compiled program (`W.vc`), and for its calls of the two
primitives (`W.call`).  Here: whatever the event, and whatever further events come while those bytes run, the CPU stays in the
handlers for ever, or returns to the program once, and then the program's state is one the program's machine steps to
(`RStep`: the port instruction, the call), nothing else changed (`Path`).  From `event_ok`, `live_event`
(`Proofs/EventStep.lean`), `call_vmgexit` and `call_pvalidate` (`Proofs/PrimCalls.lean`).
-/

namespace Snpfw.Proofs.Whole
open Snpfw Snpfw.Fwl Snpfw.Fwl.Whole Snpfw.Gen Snpfw.Proofs.OneMemory Snpfw.Proofs.Events

set_option linter.deprecated false

theorem runs_trans {E : Asm.Env} {a b c : Asm.A} (h : Asm.Runs E a b) (r : Asm.Runs E b c) : Asm.Runs E a c := by
  induction r with
  | refl => exact h
  | step _ e ih => exact .step ih e
  | event v err hv _ e ih => exact .event v err hv ih e

theorem gone_next {E : Asm.Env} {a a1 : Asm.A} (h : Asm.Gone E a) (r : Asm.Runs E a a1) : Asm.Gone E a1 := fun a' r' => by
  obtain ⟨s, f⟩ := h a' (runs_trans r r')
  exact ⟨fun x hx => (s x hx).trans ((h a1 r).1 x hx).symm, f⟩

/-- The CPU at `a` in `rom/handlers.S`, for the program: on the way to a state `a2`, `K` true all along; and there, in the
handlers for good, or out of them, with `T`. -/
def Path (E : Asm.Env) (K T : Asm.A → Prop) (a : Asm.A) : Prop :=
  ∃ a2, Asm.StepsP E (fun x => K x ∧ Asm.Live x) a a2 ∧ K a2 ∧ (Asm.Gone E a2 ∨ (Asm.fetch a2.rip = none ∧ T a2))

section
variable {E : Asm.Env} {K T : Asm.A → Prop} {a : Asm.A} (h : Path E K T a)
include h

theorem Path.asm (hK : ∀ x y, K x → Asm.Same x y → K y) {a' : Asm.A} (e : Asm.stepA E a = some a') : Path E K T a' := by
  obtain ⟨a2, st, k, g⟩ := h
  cases st with
  | refl =>
    rcases g with g | ⟨g, -⟩
    · have r := Asm.Runs.step (.refl _) e
      exact ⟨a', .refl _, hK _ _ k (g a' r).1, .inl (gone_next g r)⟩
    · simp only [Asm.stepA, g] at e; cases e
  | step _ e1 st => rw [e] at e1; cases e1; exact ⟨a2, st, k, g⟩

/-- **An event in the handlers**: the CPU stays in them. -/
theorem Path.event (ok : E.Ok) (hK : ∀ x y, K x → Asm.Same x y → K y) (hpt : ∀ x, K x → (x.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0)
    (hf : ∃ i k, Asm.fetch a.rip = some (i, k)) {v : Nat} (hv : v < 32) {err : Option UInt64} {a' : Asm.A}
    (e : Asm.deliver E a v err = some a') : Path E K T a' := by
  obtain ⟨a2, st, k, g⟩ := h
  cases st with
  | refl =>
    rcases g with g | ⟨g, -⟩
    · have r := Asm.Runs.event v err hv (.refl _) e
      exact ⟨a', .refl _, hK _ _ k (g a' r).1, .inl (gone_next g r)⟩
    · obtain ⟨_, _, hf⟩ := hf; rw [g] at hf; cases hf
  | step hl _ _ =>
    obtain ⟨y, e1, a3, st, s3, g⟩ := Asm.live_event ok (hpt _ hl.1) hl.2 hv err
    rw [e] at e1; cases e1
    exact ⟨a3, st.mono fun x hx => ⟨hK _ _ hl.1 hx.1, hx.2⟩, hK _ _ hl.1 s3, .inl g⟩

/-- **Out of the handlers.** -/
theorem Path.out (hf : Asm.fetch a.rip = none) : T a := by
  obtain ⟨a2, st, -, g⟩ := h
  cases st with
  | refl =>
    rcases g with g | ⟨-, g⟩
    · obtain ⟨-, ⟨_, _, h⟩, -⟩ := g a (.refl _); rw [hf] at h; cases h
    · exact g
  | step hl _ _ => obtain ⟨-, _, _, h, -⟩ := hl; rw [hf] at h; cases h

theorem Path.kept : K a := by
  obtain ⟨a2, st, k, -⟩ := h
  cases st with
  | refl => exact k
  | step hl _ _ => exact hl.1

/-- In the handlers, or out of them. -/
theorem Path.code : (∃ i k, Asm.fetch a.rip = some (i, k)) ∨ T a := by
  cases hf : Asm.fetch a.rip with
  | some p => exact .inl ⟨p.1, p.2, rfl⟩
  | none => exact .inr (h.out hf)

end

/-- In the handlers after an event in the program at `c`. -/
abbrev VcInv (E : Asm.Env) (c : RX) (a0 a : Asm.A) : Prop :=
  Path (vcE E c a0) (Asm.Same a0) (fun x => RStep prog romBase c (back romBase prog c x)) a

/-- In the primitive `s` the program calls at `c`. -/
abbrev CallInv (E : Asm.Env) (s : String) (c : RX) (a0 a : Asm.A) : Prop :=
  Path (callE s E c a0) (Asm.KeptC a0) (fun x => RStep prog romBase c (callBack s c x)) a

theorem vcE_ok {E : Asm.Env} (ok : E.Ok) (c : RX) (a0 : Asm.A) : (vcE E c a0).Ok := ⟨ok.rom, ok.snp⟩

/-- Nothing but the handlers' stack page changed: no other byte did. -/
theorem same_byte {a a' : Asm.A} (h : Asm.Same a a') {x : UInt64} (hx : ¬ HandlerByte x) : byteOf a'.cell x = byteOf a.cell x := by
  unfold byteOf
  rw [h]
  cases hk : Asm.okCell (x - x % 8) with
  | false => rfl
  | true =>
    obtain ⟨h1, h2, -⟩ := (Asm.okCell_iff _).mp hk
    have e8 : (x % 8).toNat = x.toNat % 8 := UInt64.toNat_mod _ _
    have e : (x - x % 8).toNat = x.toNat - x.toNat % 8 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e8]; omega), e8]
    rw [UInt64.le_iff_toNat_le, e] at h1
    rw [UInt64.lt_iff_toNat_lt, e] at h2
    simp only [UInt64.reduceToNat] at h1 h2
    exact absurd (.inl ⟨by omega, by omega⟩) hx

theorem portAt_len {l : List Piece} {mi : MInstr} {len : Nat} (h : portAt l = some (mi, len)) : len = 1 ∨ len = 2 := by
  unfold portAt at h
  split at h
  · (repeat' split at h) <;> first | (cases h; done) | (cases h; exact .inl rfl) | (cases h; exact .inr rfl)
  · cases h

/-- The program lies below the handlers. -/
theorem fetch_prog {r : Nat} (h : r < romBase + prog.length + 16) : Asm.fetch (UInt64.ofNat r) = none := by
  have hl : prog.length = 23520 := by decide +kernel
  unfold romBase at h
  rw [hl] at h
  unfold Asm.fetch
  rw [if_neg]
  rintro ⟨h1, -⟩
  have e1 : Asm.codeBase.toNat = 0xfffff400 := by decide
  rw [UInt64.le_iff_toNat_le, e1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem back_reg {f g h : Nat → UInt64} (h1 : ∀ q < 16, f q = h q) (h2 : ∀ q, ¬ q < 16 → g q = h q) :
    (fun q => if q < 16 then f q else g q) = h := by
  funext q
  split
  · rename_i hq; exact h1 q hq
  · rename_i hq; exact h2 q hq

theorem back_out {img : List Piece} {b : Nat} {c : RX} {a : Asm.A} {w len r : Nat}
    (hp : portAt (img.drop (c.rip - b)) = some (.outP w, len)) (hr : a.rip.toNat = r) (hg : ∀ q < 16, a.reg q = c.reg q)
    (hz : a.zf = c.zf) (hc : a.cf = c.cf) : back b img c a =
      ⟨r, c.reg, c.zf, c.cf, { c.st with mem := backMem c a, trace := c.st.trace ++ [.ioOut (UInt64.ofNat w) (c.reg 2 &&& 0xFFFF) (c.reg 0 &&& portMask w)] }⟩ := by
  unfold back backSt
  rw [hp, hr, hz, hc, back_reg hg fun _ _ => rfl]

theorem back_in {img : List Piece} {b : Nat} {c : RX} {a : Asm.A} {w len r : Nat} {v : UInt64}
    (hp : portAt (img.drop (c.rip - b)) = some (.inP w, len)) (hr : a.rip.toNat = r) (hg : ∀ q < 16, a.reg q = updN c.reg 0 v q)
    (hz : a.zf = c.zf) (hc : a.cf = c.cf) : back b img c a =
      ⟨r, updN c.reg 0 v, c.zf, c.cf, { c.st with mem := backMem c a, nexit := c.st.nexit + 1, trace := c.st.trace ++ [.ioIn (UInt64.ofNat w) (c.reg 2 &&& 0xFFFF)] }⟩ := by
  unfold back backSt
  rw [hp, hr, hz, hc, back_reg hg fun q hq => (by unfold updN; rw [if_neg (by omega)])]

/-- **An event in the program**: into the handlers, and there for good, or back with the program one step on.  After the #VC
of a port instruction it is for good only when the host did not do the access. -/
theorem vc_event {E : Asm.Env} (ok : E.Ok) (hr : Asm.RomIs E prog romBase) {c : RX} {a0 : Asm.A} (V : View c a0)
    (hpt : (a0.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) (h0 : romBase ≤ c.rip) (h1 : c.rip < romBase + prog.length)
    (hd : ∃ mi len, decode c.rip (prog.drop (c.rip - romBase)) = some (mi, len)) {v : Nat} (hv : v < 32) (err : Option UInt64) :
    ∃ a1, Asm.deliver (vcE E c a0) a0 v err = some a1 ∧
      ∃ a2, Asm.StepsP (vcE E c a0) (fun x => Asm.Same a0 x ∧ Asm.Live x) a1 a2 ∧ Asm.Same a0 a2 ∧
        ((Asm.Gone (vcE E c a0) a2 ∧ (v = 29 → err = some 0x7B → ∀ i w len,
            portAt (prog.drop (c.rip - romBase)) = some (if i then .inP w else .outP w, len) → ¬ Asm.Served (vcE E c a0) a0 i)) ∨
         (Asm.fetch a2.rip = none ∧ RStep prog romBase c (back romBase prog c a2))) := by
  have fits := prog_fits
  have s : Asm.Sees ⟨c.rip, c.reg, c.zf, c.cf, a0.cell, c.st⟩ a0 := ⟨V.rip, V.reg, V.zf, V.cf, fun _ _ => rfl⟩
  obtain ⟨y, e, g⟩ := Asm.event_ok (vcE_ok ok c a0) (img := prog) (b := romBase) hr s hpt h0 h0
    (show c.rip < _ by omega) hd hv err
  refine ⟨y, e, ?_⟩
  rcases g with ⟨⟨a2, st, sm, g⟩, hs⟩ | ⟨-, -, i, w, len, a2, hp, st, sm, -, g⟩
  · exact ⟨a2, st, sm, .inl ⟨g, hs⟩⟩
  · obtain ⟨m', hx, s'⟩ := g (by simp only [vcE, ite_true])
    have hlen := portAt_len hp
    have hmem : ∀ x, ¬ HandlerByte x → backMem c a2 x = c.st.mem x := fun x hx => by
      unfold backMem
      split
      · rename_i hl; rw [same_byte sm hx, V.mem x hl]
      · rfl
    have hrip : m'.rip = c.rip + len := by cases i <;> (cases hx; rfl)
    have r2 : a2.rip = UInt64.ofNat (c.rip + len) := by rw [s'.rip, hrip]
    have r2n : a2.rip.toNat = c.rip + len := by rw [r2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine ⟨a2, st, sm, .inr ⟨by rw [r2]; exact fetch_prog (by omega), _, len, h0, portAt_decode hp _, ?_⟩⟩
    cases i with
    | false => cases hx; rw [back_out hp r2n s'.reg s'.zf s'.cf]; exact .outP hmem
    | true => cases hx; rw [back_in hp r2n s'.reg s'.zf s'.cf]; exact .inP hmem

theorem VcInv.start {E : Asm.Env} (ok : E.Ok) (hr : Asm.RomIs E prog romBase) {c : RX} {a0 a1 : Asm.A} (V : View c a0)
    (hpt : (a0.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) (h0 : romBase ≤ c.rip) (h1 : c.rip < romBase + prog.length)
    (hd : ∃ mi len, decode c.rip (prog.drop (c.rip - romBase)) = some (mi, len)) {v : Nat} (hv : v < 32) {err : Option UInt64}
    (h : Asm.deliver (vcE E c a0) a0 v err = some a1) : VcInv E c a0 a1 := by
  obtain ⟨y, e, a2, st, sm, g⟩ := vc_event ok hr V hpt h0 h1 hd hv err
  rw [h] at e; cases e
  exact ⟨a2, st, sm, g.imp And.left id⟩

/-! ## The calls of the two primitives -/

theorem callE_ok {E : Asm.Env} (ok : E.Ok) (s : String) (c : RX) (a0 : Asm.A) : (callE s E c a0).Ok := ⟨ok.rom, ok.snp⟩

theorem keptC_same {a x y : Asm.A} (h : Asm.KeptC a x) (h' : Asm.Same x y) : Asm.KeptC a y := fun z hz hy =>
  (h' z hz).trans (h z hz hy)

theorem keptC_pml4 {a x : Asm.A} (h : Asm.KeptC a x) : x.cell 0x1000 = a.cell 0x1000 := h _ (by decide) (.inr (by decide))

/-- During a call no byte changed but the stack's below RSP and the handlers'. -/
theorem keptC_byte {a a' : Asm.A} (h : Asm.KeptC a a') (hs : (a.reg 4).toNat % 8 = 0) {x : UInt64}
    (hx : ¬ (0x70000 ≤ x.toNat ∧ x.toNat < 0x71000)) (hy : (a.reg 4).toNat ≤ x.toNat ∨ x.toNat < 0x71000) :
    byteOf a'.cell x = byteOf a.cell x := by
  have e8 : (x % 8).toNat = x.toNat % 8 := UInt64.toNat_mod _ _
  have e : (x - x % 8).toNat = x.toNat - x.toNat % 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e8]; omega), e8]
  unfold byteOf
  rw [h]
  · cases hk : Asm.okCell (x - x % 8) with
    | false => rfl
    | true =>
      obtain ⟨h1, h2, -⟩ := (Asm.okCell_iff _).mp hk
      rw [UInt64.le_iff_toNat_le, e] at h1
      rw [UInt64.lt_iff_toNat_lt, e] at h2
      simp only [UInt64.reduceToNat] at h1 h2
      exact absurd ⟨by omega, by omega⟩ hx
  · rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, e]
    simp only [UInt64.reduceToNat]
    omega

/-- The `call`, on the handlers' machine. -/
theorem exec_call {E : Asm.Env} {a : Asm.A} (hs : Asm.StackOk (a.reg 4 - 8)) {k next p : Nat} (hn : a.rip + UInt64.ofNat k = UInt64.ofNat next) :
    Asm.execA E a k (.call (Asm.codeBase + UInt64.ofNat p)) = some (Asm.called a next p) := by
  obtain ⟨h1, h2, h3⟩ := hs
  rw [UInt64.le_iff_toNat_le] at h2; rw [UInt64.lt_iff_toNat_lt] at h3
  simp only [UInt64.reduceToNat] at h2 h3
  have n1 : ¬ ((a.reg 4 - 8) % 8 ≠ 0 ∨ Asm.inRom (a.reg 4 - 8)) := by
    rintro (h | h)
    · exact h h1
    · simp only [Asm.inRom, UInt64.le_iff_toNat_le, UInt64.reduceToNat] at h; omega
  have n2 : ¬ Asm.inGhcb (a.reg 4 - 8) := by
    simp only [Asm.inGhcb, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; omega
  simp only [Asm.execA, Asm.push, Asm.wr, n1, n2, if_false, Option.map_some, hn]
  rfl

/-- What the model's machine does at the call, the program's does, with what the primitive left. -/
theorem call_back {img : List Piece} {b next : Nat} {s : String} {c : RX} {a0 a : Asm.A} {m' : MX} (V : View c a0)
    (hs : s = "fw_prim_vmgexit_msr" ∨ s = "fw_prim_pvalidate") (k : Asm.KeptC a0 a) (hn : a.rip.toNat = next)
    (hx : MExec img b next (.callSym s) ⟨c.rip, c.reg, c.zf, c.cf, a0.cell, c.st⟩ m') (S : Asm.Sees m' a) :
    RExec img b next (.callSym s) c (callBack s c a) := by
  cases hx with
  | @callSym _ _ p v s' reg' stk' zf cf hsym hr hroom hrun hcs hv hk =>
    have room : Room 1 (c.reg 4) := hroom
    have hmem : s'.mem = c.st.mem := by obtain ⟨_, -, e, -, -⟩ := prim_none (M := c.st.mem) hr hrun; rw [e]
    have hst : callSt s c = s' := by
      unfold callSt
      cases p <;> simp only [PrimOp.routine, reduceCtorEq] at hr
      · have e : s = "fw_prim_vmgexit_msr" := hsym.symm
        have hrun : Prim.vmgexitMsr (c.reg 7) c.st = _ := hrun
        rw [if_pos e, hrun]
      · have e : ¬ s = "fw_prim_vmgexit_msr" := by rw [← hsym]; decide
        have hrun : Prim.pvalidate (c.reg 7) (c.reg 6) (c.reg 2) c.st = _ := hrun
        rw [if_neg e, hrun]
    have hreg : ∀ q < 16, (if q < 16 then a.reg q else c.reg q) = reg' q := fun q hq => by rw [if_pos hq]; exact S.reg q hq
    unfold callBack
    rw [hst, hn]
    refine .callSym hsym hr room hrun (fun r h => ?_) (fun h => ?_) fun x hx => ?_
    · exact (hreg _ (by cases r <;> decide)).trans (hcs r h)
    · exact (hreg 0 (by decide)).trans (hv h)
    · rw [hmem]
      unfold backMem
      split
      · rename_i hl
        obtain ⟨r1, r2, r3⟩ := room
        rw [← V.mem x hl]
        exact keptC_byte k (by rw [V.reg 4 (by decide)]; omega) (by omega) (by rw [V.reg 4 (by decide)]; omega)
      · rfl

theorem low_bit (x : UInt64) (b : Bool) : (((x &&& 0xFFFFFFFFFFFFFFFE) ||| (if b then 1 else 0)) &&& 1 = 1) ↔ b = true := by
  have e : (x &&& 0xFFFFFFFFFFFFFFFE) &&& 1 = 0 := by
    rw [UInt64.and_assoc, show (0xFFFFFFFFFFFFFFFE : UInt64) &&& 1 = 0 from rfl, UInt64.and_zero]
  have d : ∀ y z : UInt64, (y ||| z) &&& 1 = (y &&& 1) ||| (z &&& 1) := fun y z => by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or, Bool.and_or_distrib_right]
  rw [d, e]
  cases b <;> decide

theorem label_msr : labelAt "fw_prim_vmgexit_msr" = some (Asm.codeBase + UInt64.ofNat Handlers.fw_prim_vmgexit_msr) := by decide +kernel
theorem label_pv : labelAt "fw_prim_pvalidate" = some (Asm.codeBase + UInt64.ofNat Handlers.fw_prim_pvalidate) := by decide +kernel

/-- **The program's call of a primitive**: into it, and back, the program one step on. -/
theorem call_ok {E : Asm.Env} (ok : E.Ok) {c : RX} {a0 : Asm.A} (V : View c a0)
    (hpt : (a0.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) (h0 : romBase ≤ c.rip) (h1 : c.rip < romBase + prog.length)
    {s : String} {len : Nat} (hd : decode c.rip (prog.drop (c.rip - romBase)) = some (.callSym s, len))
    (hc : Room 1 (c.reg 4) ∧ (s = "fw_prim_vmgexit_msr" ∨ s = "fw_prim_pvalidate" ∧ c.reg 6 = 0 ∧ c.reg 2 = 1)) :
    ∃ t a1 a2, labelAt s = some t ∧ Asm.execA (callE s E c a0) a0 len (.call t) = some a1 ∧
      Asm.StepsP (callE s E c a0) (fun x => Asm.KeptC a0 x ∧ Asm.Live x) a1 a2 ∧ Asm.KeptC a0 a2 ∧
      Asm.fetch a2.rip = none ∧ RStep prog romBase c (callBack s c a2) := by
  have fits := prog_fits
  have hlen : len = 5 := by
    obtain ⟨r, e⟩ := RomFile.callSym_pieces hd
    rw [e] at hd
    simp only [decode] at hd
    simpa using (congrArg (fun o => (o.map Prod.snd).getD 0) hd).symm
  have S : Asm.Sees ⟨c.rip, c.reg, c.zf, c.cf, a0.cell, c.st⟩ a0 := ⟨V.rip, V.reg, V.zf, V.cf, fun _ _ => rfl⟩
  obtain ⟨room, hc⟩ := hc
  have hs : Asm.StackOk (a0.reg 4 - 8) := by rw [V.reg 4 (by decide)]; exact Asm.stack_ok room
  have hn : a0.rip + UInt64.ofNat len = UInt64.ofNat (c.rip + len) := by rw [V.rip, ← UInt64.ofNat_add]
  have snp : Asm.Snp (callE s E c a0) a0 := ⟨hpt, ok.snp⟩
  have fin : ∀ {m' : MX} {a2 : Asm.A}, s = "fw_prim_vmgexit_msr" ∨ s = "fw_prim_pvalidate" → Asm.KeptC a0 a2 →
      MExec prog romBase (c.rip + len) (.callSym s) ⟨c.rip, c.reg, c.zf, c.cf, a0.cell, c.st⟩ m' → Asm.Sees m' a2 →
      Asm.fetch a2.rip = none ∧ RStep prog romBase c (callBack s c a2) := fun {m' a2} hs k hx S' => by
    have hrip : m'.rip = c.rip + len := by cases hx; rfl
    have r2 : a2.rip = UInt64.ofNat (c.rip + len) := by rw [S'.rip, hrip]
    exact ⟨by rw [r2]; exact fetch_prog (by omega), _, len, h0, hd,
      call_back V hs k (by rw [r2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]) hx S'⟩
  rcases hc with rfl | ⟨rfl, h6, h2⟩
  · obtain ⟨a2, st, k, g, f⟩ := Asm.call_vmgexit (E := callE "fw_prim_vmgexit_msr" E c a0) S room prog romBase (c.rip + len)
    obtain ⟨m', hx, S'⟩ := f (by
      rcases g with ⟨-, -, g⟩ | ⟨g, -⟩
      · rw [g]; simp only [callE, if_true]
      · exact absurd snp g)
    exact ⟨_, _, a2, label_msr, exec_call hs hn, st, k, fin (.inl rfl) k hx S'⟩
  · have ne : ¬ "fw_prim_pvalidate" = "fw_prim_vmgexit_msr" := by decide
    obtain ⟨a2, st, k, -, m', hx, S'⟩ := Asm.call_pvalidate (E := callE "fw_prim_pvalidate" E c a0) S room prog romBase (c.rip + len) h6 h2
      (fun _ => by
        have e0 : (callE "fw_prim_pvalidate" E c a0).any a0.n = if c.reg 7 &&& 0xFFF = 0 then 0 else 1 := by
          simp only [callE, ne, if_false, if_true]
        have e1 : (callE "fw_prim_pvalidate" E c a0).any (a0.n + 1) =
            (E.any (a0.n + 1) &&& 0xFFFFFFFFFFFFFFFE) ||| (if c.st.rmp (c.reg 7) then 1 else 0) := by
          simp only [callE, ne, if_false, if_true, show ¬ a0.n + 1 = a0.n by omega]
        refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
        · rw [e0, if_neg h]; rfl
        · rw [e0, if_pos h]; rfl
        · rw [e1]; exact low_bit _ _)
      (fun h => absurd snp h)
    exact ⟨_, _, a2, label_pv, exec_call hs hn, st, k, fin (.inr rfl) k hx S'⟩

theorem CallInv.start {E : Asm.Env} (ok : E.Ok) {c : RX} {a0 a1 : Asm.A} (V : View c a0)
    (hpt : (a0.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0) (h0 : romBase ≤ c.rip) (h1 : c.rip < romBase + prog.length)
    {s : String} {len : Nat} (hd : decode c.rip (prog.drop (c.rip - romBase)) = some (.callSym s, len))
    (hc : Room 1 (c.reg 4) ∧ (s = "fw_prim_vmgexit_msr" ∨ s = "fw_prim_pvalidate" ∧ c.reg 6 = 0 ∧ c.reg 2 = 1))
    {t : UInt64} (hl : labelAt s = some t) (h : Asm.execA (callE s E c a0) a0 len (.call t) = some a1) : CallInv E s c a0 a1 := by
  obtain ⟨t', a1', a2, hl', e, st, k, g⟩ := call_ok ok V hpt h0 h1 hd hc
  rw [hl] at hl'; cases hl'
  rw [h] at e; cases e
  exact ⟨a2, st, k, .inr g⟩

end Snpfw.Proofs.Whole
