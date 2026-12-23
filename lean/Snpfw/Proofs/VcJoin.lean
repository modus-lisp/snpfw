import Snpfw.Fwl.Whole
import Snpfw.Proofs.OneMemory

/-!
# An event in the program: into the handlers and back

`Fwl/Whole.lean` runs `rom/handlers.S`'s bytes for an event in the compiled program (`W.vc`).  Here: whatever the event, and
whatever further events come while they run, the CPU stays in the handlers for ever, or returns to the program once, and then
the program's state is the one after a port instruction (`RStep`), nothing else changed (`VcInv`: `start`, `asm`, `event`, `resume`).
From `event_ok` and `live_event` (`Proofs/EventStep.lean`).
-/

namespace Snpfw.Proofs.Whole
open Snpfw Snpfw.Fwl Snpfw.Fwl.Whole Snpfw.Gen Snpfw.Proofs.OneMemory

theorem runs_trans {E : Asm.Env} {a b c : Asm.A} (h : Asm.Runs E a b) (r : Asm.Runs E b c) : Asm.Runs E a c := by
  induction r with
  | refl => exact h
  | step _ e ih => exact .step ih e
  | event v err hv _ e ih => exact .event v err hv ih e

theorem gone_next {E : Asm.Env} {a a1 : Asm.A} (h : Asm.Gone E a) (r : Asm.Runs E a a1) : Asm.Gone E a1 := fun a' r' => by
  obtain ⟨s, f⟩ := h a' (runs_trans r r')
  exact ⟨fun x hx => (s x hx).trans ((h a1 r).1 x hx).symm, f⟩

/-- The CPU at `a` in the handlers, for the program at `c`: on the way to a state `a2`, nothing but the handlers' stack page
changed since `a0`; and there, in the handlers for good, or out of them, the program's state then being one step on. -/
def VcInv (E : Asm.Env) (c : RX) (a0 a : Asm.A) : Prop :=
  ∃ a2, Asm.StepsP (vcE E c a0) (fun x => Asm.Same a0 x ∧ Asm.Live x) a a2 ∧ Asm.Same a0 a2 ∧
    (Asm.Gone (vcE E c a0) a2 ∨ (Asm.fetch a2.rip = none ∧ RStep prog romBase c (back romBase prog c a2)))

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
theorem fetch_prog {r : Nat} (h : r < romBase + prog.length + 2) : Asm.fetch (UInt64.ofNat r) = none := by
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

theorem VcInv.asm {E : Asm.Env} {c : RX} {a0 a a' : Asm.A} (h : VcInv E c a0 a) (e : Asm.stepA (vcE E c a0) a = some a') :
    VcInv E c a0 a' := by
  obtain ⟨a2, st, sm, g⟩ := h
  cases st with
  | refl =>
    rcases g with g | ⟨g, -⟩
    · have r := Asm.Runs.step (.refl _) e
      exact ⟨a', .refl _, sm.trans (g a' r).1, .inl (gone_next g r)⟩
    · simp only [Asm.stepA, g] at e; cases e
  | step _ e1 st => rw [e] at e1; cases e1; exact ⟨a2, st, sm, g⟩

/-- **An event in the handlers**: the CPU stays in them. -/
theorem VcInv.event {E : Asm.Env} (ok : E.Ok) {c : RX} {a0 a a' : Asm.A} (hpt : (a0.cell 0x1000 >>> 32) &&& 0xFFFFF ≠ 0)
    (h : VcInv E c a0 a) (hf : ∃ i k, Asm.fetch a.rip = some (i, k)) {v : Nat} (hv : v < 32) {err : Option UInt64}
    (e : Asm.deliver (vcE E c a0) a v err = some a') : VcInv E c a0 a' := by
  obtain ⟨a2, st, sm, g⟩ := h
  cases st with
  | refl =>
    rcases g with g | ⟨g, -⟩
    · have r := Asm.Runs.event v err hv (.refl _) e
      exact ⟨a', .refl _, sm.trans (g a' r).1, .inl (gone_next g r)⟩
    · obtain ⟨_, _, hf⟩ := hf; rw [g] at hf; cases hf
  | step hl _ _ =>
    obtain ⟨y, e1, a3, st, s3, g⟩ := Asm.live_event (vcE_ok ok c a0) (by rw [hl.1 0x1000 (by decide)]; exact hpt) hl.2 hv err
    rw [e] at e1; cases e1
    exact ⟨a3, st.mono fun x hx => ⟨hl.1.trans hx.1, hx.2⟩, hl.1.trans s3, .inl g⟩

/-- **Out of the handlers**: the program is one step on. -/
theorem VcInv.resume {E : Asm.Env} {c : RX} {a0 a : Asm.A} (h : VcInv E c a0 a) (hf : Asm.fetch a.rip = none) :
    RStep prog romBase c (back romBase prog c a) := by
  obtain ⟨a2, st, sm, g⟩ := h
  cases st with
  | refl =>
    rcases g with g | ⟨-, g⟩
    · obtain ⟨-, ⟨_, _, h⟩, -⟩ := g a (.refl _); rw [hf] at h; cases h
    · exact g
  | step hl _ _ => obtain ⟨-, _, _, h, -⟩ := hl; rw [hf] at h; cases h

theorem VcInv.same {E : Asm.Env} {c : RX} {a0 a : Asm.A} (h : VcInv E c a0 a) : Asm.Same a0 a := by
  obtain ⟨a2, st, sm, g⟩ := h
  cases st with
  | refl => exact sm
  | step hl _ _ => exact hl.1

/-- In the handlers, or back at the program's next instruction. -/
theorem VcInv.code {E : Asm.Env} {c : RX} {a0 a : Asm.A} (h : VcInv E c a0 a) :
    (∃ i k, Asm.fetch a.rip = some (i, k)) ∨ RStep prog romBase c (back romBase prog c a) := by
  cases hf : Asm.fetch a.rip with
  | some p => exact .inl ⟨p.1, p.2, rfl⟩
  | none => exact .inr (h.resume hf)

end Snpfw.Proofs.Whole
