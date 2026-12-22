import Snpfw.Proofs.Outcome
import Snpfw.Linked
import Snpfw.Fwl.Encode
import Snpfw.Fwl.Cut

/-!
# The ROM's code, not only its definition

`rom_main_outcome` is about `Gen.Rom.rom_main`, the Lean definition.  `Linked.Rom_rom_main_code`
says the linked x86 of `fw_rom_main` (the code `fwlc --rom` prints and `rom/build.sh` puts in
the ROM) does what that definition says.  Together: every run of the ROM's code from
`fw_rom_main`, as the entry calls it, on every path the x86 model allows, either returns
having handed over a verified kernel, initrd and command line with a correct zero page, or
halts at the call of `fw_prim_fail` with one of the codes 1, 2 or 4 to 10, having not handed over.

Assumed beyond the proofs: the x86 model (`Fwl/X64.lean`, docs/compiler.md), and
the entry (`entryCode`, after the procedures, which `fw_reset32` jumps to) calls
`fw_rom_main` with RSP = 0x80000 - 8, so 1424 bytes of stack are there: `rom_entry_code_outcome`.
-/

namespace Snpfw.Proofs.RomCode
open Snpfw Snpfw.Fwl Snpfw.Linked Snpfw.Proofs.Rom Snpfw.Proofs.Once Snpfw.Proofs.Boot Snpfw.Gen.Rom

/-- The stack `fw_rom_main` needs, in bytes. -/
theorem rom_main_stack :
    8 * (2 + frameSize Deep.Rom.rom_main.params Deep.Rom.rom_main.body + Deep.Rom.rom_main.body.need)
      = 1424 := by decide +kernel

/-- **Statements 1, 2, 4 and 5, for the ROM's code.** -/
theorem rom_main_code_outcome [AddrMap] (ham : AddrMap.Ok (Program.code rom).length) (x0 : X)
    (hsh : ∀ x, x0.st.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x)
    (hpc : x0.pc = addrOf (layout rom 0) "fw_rom_main")
    (hR : Room 178 (x0.reg .rsp)) (htop : (x0.reg .rsp).toNat + 8 ≤ 0x80000) :
    Reaches (Program.code rom).toArray (fun z =>
      (∃ v s', rom_main x0.st = .ok v s' ∧ z.st = s' ∧ z.pc = AddrMap.dec (x0.stk (x0.reg .rsp)) ∧
        HandedOver x0.st s' ∧ HandLast x0.st s' ∧ z.reg .rsp = x0.reg .rsp + 8) ∨
      (∃ c, Halted (Program.code rom).toArray c z.st z ∧ c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10] : List UInt64) ∧
        ∃ t, z.st.trace = x0.st.trace ++ t ∧ NoHand t ∧ ValidatesOnce t ∧ TouchesOK x0.st z.st)) x0 := by
  have h := Rom_rom_main_code ham x0 hpc (by
    have e : 2 + frameSize Deep.Rom.rom_main.params Deep.Rom.rom_main.body + Deep.Rom.rom_main.body.need = 178 := by
      have := rom_main_stack; omega
    rw [e]; exact hR) htop
    (fun t ht => absurd ht (by simp [Deep.Rom.rom_main])) (fun t ht => absurd ht (by simp [Deep.Rom.rom_main]))
  refine h.mono fun z hz => ?_
  rcases rom_main_outcome x0.st hsh with ⟨v, s', e, hv⟩ | ⟨c, s', e, hc, hq⟩
  · rw [e] at hz
    exact .inl ⟨v, s', e, hz.2.1, hz.1, hv, rom_main_ok_last _ _ _ e, hz.2.2.2.2.1⟩
  · rw [e] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    exact .inr ⟨c, ⟨h1, h2, rfl, h4⟩, hc, by rw [h3]; exact hq⟩


/-- Runs of `c` are runs of `c ++ d`: they only fetch from `c`. -/
theorem Reaches.append [AddrMap] {c d : List Instr} {P : X → Prop} {x : X} (h : Reaches c.toArray P x) :
    Reaches (c ++ d).toArray P x := by
  induction h with
  | done hp => exact .done hp
  | @step x hex _ ih =>
    obtain ⟨y0, i, hc, h0⟩ := hex
    have hlt : x.pc < c.length := by
      have := (Array.getElem?_eq_some_iff.mp hc).1; simpa using this
    have e : (c ++ d).toArray[x.pc]? = c.toArray[x.pc]? := by
      simp only [List.getElem?_toArray]; exact List.getElem?_append_left hlt
    refine .step ⟨y0, i, by rw [e]; exact hc, h0⟩ fun y ⟨i', hc', hy⟩ => ih y ⟨i', by rw [← e]; exact hc', hy⟩

/-- The ROM's code: the procedures, then the entry calling `fw_rom_main`. -/
abbrev romCode : List Instr := Program.romCode rom "fw_rom_main"

theorem romCode_at (k : Nat) :
    romCode.toArray[(Program.code rom).length + k]? =
      (entryCode (addrOf (layout rom 0) "fw_rom_main"))[k]? := by
  simp only [List.getElem?_toArray, romCode, Program.romCode]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- **Statements 1, 2, 4 and 5, from the ROM's entry.**  Every run of the ROM's code from
`fw_entry` (any registers, any stack), on every path the x86 model allows, ends at a call of
`fw_prim_fail`: having handed over a verified kernel, initrd and command line with a correct
zero page (a real handover does not return; the model's does), or with one of the codes 1, 2 or 4 to 10
in RDI, having not handed over. -/
theorem rom_entry_code_outcome [AddrMap] (ham : AddrMap.Ok romCode.length) (x0 : X)
    (hsh : ∀ x, x0.st.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x)
    (hpc : x0.pc = (Program.code rom).length) :
    Reaches romCode.toArray (fun z => romCode.toArray[z.pc]? = some .callFail ∧ InStk (z.reg .rsp - 8) ∧
      ((HandedOver x0.st z.st ∧ HandLast x0.st z.st) ∨
        (z.reg .rdi ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10] : List UInt64) ∧
          ∃ t, z.st.trace = x0.st.trace ++ t ∧ NoHand t ∧ ValidatesOnce t ∧ TouchesOK x0.st z.st))) x0 := by
  have hlen : romCode.length = (Program.code rom).length + 4 := by
    simp [romCode, Program.romCode, entryCode]
  have ham' : AddrMap.Ok (Program.code rom).length := fun t ht => ham t (by omega)
  refine r_movImm (d := .rsp) (n := 0x80000) (by rw [hpc, ← Nat.add_zero (List.length _), romCode_at]; rfl) ?_
  refine r_callProc (t := addrOf (layout rom 0) "fw_rom_main") (by rw [hpc, romCode_at]; rfl)
    (by simp only [upd, ↓reduceIte]; decide) ?_
  have hR : Room 178 ((upd (upd x0.reg .rsp 0x80000) .rsp (upd x0.reg .rsp 0x80000 .rsp - 8)) .rsp) := by
    simp only [upd, ↓reduceIte]; decide
  have h := rom_main_code_outcome ham'
    { x0 with pc := addrOf (layout rom 0) "fw_rom_main",
              reg := upd (upd x0.reg .rsp 0x80000) .rsp (upd x0.reg .rsp 0x80000 .rsp - 8),
              stk := updS x0.stk (upd x0.reg .rsp 0x80000 .rsp - 8) (AddrMap.ra (x0.pc + 1 + 1)) }
    hsh rfl hR (by simp only [upd, ↓reduceIte]; decide)
  refine (Reaches.append (d := entryCode (addrOf (layout rom 0) "fw_rom_main")) h).trans fun z hz => ?_
  rcases hz with ⟨v, s', e, hs, hzpc, hv, hl, hzsp⟩ | ⟨c, ⟨hc, hrdi, hst, hsp⟩, hcm, t, ht, hn⟩
  · simp only [upd, updS, ↓reduceIte, hpc] at hzpc
    rw [ham _ (by omega)] at hzpc
    have e2 : (Program.code rom).length + 1 + 1 = (Program.code rom).length + 2 := by omega
    have e3 : (Program.code rom).length + 1 + 1 + 1 = (Program.code rom).length + 3 := by omega
    refine r_mov (d := .rdi) (s := .rax) ?_ (.done ⟨?_, ?_, .inl ?_⟩)
    · rw [hzpc, e2]; exact romCode_at 2
    · show romCode.toArray[z.pc + 1]? = _
      rw [hzpc, e3, romCode_at]; rfl
    · simp only [upd, reduceCtorEq, ↓reduceIte, hzsp]; decide
    · show HandedOver x0.st z.st ∧ HandLast x0.st z.st
      rw [hs]; exact ⟨hv, hl⟩
  · have hlt : z.pc < (Program.code rom).length := by
      have := (Array.getElem?_eq_some_iff.mp hc).1; simpa using this
    refine .done ⟨?_, hsp, .inr ⟨by rw [hrdi]; exact hcm, t, by rw [hst]; exact ht, by rw [hst]; exact hn⟩⟩
    simp only [List.getElem?_toArray, romCode, Program.romCode] at hc ⊢
    rw [List.getElem?_append_left hlt]; exact hc

/-- At a `call fw_prim_handover` whose hand-over, of the entry in RDI and the zero page in
RSI, is verified: the trace with that hand-over added, and the memory as it is, are what
`HandedOver` asks of the firmware's run from `s0`. -/
def HandsOverAt (s0 : St) (z : X) : Prop :=
  HandedOver s0 { z.st with trace := z.st.trace ++ [.handover (z.reg .rdi) (z.reg .rsi)] }

theorem quiet_last {pre t t' : List Ev} {a b : UInt64} {tr : List Ev}
    (h1 : tr = pre ++ t ++ [Ev.handover a b]) (h2 : tr = pre ++ t') (hn : NoHand t') : False := by
  rw [h1, List.append_assoc] at h2
  have := List.append_cancel_left h2
  exact hn _ (by rw [← this]; simp) a b rfl

/-- **Statements 1, 2, 4 and 5, from the ROM's entry, with a hand-over that does not return.**
Every run of the ROM's code from `fw_entry`, cut at its first `call fw_prim_handover` (which
does not return), on every path the x86 model allows, ends either at that call, handing over
a verified kernel, initrd and command line with a correct zero page, or at the call of
`fw_prim_fail` with one of the codes 1, 2 or 4 to 10 in RDI, having not handed over. -/
theorem rom_entry_code_cut [AddrMap] (ham : AddrMap.Ok romCode.length) (x0 : X)
    (hsh : ∀ x, x0.st.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x)
    (hpc : x0.pc = (Program.code rom).length) :
    ReachesH romCode.toArray (fun z =>
      (romCode.toArray[z.pc]? = some .callFail ∧ InStk (z.reg .rsp - 8) ∧ z.reg .rdi ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10] : List UInt64) ∧
        ∃ t, z.st.trace = x0.st.trace ++ t ∧ NoHand t ∧ ValidatesOnce t ∧ TouchesOK x0.st z.st) ∨
      (AtHand romCode.toArray z ∧ InStk (z.reg .rsp - 8) ∧ HandsOverAt x0.st z)) x0 := by
  refine ((rom_entry_code_outcome ham x0 hsh hpc).cut x0.st (Ext.refl _)
    ⟨[], by simp, fun _ h => nomatch h⟩).mono fun z ⟨he, hq, hz⟩ => ?_
  obtain ⟨t1, ht1, hn1⟩ := hq
  rcases hz with ⟨hc, hsp, ⟨-, t, a, b, ht, -⟩ | hs⟩ | ⟨ha, hr⟩
  · exact (quiet_last ht ht1 hn1).elim
  · exact .inl ⟨hc, hsp, hs⟩
  · refine .inr ⟨ha, ?_⟩
    cases hr with
    | done hp => rw [AtHand] at ha; rw [ha] at hp; cases hp.1
    | step hex hall =>
      obtain ⟨y, i, hc, hy⟩ := hex
      rw [AtHand] at ha
      rw [ha] at hc; cases hc
      have hall' := hall y ⟨_, ha, hy⟩
      cases hy with
      | callPrim h8 hrun _ _ _ =>
        refine ⟨room_sub8 h8, ?_⟩
        simp only [PrimOp.run, Prim.handover, argRegs, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, bind, EStateM.bind, pure, EStateM.pure] at hrun
        cases hrun
        obtain ⟨f, ⟨-, -, hfp⟩, ⟨t2, ht2, hm2⟩, hs2⟩ := hall'.ext.exists
        simp only at ht2 hm2 hs2
        rcases hfp with ⟨hv, t, a, b, ht, hn⟩ | ⟨-, t', ht', hn'⟩
        · rcases List.eq_nil_or_concat t2 with h0 | ⟨t3, l, rfl⟩
          · subst h0
            exact hv.congr (by rw [ht2]; simp) (hm2 rfl).1.symm (hm2 rfl).2.symm
              (hv.2.2.before (s1 := { z.st with trace := _ }) he.2 hs2)
          · exfalso
            have e : x0.st.trace ++ (t ++ [Ev.handover a b]) =
                x0.st.trace ++ ((t1 ++ Ev.handover (z.reg .rdi) (z.reg .rsi) :: t3) ++ [l]) := by
              rw [← List.append_assoc, ← ht, ht2, ht1]; simp
            have h' := (List.append_inj' (List.append_cancel_left e) rfl).1
            exact hn _ (by rw [h']; simp) (z.reg .rdi) (z.reg .rsi) rfl
        · exfalso
          have e : x0.st.trace ++ t' = x0.st.trace ++ (t1 ++ Ev.handover (z.reg .rdi) (z.reg .rsi) :: t2) := by
            rw [← ht', ht2, ht1]; simp
          exact hn'.1 _ (by rw [List.append_cancel_left e]; simp) (z.reg .rdi) (z.reg .rsi) rfl

end Snpfw.Proofs.RomCode
