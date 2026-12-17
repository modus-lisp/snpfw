import Snpfw.Proofs.Rom
import Snpfw.Proofs.RomTouch

/-!
# The ROM's outcome

`rom_main_outcome` puts the statements about `rom-main` together: `rom_main_handover` and
`rom_main_stops` (Rom), `rom_main_once` (Once) and `rom_main_touches` (RomTouch).
-/

namespace Snpfw.Proofs.Rom
open Snpfw Snpfw.Gen.Rom Snpfw.Proofs.Boot Snpfw.Proofs.Once

/-- `HandsOverVerified`, having PVALIDATEd no page twice and touched only what it may. -/
def HandedOver (s s' : St) : Prop := HandsOverVerified s s' ∧ ValidatedOnce s s' ∧ TouchesOK s s'

theorem HandedOver.congr {s s1 s2 : St} (h : HandedOver s s1)
    (ht : s2.trace = s1.trace) (hm : s2.mem = s1.mem) (hr : s2.rmp = s1.rmp)
    (hs : TouchesOK s s2) : HandedOver s s2 :=
  ⟨h.1.congr ht hm hr, by unfold ValidatedOnce; rw [ht]; exact h.2.1, hs⟩

/-- **Statements 1, 2, 4 (the zero page) and 5, for the ROM.**  Every run of `rom-main`, whatever
the host does, either hands over a verified kernel, initrd and command line with a correct zero
page, or stops with one of the codes 1, 2 or 4 to 10 (which `rom/prims.S` prints before it
halts), having not handed over.  Either way it has PVALIDATEd no page twice, and none that the
launch validated or that is shared (`ValidatesOnce`), and every byte it loaded or stored was one
it may touch (`TouchesOK`).
There is no third outcome: `M` has two, and every loop is counted. -/
theorem rom_main_outcome (s : St)
    (hsh : ∀ x, s.shared x = true → Region desc 4096 x ∨ Region bounce 0x10000 x ∨ Region ghcb_page 4096 x) :
    (∃ v s', rom_main s = .ok v s' ∧ HandedOver s s') ∨
    (∃ c s', rom_main s = .error c s' ∧ c ∈ ([1, 2, 4, 5, 6, 7, 8, 9, 10] : List UInt64) ∧
      ∃ t, s'.trace = s.trace ++ t ∧ NoHand t ∧ ValidatesOnce t ∧ TouchesOK s s') := by
  obtain ⟨t, ht, ho⟩ := rom_main_once s
  have hto := rom_main_touches s hsh
  cases h : rom_main s with
  | ok v s' =>
    rw [h] at ht hto
    exact .inl ⟨v, s', rfl, rom_main_handover s hsh h, ⟨t, ht, ho⟩, hto⟩
  | error c s' =>
    rw [h] at ht hto
    obtain ⟨t', ht', hn⟩ := rom_main_stop_quiet s c s' h
    cases List.append_cancel_left (ht'.symm.trans ht)
    exact .inr ⟨c, s', rfl, rom_main_stops s c s' h, t, ht, hn, ho, hto⟩

end Snpfw.Proofs.Rom
