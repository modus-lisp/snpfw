import Snpfw.Fwl.RomFile
import Snpfw.Proofs.Whole

/-!
# The file has every part where its machine runs it

`rom` (`Fwl/RomFile.lean`) is the list of bytes `fwlc --image` writes.  Mapped at 4 GB - 64 KB:

* `rom_length`: it is 65,536 bytes;
* `start_in`, `reset32_in`, `handlers_in`, `prog_in`, `footer_in`: each part's bytes are where the part's machine reads them;
* `names_ok`, `call_lands`, `jump_lands`: the addresses Lean fills in are the labels'.  A `call` of a primitive, read back by
  the decoder of the 64-bit machine (`decodeA`), goes to the label the model calls; the far jump has `fw_snp_entry`'s address;
* `env_ok`, `rom_is`: what the proofs about `rom/handlers.S` ask of the ROM (`Env.Ok`, `RomIs`), this file gives;
* `rom_qemu`: QEMU's parsers find in it what the footer says;
* `whole_rom`: `whole`, of a CPU that reads this file.
-/

namespace Snpfw.Proofs.RomFile
open Snpfw Snpfw.Fwl Snpfw.Fwl.RomFile Snpfw.Gen Snpfw.Fwl.Whole

set_option linter.deprecated false

/-! ## Parts in their places -/

theorem resolve_length : ∀ (l : List Piece) (a : Nat), (resolve a l).length = l.length
  | [], _ => rfl
  | _ :: l, a => by simp [resolve, resolve_length l]

theorem resolve_at : ∀ (l : List Piece) (a i : Nat), (resolve a l)[i]? = l[i]?.map (byteAt (a + i))
  | [], _, _ => by simp [resolve]
  | p :: l, a, 0 => by simp [resolve]
  | p :: l, a, i + 1 => by
    simp only [resolve, List.getElem?_cons_succ, resolve_at l]
    rw [show a + 1 + i = a + (i + 1) by omega]

/-- The parts follow one another, from `pos` on, and end at `e`. -/
def Placed (e : Nat) : Nat → List (Nat × Nat) → Prop
  | pos, [] => pos = e
  | pos, (a, n) :: r => pos ≤ a ∧ Placed e (a + n) r

instance instDec (e : Nat) : ∀ (l : List (Nat × Nat)) (pos : Nat), Decidable (Placed e pos l)
  | [], pos => inferInstanceAs (Decidable (pos = e))
  | (a, n) :: r, pos => @instDecidableAnd _ _ _ (instDec e r (a + n))

def lens (l : List (Nat × List UInt8)) : List (Nat × Nat) := l.map fun p => (p.1, p.2.length)

theorem placed_le {e : Nat} : ∀ {l : List (Nat × List UInt8)} {pos : Nat}, Placed e pos (lens l) → pos ≤ e
  | [], _, h => Nat.le_of_eq h
  | (a, b) :: r, _, ⟨h1, h2⟩ => by have := placed_le (l := r) h2; dsimp only at this; omega

theorem fill_length {e : Nat} : ∀ {l : List (Nat × List UInt8)} {pos : Nat}, Placed e pos (lens l) → (fill pos l).length = e - pos
  | [], _, h => by cases h; simp [fill]
  | (a, b) :: r, pos, ⟨h1, h2⟩ => by
    have := placed_le (l := r) h2
    simp only [fill, List.length_append, List.length_replicate, fill_length (l := r) h2]
    dsimp only at h1 this ⊢; omega

theorem fill_at {e : Nat} : ∀ {l : List (Nat × List UInt8)} {pos : Nat}, Placed e pos (lens l) → ∀ {a : Nat} {b : List UInt8}, (a, b) ∈ l →
    pos ≤ a ∧ ∀ i < b.length, (fill pos l)[a - pos + i]? = b[i]?
  | [], _, _, _, _, h => nomatch h
  | (a0, b0) :: r, pos, ⟨h1, h2⟩, a, b, h => by
    dsimp only at h1 h2
    rcases List.mem_cons.mp h with h | h
    · cases h
      refine ⟨h1, fun i hi => ?_⟩
      rw [fill, List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using hi)]
      simp
    · obtain ⟨g1, g2⟩ := fill_at (l := r) h2 h
      refine ⟨by omega, fun i hi => ?_⟩
      rw [fill, List.getElem?_append_right (by simp only [List.length_append, List.length_replicate]; omega), ← g2 i hi]
      congr 1
      simp only [List.length_append, List.length_replicate]; omega

theorem prog_length : prog.length = 23520 := by decide +kernel

theorem placed : Placed (2 ^ 32) romAddr (lens (parts "fw_rom_main")) := by
  have e : lens (parts "fw_rom_main") = [(romAddr, 23520), (Start.base, Start.code.length), (reset32At, reset32.length),
      (Handlers.base, Handlers.code.length), (romAddr + footerOff, footer.length), (Start.resetAt, Start.reset.length)] := by
    have := prog_length
    unfold prog at this
    simp only [lens, parts, List.map_cons, List.map_nil, resolve_length]
    rw [this]
  rw [e]; decide +kernel

/-- The file is 64 KB. -/
theorem rom_length : rom.length = 65536 := (fill_length placed).trans (by decide)

/-- A part's byte is in the file, at the part's address. -/
theorem part_in {a : Nat} {b : List UInt8} (h : (a, b) ∈ parts "fw_rom_main") {i : Nat} {x : UInt8} (hx : b[i]? = some x) :
    romByte (a + i) = x := by
  have hi : i < b.length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨h1, h2⟩ := fill_at placed h
  have e : a + i - romAddr = a - romAddr + i := by omega
  unfold romByte
  rw [List.getD_eq_getElem?_getD, e, show rom = fill romAddr (parts "fw_rom_main") from rfl, h2 i hi, hx]; rfl

theorem prog_in {k : Nat} {p : Piece} (h : prog[k]? = some p) : romByte (romBase + k) = byteAt (romBase + k) p :=
  part_in (a := romAddr) (b := resolve romAddr prog) (List.mem_cons_self ..) (by rw [resolve_at, h]; rfl)

theorem reset32_in {k : Nat} {p : Piece} (h : reset32[k]? = some p) : romByte (reset32At + k) = byteAt (reset32At + k) p :=
  part_in (b := resolve reset32At reset32) (by simp [parts]) (by rw [resolve_at, h]; rfl)

theorem handlers_in {k : Nat} {x : UInt8} (h : Handlers.code[k]? = some x) : romByte (Handlers.base + k) = x :=
  part_in (by simp [parts]) h

theorem footer_in {k : Nat} {x : UInt8} (h : footer[k]? = some x) : romByte (romAddr + footerOff + k) = x :=
  part_in (by simp [parts]) h

/-- What the 16- and 32-bit machine reads of the ROM. -/
theorem start_in {a : Nat} {x : UInt8} (h : Start.romAt a = some x) : romByte a = x := by
  unfold Start.romAt at h
  split at h
  · rename_i g
    have := part_in (a := Gen.Start.resetAt) (b := Gen.Start.reset) (by simp [parts]) h
    rwa [Nat.add_sub_cancel' g] at this
  · split at h
    · rename_i g
      have := part_in (a := Gen.Start.base) (b := Gen.Start.code) (by simp [parts]) h
      rwa [Nat.add_sub_cancel' g] at this
    · cases h

/-! ## The addresses filled in -/

/-- Every name a part has is a label of `rom/handlers.S`. -/
theorem names_ok : ∀ p ∈ prog ++ reset32, match p with
    | .byte _ => True
    | .rel s i => (Handlers.labels.lookup s).isSome = true ∧ i < 4
    | .abs s i => (Handlers.labels.lookup s).isSome = true ∧ i < 4 := by
  have h : ((prog ++ reset32).all fun p => match p with
    | .byte _ => true
    | .rel s i => (Handlers.labels.lookup s).isSome && decide (i < 4)
    | .abs s i => (Handlers.labels.lookup s).isSome && decide (i < 4)) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.mp h p hp
  cases p <;> simp_all

/-- The far jump out of `fw_reset32`: `EA`, the address of `fw_snp_entry`, the selector 0x10. -/
theorem jump_lands : labelAt "fw_snp_entry" = some (UInt64.ofNat (symAt "fw_snp_entry")) ∧
    (resolve (reset32At + 257) (reset32.drop 257)).take 7 = [0xEA] ++ le 4 (symAt "fw_snp_entry") ++ [0x10, 0] ∧
    symAt "fw_snp_entry" < 2 ^ 32 := by decide +kernel

/-- The labels are in the ROM. -/
theorem sym_range {s : String} (h : (Handlers.labels.lookup s).isSome = true) :
    labelAt s = some (UInt64.ofNat (symAt s)) ∧ romAddr ≤ symAt s ∧ symAt s < 2 ^ 32 := by
  have key : ∀ q ∈ Handlers.labels, q.2 < 0xC00 := by decide +kernel
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
  have hm : (s, o) ∈ Handlers.labels := by
    obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.mp ho
    rw [e]; simp
  have hl := key _ hm
  dsimp only at hl
  refine ⟨?_, ?_, ?_⟩
  · simp only [labelAt, symAt, ho, Option.map_some, Option.getD_some, Asm.codeBase, UInt64.ofNat_add]
  all_goals
    simp only [symAt, ho, Option.getD_some, romAddr, show Handlers.base = 0xFFFFF400 from rfl]; omega

theorem ite_ne' {α : Type} {c : Prop} [Decidable c] {a b v : α} (ha : a ≠ v) (hb : b ≠ v) : (if c then a else b) ≠ v := by
  split <;> assumption

theorem map_ne {o : Option Nat} {g : Nat → MInstr × Nat} {s : String} {n : Nat} (h : ∀ v, (g v).1 ≠ .callSym s) :
    o.map g ≠ some (.callSym s, n) := by
  cases o with
  | none => nofun
  | some v => exact fun e => h v (congrArg Prod.fst (Option.some.inj e))

theorem some_ne {m : MInstr} {k n : Nat} {s : String} (h : m ≠ .callSym s) : some (m, k) ≠ some (.callSym s, n) :=
  fun e => h (congrArg Prod.fst (Option.some.inj e))

theorem none_ne {α : Type} {v : α} : none ≠ some v := by intro e; cases e

/-- Each way a decoder ends but in a call of a name. -/
macro "no_call" : tactic => `(tactic| repeat' first
  | ((with_reducible refine some_ne ?_); intro e; cases e; done)
  | with_reducible exact none_ne
  | ((with_reducible refine map_ne ?_); intro _ e; cases e; done)
  | with_reducible refine ite_ne' ?_ ?_
  | split)

theorem rexW_noCall (h x : Nat) (l : List Piece) (s : String) (n : Nat) : decodeRexW h x l ≠ some (.callSym s, n) := by
  unfold decodeRexW
  split <;> (try dsimp only) <;> no_call

theorem d0F_noCall (h : Nat) (l : List Piece) (s : String) (n : Nat) : decode0F h l ≠ some (.callSym s, n) := by
  unfold decode0F
  split <;> (try dsimp only) <;> no_call

theorem call_dec (pc : UInt64) (l : List Nat) : Asm.decodeA pc (0xE8 :: l) =
    (Asm.le32 l).map fun v => (.call (pc + UInt64.ofNat 5 + Asm.sx32 v), 5) := rfl

/-- The only bytes read as a call of a name. -/
theorem callSym_pieces {h : Nat} {l : List Piece} {s : String} {n : Nat} (e : decode h l = some (.callSym s, n)) :
    ∃ r, l = .byte 0xE8 :: .rel s 0 :: .rel s 1 :: .rel s 2 :: .rel s 3 :: r := by
  cases l with
  | nil => cases e
  | cons p r =>
  cases p with
  | rel => cases e
  | abs => cases e
  | byte b0 =>
  by_cases hb : b0 = 0xE8
  · subst hb
    change (match r with
      | .rel s 0 :: .rel s1 1 :: .rel s2 2 :: .rel s3 3 :: _ =>
        if s1 = s ∧ s2 = s ∧ s3 = s then some (MInstr.callSym s, 5) else none
      | _ => (rd32 r).map fun v => (.call (h + 5 + sextI v), 5)) = _ at e
    split at e
    · split at e
      · rename_i hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        cases e
        exact ⟨_, rfl⟩
      · cases e
    · exact absurd e (map_ne fun _ => nofun)
  · refine absurd e ?_
    have hb : ¬ b0.toNat = 0xE8 := fun h => hb (UInt8.toNat_inj.mp h)
    unfold decode
    dsimp only
    refine ite_ne' (some_ne (by intro e; cases e)) ?_
    rw [if_neg hb]
    repeat' first
      | with_reducible exact rexW_noCall _ _ _ _ _
      | with_reducible exact d0F_noCall _ _ _ _
      | ((with_reducible refine some_ne ?_); intro e; cases e; done)
      | with_reducible exact none_ne
      | ((with_reducible refine map_ne ?_); intro _ e; cases e; done)
      | with_reducible refine ite_ne' ?_ ?_
      | split

/-- A displacement between two addresses of the ROM, filled in and read back. -/
theorem rel_back {t a : Nat} (h1 : romAddr ≤ t) (h2 : t < 2 ^ 32) (h3 : romAddr ≤ a) (h4 : a + 5 < 2 ^ 32) :
    ∃ b0 b1 b2 b3 : UInt8, Fwl.le32 ((t : Int) - ((a + 5 : Nat) : Int)) = [b0, b1, b2, b3] ∧ ∀ r : List Nat,
      (Asm.le32 (b0.toNat :: b1.toNat :: b2.toNat :: b3.toNat :: r)).map
        (fun v => UInt64.ofNat a + UInt64.ofNat 5 + Asm.sx32 v) = some (UInt64.ofNat t) := by
  unfold romAddr at h1 h3
  obtain ⟨v, hv⟩ : ∃ v, v = (((t : Int) - ((a + 5 : Nat) : Int)) % 2 ^ 32).toNat := ⟨_, rfl⟩
  have hv' : v < 2 ^ 32 := by omega
  refine ⟨UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v / 256 / 256 % 256), UInt8.ofNat (v / 256 / 256 / 256 % 256), ?_, fun r => ?_⟩
  · unfold Fwl.le32; rw [← hv]; rfl
  · have m : ∀ x, (UInt8.ofNat (x % 256)).toNat = x % 256 := fun x => by rw [UInt8.toNat_ofNat']; omega
    simp only [Asm.le32, m, Option.map_some, Option.some.injEq]
    have e : v % 256 + 256 * (v / 256 % 256) + 65536 * (v / 256 / 256 % 256) + 16777216 * (v / 256 / 256 / 256 % 256) = v := by omega
    rw [e]
    apply UInt64.toNat_inj.mp
    unfold Asm.sx32
    split <;> simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] <;> omega

/-- The ROM's bytes from `a` on, as the 64-bit machine's decoder takes them. -/
def romFrom (a n : Nat) : List Nat := (List.range n).map fun i => (romByte (a + i)).toNat

/-- **A call of a primitive goes to the primitive**: where the program's machine reads a call of the name `s`, the CPU reads, in
the file, a `call` to the label `s` of `rom/handlers.S`. -/
theorem call_lands {k n : Nat} {s : String} (h : decode (romBase + k) (prog.drop k) = some (.callSym s, n)) :
    ∃ t, labelAt s = some t ∧ ∀ r, Asm.decodeA (UInt64.ofNat (romBase + k)) (romFrom (romBase + k) 5 ++ r) = some (.call t, 5) := by
  obtain ⟨r, e⟩ := callSym_pieces h
  have g : ∀ i, prog[k + i]? = (prog.drop k)[i]? := fun i => by rw [List.getElem?_drop]
  rw [e] at g
  have hk : k + 4 < prog.length := (List.getElem?_eq_some_iff.mp (g 4)).1
  rw [prog_length] at hk
  have hs := (names_ok (.rel s 0) (List.mem_append_left _ (List.mem_of_getElem? (g 1)))).1
  obtain ⟨hl, h1, h2⟩ := sym_range hs
  obtain ⟨b0, b1, b2, b3, hb, hd⟩ := rel_back (a := romBase + k) h1 h2 (Nat.le_add_right _ _) (by unfold romBase; omega)
  refine ⟨_, hl, fun r => ?_⟩
  have y : ∀ i < 4, romByte (romBase + k + (i + 1)) = [b0, b1, b2, b3].getD i 0 := fun i hi => by
    have q : prog[k + (i + 1)]? = some (.rel s i) := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> exact g _
    have := prog_in q
    rw [Nat.add_assoc, this, byteAt, show romBase + (k + (i + 1)) - i + 4 = romBase + k + 5 by omega, hb]
  have y0 : romByte (romBase + k + 0) = 0xE8 := prog_in (g 0)
  have f : romFrom (romBase + k) 5 ++ r = 0xE8 :: b0.toNat :: b1.toNat :: b2.toNat :: b3.toNat :: r := by
    simp only [romFrom, List.range, List.range.loop, List.map_cons, List.map_nil, y0, y 0 (by decide), y 1 (by decide), y 2 (by decide), y 3 (by decide)]
    rfl
  rw [f]
  have hd := hd r
  simp only [Option.map_eq_some_iff] at hd
  obtain ⟨v, hv, hd⟩ := hd
  rw [call_dec, hv]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Asm.I.call.injEq, and_true]
  exact hd

/-! ## What the proofs ask of the ROM -/

/-- The CPU reads the file at 4 GB - 64 KB. -/
def Reads (E : Asm.Env) : Prop := ∀ x : UInt64, romAddr ≤ x.toNat → x.toNat < 2 ^ 32 → E.rom x = romByte x.toNat

theorem env_ok {E : Asm.Env} (h : Reads E) (snp : E.status &&& 4 = 4) : E.Ok := by
  refine ⟨fun x b hb => ?_, snp⟩
  unfold Asm.codeByte at hb
  split at hb
  · rename_i hx
    have hx : Handlers.base ≤ x.toNat := by rw [UInt64.le_iff_toNat_le] at hx; exact hx
    simp only [Asm.codeNat, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    have hi := (List.getElem?_eq_some_iff.mp hy).1
    have hlen : Handlers.code.length = 2340 := by decide +kernel
    have := handlers_in hy
    rw [Nat.add_sub_cancel' hx] at this
    unfold Handlers.base at hx hi
    rw [h x (by unfold romAddr; omega) (by omega), this]
    apply UInt64.toNat_inj.mp
    have := y.toNat_lt
    simp only [Function.comp_apply, UInt8.toNat_toUInt64, UInt64.toNat_ofNat']
    omega
  · cases hb

theorem rom_is {E : Asm.Env} (h : Reads E) : Asm.RomIs E prog romBase := fun k x hx => by
  have hk := (List.getElem?_eq_some_iff.mp hx).1
  rw [prog_length] at hk
  have e : (UInt64.ofNat (romBase + k)).toNat = romBase + k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by unfold romBase; omega)]
  rw [h _ (by rw [e]; exact Nat.le_add_right _ _) (by rw [e]; unfold romBase; omega), e, prog_in hx]; rfl

/-- **QEMU's view of the file.** -/
theorem rom_qemu : Spec.OvmfTable.hashArea (rom.getD · 0) 0x10000 = some (0x12000, 0x1000) ∧
    Spec.OvmfTable.sevMeta (rom.getD · 0) 0x10000 = some snpPages ∧
    Spec.OvmfTable.resetAddr (rom.getD · 0) 0x10000 = some apParkAddr :=
  footer_qemu _ fun i hi => by
    have hi : i < footer.length := by rw [footer_length]; exact hi
    have := footer_in (List.getElem?_eq_getElem hi)
    unfold romByte at this
    rw [show romAddr + footerOff + i - romAddr = footerOff + i by omega] at this
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- The 64-bit machine of a CPU under SEV-SNP that reads this file. -/
theorem env_snp {H : Hw} (hr : Reads H.E) (hs : H.E.status = H.cpu.status) (h7 : H.cpu.status.toUInt32 &&& 7 = 7) :
    H.E.Ok := by
  refine env_ok hr ?_
  rw [hs]
  have h := congrArg (fun x : UInt32 => x &&& 4) h7
  simp only [UInt32.and_assoc, show (7 : UInt32) &&& 4 = 4 from rfl] at h
  have e : H.cpu.status.toUInt32 &&& 4 = (H.cpu.status &&& 4).toUInt32 := by
    rw [UInt64.toUInt32_and]; rfl
  rw [e] at h
  have h1 := congrArg UInt32.toNat h
  apply UInt64.toNat_inj.mp
  have h2 : (H.cpu.status &&& 4).toNat ≤ 4 := by rw [UInt64.toNat_and]; exact Nat.and_le_right
  rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)] at h1
  exact h1

/-- **From the reset vector to the kernel**, of a CPU that reads this file (`Whole.whole`). -/
theorem whole_rom {H : Hw} (hr : Reads H.E) (hs : H.E.status = H.cpu.status) (h7 : H.cpu.status.toUInt32 &&& 7 = 7) {s : Start.S} (h0 : Start.Reset s)
    (hc : ∀ M, Snp32.snpMask s.mem = some M → M.toNat * 4294967296 = 2 ^ H.cpos) (cr3 cr4 : UInt32) (efer : UInt64) {w : W}
    (r : Run H (.low s cr3 cr4 efer) w) :
    (Whole.InKernel H (.low s cr3 cr4 efer) s.mem w ∨ Whole.InRom H (.low s cr3 cr4 efer) s.mem w) ∧ RomKept.RomKept s.mem w :=
  Whole.whole (env_snp hr hs h7) (rom_is hr) h7 h0 hc cr3 cr4 efer r

end Snpfw.Proofs.RomFile
