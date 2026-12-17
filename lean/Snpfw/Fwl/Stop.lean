import Snpfw.Fwl.Prims

/-!
# `fw_prim_fail` prints the stop and halts

`failRoutine` (in `Fwl/Encode.lean`) is the stop: entered with the code in RDI, it writes
`snpfw: stop 0x`, the code's 16 hex digits (high first) and a newline to COM1, one `out` per
byte, then halts.  `routine_fail`: every run of the machine through its bytes reaches its
`hlt` with exactly those port writes added to the trace and nothing else in the firmware
state changed.
-/

namespace Snpfw.Fwl

set_option linter.deprecated false

/-- A byte to COM1. -/
def comEv (v : UInt64) : Ev := .ioOut 1 0x3f8 v

/-- The hex digit of `n < 16`, as `rom.fw`'s `hexdigit`. -/
def hexc (n : UInt64) : UInt64 := if n < 10 then n + 48 else n + 87

/-- What a stop with code `c` writes to COM1. -/
def stopMsg (c : UInt64) : List Ev :=
  ("snpfw: stop 0x".toList.map fun ch => comEv (UInt64.ofNat ch.toNat)) ++
  ((List.range 16).map fun i => comEv (hexc ((c >>> UInt64.ofNat (60 - 4 * i)) &&& 15))) ++
  [comEv 10]

/-- Inside the routine at `A`, `k` bytes in: the code in RDI, COM1 in DX, `T` written. -/
def SInv (A k : Nat) (c : UInt64) (s0 : St) (T : List Ev) (m : MX) : Prop :=
  m.rip = A + k ∧ m.reg 7 = c ∧ m.reg 2 = 0x3f8 ∧ m.st = { s0 with trace := s0.trace ++ T }

theorem bytes_drop (R : List UInt8) (rest : List Piece) (k : Nat) (hk : k ≤ R.length) :
    (bytes R ++ rest).drop k = bytes (R.drop k) ++ rest := by
  rw [List.drop_append_of_le_length (by simp [bytes]; exact hk)]; simp [bytes, List.map_drop]

theorem low_byte (r : UInt64) (v : Nat) (hv : v < 256) :
    ((r &&& 0xFFFFFFFFFFFFFF00) ||| UInt64.ofNat v) &&& 0xFF = UInt64.ofNat v := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : v < 2 ^ 64),
    show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.or_mod_two_pow, Nat.and_mod_two_pow, show (0xFFFFFFFFFFFFFF00 : UInt64).toNat % 2 ^ 8 = 0 from rfl,
    Nat.and_zero, Nat.zero_or, Nat.mod_eq_of_lt (by omega : v < 2 ^ 8)]

theorem st_append (s0 : St) (T : List Ev) (e : Ev) :
    { ({ s0 with trace := s0.trace ++ T } : St) with
      trace := ({ s0 with trace := s0.trace ++ T } : St).trace ++ [e] } =
    { s0 with trace := s0.trace ++ (T ++ [e]) } := by
  simp [List.append_assoc]

/-- One character: `mov al, ch; out dx, al`. -/
theorem char_step {img rest : List Piece} {b A k : Nat} {c : UInt64} {s0 : St} {T : List Ev}
    {P : MX → Prop} {m : MX} {ch : UInt8} {R' : List UInt8} (hb : b ≤ A)
    (himg : img.drop (A - b) = bytes failRoutine ++ rest) (hk : k + 3 ≤ failRoutine.length)
    (hR : failRoutine.drop k = 0xB0 :: ch :: 0xEE :: R') (hI : SInv A k c s0 T m)
    (h : ∀ m', SInv A (k + 3) c s0 (T ++ [comEv (UInt64.ofNat ch.toNat)]) m' → MReaches img b P m') :
    MReaches img b P m := by
  obtain ⟨hrip, h7, h2, hst⟩ := hI
  have at_ := drop_at hb himg
  have d0 : img.drop (A + k - b) = bytes (0xB0 :: ch :: 0xEE :: R') ++ rest := by
    rw [at_ _ k rfl, bytes_drop _ _ _ (by omega), hR]
  refine MReaches.at (r := A + k) (len := 2) (mi := .movAlImm ch.toNat) hrip (by omega)
    (by rw [d0]; simp [decode, bytes]) ⟨_, .movAlImm⟩ fun m1 h1 => ?_
  cases h1
  have d1 : img.drop (A + k + 2 - b) = bytes (0xEE :: R') ++ rest := by
    rw [at_ _ (k + 2) (by omega), bytes_drop _ _ _ (by omega), show k + 2 = k + 1 + 1 by omega,
      ← List.drop_drop, ← List.drop_drop, hR]; rfl
  refine MReaches.at (r := A + k + 2) (len := 1) (mi := .outP 1) rfl (by omega)
    (by rw [d1]; simp [decode, bytes]) ⟨_, .outP⟩ fun m2 h2' => ?_
  cases h2'
  refine h _ ⟨by simp only; omega, by simp [updN, h7], by simp [updN, h2], ?_⟩
  simp only
  rw [hst, st_append]
  congr 3
  simp only [comEv, updN, if_true, show (2 : Nat) ≠ 0 by decide, if_false, h2, portMask]
  rw [Nat.mod_eq_of_lt ch.toNat_lt, low_byte _ _ ch.toNat_lt]
  rfl


theorem dig_lo : ∀ k : Fin 16, (UInt64.ofNat k.val &&& 0xFF) < UInt64.ofNat 10 →
    (((UInt64.ofNat k.val &&& 0xFFFFFFFFFFFFFF00) ||| ((UInt64.ofNat k.val + UInt64.ofNat 48) &&& 0xFF))
      &&& 0xFF) = hexc (UInt64.ofNat k.val) := by decide

theorem dig_hi : ∀ k : Fin 16, ¬ (UInt64.ofNat k.val &&& 0xFF) < UInt64.ofNat 10 →
    ((((((UInt64.ofNat k.val &&& 0xFFFFFFFFFFFFFF00) ||| ((UInt64.ofNat k.val + UInt64.ofNat 39) &&& 0xFF))
      &&& 0xFFFFFFFFFFFFFF00) |||
      ((((UInt64.ofNat k.val &&& 0xFFFFFFFFFFFFFF00) ||| ((UInt64.ofNat k.val + UInt64.ofNat 39) &&& 0xFF))
        + UInt64.ofNat 48) &&& 0xFF)) &&& 0xFF) = hexc (UInt64.ofNat k.val)) := by decide

theorem nib (x : UInt64) : (x &&& sext8 15) &&& 0xFFFFFFFF = x &&& 15 := by
  rw [show sext8 15 = 15 from rfl, UInt64.and_assoc]; rfl

theorem nib_lt (x : UInt64) : (x &&& 15).toNat < 16 := by
  rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)

set_option maxRecDepth 20000 in
theorem failRoutine_length : failRoutine.length = 358 := rfl

/-- One hex digit: `mov rax, rdi; shr rax, sh; and eax, 15; cmp al, 10; jb 1f; add al, 39;
1: add al, 48; out dx, al`. -/
theorem digit_step {img rest : List Piece} {b A k : Nat} {c : UInt64} {s0 : St} {T : List Ev}
    {P : MX → Prop} {m : MX} {sh : Nat} {R' : List UInt8} (hb : b ≤ A) (hA : A + 358 ≤ 2 ^ 64)
    (himg : img.drop (A - b) = bytes failRoutine ++ rest) (hk : k + 19 ≤ failRoutine.length)
    (hsh : sh < 64)
    (hR : failRoutine.drop k = [0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, UInt8.ofNat sh, 0x83, 0xE0, 0x0F,
      0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE] ++ R') (hI : SInv A k c s0 T m)
    (h : ∀ m', SInv A (k + 19) c s0 (T ++ [comEv (hexc ((c >>> UInt64.ofNat sh) &&& 15))]) m' →
      MReaches img b P m') :
    MReaches img b P m := by
  obtain ⟨hrip, h7, h2, hst⟩ := hI
  have hk' := hk
  rw [failRoutine_length] at hk'
  have at_ := drop_at hb himg
  have dk : ∀ j, j ≤ 19 → img.drop (A + k + j - b) =
      bytes (([0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE8, UInt8.ofNat sh, 0x83, 0xE0, 0x0F,
      0x3C, 0x0A, 0x72, 0x02, 0x04, 0x27, 0x04, 0x30, 0xEE] ++ R').drop j) ++ rest := by
    intro j hj
    rw [at_ _ (k + j) (by omega), bytes_drop _ _ _ (by omega), ← List.drop_drop, hR]
  have hshn : (UInt8.ofNat sh).toNat = sh := by
    simp only [UInt8.toNat_ofNat']; omega
  refine MReaches.at (r := A + k) (len := 3) (mi := .movRR 0 7) hrip (by omega)
    (by rw [show A + k = A + k + 0 from rfl, dk 0 (by omega)]; simp [decode, decodeRexW, bytes]) ⟨_, .movRR⟩ fun m1 h1 => ?_
  cases h1
  refine MReaches.at (r := A + k + 3) (len := 4) (mi := .shrImm 0 sh) rfl (by omega)
    (by rw [dk 3 (by omega)]; simp [decode, decodeRexW, bytes, hshn]) ⟨_, .shrImm (zf := false) (cf := false)⟩
    fun m2 h2' => ?_
  cases h2'
  refine MReaches.at (r := A + k + 3 + 4) (len := 3) (mi := .andEaxImm8 (sext8 15)) rfl (by omega)
    (by rw [show A + k + 3 + 4 = A + k + 7 by omega, dk 7 (by omega)]; simp [decode, bytes, isByte])
    ⟨_, .andEaxImm8 (zf := false) (cf := false)⟩ fun m3 h3 => ?_
  cases h3
  refine MReaches.at (r := A + k + 3 + 4 + 3) (len := 2) (mi := .cmpAlImm 10) rfl (by omega)
    (by rw [show A + k + 3 + 4 + 3 = A + k + 10 by omega, dk 10 (by omega)]; simp [decode, bytes])
    ⟨_, .cmpAlImm⟩ fun m4 h4 => ?_
  cases h4
  refine MReaches.at (r := A + k + 3 + 4 + 3 + 2) (len := 2) (mi := .jb ((A + k + 3 + 4 + 3 + 2 : Nat) + 2 + 2))
    rfl (by omega)
    (by rw [show A + k + 3 + 4 + 3 + 2 = A + k + 12 by omega, dk 12 (by omega)]; simp [decode, bytes])
    ⟨_, .jb⟩ fun m5 h5 => ?_
  cases h5
  simp only [updN, if_true, show (7 : Nat) ≠ 0 by decide, if_false, h7]
  rw [nib]
  generalize hn : (c >>> UInt64.ofNat (sh % 64)) &&& 15 = n at *
  have hn' : n = (c >>> UInt64.ofNat sh) &&& 15 := by rw [← hn, Nat.mod_eq_of_lt hsh]
  have hnl : n.toNat < 16 := by rw [hn']; exact nib_lt _
  have hof : n = UInt64.ofNat n.toNat := by simp
  have hripj : ripOf (((A + k + 3 + 4 + 3 + 2 : Nat) : Int) + 2 + 2) = A + k + 16 := by
    unfold ripOf; omega
  by_cases hlt : (n &&& 0xFF) < UInt64.ofNat 10
  · simp only [hlt, decide_true, if_true, hripj]
    refine MReaches.at (r := A + k + 16) (len := 2) (mi := .addAlImm 48) rfl (by omega)
      (by rw [dk 16 (by omega)]; simp [decode, bytes]) ⟨_, .addAlImm (zf := false) (cf := false)⟩ fun m6 h6 => ?_
    cases h6
    refine MReaches.at (r := A + k + 16 + 2) (len := 1) (mi := .outP 1) rfl (by omega)
      (by rw [show A + k + 16 + 2 = A + k + 18 by omega, dk 18 (by omega)]; simp [decode, bytes])
      ⟨_, .outP⟩ fun m7 h7' => ?_
    cases h7'
    refine h _ ⟨by simp only; omega, by simp [updN, h7], by simp [updN, h2], ?_⟩
    simp only
    rw [hst, st_append]
    congr 3
    simp only [comEv, updN, if_true, show (2 : Nat) ≠ 0 by decide, if_false, h2, portMask, ← hn']
    rw [hof] at hlt ⊢
    have hd := dig_lo ⟨n.toNat, hnl⟩ hlt
    simp only at hd
    rw [hd]; rfl
  · simp only [hlt, decide_false, Bool.false_eq_true, if_false]
    refine MReaches.at (r := A + k + 3 + 4 + 3 + 2 + 2) (len := 2) (mi := .addAlImm 39) rfl (by omega)
      (by rw [show A + k + 3 + 4 + 3 + 2 + 2 = A + k + 14 by omega, dk 14 (by omega)]; simp [decode, bytes])
      ⟨_, .addAlImm (zf := false) (cf := false)⟩ fun m6 h6 => ?_
    cases h6
    refine MReaches.at (r := A + k + 3 + 4 + 3 + 2 + 2 + 2) (len := 2) (mi := .addAlImm 48) rfl (by omega)
      (by rw [show A + k + 3 + 4 + 3 + 2 + 2 + 2 = A + k + 16 by omega, dk 16 (by omega)]; simp [decode, bytes])
      ⟨_, .addAlImm (zf := false) (cf := false)⟩ fun m7 h7' => ?_
    cases h7'
    refine MReaches.at (r := A + k + 3 + 4 + 3 + 2 + 2 + 2 + 2) (len := 1) (mi := .outP 1) rfl (by omega)
      (by rw [show A + k + 3 + 4 + 3 + 2 + 2 + 2 + 2 = A + k + 18 by omega, dk 18 (by omega)]; simp [decode, bytes])
      ⟨_, .outP⟩ fun m8 h8 => ?_
    cases h8
    refine h _ ⟨by simp only; omega, by simp [updN, h7], by simp [updN, h2], ?_⟩
    simp only
    rw [hst, st_append]
    congr 3
    simp only [comEv, updN, if_true, show (2 : Nat) ≠ 0 by decide, if_false, h2, portMask, ← hn']
    rw [hof] at hlt ⊢
    have hd := dig_hi ⟨n.toNat, hnl⟩ hlt
    simp only at hd
    rw [hd]; rfl

/-- The stop has run: at its `hlt`, `stopMsg c` written. -/
def FailDone (A : Nat) (c : UInt64) (s0 : St) (m : MX) : Prop :=
  m.rip = A + failHlt ∧ m.st = { s0 with trace := s0.trace ++ stopMsg c }

theorem fail_hlt {img rest : List Piece} {b A : Nat} (hb : b ≤ A)
    (himg : img.drop (A - b) = bytes failRoutine ++ rest) :
    decode (A + failHlt) (img.drop (A + failHlt - b)) = some (.hlt, 1) := by
  rw [drop_at hb himg _ failHlt rfl, bytes_drop _ _ _ (by rw [failRoutine_length]; decide),
    show failRoutine.drop failHlt = [0xF4, 0xEB, 0xFD] from rfl]
  simp [decode, bytes]

set_option maxHeartbeats 4000000 in
theorem routine_fail {img rest : List Piece} {b : Nat} {m0 : MX} (hb : b ≤ m0.rip)
    (hA : m0.rip + 358 ≤ 2 ^ 64) (himg : img.drop (m0.rip - b) = bytes failRoutine ++ rest) :
    MReaches img b (FailDone m0.rip (m0.reg 7) m0.st) m0 := by
  have hfl := failRoutine_length
  generalize hA' : m0.rip = A at *
  generalize hc : m0.reg 7 = c
  generalize hs : m0.st = s0
  refine MReaches.at (r := A) (len := 5) (mi := .movR32Imm 2 0x3f8) hA' hb
    (by rw [himg, show failRoutine = 0xBA :: 0xF8 :: 0x03 :: 0x00 :: 0x00 :: failRoutine.drop 5 from rfl]
        simp [decode, bytes, rd32]) ⟨_, .movR32Imm⟩ fun m h1 => ?_
  cases h1
  have hI : SInv A 5 c s0 [] { m0 with rip := A + 5, reg := updN m0.reg 2 0x3f8 } := ⟨rfl, by simp [updN, hc], rfl, by subst hs; simp⟩
  clear hc hs hA'
  refine char_step (k := 5) (ch := 115) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 8) (ch := 110) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 11) (ch := 112) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 14) (ch := 102) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 17) (ch := 119) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 20) (ch := 58) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 23) (ch := 32) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 26) (ch := 115) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 29) (ch := 116) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 32) (ch := 111) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 35) (ch := 112) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 38) (ch := 32) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 41) (ch := 48) hb himg (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 44) (ch := 120) hb himg (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 47) (sh := 60) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 66) (sh := 56) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 85) (sh := 52) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 104) (sh := 48) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 123) (sh := 44) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 142) (sh := 40) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 161) (sh := 36) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 180) (sh := 32) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 199) (sh := 28) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 218) (sh := 24) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 237) (sh := 20) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 256) (sh := 16) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 275) (sh := 12) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 294) (sh := 8) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 313) (sh := 4) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine digit_step (k := 332) (sh := 0) hb hA himg (by omega) (by omega) rfl hI fun m hI => ?_
  refine char_step (k := 351) (ch := 10) hb himg (by omega) rfl hI fun m hI => ?_
  obtain ⟨hrip, -, -, hst⟩ := hI
  refine MReaches.at (r := A + 354) (len := 1) (mi := .cli) hrip (by omega)
    (by rw [drop_at hb himg _ 354 rfl, bytes_drop _ _ _ (by omega),
          show failRoutine.drop 354 = [0xFA, 0xF4, 0xEB, 0xFD] from rfl]; simp [decode, bytes])
    ⟨_, .cli⟩ fun m' h' => ?_
  cases h'
  refine .done ⟨rfl, ?_⟩
  simp only
  rw [hst]
  congr 2

/-- `fw_prim_fail`'s routine is at `tabAt code "fw_prim_fail"` in the image. -/
theorem fail_at (code : List Instr) :
    ∃ rest, (image code).drop (tabAt code "fw_prim_fail") = bytes failRoutine ++ rest := by
  have hf : primOrder.find? (·.sym == "fw_prim_fail") = none := by decide
  have hp : (primOrder.flatMap fun p => p.routine.getD []).length = 83 := by decide
  refine ⟨tableBytes (tableLayout code) (code.foldl (fun a i => a + i.size) 0 + routines.length), ?_⟩
  have hel : (encFrom code code 0 0).length = code.foldl (fun a i => a + i.size) 0 := by
    rw [encFrom_length, foldl_size, Nat.zero_add]
  simp only [tabAt, hf, if_true]
  rw [image, List.append_assoc, ← hel, List.drop_append, List.drop_eq_nil_of_le (by omega),
    List.nil_append, Nat.add_sub_cancel_left, routines, bytes, List.map_append, List.append_assoc,
    List.drop_append, List.drop_eq_nil_of_le (by simp [hp]), List.nil_append]
  simp [hp, bytes]

theorem fail_room (code : List Instr) : tabAt code "fw_prim_fail" + 358 ≤ (image code).length := by
  obtain ⟨rest, h⟩ := fail_at code
  have := congrArg List.length h
  simp only [List.length_drop, List.length_append, bytes, List.length_map, failRoutine_length] at this
  omega

end Snpfw.Fwl
