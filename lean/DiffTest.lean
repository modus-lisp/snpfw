import Snpfw
/-! The Lean side of the differential test: the same simulated host as test/harness.c, run
through the exported definitions, printing the trace in the same format. -/
open Snpfw

def mix (z : UInt64) : UInt64 :=
  let z := z + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

def host (seed : UInt64) (k : Nat) : UInt64 :=
  let r := mix (seed * 1000003 + UInt64.ofNat k)
  if r % 64 == 0 then r >>> 4
  else if r % 64 == 1 then (0x15 : UInt64) ||| ((1 : UInt64) <<< 32)
  else 0x15

def rmp0 (seed g : UInt64) : Bool := mix (seed ^^^ g ^^^ 0x5555) % 32 == 0

def hex (x : UInt64) : String := "0x" ++ String.ofList (Nat.toDigits 16 x.toNat)

def showEv : Ev → String
  | .msr r => s!"msr {hex r}"
  | .pvalidate g a b => s!"pv {hex g} {a} {b}"
  | .store a w => s!"st {hex a} {w}"
  | .ioOut w p v => s!"out {w} {hex p} {hex v}"
  | .ioIn w p => s!"in {w} {hex p}"
  | .handover e b => s!"handover {hex e} {hex b}"

def sharedLo : UInt64 := 0x10000
def hdr : UInt64 := sharedLo
def mem0 (seed a : UInt64) : UInt8 := (mix (seed * 3 + a)).toUInt8
def hostMem (seed : UInt64) (k : Nat) (a : UInt64) : UInt8 :=
  if a - hdr < 8 then ((mix (seed * 7 + UInt64.ofNat k) % 160) >>> (8 * (a - hdr))).toUInt8
  else (mix (seed * 5 + UInt64.ofNat k * 0x10001 + a)).toUInt8

def byteHex (b : UInt8) : String :=
  let d := Nat.toDigits 16 b.toNat
  String.ofList (if d.length < 2 then '0' :: d else d)

def blobRun (seed : UInt64) : IO Unit := do
  let dst : UInt64 := 0x20000
  let cap := 64 + seed % 64
  IO.println s!"blob {seed} cap {cap}"
  let s : St := { host := host seed, nexit := 0, rmp := rmp0 seed, trace := [],
                  mem := mem0 seed, shared := fun a => sharedLo ≤ a && a < 0x11000,
                  hostMem := hostMem seed }
  let s' ← match Snpfw.Gen.Blob.copy_blob hdr (hdr + 8) dst cap s with
    | .ok v s' => do
      for e in s'.trace do IO.println (showEv e)
      IO.println s!"ok {hex v}"; pure s'
    | .error c s' => do
      for e in s'.trace do IO.println (showEv e)
      IO.println s!"fail {c}"; pure s'
  let bytes := (List.range (cap.toNat + 8)).map fun i => byteHex (s'.mem (dst - 4 + UInt64.ofNat i))
  IO.println ("mem " ++ " ".intercalate bytes)

def edge : List Nat := [0, 1, 3, 55, 56, 57, 63, 64, 65, 119, 120, 128]

def shaRun (seed : UInt64) : IO Unit := do
  let src : UInt64 := 0x30000
  let dst : UInt64 := 0x40000
  let len : UInt64 := if seed ≤ 12 then UInt64.ofNat (edge.getD (seed.toNat - 1) 0)
                      else mix (seed + 99) % 300
  IO.println s!"sha {seed} len {len}"
  let s : St := { host := host seed, nexit := 0, rmp := rmp0 seed, trace := [], mem := mem0 seed }
  let s' := match Snpfw.Gen.Sha256.sha256 src len dst s with
    | .ok _ s' => s'
    | .error _ s' => s'
  for e in s'.trace do IO.println (showEv e)
  let hexOf (a n : UInt64) : String :=
    String.join ((List.range n.toNat).map fun i => byteHex (s'.mem (a + UInt64.ofNat i)))
  IO.println s!"msg {hexOf src len}"
  IO.println s!"digest {hexOf dst 32}"

def guidBytes : Array (List UInt8) :=
  #[Spec.SevHashes.kernelGuid, Spec.SevHashes.initrdGuid, Spec.SevHashes.cmdlineGuid,
    Spec.SevHashes.tableGuid]
def badElen : List Nat := [0, 17, 49, 51, 200]
def badTlen : List Nat := [0, 17, 999, 117, 67]

/-- test/harness.c's build_table, with the digest from the specification's SHA-256. -/
def buildTable (seed gi area m : UInt64) (digest : List UInt8) : Array UInt8 := Id.run do
  let mut t : Array UInt8 := Array.replicate 256 0
  let put (t : Array UInt8) (i : Nat) (b : UInt8) := t.set! i b
  for i in [0:16] do t := put t i ((guidBytes[3]!).getD i 0)
  t := put t 16 168
  for e in [0:3] do
    let pos := 18 + 50 * e
    let g := 2 - e
    for i in [0:16] do t := put t (pos + i) ((guidBytes[g]!).getD i 0)
    t := put t (pos + 16) 50
    for i in [0:32] do
      t := put t (pos + 18 + i)
        (if g == gi.toNat then digest.getD i 0 else (mix (seed * 13 + UInt64.ofNat (pos + i))).toUInt8)
  let pos0 := 18 + 50 * (2 - gi.toNat)
  let r := mix (seed + 23)
  match m.toNat with
  | 4 => t := put t (pos0 + 18 + (seed % 32).toNat) (t[pos0 + 18 + (seed % 32).toNat]! ^^^ 1)
  | 5 => t := put t (pos0 + 16) (UInt8.ofNat (badElen.getD (seed % 5).toNat 0)); t := put t (pos0 + 17) 0
  | 6 => let v := badTlen.getD (seed % 5).toNat 0
         t := put t 16 (UInt8.ofNat v); t := put t 17 (UInt8.ofNat (v / 256))
  | 7 => t := put t (seed % 16).toNat (t[(seed % 16).toNat]! ^^^ 0x40)
  | 8 => t := put t (pos0 + (seed % 16).toNat) (t[pos0 + (seed % 16).toNat]! ^^^ 0x40)
  | 9 => t := put t (r % area).toNat (r >>> 32).toUInt8
  | 10 => for i in [0:16] do t := put t (18 + i) ((guidBytes[gi.toNat]!).getD i 0)
  | _ => pure ()
  return t

def hashesRun (seed : UInt64) : IO Unit := do
  let tbl : UInt64 := 0x50000
  let src : UInt64 := 0x60000
  let dig : UInt64 := 0x70000
  let gi := seed % 3
  let len := mix (seed + 5) % 200
  let area := 176 + (seed % 4) * 8
  let m := mix (seed + 11) % 11
  let blob := (List.range len.toNat).map fun i => mem0 seed (src + UInt64.ofNat i)
  let t := buildTable seed gi area m (Spec.Sha256.sha256 blob)
  let mem := fun a => if tbl ≤ a && a < tbl + area then t[(a - tbl).toNat]! else mem0 seed a
  IO.println s!"hashes {seed} gi {gi} len {len} area {area} m {m}"
  let s : St := { host := host seed, nexit := 0, rmp := rmp0 seed, trace := [], mem := mem }
  match Snpfw.Gen.Hashes.verify_blob tbl area gi src len dig s with
  | .ok v s' =>
    for e in s'.trace do IO.println (showEv e)
    IO.println s!"ok {hex v}"
  | .error c s' =>
    for e in s'.trace do IO.println (showEv e)
    IO.println s!"fail {c}"

/-! The boot test: test/harness.c's boot_host, pattern and table, with digests from the
specification's SHA-256. -/

def pattern (seed j : UInt64) : UInt8 := (mix (seed * 17 + j)).toUInt8
def bounce : UInt64 := 0x10100
def bshift : UInt64 := 8

def bootHost (seed m : UInt64) (k : Nat) : UInt64 :=
  let r := mix (seed * 31 + UInt64.ofNat k)
  if m == 7 && k == 4 * (seed % 4).toNat + 3 then 1
  else match k % 4 with
    | 0 => r
    | 1 => (r &&& ~~~0xFF) ||| ((if k == 1 then 4 else 0) + r % 2)
    | _ => r &&& ~~~0xFF

def bootHostMem (seed : UInt64) (k : Nat) (a : UInt64) : UInt8 :=
  if a - bounce < (1 <<< bshift) then pattern seed (a - bounce)
  else (mix (seed + UInt64.ofNat k + a)).toUInt8

def bootSize (seed m : UInt64) (which : Nat) : UInt64 :=
  (List.range 4).foldl (fun v b => v ||| ((bootHost seed m (4 * which + b) &&& 0xFF) <<< UInt64.ofNat (8 * b))) 0

def patternBytes (seed n : UInt64) : List UInt8 :=
  (List.range n.toNat).map fun i => pattern seed (UInt64.ofNat i &&& 0xFF)

def bootRun (seed : UInt64) : IO Unit := do
  let tbl : UInt64 := 0x50000
  let area : UInt64 := 176
  let m := seed % 8
  let ss := bootSize seed m 0
  let ks := bootSize seed m 1
  let is := bootSize seed m 2
  let cs := bootSize seed m 3
  let dk := Spec.Sha256.sha256 (patternBytes seed (ss &&& 0xFFFF) ++ patternBytes seed (ks &&& 0xFFFF))
  let di := Spec.Sha256.sha256 (patternBytes seed (is &&& 0xFFFF))
  let dc := Spec.Sha256.sha256 (patternBytes seed (cs &&& 0xFFFF))
  let dg : Array (List UInt8) := #[dk, di, dc]
  let t0 : Array UInt8 := Id.run do
    let mut t : Array UInt8 := Array.replicate 256 0
    for i in [0:16] do t := t.set! i ((guidBytes[3]!).getD i 0)
    t := t.set! 16 168
    for e in [0:3] do
      let pos := 18 + 50 * e
      let g := 2 - e
      for i in [0:16] do t := t.set! (pos + i) ((guidBytes[g]!).getD i 0)
      t := t.set! (pos + 16) 50
      for i in [0:32] do t := t.set! (pos + 18 + i) ((dg[g]!).getD i 0)
    if 4 ≤ m && m ≤ 6 then
      let p := 18 + 50 * (2 - (m.toNat - 4)) + 18 + (seed % 32).toNat
      t := t.set! p (t[p]! ^^^ 1)
    return t
  let mem := fun a => if tbl ≤ a && a < tbl + area then t0[(a - tbl).toNat]! else mem0 seed a
  IO.println s!"boot {seed} m {m} sizes {ss} {ks} {is} {cs}"
  let s : St := { host := bootHost seed m, nexit := 0, rmp := rmp0 seed, trace := [], mem := mem,
                  shared := fun a => sharedLo ≤ a && a < 0x11000, hostMem := bootHostMem seed }
  let r := Snpfw.Gen.Boot.measured_boot tbl area 0x60000 2048 0x64000 1024 0x66000 512 bounce bshift
    0x10800 0x70000 0x68000 ((0x10000000 : UInt64) + (seed <<< 20))
    (if seed &&& 1 == 1 then 0x11800 else 0) s
  match r with
  | .ok v s' =>
    for e in s'.trace do IO.println (showEv e)
    IO.println s!"ok {hex v}"
  | .error c s' =>
    for e in s'.trace do IO.println (showEv e)
    IO.println s!"fail {c}"

def main (args : List String) : IO Unit := do
  let nseeds := (args.head? >>= String.toNat?).getD 1000
  for i in [1:nseeds+1] do shaRun (UInt64.ofNat i)
  for i in [1:nseeds/60+1] do bootRun (UInt64.ofNat i)
  for i in [1:nseeds+1] do hashesRun (UInt64.ofNat i)
  for i in [1:nseeds+1] do blobRun (UInt64.ofNat i)
  for i in [1:nseeds+1] do
    let seed := UInt64.ofNat i
    let base0 := (mix seed &&& 0xFFFFF) <<< 12
    let base := if seed % 7 == 0 then base0 + 8 else base0
    let n := mix (seed + 77) % 40
    IO.println s!"run {seed} base {hex base} n {n}"
    let s : St := { host := host seed, nexit := 0, rmp := rmp0 seed, trace := [] }
    match Snpfw.Gen.Validate.validate_pages base n s with
    | .ok v s' =>
      for e in s'.trace do IO.println (showEv e)
      IO.println s!"ok {hex v}"
    | .error c s' =>
      for e in s'.trace do IO.println (showEv e)
      IO.println s!"fail {c}"
