/-
  FormalRV.Shor.Program.Gidney2025Phaseup — the EXOR-polynomial table that drives the paper's
  phaseup, defined and checked to invert.

  ## Why this file exists

  `phaseupPP` (GidneyPrograms.lean:306) has the paper's construction and the paper's Toffoli cost.
  But its CZ pattern is driven by an array parameter `Tbar`, and `Gidney2025Paper.paperArrs` binds
  that to a pseudo-random fixture. So the gadget emits the right NUMBER of gates in the right
  PLACES and applies a phase that is nobody's in particular. A resource count cannot tell the
  difference — the masked phase flips are Clifford, so `Tbar` contributes zero Toffoli whatever it
  contains — and an ABSENT `Tbar` is worse still: `GExpr.eval` resolves a missing array to the
  constant 0 (GateLang.lean:68), so the phaseup would silently emit no CZ at all and still cost
  exactly what the paper says.

  This file supplies the real thing.

  ## The transform (main.tex:1467-1484)

  A phaseup is parameterised by a table of bits `T` over the `n`-qubit address: it negates the
  amplitude of `|a⟩` exactly when `T_a = 1`. The address splits into a low half `L` (`n/2` qubits)
  and a high half `H`, each expanded into its POWER PRODUCT, and the phase is applied as one CZ per
  set entry of an alternate table `T̄`:

      Phaseup_T = ∏_{l,h} CZ(H*_h, L*_l) ^ T̄_{h,l}

  `H*_h` is the power-product entry for mask `h`, i.e. `∏_{i ∈ h} H_i`, which is 1 exactly when
  `h ⊆ H` as bitmasks. So the phase the circuit applies to `|H, L⟩` is

      (−1) ^ (⊕_{h ⊆ H, l ⊆ L} T̄_{h,l})

  and `T̄` must therefore satisfy

      T_{(H,L)} = ⊕_{h ⊆ H, l ⊆ L} T̄_{h,l}                                    (★)

  The paper writes the conversion as a matrix product mod 2,

      T̄ = [[1,0],[1,1]]^{⊗ len H} · T · [[1,1],[0,1]]^{⊗ len L}   (mod 2)

  which is the subset-sum (zeta) transform in each index. Over GF(2) the zeta transform is its own
  inverse, so `T̄` is computed by the SAME subset sum applied to `T` — that self-inverse property is
  the one thing worth checking rather than asserting, and §3 checks it directly by reconstructing
  `T` from `T̄` through (★) and comparing pointwise over every address.

  ## Scope

  This gives the phaseup a real, invertible classical table and a check that it is the right one.
  It does NOT connect that table to the lookups whose measurement-based uncomputation is supposed
  to GENERATE it — that is the vent (the paper's optimization #4), which remains open and is the
  last structural item in `Gidney2025Full` §7.

  No `sorry`, no `native_decide`, no new `axiom`.
-/
import FormalRV.Shor.Program.GateLang

namespace FormalRV.Shor.Program.Gidney2025Phaseup

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ## §1. The transform -/

/-- `s ⊆ x` as bitmasks. This is exactly the condition under which the power-product entry
    `∏_{i ∈ s} x_i` is 1, which is why subsets are the right index set. -/
def subMask (s x : Nat) : Bool := s &&& x == s

/-- Every submask of `x` below `2^k`. -/
def subMasksOf (k x : Nat) : List Nat :=
  (List.range (2 ^ k)).filter (fun s => subMask s x)

/-- **The EXOR-polynomial coefficient** `T̄_{h,l}`: the GF(2) subset sum of `T` over both indices.

    `T` is given as a predicate on the FULL address, with the high half in the upper `kH` bits and
    the low half in the lower `kL` bits — the packing `(H ≪ kL) ||| L` that `phaseupPP`'s two power
    products address. -/
def tbarBit (T : Nat → Bool) (kL kH h l : Nat) : Bool :=
  (subMasksOf kH h).foldl
    (fun acc x =>
      (subMasksOf kL l).foldl (fun a y => xor a (T ((x <<< kL) ||| y))) acc)
    false

/-- `T̄` packed the way `maskedPhaseFlips` reads it: entry `l` is a word whose bit `h` is
    `T̄_{h,l}` (GidneyPrograms.lean, `idx "Tbar" (tOff + mL)` tested at bit `mH`). -/
def tbarWord (T : Nat → Bool) (kL kH l : Nat) : Nat :=
  (List.range (2 ^ kH)).foldl
    (fun acc h => if tbarBit T kL kH h l then acc ||| (1 <<< h) else acc) 0

/-- The whole table as an `ArrEnv` entry: `fun l => tbarWord …`. This is what a program should
    bind `"Tbar"` to. -/
def tbarArr (T : Nat → Bool) (kL kH : Nat) : Nat → Nat := fun l => tbarWord T kL kH (l % 2 ^ kL)

/-- **The circuit's phase**, read back off `T̄` through (★): the parity of the set entries whose
    masks are submasks of the address halves. If the transform is right this equals `T`. -/
def phaseFromTbar (Tb : Nat → Nat) (kL kH H L : Nat) : Bool :=
  (subMasksOf kL L).foldl
    (fun acc l =>
      (subMasksOf kH H).foldl (fun a h => xor a ((Tb l).testBit h)) acc)
    false

/-! ## §2. Fixtures — two tables with no structure in common -/

/-- A pseudo-random phase table. -/
def T1 : Nat → Bool := fun a => (11 * a + 7 + 5 * (a / 8)) % 3 == 0
/-- A different one, so a transform that accidentally works on one is caught. -/
def T2 : Nat → Bool := fun a => (a * a + 3 * a + 1) % 5 < 2

/-- ★ A MIXING fixture, for the banded reader in §6.

    The point of banding is that distinct phaseups carry distinct corrections, so the fixture's
    period must be COPRIME to every band stride (8, 1024, 2048, 4096). Two attempts failed that,
    and the §6 guard caught both:

      * `T1` has period **8** — `11(a+8) + 5((a+8)/8) − 11a − 5(a/8) = 93 ≡ 0 (mod 3)` — so the
        unloop3 sites at `k` and `k+1`, which are 8 apart, read identical tables.
      * an LCG bit `((a·1103515245 + 12345)/1024) % 2` has period **2048**, because
        `2048·1103515245` is a multiple of 1024 and the resulting quotient increment `2·1103515245`
        is even. The unloop3 band (1024) and the cleanup band (3072) are exactly 2048 apart, so
        those two read identical tables.

    A quadratic modulo the prime 101 has period 101, which is coprime to every power of two, so no
    band stride can alias. -/
def Tmix : Nat → Bool := fun a => (a * a * 7 + a * 13 + 5) % 101 < 50

/-! ## §3. ★★★ THE TRANSFORM INVERTS — checked pointwise over every address

For a 6-qubit address (`kL = kH = 3`, the width loop3/unloop3 and the vent clear actually use)
there are 64 addresses; every one is checked. -/

/-- `T̄` reconstructs `T` at every address of a `kL + kH` qubit register. -/
def roundTrips (T : Nat → Bool) (kL kH : Nat) : Bool :=
  let Tb := tbarArr T kL kH
  (List.range (2 ^ kH)).all fun H =>
    (List.range (2 ^ kL)).all fun L =>
      phaseFromTbar Tb kL kH H L == T ((H <<< kL) ||| L)

-- ★ The width the algorithm uses: `2·w₃ = 6` and `w₁ = 6`, split 3/3.
#guard rep "EXOR transform inverts on all 64 addresses of a 6-qubit phaseup (T1, 3+3)"
  (roundTrips T1 3 3)
#guard rep "EXOR transform inverts on all 64 addresses of a 6-qubit phaseup (T2, 3+3)"
  (roundTrips T2 3 3)

-- ★ `w₄ = 5`, split 2/3 — the ASYMMETRIC case, where a transform that assumed `kL = kH` breaks.
#guard rep "EXOR transform inverts on all 32 addresses of a 5-qubit phaseup (T1, 2+3)"
  (roundTrips T1 2 3)
#guard rep "EXOR transform inverts on all 32 addresses of a 5-qubit phaseup (T2, 2+3)"
  (roundTrips T2 2 3)

-- ★ ...and across a range of splits, so the two exercised widths are not a coincidence.
#guard
  rep "EXOR transform inverts for every split kL,kH ∈ [1,3]"
    (([1,2,3] : List Nat).all fun kL => ([1,2,3] : List Nat).all fun kH =>
      roundTrips T1 kL kH && roundTrips T2 kL kH)

/-! ## §4. ★ NON-VACUITY — the table is not all-zero and the check is not trivially satisfied -/

-- A table of all zeros round-trips for ANY transform, so the check above would pass on a broken
-- one if `T̄` were empty. It is not: both fixtures produce a substantial number of set entries.
#guard
  let nzT1 := (List.range 8).countP (fun l => tbarWord T1 3 3 l != 0)
  let nzT2 := (List.range 8).countP (fun l => tbarWord T2 3 3 l != 0)
  let onesT1 := (List.range 64).countP (fun a => T1 a)
  rep s!"non-vacuous: T1 sets {onesT1}/64 addresses; T̄ has {nzT1}/8 nonzero words (T2: {nzT2}/8)"
    (nzT1 ≥ 4 && nzT2 ≥ 4 && onesT1 > 8 && onesT1 < 56)

-- ★ NEGATIVE CONTROL: perturbing ONE bit of `T̄` breaks the reconstruction at some address. If it
-- did not, `T̄` would carry redundant information and the transform would not be a bijection.
#guard
  let Tb := tbarArr T1 3 3
  let Tb' : Nat → Nat := fun l => if l == 2 then Tb l ^^^ (1 <<< 1) else Tb l
  let agrees := (List.range 8).all fun H =>
    (List.range 8).all fun L => phaseFromTbar Tb' 3 3 H L == T1 ((H <<< 3) ||| L)
  rep "NEGATIVE CONTROL: flipping one T̄ bit breaks the reconstruction" (!agrees)

-- ★ ...and the transform is INJECTIVE on the two fixtures: different `T` give different `T̄`.
#guard
  rep "T1 and T2 have different EXOR tables"
    ((List.range 8).any (fun l => tbarWord T1 3 3 l != tbarWord T2 3 3 l))

/-! ## §5. The `ArrEnv` binding a program should use

`Gidney2025Paper.paperArrs` currently binds `"Tbar"` to a fixture with a comment saying so. The
honest replacement is `tbarArr T kL kH` for the `T` that the lookup's measurement-based
uncomputation actually produces — which is the vent, and is still open. What this file changes is
that the target is now a defined, checked object: a program that wires a real `T` through
`tbarArr` gets the paper's phase, and §3 says so. -/

/-- The `"Tbar"` entry for a 6-qubit phaseup driven by `T`. -/
def tbarEntry6 (T : Nat → Bool) : String × (Nat → Nat) := ("Tbar", tbarArr T 3 3)

#guard
  let (nm, fn) := tbarEntry6 T1
  rep s!"tbarEntry6 is a usable ArrEnv binding: name = {nm}, first words = {(List.range 4).map fn}"
    (nm == "Tbar" && (List.range 8).any (fun l => fn l != 0))

/-! ## §6. A `Tbar` that serves SEVERAL widths at once

A program has phaseups at more than one address width — Gidney 2025 uses `w₄` (split `w₄/2` /
`w₄ − w₄/2`) and `2·w₃ = w₁` (split 3/3 at the paper's parameters) — but an `ArrEnv` entry is a
single `Nat → Nat`. So the table index space has to be BANDED, one disjoint region per phaseup
site, and the lookup has to dispatch on which band an index falls in to know the split.

`Gidney2025Full` lays those bands out (`tbLoop4` / `tbUnloop3` / `tbCleanup` / `tbVent`) and guards
their disjointness. This is the matching reader. Each site gets its own slice of the underlying
phase table, so distinct sites carry distinct corrections rather than all sharing one. -/

/-- Read the EXOR word for a flat `Tbar` index, dispatching on `Gidney2025Full`'s band layout to
    recover the site's split. `T` is the underlying phase table; site `s` reads the slice of `T`
    beginning at `s`'s own base, so no two sites share a table. -/
def ventBandBase : Nat := 268435456   -- 2^28, above any prime band (|P| = 20806 tops out at 85M)

def tbarBanded (w1 w3 w4 : Nat) (T : Nat → Bool) : Nat → Nat := fun idx =>
  let word (w loc : Nat) : Nat :=
    let kL := w / 2
    let base := idx - loc
    tbarWord (fun a => T (base + a)) kL (w - kL) loc
  let ventBase := ventBandBase
  if ventBase ≤ idx then
    let sp := 2 ^ (w1 / 2)
    word w1 ((idx - ventBase) % sp)
  else
    let r := idx % 4096
    if r < 1024 then
      word w4 (r % 2 ^ (w4 / 2))
    else
      let w := 2 * w3
      let off := if r < 3072 then r - 1024 else r - 3072
      word w (off % 2 ^ (w / 2))

-- ★ The banded reader agrees with the plain one on the FIRST site of each band — i.e. the
-- dispatch really does recover each site's split, rather than applying one split everywhere.
#guard
  let w1 := 6; let w3 := 3; let w4 := 5
  let B := tbarBanded w1 w3 w4 Tmix
  let ventBase := ventBandBase
  let okLoop4 := (List.range (2 ^ (w4 / 2))).all fun l =>
    B l == tbarWord (fun a => Tmix a) (w4 / 2) (w4 - w4 / 2) l
  let okUnl3 := (List.range (2 ^ w3)).all fun l =>
    B (1024 + l) == tbarWord (fun a => Tmix (1024 + a)) w3 w3 l
  let okVent := (List.range (2 ^ (w1 / 2))).all fun l =>
    B (ventBase + l) == tbarWord (fun a => Tmix (ventBase + a)) (w1 / 2) (w1 - w1 / 2) l
  rep s!"banded reader dispatches correctly: loop4 {okLoop4}, unloop3 {okUnl3}, vent {okVent}"
    (okLoop4 && okUnl3 && okVent)

-- ★ ...and different SITES really do carry different tables (they read different slices of `T`).
-- If they did not, every phaseup in the program would apply the same phase, which is exactly the
-- degeneracy a single shared fixture had.
#guard
  let B := tbarBanded 6 3 5 Tmix
  let siteA := (List.range 8).map (fun l => B (1024 + l))          -- unloop3 round 0, k = 0
  let siteB := (List.range 8).map (fun l => B (1024 + 8 + l))      -- k = 1
  let siteC := (List.range 8).map (fun l => B (3072 + l))          -- the cleanup site
  rep s!"distinct sites carry distinct tables: A = {siteA.take 4}, B = {siteB.take 4}, C = {siteC.take 4}"
    (siteA != siteB && siteA != siteC && siteB != siteC
      && siteA.any (· != 0) && siteB.any (· != 0))

end FormalRV.Shor.Program.Gidney2025Phaseup
