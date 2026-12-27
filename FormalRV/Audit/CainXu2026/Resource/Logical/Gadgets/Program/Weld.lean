import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Program.SpecHalf

/-!
# CainXu2026 resource proof: the whole-program column, the weld and its controls

The weld (`cainxu2026_R_count_parsed_holds`): the circuit's price and the line's value agree at
the measured point (`cxTopCost_at_the_point`). The controls: the lookup table is load-bearing
(`cliffDecQROM_sees_the_table`), and the point violates the program's own `requires`
(`cainxu2026_point_violates_its_own_requires`, `three_has_no_nontrivial_factor_pair`). The
column at a point the parsed `requires` admits is in `Program/AdmissiblePoint.lean`, which also
uses `zoneStrideN`, the ℕ model of `cxLayout`'s one `define` that §21b does not cover.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- `Binding` carries `ctxOf`; without it `cxCtx` would elaborate to an auto-bound implicit and
-- the theorems would be about nothing, which is why `autoImplicit` is off.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail (binWeight wgt_eq_binWeight log_eq_of_pow_le draperPSum draperGSum draperCSum)

/-! ### §21h The weld — `cainxu2026`'s column, at §20's point

`SpecCost.intro` of §20a's `rfl` (the circuit prices) and §21g (the line reads the same five
numbers).  The `∃` is load-bearing and is doing work here: `cainxu2026_program_at_thirty_peels_refuses`
shows the same subject at 30 peels is `none`, so a `∀`-shaped wrapper would have been satisfied by a
program that refuses to price. -/

/-- The bridge from §21f's closed forms to the five numerals §20a measured.  `decide`, not
    `rfl`: `binWeight` is `(Nat.digits 2 ·).sum` and the three `Σ`s are `Finset.range` folds. -/
theorem cxTopCost_at_the_point :
    cxTopCost (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0
      = { t := 826, toff := 118, cliff := 361, rot := 0, meas := 20 } := by decide

set_option maxHeartbeats 4000000 in
/-- **The `cainxu2026` column, welded.**  The subject is `prog_def cxProgC` — the whole
    program's own circuit, elaborated against `cxGadgets` — and the obligation is the artifact's own
    `resource` block, read off disk by `qparmspec_def`.

At one point, and saying so is the point.  The 31 gadget columns above are `∀`-quantified in
their gadget's arguments; this one is not, because `Circ.cost?` only returns a vector once every
`.call` has been peeled, and peeling them symbolically is §20's fourteen missing pricing lemmas.
What §21g adds is that the spec side is general — §21e is stated at an arbitrary lookup table —
so the residue is entirely on the circuit side. -/
theorem cainxu2026_R_count_parsed_holds :
    SpecCost cxProgEnv [] (elabAt cxGadgets [] 40 cxProgEnv cxProgC) cxTopReq cxDefs 64
      (cxCtxTop 4096 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0 (fun _ => 0) (fun _ => 0)) := by
  refine Meaning.SpecCost.intro cainxu2026_program_prices_at_forty_peels ?_
  have h := cainxu2026_R_count_parsed 4096 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0
    (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [cxTopCost_at_the_point] at h

/-! ### §21i The controls — including the one that refutes the point

These are not decoration.  The first two show the column is not vacuous in the lookup data; the
third shows that §21h is not an anti-vacuity certificate. -/

/-- The lookup table is load-bearing.  A `T ≡ 1` table adds one Clifford per address per output
    bit — `2^d · ww` of them — so the QROM column is genuinely a function of the data.
    The table's contribution is the invariant here (`+4` for this lookup, `+8` for the two
    of the whole program); the base is `29 = 9·3 + 2` with the decoded lookup. -/
theorem cliffDecQROM_sees_the_table :
    cliffDecQROMN (fun _ => 0) 2 1 0 0 = 29 ∧ cliffDecQROMN (fun _ => 1) 2 1 0 0 = 33 :=
  ⟨by decide, by decide⟩

/-- …and it moves the whole-program Clifford column: the chain runs two lookup-additions at this
    point, so a `T ≡ 1` table costs `2 · 4 = 8` Cliffords more.  §20 warns that its
    `aenv = []` reading is degenerate; this is the measurement that says how.
    (The base is `345` with the phase grid charged at every table, and `361` with
    the decoded lookup.) -/
theorem cxTopCost_sees_the_table :
    (cxTopCost (fun _ => 0) 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0).cliff = 361
      ∧ (cxTopCost (fun _ => 1) 3 2 3 3 4 5 2 1 1 1 1 1 2 1 0).cliff = 369 :=
  ⟨by decide, by decide⟩

/-- **The point §21h welds at does not satisfy `cainxu2026`'s own `requires`.**  Three
    conjuncts of the parsed `requires` are false there, and they are stated rather than hidden:

* `numWinMul·wMul ≥ pieceCount(bits, gSep)·pieceLen` — `1 · 1 = 1` but `1 · 5 = 5`;
* `numWinMul = ceilDiv(pieceCount(bits, gSep)·pieceLen, wMul)` — the line demands `5`, the point
  supplies `1`;
* `recSlots = measLaChain(…) + nA + ehL + regWidth(…)` — the line demands `20`, `cxProgEnv`
  binds `64`.

`specCostOK` is not conditioned on `requires`, so §21h is a true and non-trivial claim about a
point the program does not admit; it is not the `*_column_is_satisfiable` certificate the other
columns ship, and it must not be read as one.  More conjuncts fail at `cxProgEnv` (§21j).  The
certificate is `cainxu2026_column_is_satisfiable` in `Program/AdmissiblePoint.lean`, at a point
where the parsed `requires` holds. -/
theorem cainxu2026_point_violates_its_own_requires :
    (1 : Nat) * 1 < pieceCountN 3 4 * 5
      ∧ (1 : Nat) ≠ (pieceCountN 3 4 * 5 + 1 - 1) / 1
      ∧ (64 : Nat) ≠ (measLaChainN 1 1 1 1 1 + 1 + 0) + regWidthN 3 4 5 :=
  ⟨by decide, by decide, by decide⟩

/-- …and the three sub-counts that verdict rests on, so the numbers above are not hearsay. -/
theorem cainxu2026_point_subcounts :
    pieceCountN 3 4 = 1 ∧ measLaChainN 1 1 1 1 1 = 8 ∧ regWidthN 3 4 5 = 11
      ∧ cxTopToffN 3 2 4 5 2 1 1 1 1 = 118 :=
  ⟨by decide, by decide, by decide, by decide⟩


/-! ### §21j Why `cxProgEnv` cannot be made admissible

Besides the three conjuncts of `cainxu2026_point_violates_its_own_requires`, the parsed
`requires` fails at `cxProgEnv` on, among others:

* `1 < g` — `cxProgEnv` binds no `g`, which reads `0`;
* `5 ≤ nA` and `1 ≤ ehL` — the point has `nA = 1`, `ehL = 0`;
* `N·2^cm ≤ 2^bits` — `3 · 4 = 12 > 8`;
* `gSep = bits` — `4 ≠ 3`;
* `1 < ehFactorLow(ehSum(ehD, ehM), N)` — `ehRootEq(p, d, nn)` is `p·(d − p) = nn`, so
  `ehFactorLow`/`ehFactorHigh` are two factors of `N`, and `1 < ehFactorLow` asks for an odd
  composite `N`; `N = 3` is prime (`three_has_no_nontrivial_factor_pair`);
* `cxLayout`'s fourth conjunct, `addrZone + numWinMul·zoneStride(wExp, wMul) ≤ accBase`, which
  reads `200 + 1·8 = 208 ≤ 100`.

The parsed `requires` asks for `N = p·q` with distinct primes, a generator whose order is at least
`2^nA + ehD·(2^ehL − 1)`, and `N·2^cm ≤ 2^bits` with `2^cm` above the padding budget, so its
smallest points have `bits ≥ 15`; `Program/AdmissiblePoint.lean` prices the program at one. -/

/-- `N = 3` cannot be made admissible.  `ehRootEq(p,d,N) ∧ 1 < ehFactorLow(d,N)` says `N` has
    two factors both `> 1`; `3` has none.  The sqrt-valued `ehFactorLow` is not reduced here —
    `decide` gets stuck on `Nat.sqrt` — so this states the arithmetic core only. -/
theorem three_has_no_nontrivial_factor_pair :
    ∀ p ∈ Finset.range 4, ∀ q ∈ Finset.range 4, p * q = 3 → p ≤ 1 ∨ q ≤ 1 := by decide

/-- `zoneStride(we, wm)`, the one `define` in `cxLayout` that §21b did not already need. -/
def zoneStrideN (we wm : Nat) : Nat :=
  2 * (we + wm) + 2 ^ halfLoN (we + wm) + 2 ^ halfHiN (we + wm)

end FormalRV.Audit.CainXu2026.ResourceProof
