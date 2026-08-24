/-
  FormalRV.QParamSpecPPM.CliffordBranches
  ───────────────────────────────────────
  **THE H-TELEPORTATION CORRECTION TABLE — DERIVED, NOT ASSUMED — AND THE READER THAT HIDES IT.**

  ## ★★ WHY THIS EXISTS

  `DJTransport.lean` §8 concluded that a Clifford in PPM is a MEASUREMENT, not a frame, and that
  both gates DJ needs are already built in `PPM/Rules/CliffordPPMRules.lean`.  It also recorded
  three caveats, of which the first was load-bearing:

  > `hGadget` is the `+1/+1` OUTCOME BRANCH ONLY.  The other three branches need Pauli
  > corrections, which the `when c[k]:` machinery expresses but which are not written yet.

  A compilation that emitted only the lucky branch would be wrong in the same silent way `frameC`
  is.  **§2 below settles it by computation: the corrections are read off the stabiliser, not
  guessed.**

  ## ⚠⚠ AND ALONG THE WAY, A TRAP: `outputB` IS ONLY VALID ON THE `+1/+1` BRANCH

  `CliffordPPMRules.outputB` reads the first generator whose `b`-op is not identity.  After the
  gadget that generator is `+Z⊗Z⊗X` — it still ACTS ON `d` AND `a`, and its own phase is `+` in
  every branch.  The outcome signs live on the Bell generators (`±X⊗X⊗I`, `±Z⊗Z⊗I`), which
  `outputB` never looks at.

  MEASURED: `outputB` returns `some (+, X)` on **all four** branches, while the true effective
  stabiliser of `b` is `+X`, `−X`, `+X`, `−X`.  So it is right on one branch and wrong on three.

  ★ `hRule_truth_table` IS NOT WRONG — it is stated about `hGadget`, which is `pos`/`pos`, i.e.
  exactly the branch where `outputB` is valid.  The hazard is for whoever extends it, which is
  precisely what a correct Clifford compilation must do.  `effectiveB` below is the honest reader:
  it searches the generated GROUP for an element that is identity on `d` and `a`.
-/
import FormalRV.PPM.Rules.CliffordPPMRules

namespace FormalRV.QParamSpecPPM.CliffordBranches

open FormalRV.Framework.CliffordPPMRules FormalRV.Framework.PauliSem FormalRV.Framework.PPMOp

/-! ## §1. The gadget on an ARBITRARY outcome pair. -/

/-- `hGadget` runs the `+1/+1` branch.  This runs the branch the outcomes actually select:
`b1` is the `X_d X_a` outcome, `b2` the `Z_d Z_a` one. -/
def hGadgetAt (b1 b2 : Bool) (s : StabilizerState) : StabilizerState :=
  let s1 := if b1 then apply_PPM_neg s measXX else apply_PPM_pos s measXX
  if b2 then apply_PPM_neg s1 measZZ else apply_PPM_pos s1 measZZ

/-- ★ **THE HONEST READER.**  The effective stabiliser of qubit `b` is a group element that is
IDENTITY on `d` and `a` — so it must be searched for among PRODUCTS of generators, not read off a
single one.  Three generators, eight products. -/
def effectiveB (s : StabilizerState) : Option (Phase × Pauli) :=
  let combos : List (List Bool) :=
    [[false,false,false],[true,false,false],[false,true,false],[false,false,true],
     [true,true,false],[true,false,true],[false,true,true],[true,true,true]]
  combos.findSome? (fun sel =>
    let prod := (s.zip sel).foldl
      (fun acc (g, take) => if take then acc.mul g else acc)
      (⟨Phase.plus, [Pauli.I, Pauli.I, Pauli.I]⟩ : PauliString)
    match prod.ops with
    | [Pauli.I, Pauli.I, op] => if op == Pauli.I then none else some (prod.phase, op)
    | _ => none)

/-! ## §2. ★★★ THE CORRECTION TABLE, BY COMPUTATION. -/

/-- ★★ **THE `+1/+1` BRANCH IS `H`** — and `effectiveB` agrees with the shipped
`hRule_truth_table`, which is the check that the honest reader did not change the answer where the
existing one is valid. -/
theorem h_plusplus_is_H :
    effectiveB (hGadgetAt false false input0)     = some (Phase.plus,  Pauli.X)
  ∧ effectiveB (hGadgetAt false false input1)     = some (Phase.minus, Pauli.X)
  ∧ effectiveB (hGadgetAt false false inputPlus)  = some (Phase.plus,  Pauli.Z)
  ∧ effectiveB (hGadgetAt false false inputMinus) = some (Phase.minus, Pauli.Z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- ★★ **THE `Z⊗Z` OUTCOME FLIPS THE `Z`-BASIS INPUTS AND LEAVES THE `X`-BASIS ONES ALONE.**
So a `−1` there is repaired by a `Z` on `b`. -/
theorem h_zz_outcome_flips_z_basis :
    effectiveB (hGadgetAt false true input0)     = some (Phase.minus, Pauli.X)
  ∧ effectiveB (hGadgetAt false true input1)     = some (Phase.plus,  Pauli.X)
  ∧ effectiveB (hGadgetAt false true inputPlus)  = some (Phase.plus,  Pauli.Z)
  ∧ effectiveB (hGadgetAt false true inputMinus) = some (Phase.minus, Pauli.Z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- ★★ **THE `X⊗X` OUTCOME FLIPS THE `X`-BASIS INPUTS AND LEAVES THE `Z`-BASIS ONES ALONE.**
So a `−1` there is repaired by an `X` on `b`. -/
theorem h_xx_outcome_flips_x_basis :
    effectiveB (hGadgetAt true false input0)     = some (Phase.plus,  Pauli.X)
  ∧ effectiveB (hGadgetAt true false input1)     = some (Phase.minus, Pauli.X)
  ∧ effectiveB (hGadgetAt true false inputPlus)  = some (Phase.minus, Pauli.Z)
  ∧ effectiveB (hGadgetAt true false inputMinus) = some (Phase.plus,  Pauli.Z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- ★★ **BOTH `−1` ⇒ BOTH FLIP**, so the repair is `X` and `Z` together. -/
theorem h_both_outcomes_flip_both :
    effectiveB (hGadgetAt true true input0)     = some (Phase.minus, Pauli.X)
  ∧ effectiveB (hGadgetAt true true input1)     = some (Phase.plus,  Pauli.X)
  ∧ effectiveB (hGadgetAt true true inputPlus)  = some (Phase.minus, Pauli.Z)
  ∧ effectiveB (hGadgetAt true true inputMinus) = some (Phase.plus,  Pauli.Z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-! ### ⇒ **THE RULE, READ OFF §2** — and it is the textbook one, now derived here:

      outcome of `X_d X_a` = −1   ⇒   apply  `X`  on `b`
      outcome of `Z_d Z_a` = −1   ⇒   apply  `Z`  on `b`

Both are PAULI corrections, so both are expressible as `when m[k]: frame X q[b]` /
`when m[k]: frame Z q[b]` — the production `20_ZZmerge.qppm` already uses and the ground layer
already carries (`frameP`, unlike `frameC`, survives lowering).

★ SO THE H GADGET IS FULLY EXPRESSIBLE IN THE EXISTING GRAMMAR, on every branch, with no new
constructor anywhere. -/

/-! ## §3. ⚠⚠ THE TRAP, EXHIBITED. -/

/-- ⚠⚠ **`outputB` REPORTS THE `+1/+1` ANSWER ON A BRANCH WHERE IT IS FALSE.**  At the `Z⊗Z = −1`
branch the output qubit is stabilised by `−X`, and `outputB` says `+X`.

★ It is not a bug in `hRule_truth_table`, which is stated about `hGadget` (`pos`/`pos`) and is
true.  It is a hazard for the extension — and the extension is exactly what compiling a Clifford
to measurements requires. -/
theorem outputB_is_wrong_off_the_plus_branch :
    outputB    (hGadgetAt false true input0) = some (Phase.plus,  Pauli.X)
  ∧ effectiveB (hGadgetAt false true input0) = some (Phase.minus, Pauli.X) := by
  refine ⟨?_, ?_⟩ <;> rfl

/-- ⚠ …and it is blind on ALL THREE non-trivial branches, not just one: `outputB` returns the very
same value in every branch, so it cannot distinguish them at all. -/
theorem outputB_cannot_see_the_branch :
    outputB (hGadgetAt false false input0) = outputB (hGadgetAt false true input0)
  ∧ outputB (hGadgetAt false false input0) = outputB (hGadgetAt true  false input0)
  ∧ outputB (hGadgetAt false false input0) = outputB (hGadgetAt true  true  input0) := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- ★ …while `effectiveB` DOES distinguish them — the anti-vacuity companion, so §3 is not read as
"the branches are the same". -/
theorem effectiveB_can_see_the_branch :
    effectiveB (hGadgetAt false false input0) ≠ effectiveB (hGadgetAt false true input0)
  ∧ effectiveB (hGadgetAt false false inputPlus) ≠ effectiveB (hGadgetAt true false inputPlus) := by
  refine ⟨?_, ?_⟩ <;> decide

end FormalRV.QParamSpecPPM.CliffordBranches
