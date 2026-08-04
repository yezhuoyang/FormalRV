/-
  FormalRV.QEC.Semantics.MixedAxisLoss
  ────────────────────────────────────
  **⚠ A DEFECT FOUND WHILE BUILDING THE SIMULATION SQUARE.**

  `QEC/Parametric/SurgeryFlat.lean` compiles a `PPMStmt` to lattice surgery through

      productAxis : PauliProduct → PKind
      | []      => PKind.z
      | f :: _  => f.kind          -- ← the HEAD factor's kind; the rest is discarded

  and its own doc comment asserts *"Mixed products are rejected upstream by
  `Lower.suppOrFail`"*.  **That assertion is false on this call path.**  `suppOrFail` is called
  only from inside `Lower.lean` (grep: every occurrence is in that file); `compileStmtP` never
  calls it.  So on the `SurgeryFlat` route — the route `VanillaShorD25` takes — a mixed product
  compiles SILENTLY, along the head factor's axis, with every other factor's kind dropped.

  §2 makes the consequence precise and parametric: the compiled output is a function of
  `(productAxis P, productWires P)` alone, so two products that differ only in a non-head factor's
  KIND compile to the SAME lattice surgery.  §3 exhibits the pair: `Z₀X₁` and `Z₀Z₁` — different
  operators, one circuit.

  This module does not change the compiler.  It records the defect as a gated theorem, which is
  the honest thing to do with a finding in committed code: a claim in a header can be read past,
  a `#verify_clean`-gated falsifier cannot.

  ## Relation to the simulation square

  `SimSquare`/`ProgramSimulation` prove `logical PPM ⟷ encoded PPM`.  This defect is one layer
  below, at `encoded PPM ⟶ lattice surgery`, which is the seam those modules explicitly do not
  cross.  It is therefore not repaired by them, and it is a concrete reason that seam needs work
  beyond the ancilla-detach gap `SurgeryReduction` already records.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Parametric.SurgeryFlat
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.MixedAxisLoss

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric

/-! ## §1. The axis reader forgets everything after the head. -/

/-- **⚠ THE AXIS IS THE HEAD FACTOR'S KIND.**  Parametric: for ANY tail, the axis is the head's. -/
theorem productAxis_head (f : PFactor) (rest : PauliProduct) :
    productAxis (f :: rest) = f.kind := rfl

/-- ...so two products agreeing on their head have the same axis whatever their tails. -/
theorem productAxis_blind_to_tail (f : PFactor) (r r' : PauliProduct) :
    productAxis (f :: r) = productAxis (f :: r') := rfl

/-! ## §2. ★★ THE COMPILED CIRCUIT IS A FUNCTION OF (AXIS, WIRES) ALONE.

Parametric, at every routing spec, distance and magic base — no evaluation anywhere. -/

theorem compileStmtP_measure_determined (S : RoutingSpec) (d magicBase : Nat) (dst : CVar)
    (P P' : PauliProduct)
    (hw : productWires P = productWires P') (ha : productAxis P = productAxis P') :
    compileStmtP S d magicBase (.measure dst P)
      = compileStmtP S d magicBase (.measure dst P') := by
  show oneSurgery S d none (productAxis P) (productWires P)
        = oneSurgery S d none (productAxis P') (productWires P')
  rw [hw, ha]

/-! ## §3. ★★★ THE FALSIFIER.

`Z₀X₁` and `Z₀Z₁` are different Pauli products — they do not even commute with the same
operators — and they compile to the SAME lattice surgery. -/

/-- The mixed product `Z₀X₁`. -/
def mixed : PauliProduct := [⟨0, PKind.z⟩, ⟨1, PKind.x⟩]

/-- Its all-`Z` shadow `Z₀Z₁`. -/
def shadow : PauliProduct := [⟨0, PKind.z⟩, ⟨1, PKind.z⟩]

/-- They are different operators. -/
theorem mixed_ne_shadow : mixed ≠ shadow := by decide

/-- ...and they differ where it matters: the factor on wire 1 carries a different kind, which is
the whole point — that kind is what the compiler drops. -/
theorem mixed_ne_shadow_at_wire1 :
    (mixed.getD 1 ⟨0, PKind.z⟩).kind = PKind.x
    ∧ (shadow.getD 1 ⟨0, PKind.z⟩).kind = PKind.z := by
  refine ⟨rfl, rfl⟩

/-- But the compiler cannot tell them apart. -/
theorem axis_and_wires_agree :
    productAxis mixed = productAxis shadow ∧ productWires mixed = productWires shadow := by
  refine ⟨rfl, rfl⟩

/-- **★★★ SO THEY COMPILE TO THE SAME CIRCUIT** — at every routing spec, distance and magic
base.  The `X` on wire 1 is emitted as a `Z`. -/
theorem mixed_compiles_as_shadow (S : RoutingSpec) (d magicBase : Nat) (dst : CVar) :
    compileStmtP S d magicBase (.measure dst mixed)
      = compileStmtP S d magicBase (.measure dst shadow) :=
  compileStmtP_measure_determined S d magicBase dst mixed shadow
    axis_and_wires_agree.2 axis_and_wires_agree.1

/-- **★ AND THE LOSS IS NOT AN ARTEFACT OF THE EXAMPLE.**  The `.frame` and selective forms read
the axis the same way, so the same collapse happens there.  (`measureSel` is the adaptive
primitive the π/8 block needs, so this is on the hot path, not a corner.) -/
theorem selective_forms_read_the_same_axis (S : RoutingSpec) (d magicBase : Nat) (dst : CVar)
    (sel : List CVar) (Pe : PauliProduct) :
    compileStmtP S d magicBase (.measureSel sel dst mixed Pe)
      = compileStmtP S d magicBase (.measureSel sel dst shadow Pe) := by
  show (let k := max (productWires mixed).length (productWires Pe).length
        let h := reqFor S d none k
        [ LSPhase.request h
        , .condMerge (sel.map wireOf) (productAxis mixed) (productWires mixed)
                                      (productAxis Pe) (productWires Pe)
        , .extract d, .split, .release h ]) = _
  rfl

/-! ## §4. THE GATE. -/

#verify_clean productAxis_head
#verify_clean productAxis_blind_to_tail
#verify_clean compileStmtP_measure_determined
#verify_clean mixed_ne_shadow
#verify_clean mixed_ne_shadow_at_wire1
#verify_clean axis_and_wires_agree
#verify_clean mixed_compiles_as_shadow
#verify_clean selective_forms_read_the_same_axis

end FormalRV.QEC.Semantics.MixedAxisLoss
