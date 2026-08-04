/-
  FormalRV.QEC.Parametric.CssAxis
  ───────────────────────────────
  **A DEFECT IN `Lower.lean`, PROVED — AND THE FIX, PROVED.**

  ## The defect

  `MagicMerge.mergeGadget` is `canonicalXSurgery` (MagicMerge.lean:61-63) — an **X**-surgery.  Its
  own header states the side condition (XSurgeryBuilder.lean:18-19):

      "CSS-ness of the merged code needs `ℓ ∈ ker(H_Z)`, i.e. that `ℓ` really is an X-type logical"

  But `Lower.blockSupp` feeds `blk.basis.lz` for every `PKind.z` factor (Lower.lean:113) — a
  **Z**-logical, which lies in `ker(H_X)`, not `ker(H_Z)`.  The seam row `ℓ ++ [true]` is inserted
  into `merged_hx` (LDPCSurgery.lean:124-128) while the patch's Z-checks sit unchanged in
  `merged_hz`, and the two ANTICOMMUTE.

  Concretely at `rotatedSurface 3`: `hz` contains the check `{0,3}` and `logicalZSupp 3 = {0,1,2}`
  (RotatedLogical.lean:30,36); their overlap is `{0}`, of ODD size.

  `verify_surgery_gadget` cannot detect this — it is
  `dimensions_consistent && tau_s_sufficient && merged_is_qldpc && targets_logical_correctly`
  (LDPCSurgery.lean:202-206), with **no `css_condition` conjunct**.  So every `PKind.z` measurement
  in `Separation.lean` compiles to `d` rounds of extraction over an object that is not a stabilizer
  code.  Those theorems are all TRUE — they are statements about lists of `PhysOp` — but the merged
  object they describe does not exist on a device.  This is why "the build passed" is not evidence.

  ## The fix

  `canonicalZSurgery qec ℓ tau bound = canonicalXSurgery (cssDual qec) ℓ tau bound`
  (ZSurgeryBuilder.lean:29-31) already exists.  On the DUAL block the Z-logical IS an X-logical, so
  the same builder is correct once the composite is oriented for the measured axis.  `Gidney21`
  makes the same move (`cssDualC` / `orientedCSS`, MixedMerge.lean:39-45) — machinery this module's
  predecessor failed to reuse.

  §3 proves the defect and §4 proves the fix, on the SAME board with the SAME builder, so the only
  difference between them is the axis.  That is what makes the control attributable.
-/
import FormalRV.QEC.Parametric.Separation
import FormalRV.QEC.LatticeSurgery.ZSurgeryBuilder
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric.CssAxis

open FormalRV.QEC
open FormalRV.QEC.LogicalLayout
open FormalRV.QEC.Parametric
open FormalRV.PPM.Prog
open FormalRV.Framework.LDPC

/-! ## §1. The merged code, as a code. -/

/-- The merged code of a surgery gadget, viewed as a `CSSCode` so its commutation can be checked.
`css_condition c = orthogonal c.hx c.hz` (CSSCode.lean:67). -/
def mergedCSS (g : SurgeryGadget) : CSSCode :=
  ⟨g.merged_n, g.merged_hx, g.merged_hz⟩

/-! ## §2. The two supports the demo board can produce. -/

/-- The Z̄ support of patch 0 — what `measure c Z[0]` lowers to. -/
def zSupp : BoolVec := boardSupp Separation.demoBoard [⟨0, PKind.z⟩]

/-- The X̄ support of patch 0 — what `measure c X[0]` lowers to. -/
def xSupp : BoolVec := boardSupp Separation.demoBoard [⟨0, PKind.x⟩]

/-- They are genuinely different vectors, so §3 and §4 are not comparing one thing with itself. -/
theorem supports_differ : zSupp ≠ xSupp := by decide

/-! ## §3. ★ THE DEFECT, PROVED.

The merge that `Lower.lean` currently emits for a `Z` measurement is not a CSS code. -/

/-- **THE BUG.**  Feeding a Z-logical to the X-surgery builder produces a merged object whose
X-checks and Z-checks do NOT commute. -/
theorem z_support_breaks_css :
    (mergedCSS (mergeGadget Separation.demoBoard zSupp 3 70)).css_condition = false := by decide

/-- **AND THE STRUCTURAL VERIFIER DOES NOT NOTICE.**  This is the attributability statement: the
defect is invisible to the check the repo relies on, which is exactly why it survived. -/
theorem verifier_misses_the_defect :
    SurgeryGadget.verify_surgery_gadget (mergeGadget Separation.demoBoard zSupp 3 70) = true
      ∧ (mergedCSS (mergeGadget Separation.demoBoard zSupp 3 70)).css_condition = false := by
  exact ⟨by decide, z_support_breaks_css⟩

/-! ## §4. ★ THE NEGATIVE CONTROL, AND THE FIX.

Same board, same builder, same distance, same bound — only the AXIS differs.  So §3 cannot be
blamed on the board, the code, or the builder. -/

/-- **CONTROL.**  An X-logical support through the SAME builder DOES give a CSS merged code.  This
localises §3's failure to the axis mismatch and nothing else. -/
theorem x_support_keeps_css :
    (mergedCSS (mergeGadget Separation.demoBoard xSupp 3 70)).css_condition = true := by decide

/-- **THE ORIENTED MERGE.**  Primal composite for an X measurement; CSS dual for a Z measurement —
on the dual block a Z-logical IS an X-logical, so the existing builder becomes correct.
Reuses `canonicalZSurgery` (ZSurgeryBuilder.lean:29) rather than re-deriving it. -/
def orientedMerge (blocks : List CodeBlock) (axis : PKind) (supp : BoolVec)
    (d bound : Nat) : SurgeryGadget :=
  match axis with
  | PKind.x => canonicalXSurgery ((compositeOf blocks).toQECCode 1 d) supp d bound
  | _       => canonicalZSurgery ((compositeOf blocks).toQECCode 1 d) supp d bound

/-- **THE FIX WORKS.**  The oriented merge of the SAME Z support IS a CSS code. -/
theorem oriented_z_is_css :
    (mergedCSS (orientedMerge Separation.demoBoard PKind.z zSupp 3 70)).css_condition = true := by decide

/-- ...and the oriented X merge is unchanged from the current behaviour, so the fix is a refinement
rather than a replacement. -/
theorem oriented_x_agrees :
    orientedMerge Separation.demoBoard PKind.x xSupp 3 70 = mergeGadget Separation.demoBoard xSupp 3 70 := rfl

/-- **THE ORIENTED MERGE STILL RUNS `d` ROUNDS, AT EVERY `d`** — the fix does not cost the
fault-tolerance content.  Parametric in `d`, by `rfl`. -/
theorem orientedMerge_rounds (blocks : List CodeBlock) (axis : PKind) (supp : BoolVec)
    (d bound : Nat) : (orientedMerge blocks axis supp d bound).tau_s = d := by
  cases axis <;> rfl

/-! ## §5. What is still NOT fixed — stated, not omitted.

`orientedMerge` repairs the CSS commutation.  It does NOT make the merge a real lattice surgery:

* `canonicalXSurgery` sets `ancilla_n := 1` (XSurgeryBuilder.lean:43), so the "seam" is ONE qubit
  and two X-checks — an algebraic gauge-fixing stand-in, not a ~`d`-qubit geometric strip.  No
  repo gadget has `ancilla_n` proportional to `d`; all 16 constructions use 0, 1 or 2.
* The seam row therefore has weight `|ℓ| + 1`, read by ONE syndrome ancilla whose CNOT fan spans
  every patch the product touches (`CheckBlock.ops`, PhysCircuit.lean:255-257).  That is neither
  geometrically local nor hook-error protected; `tau_s = d` rounds do not repair it.
* A MIXED product (X on one patch, Z on another) is still not expressible: one orientation is
  chosen for the whole composite.
* `toQECCode 1 d` declares `k = 1` for a board holding many logical qubits, and `tau_s_sufficient`
  reads that declared `d` — the one fault-tolerance conjunct the verifier checks is checked against
  a number the caller supplied. -/

/-! ## §6. THE GATE. -/

#verify_clean supports_differ
#verify_clean z_support_breaks_css
#verify_clean verifier_misses_the_defect
#verify_clean x_support_keeps_css
#verify_clean oriented_z_is_css
#verify_clean oriented_x_agrees
#verify_clean orientedMerge_rounds

end FormalRV.QEC.Parametric.CssAxis
