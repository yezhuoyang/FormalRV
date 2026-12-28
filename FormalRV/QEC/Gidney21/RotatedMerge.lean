import FormalRV.Compile.Code.CanonicalProduct
import FormalRV.QEC.Gidney21.SurgerySemantics
import FormalRV.QEC.Codes.Surface.RotatedWeight
import FormalRV.QEC.LatticeSurgery.XSurgeryBuilder
import FormalRV.QEC.LatticeSurgery.ZSurgeryBuilder
import FormalRV.QEC.CSSCode

/-!
# Lattice-surgery merges measuring rotated-surface logicals

This module defines `rotatedXMerge` and `rotatedZMerge`, the `canonicalXSurgery` and
`canonicalZSurgery` gadgets on the rotated `[[d², 1, d]]` patch whose targets are the verified
logicals `logicalX d` and `logicalZ d`. Both pass `verify_surgery_gadget` at every distance
`d ≥ 1`, for every round count with `2d ≤ 3τ` and every qLDPC bound of at least 4 and at least
`d + 1` (`rotatedXMerge_verifies`, `rotatedZMerge_verifies`); the statements at `d = 3` and `d = 27`
are instances. At those two distances both satisfy `MergeFullyCorrect`: the merged code's syndrome
extraction and the joint logical measurement are both correct (`rotatedXMerge27_fully_correct`,
`rotatedZMerge27_fully_correct`). The targets are genuine logical operators at every distance
(`Codes.Surface.logicalX_valid`, `Codes.Surface.logicalZ_valid`).
-/

namespace FormalRV.QEC.Gidney21

open FormalRV.QEC FormalRV.QEC.Circuit
open FormalRV.QEC.Codes.Surface
open FormalRV.Framework.LDPC
open FormalRV.Framework.SurgeryCorrect
open FormalRV.LatticeSurgery

/-! ## §1. The rotated-surface logical-X measurement merge. -/

/-- **The merge that measures the logical X̄ of a rotated `[[d²,1,d]]`
patch**: `canonicalXSurgery` on the patch's `QECCode` with the genuine
logical-X support (`logicalX d`), `tau` surgery rounds, qLDPC bound `bound`. -/
def rotatedXMerge (d tau bound : Nat) : SurgeryGadget :=
  canonicalXSurgery ((rotatedSurface d).toQECCode 1 d) (logicalX d) tau bound

/-- **The rotated-surface X-merge passes the structural verifier at every distance** `d ≥ 1`, for
every round count with `2d ≤ 3τ` and every qLDPC bound of at least 4 and at least `d + 1`: the
checks have weight at most 4, and the new check on X̄ has weight `d + 1`. -/
theorem rotatedXMerge_verifies (d tau bound : Nat) (hd : 1 ≤ d) (htau : 2 * d ≤ 3 * tau)
    (hb : 4 ≤ bound) (hbd : d + 1 ≤ bound) :
    SurgeryGadget.verify_surgery_gadget (rotatedXMerge d tau bound) = true := by
  obtain ⟨hx, hz⟩ := (Bool.and_eq_true _ _).mp (rotatedSurface_well_shaped d)
  have hp : (logicalX d).length = d * d := suppRow_length d _
  exact Compile.CanonicalProduct.verified ((rotatedSurface d).toQECCode 1 d) (logicalX d) tau bound
    hx hz hp (rotatedSurface_css d)
    (fun z hzm => (dotBit_comm _ _).trans (hz_orthogonal_logicalX d z hzm)) htau
    (Compile.CanonicalProduct.merged_is_qldpc _ _ tau bound hx hz hp
      (fun row h => Nat.le_trans (colourChecks_row_weight d true row h) hb)
      (fun row h => Nat.le_trans (colourChecks_row_weight d false row h) hb)
      (by rw [logicalX_weight d hd]; exact hbd)
      (fun j hj => Nat.le_trans
        (Nat.add_le_add_right (colourChecks_column_weight d true hj) 1) (by omega))
      (fun j hj => Nat.le_trans (colourChecks_column_weight d false hj) (by omega))
      (by omega))

/-! ## §2. d = 3 — fully verified, fast. -/

/-- The d=3 rotated-surface X-merge passes the structural verifier. -/
theorem rotatedXMerge3_verifies :
    SurgeryGadget.verify_surgery_gadget (rotatedXMerge 3 2 12) = true :=
  rotatedXMerge_verifies 3 2 12 (by decide) (by decide) (by decide) (by decide)

/-- **The d=3 X-merge is fully semantically correct** — syndrome extraction
of the merged code and the logical measurement. -/
theorem rotatedXMerge3_fully_correct : MergeFullyCorrect (rotatedXMerge 3 2 12) :=
  mergeFullyCorrect_of (rotatedXMerge 3 2 12)

/-- The d=3 X-merge's syndrome extraction measures the merged stabilizers. -/
theorem rotatedXMerge3_syndrome_correct :
    Round.measuredDataObs
        ((mergedCSS (rotatedXMerge 3 2 12)).n
          + (mergedCSS (rotatedXMerge 3 2 12)).hx.length
          + (mergedCSS (rotatedXMerge 3 2 12)).hz.length)
        (mergedCSS (rotatedXMerge 3 2 12)).n
        (SurgeryGadget.extractionRound (rotatedXMerge 3 2 12))
      = (mergedCSS (rotatedXMerge 3 2 12)).toStabilizers :=
  merge_syndrome_correct (rotatedXMerge 3 2 12) (by decide)

/-- The d=3 X-merge measures its target joint logical Pauli (eigenvalue =
parity of the selected merged-X-check outcomes), for every outcome. -/
theorem rotatedXMerge3_logical_correct (signs : List Bool)
    (hsig : signs.length = (rotatedXMerge 3 2 12).merged_hx.length) :
    selectedSignedProduct (rotatedXMerge 3 2 12).span_witness
        (rotatedXMerge 3 2 12).merged_hx signs
      = signedXRow (selectedParity (rotatedXMerge 3 2 12).span_witness signs)
          (rotatedXMerge 3 2 12).target_pauli :=
  ((rotatedXMerge3_fully_correct).2 signs hsig rotatedXMerge3_verifies
    (by decide) (by decide))

/-! ## §3. d = 27 — the GE2021 distance, verified. -/

/-- **The GE2021-distance (d=27) rotated-surface X-merge passes the verifier**
(`3·18 = 54 ≥ 2·27`; qLDPC bound 40). -/
theorem rotatedXMerge27_verifies :
    SurgeryGadget.verify_surgery_gadget (rotatedXMerge 27 18 40) = true :=
  rotatedXMerge_verifies 27 18 40 (by decide) (by decide) (by decide) (by decide)

/-- **The d=27 X-merge is fully semantically correct** — its detailed
syndrome extraction of the merged `[[~730,·]]` code and the logical
measurement are both correct (the per-merge correctness, at GE2021 scale). -/
theorem rotatedXMerge27_fully_correct : MergeFullyCorrect (rotatedXMerge 27 18 40) :=
  mergeFullyCorrect_of (rotatedXMerge 27 18 40)

/-- The d=27 merge runs `tau = 18` surgery rounds (the code-depth-limited
fault-tolerant count, honestly modeled, not verified for FT). -/
theorem rotatedXMerge27_rounds : (rotatedXMerge 27 18 40).tau_s = 18 := rfl

/-! ## §4. The rotated-surface logical-Z measurement merge (completeness). -/

/-- **The merge that measures the logical Z̄ of a rotated `[[d²,1,d]]`
patch**: `canonicalZSurgery` (= X-surgery on the CSS dual) with the genuine
logical-Z support (`logicalZ d`).  Closes the pure-Z measurement case as a
first-class builder (no more hand-rolled dual). -/
def rotatedZMerge (d tau bound : Nat) : SurgeryGadget :=
  canonicalZSurgery ((rotatedSurface d).toQECCode 1 d) (logicalZ d) tau bound

/-- **The rotated-surface Z-merge passes the structural verifier at every distance** `d ≥ 1`,
under the same bounds as the X-merge: it is the X-merge of the dual code. -/
theorem rotatedZMerge_verifies (d tau bound : Nat) (hd : 1 ≤ d) (htau : 2 * d ≤ 3 * tau)
    (hb : 4 ≤ bound) (hbd : d + 1 ≤ bound) :
    SurgeryGadget.verify_surgery_gadget (rotatedZMerge d tau bound) = true := by
  obtain ⟨hx, hz⟩ := (Bool.and_eq_true _ _).mp (rotatedSurface_well_shaped d)
  have hp : (logicalZ d).length = d * d := suppRow_length d _
  have hcss : orthogonal (rotatedSurface d).hz (rotatedSurface d).hx = true :=
    (orthogonal_iff _ _).mpr fun z hzm x hxm =>
      (dotBit_comm _ _).trans ((orthogonal_iff _ _).mp (rotatedSurface_css d) x hxm z hzm)
  exact Compile.CanonicalProduct.verified (cssDual ((rotatedSurface d).toQECCode 1 d))
    (logicalZ d) tau bound hz hx hp hcss
    (fun x hxm => (dotBit_comm _ _).trans (hx_orthogonal_logicalZ d x hxm)) htau
    (Compile.CanonicalProduct.merged_is_qldpc _ _ tau bound hz hx hp
      (fun row h => Nat.le_trans (colourChecks_row_weight d false row h) hb)
      (fun row h => Nat.le_trans (colourChecks_row_weight d true row h) hb)
      (by rw [logicalZ_weight d hd]; exact hbd)
      (fun j hj => Nat.le_trans
        (Nat.add_le_add_right (colourChecks_column_weight d false hj) 1) (by omega))
      (fun j hj => Nat.le_trans (colourChecks_column_weight d true hj) (by omega))
      (by omega))

/-- The d=3 rotated-surface Z-merge passes the structural verifier. -/
theorem rotatedZMerge3_verifies :
    SurgeryGadget.verify_surgery_gadget (rotatedZMerge 3 2 12) = true :=
  rotatedZMerge_verifies 3 2 12 (by decide) (by decide) (by decide) (by decide)

/-- **The d=3 Z-merge is fully semantically correct** — syndrome extraction of
the merged code and the logical-Z measurement (as the dual's X-surgery). -/
theorem rotatedZMerge3_fully_correct : MergeFullyCorrect (rotatedZMerge 3 2 12) :=
  mergeFullyCorrect_of (rotatedZMerge 3 2 12)

/-- The d=3 Z-merge measures its target joint logical Pauli, for every
outcome. -/
theorem rotatedZMerge3_logical_correct (signs : List Bool)
    (hsig : signs.length = (rotatedZMerge 3 2 12).merged_hx.length) :
    selectedSignedProduct (rotatedZMerge 3 2 12).span_witness
        (rotatedZMerge 3 2 12).merged_hx signs
      = signedXRow (selectedParity (rotatedZMerge 3 2 12).span_witness signs)
          (rotatedZMerge 3 2 12).target_pauli :=
  ((rotatedZMerge3_fully_correct).2 signs hsig rotatedZMerge3_verifies
    (by decide) (by decide))

/-- **The GE2021-distance (d=27) rotated-surface Z-merge passes the
verifier.** -/
theorem rotatedZMerge27_verifies :
    SurgeryGadget.verify_surgery_gadget (rotatedZMerge 27 18 40) = true :=
  rotatedZMerge_verifies 27 18 40 (by decide) (by decide) (by decide) (by decide)

/-- **The d=27 Z-merge is fully semantically correct** — detailed syndrome
extraction and the logical-Z measurement, at GE2021 scale. -/
theorem rotatedZMerge27_fully_correct : MergeFullyCorrect (rotatedZMerge 27 18 40) :=
  mergeFullyCorrect_of (rotatedZMerge 27 18 40)

end FormalRV.QEC.Gidney21
