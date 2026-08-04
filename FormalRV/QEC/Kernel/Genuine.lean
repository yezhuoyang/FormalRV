/-
  FormalRV.QEC.Kernel.Genuine
  ───────────────────────────
  **THE MISSING CONJUNCT — repairing `verify_surgery_gadget`.**

  `SyscallStudy/Calibration.lean` proves (`canonicalX_targets_is_vacuous`) that the fourth conjunct
  of `verify_surgery_gadget` is a TAUTOLOGY on `canonicalXSurgery` — the builder every verified
  gadget in this repository is made by, including `mergeGadget`, `rotatedXMerge`, `rotatedZMerge`
  and the `Codes/*` demos.  The consequence is exhibited there: a gadget whose target is the
  ALL-ZERO vector — a "merge" measuring the IDENTITY — passes the complete verifier, and so does one
  whose target is a stabilizer.  Neither is a logical operator.

  So "passes `verify_surgery_gadget`" does not mean "performs a logical measurement", and every
  resource number in the corpus is the cost of *a gadget passing a four-part structural check, two
  parts of which carry no information on this builder*.

  This module supplies the repair.  `verifyGenuineX` is `verify_surgery_gadget` conjoined with the
  genuineness test that `RotatedLogical.isXLogical` performs, generalised from the rotated surface
  code to an arbitrary CSS data code:

      the measured operator commutes with every Z-check, and is NOT in the X-check row space.

  §3 proves this is EXACTLY the missing information (not merely *some* extra condition), §4 proves
  it is strictly stronger by exhibiting the two gadgets it now rejects, and §5 proves it is not
  vacuous by discharging it at d = 3, 5, 7.
-/
import FormalRV.QEC.Gidney21.RotatedMerge
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel

open FormalRV.Framework
open FormalRV.Framework.LDPC
open FormalRV.QEC
open FormalRV.QEC.Codes.Surface
open FormalRV.QEC.Gidney21
open FormalRV.QEC.LogicalFinder

/-! ## §1. Genuineness, for an arbitrary CSS data code.

`RotatedLogical.isXLogical` (RotatedLogical.lean:48) is written against `rotatedSurface d`.  The
same two clauses make sense for any `QECCode`, and the corpus needs the general form because its
gadgets sit on Steane, HGP, bivariate-bicycle and lifted-product codes as well. -/

/-- `v` is a genuine X-LOGICAL of `qec`: it commutes with every Z-check, and is not a product of
X-checks.  Both clauses are needed — the first alone admits an operator that acts trivially on the
code space, the second alone admits one that does not preserve it. -/
def isXLogicalOf (qec : QECCode) (v : BoolVec) : Bool :=
  (qec.hz.all (fun r => ! gf2dot r v)) && ! inRowspace qec.hx v

/-- The general predicate agrees with the corpus's rotated-surface one. -/
theorem isXLogicalOf_rotated (d : Nat) (v : BoolVec) :
    isXLogicalOf ((rotatedSurface d).toQECCode 1 d) v = isXLogical d v := rfl

/-- The data-register part of a gadget's declared target. -/
def targetData (g : SurgeryGadget) : BoolVec := g.target_pauli.take g.data_code.n

/-- **THE REPAIRED VERIFIER.**  The four structural conjuncts, PLUS the genuineness of the operator
actually being measured. -/
def verifyGenuineX (g : SurgeryGadget) : Bool :=
  g.verify_surgery_gadget && isXLogicalOf g.data_code (targetData g)

/-! ## §2. It is a strengthening, by construction. -/

/-- **Anything the repaired verifier accepts, the original accepts.**  So no gadget already in the
corpus is invalidated by adopting it; the change is monotone. -/
theorem verifyGenuineX_strengthens (g : SurgeryGadget) (h : verifyGenuineX g = true) :
    g.verify_surgery_gadget = true :=
  (Bool.and_eq_true _ _ |>.mp h).1

/-- ...and it additionally certifies genuineness — the conjunct the original lacks. -/
theorem verifyGenuineX_gives_genuine (g : SurgeryGadget) (h : verifyGenuineX g = true) :
    isXLogicalOf g.data_code (targetData g) = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

/-! ## §3. ★ THE ADDED CONJUNCT IS EXACTLY THE MISSING INFORMATION.

Proved for EVERY data code and EVERY target of the right length, so this is a statement about the
builder, not about an instance.  Together with `Calibration.canonicalX_targets_is_vacuous` — which
says the original's fourth conjunct holds unconditionally here — it pins that the ONLY thing the
repair adds is genuineness, and that genuineness was entirely absent before. -/

theorem canonicalX_targetData (qec : QECCode) (ℓ : BoolVec) (tau b : Nat)
    (hlen : ℓ.length = qec.n) :
    targetData (canonicalXSurgery qec ℓ tau b) = ℓ := by
  show (ℓ ++ [false]).take qec.n = ℓ
  rw [← hlen]
  simp

/-- **★ THE REPAIR, IN CLOSED FORM.**  On the canonical builder the repaired verifier is exactly
"the original verifier, and the target really is a logical operator". -/
theorem verifyGenuineX_canonical (qec : QECCode) (ℓ : BoolVec) (tau b : Nat)
    (hlen : ℓ.length = qec.n) :
    verifyGenuineX (canonicalXSurgery qec ℓ tau b) = true
      ↔ (SurgeryGadget.verify_surgery_gadget (canonicalXSurgery qec ℓ tau b) = true
          ∧ isXLogicalOf qec ℓ = true) := by
  unfold verifyGenuineX
  rw [canonicalX_targetData qec ℓ tau b hlen]
  show (SurgeryGadget.verify_surgery_gadget (canonicalXSurgery qec ℓ tau b)
        && isXLogicalOf qec ℓ) = true ↔ _
  simp

/-! ## §4. ★★ THE SEPARATING OBLIGATION — what the repair now rejects.

⚠ A strengthening that rejects nothing is decoration.  These are the two gadgets from
`Calibration.lean` §6 that the ORIGINAL verifier accepts; the repaired one rejects both, and each
differs from the genuine `rotatedXMerge 3 2 12` in exactly one place: its target. -/

/-- The identity "merge": target = the all-zero vector.  It measures nothing. -/
def nullMerge : SurgeryGadget :=
  canonicalXSurgery ((rotatedSurface 3).toQECCode 1 3) (zero_vec 9) 2 12

/-- The stabilizer "merge": target = an X-check.  A no-op on the code space. -/
def stabMerge : SurgeryGadget :=
  canonicalXSurgery ((rotatedSurface 3).toQECCode 1 3)
    ((rotatedSurface 3).hx.headD (zero_vec 9)) 2 12

/-- **★ THE IDENTITY MERGE: ACCEPTED BY THE ORIGINAL, REJECTED BY THE REPAIR.**  This single pair is
the whole content of the defect and of its fix. -/
theorem repair_rejects_identity_merge :
    SurgeryGadget.verify_surgery_gadget nullMerge = true
      ∧ verifyGenuineX nullMerge = false := by
  refine ⟨by decide, by decide⟩

/-- **★ AND THE STABILIZER MERGE.** -/
theorem repair_rejects_stabilizer_merge :
    SurgeryGadget.verify_surgery_gadget stabMerge = true
      ∧ verifyGenuineX stabMerge = false := by
  refine ⟨by decide, by decide⟩

/-! ## §5. ★ NON-VACUITY — the repair still accepts real lattice surgery.

A verifier that rejects everything separates perfectly and certifies nothing.  These discharge the
repaired predicate on the genuine rotated-surface merges at every distance the kernel can reach.
All by kernel `decide`; none uses `native_decide`. -/

set_option maxRecDepth 40000 in
theorem genuine_accepts_rotatedX3 : verifyGenuineX (rotatedXMerge 3 2 12) = true := by decide

set_option maxRecDepth 40000 in
theorem genuine_accepts_rotatedX5 : verifyGenuineX (rotatedXMerge 5 4 12) = true := by decide

set_option maxRecDepth 40000 in
theorem genuine_accepts_rotatedX7 : verifyGenuineX (rotatedXMerge 7 5 12) = true := by decide

/-- **★ THE HEADLINE.**  At d = 3, 5, 7 the repaired verifier accepts the genuine merge and rejects
both degenerate ones — so it is strictly stronger than `verify_surgery_gadget` AND still inhabited.
This is the pair of facts a strengthening has to supply. -/
theorem repair_is_strictly_stronger_and_inhabited :
    (verifyGenuineX (rotatedXMerge 3 2 12) = true
      ∧ verifyGenuineX (rotatedXMerge 5 4 12) = true
      ∧ verifyGenuineX (rotatedXMerge 7 5 12) = true)
    ∧ (SurgeryGadget.verify_surgery_gadget nullMerge = true ∧ verifyGenuineX nullMerge = false)
    ∧ (SurgeryGadget.verify_surgery_gadget stabMerge = true ∧ verifyGenuineX stabMerge = false) :=
  ⟨⟨genuine_accepts_rotatedX3, genuine_accepts_rotatedX5, genuine_accepts_rotatedX7⟩,
   repair_rejects_identity_merge, repair_rejects_stabilizer_merge⟩

/-! ## §6. THE GATE. -/

#verify_clean isXLogicalOf_rotated
#verify_clean verifyGenuineX_strengthens
#verify_clean verifyGenuineX_gives_genuine
#verify_clean canonicalX_targetData
#verify_clean verifyGenuineX_canonical
#verify_clean repair_rejects_identity_merge
#verify_clean repair_rejects_stabilizer_merge
#verify_clean genuine_accepts_rotatedX3
#verify_clean genuine_accepts_rotatedX5
#verify_clean genuine_accepts_rotatedX7
#verify_clean repair_is_strictly_stronger_and_inhabited

end FormalRV.QEC.Kernel
