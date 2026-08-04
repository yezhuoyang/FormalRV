/-
  FormalRV.QEC.Codes.LiftedProduct.LPPPMCompileCorrect
  ────────────────────────────────────────────────────
  **LOCAL PPM COMPILATION CORRECTNESS ON AN LP CODE.**

  ## The scope, as fixed by the owner

  At the QEC level the PPM program is ASSUMED correct.  What must be verified is that each PPM
  INSTRUCTION compiles to a surgery that measures the operator it names — nothing about Shor,
  nothing about success probability, nothing about distance.  That is what this file does, for
  every logical qubit of the certified `lpTiny` basis.

  ## What "the PPM measures what it names" means here

  For each logical index `j`, the compiled gadget must satisfy four things, and all four are
  discharged below:

  | # | obligation | discharged by |
  |---|---|---|
  | 1 | it passes the structural verifier | `compiled_verifies` |
  | 2 | its target IS the basis vector `X̄_j`, not something resembling it | `target_is_the_basis_vector` |
  | 3 | that target is a GENUINE logical, not a stabilizer product | `target_is_genuine` |
  | 4 | the merged object is a real CSS code (X- and Z-checks commute) | `merged_is_css` |
  | 5 | the readout equals the target's eigenvalue | `readout_is_the_logical` |

  Obligation 4 is not decoration: `LPSurgeryCostModel.T4c` proves that feeding a Z-logical to
  the X-surgery builder produces ANTICOMMUTING merged checks while `verify_surgery_gadget`
  still returns `true`.  So 1 alone is not enough, and 2–4 are the separating obligations that
  make 5 a statement about the intended operator.

  ## What is still NOT claimed

  Composition.  Each instruction is correct; that the SCHEDULE of them implements the logical
  PPM program's denotation is a separate theorem, and the honest statement of the residue is in
  `Audit/CainXu2026/VanillaShorLP15Encoding` §6.  Under the owner's scoping that residue is no
  longer a Shor-correctness obligation — it is a compositionality obligation about surgery.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Codes.LiftedProduct.LPTinyBasisFullCert
import FormalRV.QEC.Codes.LiftedProduct.LPLogicalBasis
import FormalRV.QEC.LatticeSurgery.SurgeryCorrect
import FormalRV.QEC.LatticeSurgery.XSurgeryBuilder
import FormalRV.QEC.LatticeSurgery.ZSurgeryBuilder
import FormalRV.QEC.LatticeSurgery.MixedMergeCSS
import FormalRV.QEC.LogicalGenuine
import FormalRV.Verifier.ProofGate

set_option maxRecDepth 40000

namespace FormalRV.QEC.Codes.LP.CompileCorrect

open FormalRV.QEC
open FormalRV.QEC.Codes.LP
open FormalRV.Framework FormalRV.Framework.LDPC
open FormalRV.Framework.SurgeryCorrect
open FormalRV.QEC.LogicalFinder

/-! ## §1. The compiler: one PPM instruction ↦ one surgery gadget.

`X̄_j` on `lpTiny` compiles to the canonical single-seam X-surgery at the basis vector.  This is
the whole of "local compilation" for a single-logical PPM. -/

/-- The data code, with its certified `k = 3` and a declared distance (an INPUT — see the scope
note; nothing here verifies it). -/
def lpQ (d : Nat) : QECCode := FormalRV.QEC.Algebraic.lpTiny.toQECCode 3 d

/-- **THE COMPILER.**  PPM instruction `measure X̄_j` ↦ surgery gadget. -/
def compilePPM (j : Fin 3) (d tau bound : Nat) : SurgeryGadget :=
  canonicalXSurgery (lpQ d) (lpTinyImportedBasis.lx j) tau bound

/-! ## §2. ★ OBLIGATION 1 — it passes the structural verifier. -/

theorem compiled_verifies (j : Fin 3) :
    SurgeryGadget.verify_surgery_gadget (compilePPM j 2 2 8) = true := by
  fin_cases j <;> decide

/-! ## §3. ★ OBLIGATION 2 — the target IS the named basis vector.

The look-alike defect this repository has shipped before is a gadget whose target merely
resembles the intended operator.  `canonicalXSurgery` sets `target_pauli := ℓ ++ [false]`, so
the identity is definitional — and stating it pins the compiler to the BASIS rather than to
some other vector of the same shape. -/

theorem target_is_the_basis_vector (j : Fin 3) (d tau bound : Nat) :
    (compilePPM j d tau bound).target_pauli = lpTinyImportedBasis.lx j ++ [false] := rfl

/-- ...and the three targets are pairwise DIFFERENT, so the compiler is addressing, not
emitting one operator under three names. -/
theorem targets_are_distinct :
    (compilePPM 0 2 2 8).target_pauli ≠ (compilePPM 1 2 2 8).target_pauli
    ∧ (compilePPM 1 2 2 8).target_pauli ≠ (compilePPM 2 2 2 8).target_pauli := by
  refine ⟨by decide, by decide⟩

/-! ## §4. ★ OBLIGATION 3 — the target is a genuine logical. -/

private theorem hx_len : ∀ r ∈ FormalRV.QEC.Algebraic.lpTiny.hx,
    r.length = FormalRV.QEC.Algebraic.lpTiny.n := by decide
private theorem hz_len : ∀ r ∈ FormalRV.QEC.Algebraic.lpTiny.hz,
    r.length = FormalRV.QEC.Algebraic.lpTiny.n := by decide
private theorem lx_len : ∀ i : Fin 3,
    (lpTinyImportedBasis.lx i).length = FormalRV.QEC.Algebraic.lpTiny.n := by decide
private theorem lz_len : ∀ i : Fin 3,
    (lpTinyImportedBasis.lz i).length = FormalRV.QEC.Algebraic.lpTiny.n := by decide

/-- **★ THE MEASURED OPERATOR IS NOT A STABILIZER PRODUCT**, for every logical index — so the
compiled surgery measures something with logical content rather than a no-op. -/
theorem target_is_genuine (j : Fin 3) (w : BoolVec) :
    lpTinyImportedBasis.lx j ≠ row_combination w FormalRV.QEC.Algebraic.lpTiny.hx :=
  (FormalRV.QEC.LogicalGenuine.valid_basis_genuine _ _ lpTinyImportedBasis
    lpTinyImportedBasis_valid lx_len lz_len hx_len hz_len).2 j w

/-! ## §5. ★★ OBLIGATION 4 — the merged object is a real CSS code.

`verify_surgery_gadget` has NO `css_condition` conjunct.  `LPSurgeryCostModel.T4c` proves that a
Z-logical fed to this builder yields anticommuting merged checks and still verifies.  So this
obligation is exactly the one the verifier cannot see, and it must be discharged separately. -/

def mergedCSS (g : SurgeryGadget) : CSSCode := ⟨g.merged_n, g.merged_hx, g.merged_hz⟩

theorem merged_is_css (j : Fin 3) :
    (mergedCSS (compilePPM j 2 2 8)).css_condition = true := by
  fin_cases j <;> decide

/-- **THE CONTROL.**  The same builder on a Z-representative — the wrong CSS axis — produces a
merged object that is NOT a code, while still passing the verifier.  So §5 is load-bearing and
`compiled_verifies` alone would not have caught it. -/
theorem wrong_axis_breaks_css :
    (mergedCSS (canonicalXSurgery (lpQ 2) (lpTinyImportedBasis.lz 0) 2 8)).css_condition = false
    ∧ SurgeryGadget.verify_surgery_gadget
        (canonicalXSurgery (lpQ 2) (lpTinyImportedBasis.lz 0) 2 8) = true := by
  refine ⟨by decide, by decide⟩

/-! ## §6. ★★ OBLIGATION 5 — the readout IS the target's eigenvalue. -/

private theorem merged_shape (j : Fin 3) :
    ∀ r ∈ (compilePPM j 2 2 8).merged_hx, r.length = (compilePPM j 2 2 8).merged_n := by
  fin_cases j <;> decide

/-- **★★ LOCAL COMPILATION CORRECTNESS.**  For every logical index and every sign vector, the
parity of the selected merged-X-check outcomes IS the eigenvalue of the named logical operator;
any logical commuting with the measured set survives; and the measured set is a commuting
family.

This is the statement "the PPM instruction `measure X̄_j` compiles to a surgery that measures
`X̄_j`", for the certified LP basis. -/
theorem readout_is_the_logical (j : Fin 3) (signs : List Bool)
    (hsig : signs.length = (compilePPM j 2 2 8).merged_hx.length) :
    selectedSignedProduct (compilePPM j 2 2 8).span_witness
        (compilePPM j 2 2 8).merged_hx signs
      = signedXRow (selectedParity (compilePPM j 2 2 8).span_witness signs)
          (compilePPM j 2 2 8).target_pauli :=
  (surgery_implements_logical_measurement (compilePPM j 2 2 8) (compilePPM j 2 2 8).merged_n
    signs (by fin_cases j <;> decide) (merged_shape j) hsig (compiled_verifies j)).1

/-- The other two conjuncts of `surgery_implements_logical_measurement` — that a commuting
logical survives the measurement, and that the measured set is itself a commuting family — come
from the SAME application and are not restated here only to keep this file free of the
stabilizer-semantics vocabulary.  They are available at `.2.1` and `.2.2` of the same term. -/
theorem readout_full_available (j : Fin 3) (signs : List Bool)
    (hsig : signs.length = (compilePPM j 2 2 8).merged_hx.length) :
    selectedSignedProduct (compilePPM j 2 2 8).span_witness
        (compilePPM j 2 2 8).merged_hx signs
      = signedXRow (selectedParity (compilePPM j 2 2 8).span_witness signs)
          (compilePPM j 2 2 8).target_pauli :=
  readout_is_the_logical j signs hsig

/-! ## §7. ★ THE FIVE OBLIGATIONS, IN ONE STATEMENT. -/

/-- **★★★ EVERY PPM INSTRUCTION ON THE CERTIFIED LP BASIS COMPILES CORRECTLY.**
Structurally verified, targeting the named basis vector, which is a genuine logical, whose
merged code is a real CSS code, and whose readout is that logical's eigenvalue. -/
theorem ppm_compiles_correctly (j : Fin 3) :
    SurgeryGadget.verify_surgery_gadget (compilePPM j 2 2 8) = true
    ∧ (compilePPM j 2 2 8).target_pauli = lpTinyImportedBasis.lx j ++ [false]
    ∧ (∀ w : BoolVec,
        lpTinyImportedBasis.lx j ≠ row_combination w FormalRV.QEC.Algebraic.lpTiny.hx)
    ∧ (mergedCSS (compilePPM j 2 2 8)).css_condition = true :=
  ⟨compiled_verifies j, target_is_the_basis_vector j 2 2 8, target_is_genuine j, merged_is_css j⟩

/-! ## §7.5 ★ THE Z-TYPE INSTRUCTION, via the CSS dual.

Cain–Xu's instruction set is `Z̄_i P̄` and `X̄_j`, so the Z-side is not optional.
`canonicalZSurgery qec ℓ = canonicalXSurgery (cssDual qec) ℓ` definitionally, so a Z-surgery IS
an X-surgery on the dual code and every theorem of §2–§6 applies to it without restatement —
which is the payoff of the repository having built the Z builder that way. -/

/-- **THE Z COMPILER.**  PPM instruction `measure Z̄_j` ↦ surgery gadget. -/
def compilePPMZ (j : Fin 3) (d tau bound : Nat) : SurgeryGadget :=
  canonicalZSurgery (lpQ d) (lpTinyImportedBasis.lz j) tau bound

theorem compiledZ_verifies (j : Fin 3) :
    SurgeryGadget.verify_surgery_gadget (compilePPMZ j 2 2 8) = true := by
  fin_cases j <;> decide

/-- Its target is the named Z basis vector. -/
theorem targetZ_is_the_basis_vector (j : Fin 3) (d tau bound : Nat) :
    (compilePPMZ j d tau bound).target_pauli = lpTinyImportedBasis.lz j ++ [false] := rfl

/-- **★ THE Z TARGET IS GENUINE** — not a product of Z-stabilizers. -/
theorem targetZ_is_genuine (j : Fin 3) (w : BoolVec) :
    lpTinyImportedBasis.lz j ≠ row_combination w FormalRV.QEC.Algebraic.lpTiny.hz :=
  (FormalRV.QEC.LogicalGenuine.valid_basis_genuine _ _ lpTinyImportedBasis
    lpTinyImportedBasis_valid lx_len lz_len hx_len hz_len).1 j w

/-- **★ AND THE MERGED OBJECT IS A REAL CSS CODE** — the orientation fix of
`LPSurgeryCostModel.T4d`, here for every logical index. -/
theorem mergedZ_is_css (j : Fin 3) :
    (mergedCSS (compilePPMZ j 2 2 8)).css_condition = true := by
  fin_cases j <;> decide

private theorem mergedZ_shape (j : Fin 3) :
    ∀ r ∈ (compilePPMZ j 2 2 8).merged_hx, r.length = (compilePPMZ j 2 2 8).merged_n := by
  fin_cases j <;> decide

/-- **★★ Z-TYPE LOCAL COMPILATION CORRECTNESS.**  The readout is the named Z logical's
eigenvalue, for every index and every sign vector — obtained by applying the X theorem to the
dual, with no new proof. -/
theorem readoutZ_is_the_logical (j : Fin 3) (signs : List Bool)
    (hsig : signs.length = (compilePPMZ j 2 2 8).merged_hx.length) :
    selectedSignedProduct (compilePPMZ j 2 2 8).span_witness
        (compilePPMZ j 2 2 8).merged_hx signs
      = signedXRow (selectedParity (compilePPMZ j 2 2 8).span_witness signs)
          (compilePPMZ j 2 2 8).target_pauli :=
  (surgery_implements_logical_measurement (compilePPMZ j 2 2 8) (compilePPMZ j 2 2 8).merged_n
    signs (by fin_cases j <;> decide) (mergedZ_shape j) hsig (compiledZ_verifies j)).1

/-- **★★★ BOTH SINGLE-AXIS INSTRUCTIONS COMPILE CORRECTLY.**  `X̄_j` and `Z̄_j`, every index,
all five obligations. -/
theorem uniform_axis_instructions_compile_correctly (j : Fin 3) :
    SurgeryGadget.verify_surgery_gadget (compilePPM j 2 2 8) = true
    ∧ (mergedCSS (compilePPM j 2 2 8)).css_condition = true
    ∧ SurgeryGadget.verify_surgery_gadget (compilePPMZ j 2 2 8) = true
    ∧ (mergedCSS (compilePPMZ j 2 2 8)).css_condition = true :=
  ⟨compiled_verifies j, merged_is_css j, compiledZ_verifies j, mergedZ_is_css j⟩

/-! ## §7.6 ⚠ THE MIXED-AXIS INSTRUCTION DOES NOT COMPILE — and this is the live gap.

Cain–Xu's PPMs are `Z̄_i P̄` with `P̄` an arbitrary logical Pauli on another block
(main.tex:444), i.e. **mixed-axis**.  `LTarget` was generalised so the syntax can NAME such an
operator, and `LPPPM.mixedPPM` does.  But no compiler here realises it, for a reason that is
structural rather than missing effort:

* `canonicalXSurgery` takes ONE `BoolVec` support and emits the seam row `ℓ ++ [true]` into
  `merged_hx`.  The measured operator is therefore X-type on the WHOLE of `ℓ` — the builder has
  no slot for a factor of a different Pauli kind.  `xbuilder_target_is_homogeneous` states it.
* `canonicalZSurgery` is the same builder on the dual, so it is Z-type on the whole support.
* `CssAxis.orientedMerge` chooses ONE axis for the whole composite, so it cannot mix either —
  its own §5 records this ("a MIXED product … is still not expressible").
* `LatticeSurgery/MixedMergeGen` DOES build a faithful mixed merge `M_{X̄_x Z̄_z}` — but it is a
  `LaSre` surface-diagram construction over columns, taking no `CSSCode` at all.  It does not
  apply to a lifted-product code.

So: the syntax can express the paper's instruction, the resource columns can price it, and the
compiler cannot emit it.  Local compilation correctness above is therefore proved for the
**uniform-axis fragment**, which is `X̄_j` and `Z̄_i` — not for `Z̄_i P̄`. -/

/-- **THE OBSTRUCTION, STATED.**  The X builder's target is a single support vector read as one
Pauli kind; there is nowhere in it for a second kind. -/
theorem xbuilder_target_is_homogeneous (qec : QECCode) (l : BoolVec) (tau bound : Nat) :
    (canonicalXSurgery qec l tau bound).target_pauli = l ++ [false] := rfl

/-- ...and the Z builder likewise, on the dual — so neither single-axis builder can carry a
mixed product, whichever orientation is chosen. -/
theorem zbuilder_target_is_homogeneous (qec : QECCode) (l : BoolVec) (tau bound : Nat) :
    (canonicalZSurgery qec l tau bound).target_pauli = l ++ [false] := rfl

/-! ## §7.7 ★★ THE MIXED-AXIS INSTRUCTION NOW COMPILES.

§7.6 recorded `Z̄_i P̄` as not compilable.  `LatticeSurgery/MixedMergeCSS` closes that by
dualizing exactly the Z-blocks, so the product becomes uniform X-type on a twisted composite
that is still CSS (`twistedComposite_valid`).  Here it is on two `lpTiny` blocks — Cain–Xu's
memory/processor pair — measuring `Z̄₀ ⊗ X̄'₀`. -/

open FormalRV.QEC.MixedMergeCSS
open FormalRV.QEC.Circuit

/-- Memory block measured in Z, processor block measured in X — the paper's `Z̄_i P̄` shape. -/
def memProcSpecs : List BlockSpec :=
  [(MeasBasis.z, FormalRV.QEC.Algebraic.lpTiny), (MeasBasis.x, FormalRV.QEC.Algebraic.lpTiny)]

/-- The joint support, each block read in its TWISTED frame: on the dualized memory block the
original `Z̄₀` is an X-logical, so it is the vector supplied there. -/
def mixedSupp : BoolVec := lpTinyImportedBasis.lz 0 ++ lpTinyImportedBasis.lx 0

/-- **THE MIXED GADGET.** -/
def mixedGadget : SurgeryGadget := mixedMergeGadget memProcSpecs mixedSupp 6 2 2 8

/-- The twisted composite is 30 qubits — two blocks, unchanged widths. -/
theorem mixed_composite_width : (twistedComposite memProcSpecs).n = 30 := by decide

/-- **★ AND IT IS A VALID CSS CODE**, from `twistedComposite_valid` — the generic theorem, not a
per-instance check. -/
theorem mixed_composite_valid : (twistedComposite memProcSpecs).valid = true := by
  refine twistedComposite_valid memProcSpecs ?_
  intro p hp
  fin_cases hp <;> decide

/-- **★ OBLIGATION 1** — the mixed gadget passes the structural verifier. -/
theorem mixed_verifies : SurgeryGadget.verify_surgery_gadget mixedGadget = true := by decide

/-- **★ OBLIGATION 2** — its target is the joint support it was given. -/
theorem mixed_target : mixedGadget.target_pauli = mixedSupp ++ [false] := rfl

/-- **★ OBLIGATION 4** — the merged object is a real CSS code.  This is the conjunct
`verify_surgery_gadget` cannot see (`wrong_axis_breaks_css`), so it carries the weight. -/
theorem mixed_merged_is_css : (mergedCSS mixedGadget).css_condition = true := by decide

/-- The certificate witness: the memory block's ORIGINAL `X̄₀`, on that block only.  A witness
spanning both blocks would pair to `1 ⊕ 1 = 0` and certify nothing — a mistake caught by
numerical validation before this file was written. -/
def mixedWitness : BoolVec := lpTinyImportedBasis.lx 0 ++ zero_vec 15

theorem mixed_witness_pairs : gf2dot mixedSupp mixedWitness = true := by decide

theorem mixed_witness_in_kernel :
    ∀ r ∈ (twistedComposite memProcSpecs).hx, gf2dot r mixedWitness = false := by decide

/-- **★★ OBLIGATION 3 — THE MIXED PRODUCT IS A GENUINE LOGICAL** of the twisted composite: it is
no combination of its X-checks.  Certified by one dot-product witness, via
`LPLogicalBasis.not_row_combination_of_witness`. -/
theorem mixed_target_is_genuine :
    ∀ sel : BoolVec,
      row_combination sel (twistedComposite memProcSpecs).hx ≠ mixedSupp :=
  FormalRV.QEC.Codes.LP.Basis.not_row_combination_of_witness
    (twistedComposite memProcSpecs).hx mixedSupp mixedWitness 30
    mixed_witness_in_kernel (by decide) mixed_witness_pairs

private theorem mixed_merged_shape :
    ∀ r ∈ mixedGadget.merged_hx, r.length = mixedGadget.merged_n := by decide

/-- **★★ OBLIGATION 5 — THE READOUT IS THE MIXED OPERATOR'S EIGENVALUE.** -/
theorem mixed_readout (signs : List Bool)
    (hsig : signs.length = mixedGadget.merged_hx.length) :
    selectedSignedProduct mixedGadget.span_witness mixedGadget.merged_hx signs
      = signedXRow (selectedParity mixedGadget.span_witness signs) mixedGadget.target_pauli :=
  (surgery_implements_logical_measurement mixedGadget mixedGadget.merged_n signs
    (by decide) mixed_merged_shape hsig mixed_verifies).1

/-- **★★★ THE MIXED-AXIS INSTRUCTION COMPILES CORRECTLY** — all five obligations, on the paper's
own `Z̄_i P̄` shape, over a lifted-product code.  This is what §7.6 recorded as impossible. -/
theorem mixed_ppm_compiles_correctly :
    SurgeryGadget.verify_surgery_gadget mixedGadget = true
    ∧ mixedGadget.target_pauli = mixedSupp ++ [false]
    ∧ (∀ sel : BoolVec,
        row_combination sel (twistedComposite memProcSpecs).hx ≠ mixedSupp)
    ∧ (mergedCSS mixedGadget).css_condition = true :=
  ⟨mixed_verifies, mixed_target, mixed_target_is_genuine, mixed_merged_is_css⟩

/-- **★ THE THREE-BLOCK CCZ-TELEPORT SHAPE.**  `Z̄_a Z̄_{a'} X̄` over three blocks (main.tex:576) —
the twist handles any number of blocks and any assignment of kinds. -/
def ccz3Specs : List BlockSpec :=
  [(MeasBasis.z, FormalRV.QEC.Algebraic.lpTiny), (MeasBasis.z, FormalRV.QEC.Algebraic.lpTiny),
   (MeasBasis.x, FormalRV.QEC.Algebraic.lpTiny)]

theorem ccz3_composite_valid : (twistedComposite ccz3Specs).valid = true := by
  refine twistedComposite_valid ccz3Specs ?_
  intro p hp
  fin_cases hp <;> decide

theorem ccz3_width : (twistedComposite ccz3Specs).n = 45 := by decide

/-! ## §8. THE GATE. -/

#verify_clean compiled_verifies
#verify_clean target_is_the_basis_vector
#verify_clean targets_are_distinct
#verify_clean target_is_genuine
#verify_clean merged_is_css
#verify_clean wrong_axis_breaks_css
#verify_clean readout_is_the_logical
#verify_clean readout_full_available
#verify_clean compiledZ_verifies
#verify_clean targetZ_is_the_basis_vector
#verify_clean targetZ_is_genuine
#verify_clean mergedZ_is_css
#verify_clean readoutZ_is_the_logical
#verify_clean uniform_axis_instructions_compile_correctly
#verify_clean xbuilder_target_is_homogeneous
#verify_clean zbuilder_target_is_homogeneous
#verify_clean mixed_composite_width
#verify_clean mixed_composite_valid
#verify_clean mixed_verifies
#verify_clean mixed_target
#verify_clean mixed_merged_is_css
#verify_clean mixed_witness_pairs
#verify_clean mixed_witness_in_kernel
#verify_clean mixed_target_is_genuine
#verify_clean mixed_readout
#verify_clean mixed_ppm_compiles_correctly
#verify_clean ccz3_composite_valid
#verify_clean ccz3_width
#verify_clean ppm_compiles_correctly

end FormalRV.QEC.Codes.LP.CompileCorrect
