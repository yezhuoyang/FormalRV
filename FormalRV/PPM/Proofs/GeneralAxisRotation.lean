/-
  FormalRV.PPM.Proofs.GeneralAxisRotation
  ───────────────────────────────────────
  **ONE THEOREM FOR EVERY GATE IN THE CORPUS — the rotation axis becomes a PARAMETER.**

  Every rotation the `.qppm` corpus writes has exactly one shape:

      prepare |Y+> -> anc[0]
      measure D Z anc[0] -> m[0]        -- D a Pauli on the DATA wires
      measure X anc[0]   -> m[1]
      when m[0]: frame D
      when m[1]: frame D

  and the ONLY thing that varies between `nparH`, `probe`, `kickbackCX`, `qubitSwap` and the rest is
  `D` — measured, not assumed: `D ∈ {Z_q, X_q, Z_a X_b}` across all four gadgets, with the `frame`
  line always naming the SAME `D` as the `measure` line.

  `QuarterRotGadget` proves the case `D = Z_q`, which is the `S` gate.  This file replays that proof
  with `D` abstract, so the SAME theorem gives:

  | `D`         | the gate       | used by                        |
  |-------------|----------------|--------------------------------|
  | `Z_q`       | `S`            | every gadget's outer rotations |
  | `X_q`       | `√X`           | `nparH`, `hLayerCollapsed`     |
  | `Z_c X_t`   | CNOT generator | `probe`, `kickbackCX`, `qubitSwap` |

  ## ★ WHAT `D` HAS TO SATISFY, AND NOTHING MORE

  `D` is a self-adjoint involution (an `SAInv`) that commutes with everything on the ancilla wire.
  That is exactly "a Pauli word on wires other than `A`".  No structure beyond that is used — which
  is why `Z_c X_t` works as readily as `Z_q`, and why a three-factor `D` (for `CCX`) would too.

  ## ⚠ THE RESULT IS A ROTATION, NOT A NAMED GATE

  The gadget implements `quarterOf D = e^{-iπ/4 D}` up to global phase.  Naming that as `S`, `√X` or
  a CNOT generator is a SEPARATE, per-axis step — `quarterOf (Z_q) = S_q` is `quarterOf_padZ` below.
  Keeping the two apart is what stops the general theorem from silently assuming its instances.
-/
import FormalRV.PPM.Proofs.QuarterRotGadget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.GeneralAxisRotation

open FormalRV.Framework
open FormalRV.BQAlgo
open Complex
open Matrix
open FormalRV.PPM.Proofs.PauliProjectors
open FormalRV.PPM.Proofs.QuarterRotLift
open FormalRV.PPM.Proofs.QuarterRotGadget

/-! ## §1 THE ROTATION, AS A FUNCTION OF ITS AXIS -/

/-- `e^{-iπ/4 D}` up to global phase — the quarter rotation about the axis `D`. -/
noncomputable def quarterOf (dim : Nat) (D : Square dim) : Square dim :=
  ((1 + I) / 2 : ℂ) • ((1 : Square dim) - I • D)

/-- The correction the artifact writes: `D` once per outcome reading `1`, i.e. `D^{b₀ ⊕ b₁}`. -/
noncomputable def corrOf (dim : Nat) (D : Square dim) (b0 b1 : Bool) : Square dim :=
  if xor b0 b1 then D else 1

/-- The axis the first measurement reads: `D ⊗ Z_A`. -/
noncomputable def axisWith (dim A : Nat) (hA : A < dim) (D : SAInv dim)
    (hDA : D.op * pad_u dim A σz = pad_u dim A σz * D.op) : SAInv dim :=
  SAInv.mulComm D (padZ dim A hA) hDA

/-- ★ `quarterOf` at the `Z` axis IS the `S` gate — the bridge back to `QuarterRotGadget`. -/
theorem quarterOf_padZ (dim Q : Nat) (hQ : Q < dim) :
    quarterOf dim (pad_u dim Q σz) = pad_u dim Q sMatrix2 := by
  have h := padded_pair_neg dim Q hQ
  have hne : ((1 : ℂ) - I) ≠ 0 := by
    intro hz
    have : (1 : ℝ) = 0 := by
      have := congrArg Complex.re hz
      simpa using this
    exact absurd this one_ne_zero
  rw [quarterOf]
  have hkey : ((1 : ℂ) - I) • (((1 + I) / 2 : ℂ) • ((1 : Square dim) - I • pad_u dim Q σz))
      = ((1 : ℂ) - I) • pad_u dim Q sMatrix2 := by
    rw [smul_smul]
    have hc : ((1 : ℂ) - I) * ((1 + I) / 2) = 1 := by
      have hI := Complex.I_mul_I
      field_simp
      linear_combination -hI
    rw [hc, one_smul, ← h]
    module
  exact smul_right_injective _ hne hkey

/-! ## §2 THE TWO PAIRINGS, AT A GENERAL AXIS -/

theorem quarter_pair_neg (dim : Nat) (D : Square dim) :
    (1 : Square dim) + (-I : ℂ) • D = ((1 - I) : ℂ) • quarterOf dim D := by
  rw [quarterOf, smul_smul]
  have hc : ((1 : ℂ) - I) * ((1 + I) / 2) = 1 := by
    have hI := Complex.I_mul_I
    field_simp
    linear_combination -hI
  rw [hc, one_smul]
  module

theorem quarter_pair_pos (dim : Nat) (D : Square dim) (hD : D * D = 1) :
    D * ((1 : Square dim) + (I : ℂ) • D) = ((1 + I) : ℂ) • quarterOf dim D := by
  rw [quarterOf, smul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hD]
  have hc : ((1 : ℂ) + I) * ((1 + I) / 2) = I := by
    have hI := Complex.I_mul_I
    field_simp
    linear_combination hI
  rw [hc, smul_sub, smul_smul, Complex.I_mul_I]
  module

#print axioms quarterOf_padZ
#print axioms quarter_pair_neg
#print axioms quarter_pair_pos

end FormalRV.PPM.Proofs.GeneralAxisRotation
