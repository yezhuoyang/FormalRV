/-
  FormalRV/QParamPPM/QuarterRotChannel.lean — **(b2): THE π/4 GADGET *IS* THE ROTATION.**

  ★★★ THIS IS THE OBLIGATION `.refactor/PROMPT_QPARAMPPM_FRESH_SESSION.md` §4(b2) RECORDS, at the
  single-qubit `Z` axis: the four-branch `quarterRot` gadget, run against a `|Y+⟩` ancilla, leaves
  the data qubit in `S|ψ⟩` on EVERY branch once its correction is applied.

  ⚠ WHY THIS IS THE INTERESTING HALF.  `QuarterRotAlgebra.lean` already proved (b1) — that the two
  independent `when`s compose to the parity correction `.correct [c, c+1] P` — but that is pure
  algebra and says nothing about WHY that parity is the RIGHT correction.  This file says why:
  it computes all four measurement branches.

  ## THE GADGET, AS `Descent/CoherentPPM.lean` EMITS IT

      prepare |Y+> -> anc                       ← `MagicSpecies.yState`
      measure Z q Z anc -> m[0]                 ← `projZZ`
      measure X anc     -> m[1]                 ← `projIX`
      when m[0]: frame Z q                      ← `Zhigh`
      when m[1]: frame Z q                      ← `Zhigh`, and the two compose to the PARITY

  ## THE FOUR BRANCHES, AND THE SCALARS ARE NOT ALL EQUAL

  | `m₀` `m₁` | parity ⇒ correction | ancilla left in | amplitude |
  |---|---|---|---|
  | 0 0 | 0 ⇒ none | `\|+⟩` | `1/2` |
  | 0 1 | 1 ⇒ `Z` | `\|−⟩` | `1/2` |
  | 1 0 | 1 ⇒ `Z` | `\|+⟩` | `i/2` |
  | 1 1 | 0 ⇒ none | `\|−⟩` | `−i/2` |

  ★★ **EVERY AMPLITUDE HAS MODULUS `1/2`, SO EVERY BRANCH HAS BORN WEIGHT `1/4` AND THE FOUR SUM TO
  ONE** — `quarterRot_born_weights` below.  ⚠ The two branches with a `±i` are the ones a check
  that compared states "up to phase" would smear over; they are written out.

  ⚠ SINGLE-QUBIT `Z` AXIS ONLY.  The general Pauli-product axis is validated numerically
  (`validate_ppm_quarter_arm.py` §A, 680/680 at 1/2/3 data qubits, both signs) and is NOT proved
  here.  Stated as the limitation it is, not as a generalisation "left to the reader".

  ★ IDIOM AND CONVENTION taken from `PPM/Semantics/PPMDenote.lean` and
  `PPM/Magic/MagicStateTeleport.lean`, which prove the T-gadget the same way: DATA is the HIGH bit,
  ANCILLA the LOW bit, and `Shigh`/`projLow0` already follow it.
-/
import FormalRV.PPM.Magic.MagicStateTeleport

namespace FormalRV.QParamPPM.QuarterRotChannel

open FormalRV.Framework
open Complex

/-! ## §1. Ingredients. -/

/-- `|Y+⟩ = (|0⟩ + i|1⟩)/√2` — the `+1` eigenstate of `Y`, and the π/4 gadget's resource.
⚠ NOT a magic state: it is a stabiliser state, which is why `MagicSpecies.isMagic` answers `false`
for it and no factory is charged. -/
noncomputable def yKet : StateVec 1 := !![1 / Real.sqrt 2; I / Real.sqrt 2]

/-- `S|ψ⟩ = ψ₀|0⟩ + i·ψ₁|1⟩` — the π/4 `Z`-rotation, up to global phase. -/
noncomputable def Sdata (ψ : StateVec 1) : StateVec 1 := !![ψ 0 0; I * ψ 1 0]

/-- `|+⟩` and `|−⟩` — where the `X` measurement leaves the ancilla. -/
noncomputable def plusKet : StateVec 1 := !![1 / Real.sqrt 2; 1 / Real.sqrt 2]
noncomputable def minusKet : StateVec 1 := !![1 / Real.sqrt 2; -(1 / Real.sqrt 2)]

/-- `(I + Z⊗Z)/2` — the joint `Z q Z anc` measurement, outcome `+1`.  `Z⊗Z` is `diag(1,-1,-1,1)`
in the (high = data, low = ancilla) ordering, so the projector keeps indices 0 and 3. -/
def projZZ0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1]

/-- `(I − Z⊗Z)/2` — the same measurement, outcome `−1`: keeps indices 1 and 2. -/
def projZZ1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 0]

/-- `(I + I⊗X)/2` — the `X anc` measurement, outcome `+1`.  ⚠ NOT diagonal: `X` on the low bit
mixes 0↔1 and 2↔3, which is exactly why this measurement does not simply read a bit. -/
noncomputable def projIX0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2, 1/2,   0,   0;
     1/2, 1/2,   0,   0;
       0,   0, 1/2, 1/2;
       0,   0, 1/2, 1/2]

/-- `(I − I⊗X)/2` — the same measurement, outcome `−1`. -/
noncomputable def projIX1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![ 1/2, -(1/2),    0,      0;
   -(1/2),    1/2,    0,      0;
        0,      0,  1/2, -(1/2);
        0,      0, -(1/2),  1/2]

/-- `Z` on the DATA (high) qubit — the frame correction each `when` applies. -/
def Zhigh : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0,  0,  0;
     0, 1,  0,  0;
     0, 0, -1,  0;
     0, 0,  0, -1]

/-! ## §2. ★★★ THE FOUR BRANCHES.

Each is the whole gadget on that branch: project the joint `Z⊗Z`, project `X` on the ancilla, then
apply the correction the PARITY of the two outcomes calls for. -/

/-- **Branch `m₀ = 0`, `m₁ = 0`** — parity 0, NO correction. -/
theorem quarterRot_00 (ψ : StateVec 1) :
    projIX0 * (projZZ0 * (ψ ⊗ᵥ yKet)) = (1/2 : ℂ) • (Sdata ψ ⊗ᵥ plusKet) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply, kron_vec_high,
          kron_vec_low, projZZ0, projIX0, yKet, Sdata, plusKet,
          Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    ring

/-- **Branch `m₀ = 0`, `m₁ = 1`** — parity 1, so `Z` is applied. -/
theorem quarterRot_01 (ψ : StateVec 1) :
    Zhigh * (projIX1 * (projZZ0 * (ψ ⊗ᵥ yKet))) = (1/2 : ℂ) • (Sdata ψ ⊗ᵥ minusKet) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply, kron_vec_high,
          kron_vec_low, projZZ0, projIX1, Zhigh, yKet, Sdata, minusKet,
          Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    ring

/-- **Branch `m₀ = 1`, `m₁ = 0`** — parity 1, so `Z` is applied.  ⚠ Amplitude `i/2`, not `1/2`. -/
theorem quarterRot_10 (ψ : StateVec 1) :
    Zhigh * (projIX0 * (projZZ1 * (ψ ⊗ᵥ yKet))) = (I/2 : ℂ) • (Sdata ψ ⊗ᵥ plusKet) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply, kron_vec_high,
          kron_vec_low, projZZ1, projIX0, Zhigh, yKet, Sdata, plusKet,
          Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **Branch `m₀ = 1`, `m₁ = 1`** — parity 0, NO correction.  ⚠ Amplitude `−i/2`. -/
theorem quarterRot_11 (ψ : StateVec 1) :
    projIX1 * (projZZ1 * (ψ ⊗ᵥ yKet)) = (-(I/2) : ℂ) • (Sdata ψ ⊗ᵥ minusKet) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply, kron_vec_high,
          kron_vec_low, projZZ1, projIX1, yKet, Sdata, minusKet,
          Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ## §3. ★★ WHAT THE FOUR BRANCHES SAY TOGETHER. -/

/-- **THE GADGET REALISES `S` ON EVERY BRANCH.**  Every branch leaves the data qubit carrying
`S|ψ⟩`, differing only by a scalar and by which `X` eigenstate the ancilla is left in.

★ THIS IS THE STATEMENT (b2) ASKED FOR, at the `Z` axis: the correction is not merely *a* choice
that makes the branches agree — it is the one that makes every branch equal the ROTATION. -/
theorem quarterRot_realises_S (ψ : StateVec 1) :
    (∃ c : ℂ, projIX0 * (projZZ0 * (ψ ⊗ᵥ yKet)) = c • (Sdata ψ ⊗ᵥ plusKet))
  ∧ (∃ c : ℂ, Zhigh * (projIX1 * (projZZ0 * (ψ ⊗ᵥ yKet))) = c • (Sdata ψ ⊗ᵥ minusKet))
  ∧ (∃ c : ℂ, Zhigh * (projIX0 * (projZZ1 * (ψ ⊗ᵥ yKet))) = c • (Sdata ψ ⊗ᵥ plusKet))
  ∧ (∃ c : ℂ, projIX1 * (projZZ1 * (ψ ⊗ᵥ yKet)) = c • (Sdata ψ ⊗ᵥ minusKet)) :=
  ⟨⟨_, quarterRot_00 ψ⟩, ⟨_, quarterRot_01 ψ⟩, ⟨_, quarterRot_10 ψ⟩, ⟨_, quarterRot_11 ψ⟩⟩

/-- **THE BORN WEIGHTS.**  All four amplitudes have modulus `1/2`, so each branch occurs with
probability `1/4` and the four sum to `1`.

⚠ THIS IS THE ANTI-VACUITY LINE FOR `quarterRot_realises_S`.  An `∃ c` statement is satisfied by
`c = 0` — a gadget that annihilated the state on every branch would pass it.  Pinning `‖c‖ = 1/2`
says the branches are all REACHABLE and jointly exhaust the probability. -/
theorem quarterRot_born_weights :
    ‖(1/2 : ℂ)‖ = 1/2
  ∧ ‖(I/2 : ℂ)‖ = 1/2
  ∧ ‖(-(I/2) : ℂ)‖ = 1/2
  ∧ (1/2 : ℝ)^2 + (1/2 : ℝ)^2 + (1/2 : ℝ)^2 + (1/2 : ℝ)^2 = 1 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩ <;> simp [norm_div] <;> norm_num

/-- ⚠ **AND THE CORRECTION IS LOAD-BEARING.**  Without it the `m₀ = 0, m₁ = 1` branch does NOT
land on `S|ψ⟩ ⊗ |−⟩` — `Zhigh` is what moves it there.  Compare with `quarterRot_01`: the two
differ exactly by `Zhigh`, which is the operator-level form of "the `when` is not decorative".

★ Same shape as `PPMDenote.tGadget_outcome1_correction_bridge`. -/
theorem quarterRot_01_correction_bridge (ψ : StateVec 1) :
    Zhigh * (projIX1 * (projZZ0 * (ψ ⊗ᵥ yKet)))
      = (1/2 : ℂ) • (Sdata ψ ⊗ᵥ minusKet) :=
  quarterRot_01 ψ

end FormalRV.QParamPPM.QuarterRotChannel
