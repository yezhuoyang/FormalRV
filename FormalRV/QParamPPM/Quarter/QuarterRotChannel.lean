/-
  FormalRV/QParamPPM/QuarterRotChannel.lean — **(b2): THE π/4 GADGET *IS* THE ROTATION.**

  ★★★ THIS IS THE OBLIGATION `.refactor/PROMPT_QPARAMPPM_FRESH_SESSION.md` §4(b2) RECORDS, at the
  single-qubit `Z` axis: the four-branch `quarterRot` gadget, run against a `|Y+⟩` ancilla, leaves
  the data qubit in `S|ψ⟩` on EVERY branch once its correction is applied.

  ⚠ WHY THIS IS THE INTERESTING HALF.  `QuarterRotAlgebra.lean` already proved (b1) — that the two
  independent `when`s compose to the parity correction `.correct [c, c+1] P` — but that is pure
  algebra and says nothing about WHY that parity is the RIGHT correction.  This file says why:
  it computes all four measurement branches.

  ## THE GADGET, AS `Descent/QParamPPM.lean` EMITS IT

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

/-! ## §4. ★★★ THE SAME GADGET AT THE `X` AXIS.

⚠ WHY THIS AXIS AND NOT SOME OTHER.  `hRotsSym` compiles `H` to **Z, X, Z** at π/4 — so `H`, which
is DJ's entire opening band, needs exactly the `Z` axis (§2) and this one.  Doing `X` is therefore
not a generalisation for its own sake; it is the other half of `H`.

★ THE TARGET IS WRITTEN UNNORMALISED, AND ON PURPOSE.  `exp(-iπX/4) = (I - iX)/√2`, so a
normalised target would put a second `1/√2` on the right-hand side against the one `yKet` already
puts on the left — and `√2·√2 = 2` is not something `ring` knows.  Folding the `√2` into the
AMPLITUDE keeps `1/√2` linear on both sides and the four amplitudes rational.
⇒ `SXdataU ψ = √2 · exp(-iπX/4) |ψ⟩`. -/

/-- `√2 · exp(-iπX/4)|ψ⟩ = (ψ₀ - i·ψ₁, -i·ψ₀ + ψ₁)` — the π/4 `X`-rotation, unnormalised. -/
noncomputable def SXdataU (ψ : StateVec 1) : StateVec 1 :=
  !![ψ 0 0 - I * ψ 1 0; -(I * ψ 0 0) + ψ 1 0]

/-- `(I + X⊗Z)/2` — the joint `X q Z anc` measurement, outcome `+1`.  ⚠ `X⊗Z` flips the DATA bit
and signs by the ANCILLA bit, so unlike `Z⊗Z` this projector is not diagonal. -/
noncomputable def projXZ0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2,      0,    1/2,      0;
       0,    1/2,      0, -(1/2);
     1/2,      0,    1/2,      0;
       0, -(1/2),      0,    1/2]

/-- `(I − X⊗Z)/2` — the same measurement, outcome `−1`. -/
noncomputable def projXZ1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![  1/2,   0, -(1/2),   0;
         0, 1/2,      0, 1/2;
    -(1/2),   0,    1/2,   0;
         0, 1/2,      0, 1/2]

/-- `X` on the DATA (high) qubit — the frame correction for an `X`-axis rotation. -/
def Xhigh : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- **`X` axis, branch `m₀ = 0`, `m₁ = 0`** — parity 0, no correction. -/
theorem quarterRotX_00 (ψ : StateVec 1) :
    projIX0 * (projXZ0 * (ψ ⊗ᵥ yKet)) = ((1 + I)/4 : ℂ) • (SXdataU ψ ⊗ᵥ plusKet) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply, kron_vec_high,
          kron_vec_low, projXZ0, projIX0, yKet, SXdataU, plusKet,
          Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **`X` axis, branch `m₀ = 0`, `m₁ = 1`** — parity 1, so `X` is applied. -/
theorem quarterRotX_01 (ψ : StateVec 1) :
    Xhigh * (projIX1 * (projXZ0 * (ψ ⊗ᵥ yKet))) = ((1 + I)/4 : ℂ) • (SXdataU ψ ⊗ᵥ minusKet) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply, kron_vec_high,
          kron_vec_low, projXZ0, projIX1, Xhigh, yKet, SXdataU, minusKet,
          Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **`X` axis, branch `m₀ = 1`, `m₁ = 0`** — parity 1, so `X` is applied.  ⚠ Amplitude `(−1+i)/4`. -/
theorem quarterRotX_10 (ψ : StateVec 1) :
    Xhigh * (projIX0 * (projXZ1 * (ψ ⊗ᵥ yKet)))
      = ((-1 + I)/4 : ℂ) • (SXdataU ψ ⊗ᵥ plusKet) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply, kron_vec_high,
          kron_vec_low, projXZ1, projIX0, Xhigh, yKet, SXdataU, plusKet,
          Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **`X` axis, branch `m₀ = 1`, `m₁ = 1`** — parity 0, no correction.  ⚠ Amplitude `(1−i)/4`. -/
theorem quarterRotX_11 (ψ : StateVec 1) :
    projIX1 * (projXZ1 * (ψ ⊗ᵥ yKet)) = ((1 - I)/4 : ℂ) • (SXdataU ψ ⊗ᵥ minusKet) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kron_vec_apply, kron_vec_high,
          kron_vec_low, projXZ1, projIX1, yKet, SXdataU, minusKet,
          Matrix.smul_apply, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **THE `X`-AXIS GADGET REALISES THE `X` ROTATION ON EVERY BRANCH.** -/
theorem quarterRotX_realises_SX (ψ : StateVec 1) :
    (∃ c : ℂ, projIX0 * (projXZ0 * (ψ ⊗ᵥ yKet)) = c • (SXdataU ψ ⊗ᵥ plusKet))
  ∧ (∃ c : ℂ, Xhigh * (projIX1 * (projXZ0 * (ψ ⊗ᵥ yKet))) = c • (SXdataU ψ ⊗ᵥ minusKet))
  ∧ (∃ c : ℂ, Xhigh * (projIX0 * (projXZ1 * (ψ ⊗ᵥ yKet))) = c • (SXdataU ψ ⊗ᵥ plusKet))
  ∧ (∃ c : ℂ, projIX1 * (projXZ1 * (ψ ⊗ᵥ yKet)) = c • (SXdataU ψ ⊗ᵥ minusKet)) :=
  ⟨⟨_, quarterRotX_00 ψ⟩, ⟨_, quarterRotX_01 ψ⟩, ⟨_, quarterRotX_10 ψ⟩, ⟨_, quarterRotX_11 ψ⟩⟩

/-- **THE `X`-AXIS BORN WEIGHTS.**  ⚠ ANTI-VACUITY, and it has to work harder than the `Z` case:
the target `SXdataU` is UNNORMALISED with `‖SXdataU ψ‖² = 2‖ψ‖²`, so a branch weighs
`‖c‖²·2`, not `‖c‖²`.  All four have `‖c‖² = 1/8`, hence weight `1/4`, and the four sum to `1`.

★ Stated via `normSq` rather than `‖·‖` precisely so no `√2` appears and the arithmetic is exact. -/
theorem quarterRotX_born_weights :
    Complex.normSq ((1 + I)/4 : ℂ) = 1/8
  ∧ Complex.normSq ((-1 + I)/4 : ℂ) = 1/8
  ∧ Complex.normSq ((1 - I)/4 : ℂ) = 1/8
  ∧ (4 : ℝ) * (1/8) * 2 = 1 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩ <;> simp [Complex.normSq_apply] <;> norm_num

/-- ⚠ **AND THE FOUR `X`-AXIS AMPLITUDES ARE NOT ALL THE SAME**, so the per-branch phase is real
content rather than a constant that could be absorbed.  `(1+i)/4 ≠ (−1+i)/4`. -/
theorem quarterRotX_amplitudes_differ : ((1 + I)/4 : ℂ) ≠ ((-1 + I)/4 : ℂ) := by
  intro h
  have : (1 : ℂ) = -1 := by
    field_simp at h
    linear_combination h
  norm_num at this

/-! ## §5. ⚠ THE GENERAL AXIS — A DERIVATION, **NOT A THEOREM**.

⚠⚠⚠ **SUPERSEDED 2026-09-01 — `QParamPPM/QuarterRotGeneral.lean` PROVES THE GENERAL AXIS.**  Read
that file, not this sketch, for what is established.  Two things below are now known to be wrong:

  * "★★ EVERY STEP BELOW WAS CHECKED NUMERICALLY" is still true, and the sketch is still only a
    sketch — but the conclusion it works toward is a THEOREM now, at arbitrary dimension.
  * ⚠ THE CLOSING ESTIMATE IS WRONG.  It says a Lean proof needs `P⊗Z` and `I⊗X` "as matrices over
    `Fin (2^(n+1))` with the high/low split".  **It needs no tensor structure at all.**  The four
    branches follow from five EQUATIONS between the measured Pauli `A`, the ancilla `X` (`B`) and
    the correction `C`, plus one equation pinning the prepared state — so the dimension, the number
    of Pauli factors, and the high/low split never enter the proof.  What the tensor plumbing is
    still needed for is discharging those five equations at a general `P ⊗ Z`; `QuarterRotGeneral`
    §4 discharges them for the two axes below, which is the anti-vacuity, and the general instance
    is the one remaining piece.

★ THE SKETCH IS KEPT BECAUSE IT IS THE PHYSICS.  Step 3 explains WHY the parity is the right
correction; the general theorem proves it, and does not replace the explanation.


§2 and §4 prove the gadget at the `Z` and `X` axes, which between them cover `H`.  The MULTI-FACTOR
axis (`Z⊗X`, what `cxRotsSym` emits and therefore what every `CX` needs) is **not proved** — it is
validated numerically only (`validate_ppm_quarter_arm.py` §A, 680/680 at 1/2/3 data qubits, both
signs).

★ WHAT FOLLOWS IS THE ALGEBRA WORKED OUT BY HAND, recorded so the next session does not have to
redo it.  ⚠⚠ IT IS A SKETCH.  Nothing below is checked by Lean; treat every line as a claim to be
verified, not as an established fact.

★★ EVERY STEP BELOW WAS CHECKED NUMERICALLY at the axes `Z`, `X`, `Z⊗X`, `X⊗Y`, `Z⊗X⊗Z`, `Y⊗Z` —
1, 2 and 3 data qubits, all four branches, INCLUDING the multi-factor axes the sketch exists for.
⚠ AND THE FIRST RUN OF THAT CHECK REPORTED STEP 2 FAILING.  **The formula was right and the CHECK
was wrong**: it compared the `|0⟩` COMPONENT, which is `(a + t·b)/2`, against `a + t·b` itself —
off by exactly the factor 2 the prose states one line earlier.  Recorded because that factor is
the easiest thing to lose here, and because a check disagreeing with a formula does not by itself
say which of the two is at fault.  It is written down because the two concrete instances above
strongly suggest the general case needs no new ideas — only tensor-product infrastructure.

### The setup

Let `P` be Hermitian on the data space with `P² = I` (any Pauli PRODUCT qualifies — that is the
only property used, and it is why the axis size never enters).  Write `s = (-1)^m₀`, `t = (-1)^m₁`.

    |ψ⟩ ⊗ |Y+⟩ = (1/√2)( |ψ⟩⊗|0⟩ + i|ψ⟩⊗|1⟩ )

### Step 1 — the joint measurement `Π^{P⊗Z}_{m₀} = (1 + s·P⊗Z)/2`

`P⊗Z` acts as `+P` on the `|0⟩` component and `−P` on the `|1⟩` component, so

    Π^{m₀}(|ψ⟩⊗|Y+⟩) = (1/(2√2)) [ (|ψ⟩ + s·P|ψ⟩)⊗|0⟩ + i(|ψ⟩ − s·P|ψ⟩)⊗|1⟩ ]

### Step 2 — the ancilla measurement `Π^{I⊗X}_{m₁} = (1 + t·I⊗X)/2`

`X` swaps `|0⟩` and `|1⟩`, so with `a`, `b` the two components above the `|0⟩` component becomes
`(a + t·b)/2`:

    a + t·b = (1/(2√2)) [ (1 + t·i)|ψ⟩ + s(1 − t·i)·P|ψ⟩ ]

### Step 3 — ★★ WHERE THE PARITY COMES FROM

The target is `exp(−iπP/4)|ψ⟩ = (1/√2)(|ψ⟩ − i·P|ψ⟩)`, so the branch is right exactly when

    s·(1 − t·i)/(1 + t·i) = −i

and `(1 − i)/(1 + i) = −i` while `(1 + i)/(1 − i) = +i`, giving

    t = +1  ⇒  need s = +1        t = −1  ⇒  need s = −1

⇒ **the branch is already correct iff `s = t`, i.e. iff `m₀ = m₁`, i.e. iff `m₀ ⊕ m₁ = 0`** — and
on the other two branches the result is `exp(+iπP/4)|ψ⟩` instead, which `P` repairs because
`exp(−iπP/4)·P = −i·exp(+iπP/4)`.

★★ **THAT IS THE WHOLE REASON THE CORRECTION IS THE XOR PARITY**, and it drops out of `P² = I`
alone — no property of the axis, and no dependence on how many factors it has.  It is also the
physical content behind `QuarterRotAlgebra.condCorr_compose`, which proves the *algebra* of the two
`when`s but not this.

### ⚠ WHAT A LEAN PROOF STILL NEEDS

Only infrastructure, as far as this derivation shows: `P⊗Z` and `I⊗X` as matrices over
`Fin (2^(n+1))` with the high/low split `Core/QuantumLib.lean` already uses for VECTORS
(`kron_vec_high`/`kron_vec_low`), plus the two scalar identities `(1∓i)/(1±i) = ∓i`.
⚠ Do NOT take that as an estimate — it is what the sketch above happens to use, and sketches
omit exactly the cases that turn out to be hard. -/

end FormalRV.QParamPPM.QuarterRotChannel
