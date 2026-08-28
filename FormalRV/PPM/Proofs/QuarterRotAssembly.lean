/-
  FormalRV.PPM.Proofs.QuarterRotAssembly
  ──────────────────────────────────────
  **JOINING `c_eval` OF THE EMITTED `Com` TO THE BRANCH SUM — the plumbing under §11.**

  `QuarterRotGadget` §11 collapses the four outcome branches, but it states that collapse over a
  hand-written sum of `branchTerm`s.  `MeasPChannel.measP_pair_channel` produces the gadget's real
  state as a NESTED `axisMeasWrite` — two measurements, each writing a record.  This file is the
  bridge: it rewrites the nested form as a four-term sum indexed by `(b₀, b₁)`, in exactly the shape
  §11 consumes.

  ## ★★ WHY A `recFlip`-INDEXED FORM AND NOT A HAND-EXPANDED ONE

  `axisMeasWrite` is `X_R (P₁ ρ P₁) X_R + P₀ ρ P₀` — the two branches are written ASYMMETRICALLY,
  one carrying a record flip and one not.  Expanding a nested pair by hand gives four terms of three
  different shapes and every subsequent step has to case-split on which is which.  `recFlip R b`
  (`= X_R` on `true`, `= 1` on `false`) makes both branches one shape indexed by `b`, so the nested
  expansion is a single `Bool`-indexed statement and the four-term regrouping the second correction
  needs (`MeasPChannel.cond_on_record_four`) reads off it directly.

  ## ⚠ WHAT THE COMMUTATION HYPOTHESES ARE ACTUALLY FOR

  `axisMeasWrite_conj` is the step that lets the FIRST correction's `Z_Q` pass through the SECOND
  measurement's `axisMeasWrite` and land on the state.  Without it the first correction's output is
  not in `axisMeasWrite` form and `cond_on_record_four` cannot see its branches.  The hypotheses are
  wire-disjointness facts (`Q ≠ A`, `Q ≠ R₁`), not physics.
-/
import FormalRV.PPM.Proofs.QuarterRotGadget
import FormalRV.QParamSpec.QParamMeaning

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.QuarterRotAssembly

open FormalRV.Framework
open FormalRV.BQAlgo
open Complex
open Matrix
open FormalRV.PPM.Proofs.PauliProjectors
open FormalRV.PPM.Proofs.MeasPChannel
open FormalRV.PPM.Proofs.MeasBridge
open FormalRV.PPM.Proofs.QuarterRotGadget
open FormalRV.PPM.Proofs.QuarterRotLift
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParamSpec.QParamSpec.Meaning (resetAt resetChain forgetRest)

/-! ## §1 THE RECORD FLIP, AS A `Bool`-INDEXED OPERATOR

★ `axisMeasWrite`'s two branches differ by whether the record is flipped.  Naming that flip as a
function of the outcome turns an asymmetric two-term sum into one uniform indexed term. -/

/-- The flip the measurement writes onto the record wire on outcome `b`. -/
noncomputable def recFlip (dim R : Nat) (b : Bool) : Square dim :=
  if b then pad_u dim R σx else 1

theorem recFlip_false (dim R : Nat) : recFlip dim R false = 1 := by
  simp [recFlip]

theorem recFlip_true (dim R : Nat) : recFlip dim R true = pad_u dim R σx := by
  simp [recFlip]

/-- `σx` padded to a wire is Hermitian. -/
theorem padX_op_herm (dim R : Nat) : (pad_u dim R σx)ᴴ = pad_u dim R σx := by
  rw [pad_u_conjTranspose]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]

theorem recFlip_herm (dim R : Nat) (b : Bool) : (recFlip dim R b)ᴴ = recFlip dim R b := by
  cases b
  · rw [recFlip_false]; exact Matrix.conjTranspose_one
  · rw [recFlip_true]; exact padX_op_herm dim R

/-- ★★★ **`axisMeasWrite` AS ONE `Bool`-INDEXED SUM.**  Definitionally the same thing; the point is
that both branches now have the SAME shape, which is what makes §3's nesting a one-liner. -/
theorem axisMeasWrite_eq_sum (dim R : Nat) (P : SAInv dim) (τ : DensityMat dim) :
    axisMeasWrite dim R P τ
      = recFlip dim R true * (P.proj true * τ * P.proj true) * recFlip dim R true
        + recFlip dim R false * (P.proj false * τ * P.proj false) * recFlip dim R false := by
  rw [axisMeasWrite, recFlip_true, recFlip_false, Matrix.one_mul, Matrix.mul_one]

/-! ## §2 ★★★★★ **CONJUGATION PASSES THROUGH A MEASUREMENT WRITE**

★★ THIS IS THE STEP THE FIRST CORRECTION NEEDS.  `cond_on_nested` leaves the corrected branch as
`Z_Q · axisMeasWrite R₁ P₁ (…) · Z_Q`.  For the SECOND correction to see its two branches, that has
to be back in `axisMeasWrite` form — i.e. `Z_Q` has to move inside.  It does, because `Z_Q` lives on
a wire that is neither the ancilla `P₁` reads nor the record `R₁` writes. -/

theorem axisMeasWrite_conj (dim R : Nat) (P : SAInv dim) (U : Square dim) (τ : DensityMat dim)
    (hUP : ∀ b : Bool, U * P.proj b = P.proj b * U)
    (hUX : U * pad_u dim R σx = pad_u dim R σx * U) :
    U * axisMeasWrite dim R P τ * Uᴴ = axisMeasWrite dim R P (U * τ * Uᴴ) := by
  -- the adjoint commutations, from the hypotheses and Hermitian-ness of the two operators
  have hUhP : ∀ b : Bool, P.proj b * Uᴴ = Uᴴ * P.proj b := by
    intro b
    have h := congrArg Matrix.conjTranspose (hUP b)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, SAInv.proj_herm] at h
    exact h
  have hUhX : pad_u dim R σx * Uᴴ = Uᴴ * pad_u dim R σx := by
    have h := congrArg Matrix.conjTranspose hUX
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, padX_op_herm] at h
    exact h
  -- ★ the projector sandwich, at either outcome
  have key : ∀ b : Bool, U * (P.proj b * τ * P.proj b) * Uᴴ
      = P.proj b * (U * τ * Uᴴ) * P.proj b := by
    intro b
    calc U * (P.proj b * τ * P.proj b) * Uᴴ
        = ((U * P.proj b) * τ) * (P.proj b * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = ((P.proj b * U) * τ) * (Uᴴ * P.proj b) := by rw [hUP b, hUhP b]
      _ = P.proj b * (U * τ * Uᴴ) * P.proj b := by simp only [Matrix.mul_assoc]
  -- ★ …and the same with the record flip wrapped around it
  have keyF : U * (pad_u dim R σx * (P.proj true * τ * P.proj true) * pad_u dim R σx) * Uᴴ
      = pad_u dim R σx * (P.proj true * (U * τ * Uᴴ) * P.proj true) * pad_u dim R σx := by
    calc U * (pad_u dim R σx * (P.proj true * τ * P.proj true) * pad_u dim R σx) * Uᴴ
        = (U * pad_u dim R σx) * (P.proj true * τ * P.proj true) * (pad_u dim R σx * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = (pad_u dim R σx * U) * (P.proj true * τ * P.proj true) * (Uᴴ * pad_u dim R σx) := by
          rw [hUX, hUhX]
      _ = pad_u dim R σx * (U * (P.proj true * τ * P.proj true) * Uᴴ) * pad_u dim R σx := by
          simp only [Matrix.mul_assoc]
      _ = pad_u dim R σx * (P.proj true * (U * τ * Uᴴ) * P.proj true) * pad_u dim R σx := by
          rw [key true]
  rw [axisMeasWrite, axisMeasWrite, Matrix.mul_add, Matrix.add_mul, keyF, key false]

#print axioms axisMeasWrite_conj

/-! ## §3 ★★★★★★ **THE NESTED PAIR, AS FOUR UNIFORM BRANCHES**

★★★ This is the shape `QuarterRotGadget` §11 consumes.  The two records are written independently,
so each `(b₀, b₁)` term carries its OWN pair of flips and its own pair of projectors — and the
projectors sit together, with the flips outside, because they live on disjoint wires. -/

/-- One `(b₀, b₁)` term of the nested pair: both projectors applied, both records flipped. -/
noncomputable def nestedTerm (dim R0 R1 : Nat) (P0 P1 : SAInv dim) (b0 b1 : Bool)
    (σ : DensityMat dim) : DensityMat dim :=
  (recFlip dim R1 b1 * recFlip dim R0 b0)
    * (P1.proj b1 * P0.proj b0 * σ * P0.proj b0 * P1.proj b1)
    * (recFlip dim R0 b0 * recFlip dim R1 b1)

/-- ★★★★★★ **THE FOUR-TERM EXPANSION.**  `measP_pair_channel` produces the left side; §11 consumes
the right side.  The hypotheses are wire-disjointness: the outer measurement's projector and record
flip both commute with the inner measurement's record flip. -/
theorem axisMeasWrite_nested_four (dim R0 R1 : Nat) (P0 P1 : SAInv dim) (σ : DensityMat dim)
    (hP1F0 : ∀ b : Bool, P1.proj b * pad_u dim R0 σx = pad_u dim R0 σx * P1.proj b)
    (hF1F0 : pad_u dim R1 σx * pad_u dim R0 σx = pad_u dim R0 σx * pad_u dim R1 σx) :
    axisMeasWrite dim R1 P1 (axisMeasWrite dim R0 P0 σ)
      = (nestedTerm dim R0 R1 P0 P1 true true σ + nestedTerm dim R0 R1 P0 P1 false true σ)
        + (nestedTerm dim R0 R1 P0 P1 true false σ + nestedTerm dim R0 R1 P0 P1 false false σ) := by
  -- ★ the flips commute past the outer projector at BOTH outcomes, uniformly
  have hcomm : ∀ b0 b1 : Bool,
      P1.proj b1 * recFlip dim R0 b0 = recFlip dim R0 b0 * P1.proj b1 := by
    intro b0 b1
    cases b0
    · rw [recFlip_false, Matrix.mul_one, Matrix.one_mul]
    · rw [recFlip_true]; exact hP1F0 b1
  have hcommF : ∀ b0 b1 : Bool,
      recFlip dim R1 b1 * recFlip dim R0 b0 = recFlip dim R0 b0 * recFlip dim R1 b1 := by
    intro b0 b1
    cases b0
    · rw [recFlip_false, Matrix.mul_one, Matrix.one_mul]
    · cases b1
      · rw [recFlip_false, Matrix.mul_one, Matrix.one_mul]
      · rw [recFlip_true, recFlip_true]; exact hF1F0
  -- ★ the outer write, applied to ONE inner branch
  have hone : ∀ b0 : Bool,
      axisMeasWrite dim R1 P1
          (recFlip dim R0 b0 * (P0.proj b0 * σ * P0.proj b0) * recFlip dim R0 b0)
        = nestedTerm dim R0 R1 P0 P1 b0 true σ + nestedTerm dim R0 R1 P0 P1 b0 false σ := by
    intro b0
    rw [axisMeasWrite_eq_sum, nestedTerm, nestedTerm]
    congr 1 <;>
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P1.proj _) (recFlip dim R0 b0), hcomm b0 _]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (P0.proj b0) (recFlip dim R0 b0),
            ← Matrix.mul_assoc (P0.proj b0 * recFlip dim R0 b0) (P1.proj _)]
        rw [Matrix.mul_assoc (P0.proj b0), ← hcomm b0 _]
        simp only [Matrix.mul_assoc]
  rw [axisMeasWrite_eq_sum dim R0 P0 σ, axisMeasWrite_add, hone true, hone false]
  abel

#print axioms axisMeasWrite_nested_four


/-! ## §4 ★★★★★ **WHICH BRANCH WROTE WHICH RECORD**

★★★ `cond_on_record_four` routes a correction by asking, of each of the four terms, whether its
record reads `1` (`SetAt`) or `0` (`CleanAt`).  §4 answers that for `nestedTerm`, and the answer is
the whole point of the `recFlip` indexing: **the `b₀` branch is `SetAt R₀` exactly when `b₀` is
`true`**, uniformly in `b₁`, because the only thing distinguishing them is `recFlip R₀ b₀`.

⚠ THE OUTER MEASUREMENT'S FLIP MUST BE CARRIED PAST THE INNER ONE.  On the `b₀ = true` branch the
term reads `(F₁ X_{R₀}) · M · (X_{R₀} F₁)`, and `setAt_of_cleanAt` wants `X_{R₀} · (clean) · X_{R₀}`.
Getting there needs `F₁` and `X_{R₀}` to commute — a disjointness fact, and the hypothesis is stated
rather than assumed. -/

/-- The `b₀ = false` branch, with the (identity) inner flip removed. -/
theorem nestedTerm_false_shape (dim R0 R1 : Nat) (P0 P1 : SAInv dim) (b1 : Bool)
    (σ : DensityMat dim) :
    nestedTerm dim R0 R1 P0 P1 false b1 σ
      = recFlip dim R1 b1
          * (P1.proj b1 * (P0.proj false * σ * P0.proj false) * P1.proj b1)
          * recFlip dim R1 b1 := by
  rw [nestedTerm, recFlip_false, Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- The `b₀ = true` branch, with `X_{R₀}` pulled to the OUTSIDE — the shape `setAt_of_cleanAt` wants. -/
theorem nestedTerm_true_shape (dim R0 R1 : Nat) (P0 P1 : SAInv dim) (b1 : Bool)
    (σ : DensityMat dim)
    (hF1F0 : pad_u dim R1 σx * pad_u dim R0 σx = pad_u dim R0 σx * pad_u dim R1 σx) :
    nestedTerm dim R0 R1 P0 P1 true b1 σ
      = pad_u dim R0 σx
          * (recFlip dim R1 b1
              * (P1.proj b1 * (P0.proj true * σ * P0.proj true) * P1.proj b1)
              * recFlip dim R1 b1)
          * pad_u dim R0 σx := by
  have hswap : recFlip dim R1 b1 * pad_u dim R0 σx = pad_u dim R0 σx * recFlip dim R1 b1 := by
    cases b1
    · rw [recFlip_false, Matrix.mul_one, Matrix.one_mul]
    · rw [recFlip_true]; exact hF1F0
  have hswap' : pad_u dim R0 σx * recFlip dim R1 b1 = recFlip dim R1 b1 * pad_u dim R0 σx :=
    hswap.symm
  rw [nestedTerm, recFlip_true]
  calc (recFlip dim R1 b1 * pad_u dim R0 σx)
          * (P1.proj b1 * P0.proj true * σ * P0.proj true * P1.proj b1)
          * (pad_u dim R0 σx * recFlip dim R1 b1)
      = (pad_u dim R0 σx * recFlip dim R1 b1)
          * (P1.proj b1 * P0.proj true * σ * P0.proj true * P1.proj b1)
          * (recFlip dim R1 b1 * pad_u dim R0 σx) := by rw [hswap, hswap']
    _ = pad_u dim R0 σx
          * (recFlip dim R1 b1
              * (P1.proj b1 * (P0.proj true * σ * P0.proj true) * P1.proj b1)
              * recFlip dim R1 b1)
          * pad_u dim R0 σx := by simp only [Matrix.mul_assoc]

/-- ★ **THE COMMON CORE, GENERAL IN THE WIRE BEING CLASSIFIED.**  Everything except the flip on
`W` itself preserves `CleanAt W`.  ★★ Stated over an ARBITRARY flip wire `F` so the `R₀` and the
`R₁` classification are the same lemma read two ways — `(W,F) = (R₀,R₁)` and `(W,F) = (R₁,R₀)`. -/
theorem core_cleanAt (dim W F : Nat) (P0 P1 : SAInv dim) (b0 b1 bf : Bool)
    (σ : DensityMat dim) (hσ : CleanAt dim W σ)
    (hP0 : BaseUCom.proj W dim false * P0.proj b0 = P0.proj b0 * BaseUCom.proj W dim false)
    (hP1 : BaseUCom.proj W dim false * P1.proj b1 = P1.proj b1 * BaseUCom.proj W dim false)
    (hF : BaseUCom.proj W dim false * pad_u dim F σx
        = pad_u dim F σx * BaseUCom.proj W dim false) :
    CleanAt dim W
      (recFlip dim F bf
        * (P1.proj b1 * (P0.proj b0 * σ * P0.proj b0) * P1.proj b1)
        * recFlip dim F bf) := by
  have h1 : CleanAt dim W (P0.proj b0 * σ * P0.proj b0) := by
    have h := MeasBridge.cleanAt_conj dim W (P0.proj b0) hP0 σ hσ
    rwa [SAInv.proj_herm] at h
  have h2 : CleanAt dim W
      (P1.proj b1 * (P0.proj b0 * σ * P0.proj b0) * P1.proj b1) := by
    have h := MeasBridge.cleanAt_conj dim W (P1.proj b1) hP1 _ h1
    rwa [SAInv.proj_herm] at h
  cases bf
  · rw [recFlip_false, Matrix.mul_one, Matrix.one_mul]; exact h2
  · rw [recFlip_true]
    have h := MeasBridge.cleanAt_conj dim W (pad_u dim F σx) hF _ h2
    rwa [padX_op_herm] at h

/-- ★★★★ **THE `b₀ = false` BRANCH DID NOT WRITE `m[0]`.** -/
theorem nestedTerm_cleanAt_R0 (dim R0 R1 : Nat) (P0 P1 : SAInv dim) (b1 : Bool)
    (σ : DensityMat dim) (hσ : CleanAt dim R0 σ)
    (hP0 : BaseUCom.proj R0 dim false * P0.proj false = P0.proj false * BaseUCom.proj R0 dim false)
    (hP1 : BaseUCom.proj R0 dim false * P1.proj b1 = P1.proj b1 * BaseUCom.proj R0 dim false)
    (hF1 : BaseUCom.proj R0 dim false * pad_u dim R1 σx
        = pad_u dim R1 σx * BaseUCom.proj R0 dim false) :
    CleanAt dim R0 (nestedTerm dim R0 R1 P0 P1 false b1 σ) := by
  rw [nestedTerm_false_shape]
  exact core_cleanAt dim R0 R1 P0 P1 false b1 b1 σ hσ hP0 hP1 hF1

/-- ★★★★ **THE `b₀ = true` BRANCH DID WRITE `m[0]`** — so the `when m[0]` correction selects it. -/
theorem nestedTerm_setAt_R0 (dim R0 R1 : Nat) (hR0 : R0 < dim) (P0 P1 : SAInv dim) (b1 : Bool)
    (σ : DensityMat dim) (hσ : CleanAt dim R0 σ)
    (hP0 : BaseUCom.proj R0 dim false * P0.proj true = P0.proj true * BaseUCom.proj R0 dim false)
    (hP1 : BaseUCom.proj R0 dim false * P1.proj b1 = P1.proj b1 * BaseUCom.proj R0 dim false)
    (hF1 : BaseUCom.proj R0 dim false * pad_u dim R1 σx
        = pad_u dim R1 σx * BaseUCom.proj R0 dim false)
    (hF1F0 : pad_u dim R1 σx * pad_u dim R0 σx = pad_u dim R0 σx * pad_u dim R1 σx) :
    SetAt dim R0 (nestedTerm dim R0 R1 P0 P1 true b1 σ) := by
  rw [nestedTerm_true_shape dim R0 R1 P0 P1 b1 σ hF1F0]
  exact setAt_of_cleanAt dim R0 hR0 _
    (core_cleanAt dim R0 R1 P0 P1 true b1 b1 σ hσ hP0 hP1 hF1)

#print axioms nestedTerm_cleanAt_R0
#print axioms nestedTerm_setAt_R0


/-! ## §5 ★★★★★ **THE MIRROR AT `R₁` — and it is CHEAPER, for a structural reason**

★★ At `R₀` the flip sits INSIDE the outer measurement's flip, so pulling it out cost a commutation
hypothesis (§4 `hF1F0`).  At `R₁` the flip is ALREADY outermost — `nestedTerm`'s left factor is
`recFlip R₁ b₁ * recFlip R₀ b₀` — so `setAt_of_cleanAt` applies after pure re-association and NO
commutation is needed.  ⚠ That asymmetry is real, not an artifact of how I wrote it: the second
measurement genuinely runs after the first, and its record is written last. -/

/-- The `b₁ = false` branch, with the (identity) outer flip removed. -/
theorem nestedTerm_b1_false_shape (dim R0 R1 : Nat) (P0 P1 : SAInv dim) (b0 : Bool)
    (σ : DensityMat dim) :
    nestedTerm dim R0 R1 P0 P1 b0 false σ
      = recFlip dim R0 b0
          * (P1.proj false * (P0.proj b0 * σ * P0.proj b0) * P1.proj false)
          * recFlip dim R0 b0 := by
  rw [nestedTerm, recFlip_false, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- The `b₁ = true` branch.  ★ Pure re-association — `X_{R₁}` is already on the outside. -/
theorem nestedTerm_b1_true_shape (dim R0 R1 : Nat) (P0 P1 : SAInv dim) (b0 : Bool)
    (σ : DensityMat dim) :
    nestedTerm dim R0 R1 P0 P1 b0 true σ
      = pad_u dim R1 σx
          * (recFlip dim R0 b0
              * (P1.proj true * (P0.proj b0 * σ * P0.proj b0) * P1.proj true)
              * recFlip dim R0 b0)
          * pad_u dim R1 σx := by
  rw [nestedTerm, recFlip_true]
  simp only [Matrix.mul_assoc]

/-- ★★★★ **THE `b₁ = false` BRANCH DID NOT WRITE `m[1]`.** -/
theorem nestedTerm_cleanAt_R1 (dim R0 R1 : Nat) (P0 P1 : SAInv dim) (b0 : Bool)
    (σ : DensityMat dim) (hσ : CleanAt dim R1 σ)
    (hP0 : BaseUCom.proj R1 dim false * P0.proj b0 = P0.proj b0 * BaseUCom.proj R1 dim false)
    (hP1 : BaseUCom.proj R1 dim false * P1.proj false
        = P1.proj false * BaseUCom.proj R1 dim false)
    (hF0 : BaseUCom.proj R1 dim false * pad_u dim R0 σx
        = pad_u dim R0 σx * BaseUCom.proj R1 dim false) :
    CleanAt dim R1 (nestedTerm dim R0 R1 P0 P1 b0 false σ) := by
  rw [nestedTerm_b1_false_shape]
  exact core_cleanAt dim R1 R0 P0 P1 b0 false b0 σ hσ hP0 hP1 hF0

/-- ★★★★ **THE `b₁ = true` BRANCH DID WRITE `m[1]`** — so the `when m[1]` correction selects it. -/
theorem nestedTerm_setAt_R1 (dim R0 R1 : Nat) (hR1 : R1 < dim) (P0 P1 : SAInv dim) (b0 : Bool)
    (σ : DensityMat dim) (hσ : CleanAt dim R1 σ)
    (hP0 : BaseUCom.proj R1 dim false * P0.proj b0 = P0.proj b0 * BaseUCom.proj R1 dim false)
    (hP1 : BaseUCom.proj R1 dim false * P1.proj true
        = P1.proj true * BaseUCom.proj R1 dim false)
    (hF0 : BaseUCom.proj R1 dim false * pad_u dim R0 σx
        = pad_u dim R0 σx * BaseUCom.proj R1 dim false) :
    SetAt dim R1 (nestedTerm dim R0 R1 P0 P1 b0 true σ) := by
  rw [nestedTerm_b1_true_shape]
  exact setAt_of_cleanAt dim R1 hR1 _
    (core_cleanAt dim R1 R0 P0 P1 b0 true b0 σ hσ hP0 hP1 hF0)

#print axioms nestedTerm_cleanAt_R1
#print axioms nestedTerm_setAt_R1


/-! ## §6 ★★★★★★ **THE TWO CORRECTIONS, ROUTED — `Z^{b₀ ⊕ b₁}` FALLS OUT**

★★★ The `.qppm` writes `when m[0]: frame Z q` and `when m[1]: frame Z q` — two INDEPENDENT
conditionals, each applying the same `Z`.  §6 runs both against the four-term state and lands on

    b₀=T b₁=T → Z·Z = 1     b₀=F b₁=T → Z     b₀=T b₁=F → Z     b₀=F b₁=F → 1

which is `Z^{b₀ ⊕ b₁}` — exactly `QuarterRotGadget.corrZ`.  ⚠ THE `xor` IS NOT WRITTEN ANYWHERE IN
THE ARTIFACT.  It is a CONSEQUENCE of two separate conditionals both firing on the doubly-flagged
branch, and `hZ2` (`Z·Z = 1`) is where it comes from.  A development that assumed the correction was
`Z` on "the branches that need it" would have to say which those are, and would get the `(T,T)`
branch wrong — it needs NO correction, not one.

★ `Z` is abstract here (`hT`, `hZ2`) rather than `pad_u Q σz`, so §6 is about the ROUTING and cannot
accidentally depend on which Pauli the frame applies. -/

theorem corrections_route (dim R0 R1 : Nat) (hR0 : R0 < dim) (hR1 : R1 < dim)
    (P0 P1 : SAInv dim) (T : BaseCom dim) (Z : Square dim) (σ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = Z * τ * Z)
    (hZ2 : Z * Z = 1) (hZh : Zᴴ = Z)
    (hσ0 : CleanAt dim R0 σ) (hσ1 : CleanAt dim R1 σ)
    (hP0R0 : ∀ b : Bool,
      BaseUCom.proj R0 dim false * P0.proj b = P0.proj b * BaseUCom.proj R0 dim false)
    (hP1R0 : ∀ b : Bool,
      BaseUCom.proj R0 dim false * P1.proj b = P1.proj b * BaseUCom.proj R0 dim false)
    (hF1R0 : BaseUCom.proj R0 dim false * pad_u dim R1 σx
        = pad_u dim R1 σx * BaseUCom.proj R0 dim false)
    (hP0R1 : ∀ b : Bool,
      BaseUCom.proj R1 dim false * P0.proj b = P0.proj b * BaseUCom.proj R1 dim false)
    (hP1R1 : ∀ b : Bool,
      BaseUCom.proj R1 dim false * P1.proj b = P1.proj b * BaseUCom.proj R1 dim false)
    (hF0R1 : BaseUCom.proj R1 dim false * pad_u dim R0 σx
        = pad_u dim R0 σx * BaseUCom.proj R1 dim false)
    (hP1F0 : ∀ b : Bool, P1.proj b * pad_u dim R0 σx = pad_u dim R0 σx * P1.proj b)
    (hF1F0 : pad_u dim R1 σx * pad_u dim R0 σx = pad_u dim R0 σx * pad_u dim R1 σx)
    (hZR1t : BaseUCom.proj R1 dim true * Z = Z * BaseUCom.proj R1 dim true)
    (hZR1f : BaseUCom.proj R1 dim false * Z = Z * BaseUCom.proj R1 dim false) :
    c_eval (Com.meas R1 T Com.cskip)
        (c_eval (Com.meas R0 T Com.cskip)
          (axisMeasWrite dim R1 P1 (axisMeasWrite dim R0 P0 σ)))
      = (nestedTerm dim R0 R1 P0 P1 true true σ
          + Z * nestedTerm dim R0 R1 P0 P1 false true σ * Z)
        + (Z * nestedTerm dim R0 R1 P0 P1 true false σ * Z
          + nestedTerm dim R0 R1 P0 P1 false false σ) := by
  -- ── who wrote m[0] ──────────────────────────────────────────────────────────────────────────
  have s_tt : SetAt dim R0 (nestedTerm dim R0 R1 P0 P1 true true σ) :=
    nestedTerm_setAt_R0 dim R0 R1 hR0 P0 P1 true σ hσ0 (hP0R0 true) (hP1R0 true) hF1R0 hF1F0
  have s_tf : SetAt dim R0 (nestedTerm dim R0 R1 P0 P1 true false σ) :=
    nestedTerm_setAt_R0 dim R0 R1 hR0 P0 P1 false σ hσ0 (hP0R0 true) (hP1R0 false) hF1R0 hF1F0
  have c_ft : CleanAt dim R0 (nestedTerm dim R0 R1 P0 P1 false true σ) :=
    nestedTerm_cleanAt_R0 dim R0 R1 P0 P1 true σ hσ0 (hP0R0 false) (hP1R0 true) hF1R0
  have c_ff : CleanAt dim R0 (nestedTerm dim R0 R1 P0 P1 false false σ) :=
    nestedTerm_cleanAt_R0 dim R0 R1 P0 P1 false σ hσ0 (hP0R0 false) (hP1R0 false) hF1R0
  -- ── who wrote m[1] (the `Z`-corrected terms included) ────────────────────────────────────────
  have s1_ft : SetAt dim R1 (nestedTerm dim R0 R1 P0 P1 false true σ) :=
    nestedTerm_setAt_R1 dim R0 R1 hR1 P0 P1 false σ hσ1 (hP0R1 false) (hP1R1 true) hF0R1
  have c1_ff : CleanAt dim R1 (nestedTerm dim R0 R1 P0 P1 false false σ) :=
    nestedTerm_cleanAt_R1 dim R0 R1 P0 P1 false σ hσ1 (hP0R1 false) (hP1R1 false) hF0R1
  have s1_tt : SetAt dim R1 (Z * nestedTerm dim R0 R1 P0 P1 true true σ * Z) := by
    have h := setAt_conj dim R1 Z hZR1t _
      (nestedTerm_setAt_R1 dim R0 R1 hR1 P0 P1 true σ hσ1 (hP0R1 true) (hP1R1 true) hF0R1)
    rwa [hZh] at h
  have c1_tf : CleanAt dim R1 (Z * nestedTerm dim R0 R1 P0 P1 true false σ * Z) := by
    have h := MeasBridge.cleanAt_conj dim R1 Z hZR1f _
      (nestedTerm_cleanAt_R1 dim R0 R1 P0 P1 true σ hσ1 (hP0R1 true) (hP1R1 false) hF0R1)
    rwa [hZh] at h
  -- ★ the doubly-flagged branch is corrected TWICE, and `Z·Z = 1` is what makes that a no-op
  have hcollapse : Z * (Z * nestedTerm dim R0 R1 P0 P1 true true σ * Z) * Z
      = nestedTerm dim R0 R1 P0 P1 true true σ := by
    calc Z * (Z * nestedTerm dim R0 R1 P0 P1 true true σ * Z) * Z
        = (Z * Z) * nestedTerm dim R0 R1 P0 P1 true true σ * (Z * Z) := by
          simp only [Matrix.mul_assoc]
      _ = nestedTerm dim R0 R1 P0 P1 true true σ := by
          rw [hZ2, Matrix.one_mul, Matrix.mul_one]
  -- ── the two conditionals, in order ───────────────────────────────────────────────────────────
  rw [axisMeasWrite_nested_four dim R0 R1 P0 P1 σ hP1F0 hF1F0,
      cond_on_record_four dim R0 T _ _ _ _ s_tt s_tf c_ft c_ff,
      hT (nestedTerm dim R0 R1 P0 P1 true true σ + nestedTerm dim R0 R1 P0 P1 true false σ),
      Matrix.mul_add, Matrix.add_mul,
      cond_on_record_four dim R1 T _ _ _ _ s1_tt s1_ft c1_tf c1_ff,
      hT (Z * nestedTerm dim R0 R1 P0 P1 true true σ * Z
            + nestedTerm dim R0 R1 P0 P1 false true σ),
      Matrix.mul_add, Matrix.add_mul, hcollapse]

#print axioms corrections_route


/-! ## §7 ★★★★★★ **THE BRIDGE — what §6 produced IS what §11 collapses**

★★★ §6 ends on `corr · nestedTerm · corr`; §11 consumes `branchTerm`.  They differ only in
bookkeeping: `nestedTerm` carries the two record flips on the outside and keeps the correction
separate, `branchTerm` folds the correction into the Kraus operator and knows nothing about records.
§7 is the equality, and after it the two halves of this development meet. -/

/-- `σz` padded to a wire is Hermitian. -/
theorem padZ_op_herm (dim Q : Nat) : (pad_u dim Q σz)ᴴ = pad_u dim Q σz := by
  rw [pad_u_conjTranspose]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz, Matrix.conjTranspose_apply]

theorem corrZ_herm (dim Q : Nat) (b0 b1 : Bool) : (corrZ dim Q b0 b1)ᴴ = corrZ dim Q b0 b1 := by
  rw [corrZ]
  split
  · exact padZ_op_herm dim Q
  · exact Matrix.conjTranspose_one

/-- ★★★ **`branchTerm` IS `corr · core · corr`.**  The Kraus form of §11 unfolded into the shape §6
produces: the correction outside, the two projectors sandwiching the state. -/
theorem branchTerm_eq_corr_core (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (b0 b1 : Bool) (σ : DensityMat dim) :
    branchTerm dim Q A hQ hA hQA b0 b1 σ
      = corrZ dim Q b0 b1
          * ((padX dim A hA).proj b1 * (padZZ dim Q A hQ hA hQA).proj b0 * σ
              * (padZZ dim Q A hQ hA hQA).proj b0 * (padX dim A hA).proj b1)
          * corrZ dim Q b0 b1 := by
  rw [branchTerm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      SAInv.proj_herm, SAInv.proj_herm, corrZ_herm]
  simp only [Matrix.mul_assoc]

/-- ★★★ **A CONJUGATION ON A DISJOINT WIRE SLIDES PAST BOTH RECORD FLIPS.**  ⚠ The hypotheses are
exactly wire-disjointness (`Q ≠ R₀`, `Q ≠ R₁`); at colliding wires this is FALSE and the statement
will not instantiate. -/
theorem nestedTerm_conj_out (dim R0 R1 : Nat) (P0 P1 : SAInv dim) (b0 b1 : Bool)
    (σ : DensityMat dim) (U : Square dim)
    (hUF0 : U * recFlip dim R0 b0 = recFlip dim R0 b0 * U)
    (hUF1 : U * recFlip dim R1 b1 = recFlip dim R1 b1 * U) :
    U * nestedTerm dim R0 R1 P0 P1 b0 b1 σ * U
      = (recFlip dim R1 b1 * recFlip dim R0 b0)
          * (U * (P1.proj b1 * P0.proj b0 * σ * P0.proj b0 * P1.proj b1) * U)
          * (recFlip dim R0 b0 * recFlip dim R1 b1) := by
  -- ★ the flip PAIR commutes with `U`, in both the left and the right grouping
  have hUFF : U * (recFlip dim R1 b1 * recFlip dim R0 b0)
      = (recFlip dim R1 b1 * recFlip dim R0 b0) * U := by
    rw [← Matrix.mul_assoc, hUF1, Matrix.mul_assoc, hUF0, ← Matrix.mul_assoc]
  have hFFU : (recFlip dim R0 b0 * recFlip dim R1 b1) * U
      = U * (recFlip dim R0 b0 * recFlip dim R1 b1) := by
    rw [Matrix.mul_assoc, ← hUF1, ← Matrix.mul_assoc, ← hUF0, Matrix.mul_assoc]
  rw [nestedTerm]
  calc U * ((recFlip dim R1 b1 * recFlip dim R0 b0)
          * (P1.proj b1 * P0.proj b0 * σ * P0.proj b0 * P1.proj b1)
          * (recFlip dim R0 b0 * recFlip dim R1 b1)) * U
      = (U * (recFlip dim R1 b1 * recFlip dim R0 b0))
          * (P1.proj b1 * P0.proj b0 * σ * P0.proj b0 * P1.proj b1)
          * ((recFlip dim R0 b0 * recFlip dim R1 b1) * U) := by
        simp only [Matrix.mul_assoc]
    _ = ((recFlip dim R1 b1 * recFlip dim R0 b0) * U)
          * (P1.proj b1 * P0.proj b0 * σ * P0.proj b0 * P1.proj b1)
          * (U * (recFlip dim R0 b0 * recFlip dim R1 b1)) := by
        rw [hUFF, hFFU]
    _ = (recFlip dim R1 b1 * recFlip dim R0 b0)
          * (U * (P1.proj b1 * P0.proj b0 * σ * P0.proj b0 * P1.proj b1) * U)
          * (recFlip dim R0 b0 * recFlip dim R1 b1) := by
        simp only [Matrix.mul_assoc]

/-- ★★★★★★ **THE BRIDGE.**  A corrected branch, as §6 leaves it, IS the record-flipped `branchTerm`
that §11 sums.  ★ After this the two halves of the development are joined: `measP_pair_channel` →
§3 → §6 → §7 → §11. -/
theorem corrected_term_eq_branchTerm (dim Q A R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) (b0 b1 : Bool) (σ : DensityMat dim)
    (hUF0 : corrZ dim Q b0 b1 * recFlip dim R0 b0 = recFlip dim R0 b0 * corrZ dim Q b0 b1)
    (hUF1 : corrZ dim Q b0 b1 * recFlip dim R1 b1 = recFlip dim R1 b1 * corrZ dim Q b0 b1) :
    corrZ dim Q b0 b1
        * nestedTerm dim R0 R1 (padZZ dim Q A hQ hA hQA) (padX dim A hA) b0 b1 σ
        * corrZ dim Q b0 b1
      = (recFlip dim R1 b1 * recFlip dim R0 b0)
          * branchTerm dim Q A hQ hA hQA b0 b1 σ
          * (recFlip dim R0 b0 * recFlip dim R1 b1) := by
  rw [nestedTerm_conj_out dim R0 R1 (padZZ dim Q A hQ hA hQA) (padX dim A hA) b0 b1 σ
        (corrZ dim Q b0 b1) hUF0 hUF1,
      branchTerm_eq_corr_core]

#print axioms branchTerm_eq_corr_core
#print axioms corrected_term_eq_branchTerm


/-! ## §8 ★★★★★★ **THE MEASUREMENT-AND-CORRECTION STAGE, AS ONE EQUATION**

★★★ §6 routed the corrections; §7 identified each corrected branch with a `branchTerm`.  §8 is the
composite: **the state after both measurements and both conditionals IS the record-flipped
`branchTerm` sum** — which is exactly what `QuarterRotGadget.quarterRot_four_branch_sum` collapses.

★ The `corrZ` values are what make the four cases uniform: `corrZ b b = 1` (no correction, or two
that cancel) and `corrZ b (!b) = Z`.  The `(T,T)` branch is corrected TWICE and therefore not at
all — see §6. -/

/-- Both outcomes agreeing means NO net correction — either none fired, or two did and cancelled. -/
theorem corrZ_same (dim Q : Nat) (b : Bool) : corrZ dim Q b b = 1 := by
  rw [corrZ, if_neg (by cases b <;> decide)]

/-- Outcomes disagreeing means exactly one conditional fired. -/
theorem corrZ_diff (dim Q : Nat) (b : Bool) : corrZ dim Q b (!b) = pad_u dim Q σz := by
  rw [corrZ, if_pos (by cases b <;> decide)]

/-- ★ The correction slides past EITHER record flip, at every outcome pair, from one disjointness
fact per record wire. -/
theorem corrZ_comm_recFlip (dim Q R : Nat) (b0 b1 bf : Bool)
    (h : pad_u dim Q σz * pad_u dim R σx = pad_u dim R σx * pad_u dim Q σz) :
    corrZ dim Q b0 b1 * recFlip dim R bf = recFlip dim R bf * corrZ dim Q b0 b1 := by
  rw [corrZ, recFlip]
  split <;> split
  · exact h
  · rw [Matrix.mul_one, Matrix.one_mul]
  · rw [Matrix.one_mul, Matrix.mul_one]
  · rfl

/-- ★★★★★★ **THE STAGE.**  Everything the gadget does between the prepared ancilla and the next
reset, as a single equation whose right-hand side is the sum `§11` collapses. -/
theorem stage_eq_branchTerm_sum (dim Q A R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) (hR0 : R0 < dim) (hR1 : R1 < dim)
    (T : BaseCom dim) (σ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hZ2 : pad_u dim Q σz * pad_u dim Q σz = 1)
    (hσ0 : CleanAt dim R0 σ) (hσ1 : CleanAt dim R1 σ)
    (hP0R0 : ∀ b : Bool, BaseUCom.proj R0 dim false * (padZZ dim Q A hQ hA hQA).proj b
        = (padZZ dim Q A hQ hA hQA).proj b * BaseUCom.proj R0 dim false)
    (hP1R0 : ∀ b : Bool, BaseUCom.proj R0 dim false * (padX dim A hA).proj b
        = (padX dim A hA).proj b * BaseUCom.proj R0 dim false)
    (hF1R0 : BaseUCom.proj R0 dim false * pad_u dim R1 σx
        = pad_u dim R1 σx * BaseUCom.proj R0 dim false)
    (hP0R1 : ∀ b : Bool, BaseUCom.proj R1 dim false * (padZZ dim Q A hQ hA hQA).proj b
        = (padZZ dim Q A hQ hA hQA).proj b * BaseUCom.proj R1 dim false)
    (hP1R1 : ∀ b : Bool, BaseUCom.proj R1 dim false * (padX dim A hA).proj b
        = (padX dim A hA).proj b * BaseUCom.proj R1 dim false)
    (hF0R1 : BaseUCom.proj R1 dim false * pad_u dim R0 σx
        = pad_u dim R0 σx * BaseUCom.proj R1 dim false)
    (hP1F0 : ∀ b : Bool, (padX dim A hA).proj b * pad_u dim R0 σx
        = pad_u dim R0 σx * (padX dim A hA).proj b)
    (hF1F0 : pad_u dim R1 σx * pad_u dim R0 σx = pad_u dim R0 σx * pad_u dim R1 σx)
    (hZR1t : BaseUCom.proj R1 dim true * pad_u dim Q σz
        = pad_u dim Q σz * BaseUCom.proj R1 dim true)
    (hZR1f : BaseUCom.proj R1 dim false * pad_u dim Q σz
        = pad_u dim Q σz * BaseUCom.proj R1 dim false)
    (hZF0 : pad_u dim Q σz * pad_u dim R0 σx = pad_u dim R0 σx * pad_u dim Q σz)
    (hZF1 : pad_u dim Q σz * pad_u dim R1 σx = pad_u dim R1 σx * pad_u dim Q σz) :
    c_eval (Com.meas R1 T Com.cskip)
        (c_eval (Com.meas R0 T Com.cskip)
          (axisMeasWrite dim R1 (padX dim A hA)
            (axisMeasWrite dim R0 (padZZ dim Q A hQ hA hQA) σ)))
      = ((recFlip dim R1 true * recFlip dim R0 true)
            * branchTerm dim Q A hQ hA hQA true true σ
            * (recFlip dim R0 true * recFlip dim R1 true)
          + (recFlip dim R1 true * recFlip dim R0 false)
            * branchTerm dim Q A hQ hA hQA false true σ
            * (recFlip dim R0 false * recFlip dim R1 true))
        + ((recFlip dim R1 false * recFlip dim R0 true)
            * branchTerm dim Q A hQ hA hQA true false σ
            * (recFlip dim R0 true * recFlip dim R1 false)
          + (recFlip dim R1 false * recFlip dim R0 false)
            * branchTerm dim Q A hQ hA hQA false false σ
            * (recFlip dim R0 false * recFlip dim R1 false)) := by
  have hZh : (pad_u dim Q σz)ᴴ = pad_u dim Q σz := padZ_op_herm dim Q
  -- ★ each corrected branch, identified with its `branchTerm`
  have e : ∀ b0 b1 : Bool,
      corrZ dim Q b0 b1
          * nestedTerm dim R0 R1 (padZZ dim Q A hQ hA hQA) (padX dim A hA) b0 b1 σ
          * corrZ dim Q b0 b1
        = (recFlip dim R1 b1 * recFlip dim R0 b0)
            * branchTerm dim Q A hQ hA hQA b0 b1 σ
            * (recFlip dim R0 b0 * recFlip dim R1 b1) := by
    intro b0 b1
    exact corrected_term_eq_branchTerm dim Q A R0 R1 hQ hA hQA b0 b1 σ
      (corrZ_comm_recFlip dim Q R0 b0 b1 b0 hZF0) (corrZ_comm_recFlip dim Q R1 b0 b1 b1 hZF1)
  -- ★ …with the `corrZ` values spelled out, so the four cases match §6's output
  have e_tt := e true true
  have e_ft := e false true
  have e_tf := e true false
  have e_ff := e false false
  rw [corrZ_same dim Q true, Matrix.one_mul, Matrix.mul_one] at e_tt
  rw [corrZ_same dim Q false, Matrix.one_mul, Matrix.mul_one] at e_ff
  rw [show corrZ dim Q false true = pad_u dim Q σz from corrZ_diff dim Q false] at e_ft
  rw [show corrZ dim Q true false = pad_u dim Q σz from corrZ_diff dim Q true] at e_tf
  rw [corrections_route dim R0 R1 hR0 hR1 (padZZ dim Q A hQ hA hQA) (padX dim A hA)
        T (pad_u dim Q σz) σ hT hZ2 hZh hσ0 hσ1 hP0R0 hP1R0 hF1R0 hP0R1 hP1R1 hF0R1
        hP1F0 hF1F0 hZR1t hZR1f,
      e_tt, e_ft, e_tf, e_ff]

#print axioms stage_eq_branchTerm_sum


/-! ## §9 ★★★★★★ **FORGETTING THE RECORDS — the branch-free form, in the SPEC'S OWN VOCABULARY**

★★★ §8 ends with the record flips still on the right-hand side, and they are REAL: the records hold
the outcomes.  The branch-free statement is reached by FORGETTING them — and "forget" is not an
invention for this proof, it is `QParamSpec`'s `forgetRest`, the operation the ket arm of
`specTriple` already uses.  So the gadget lands in the vocabulary the obligation is written in.

⚠ DUPLICATION, DECLARED.  `c_eval_resetAt` / `resetAt_blind_to_X` / `resetAt_comm_xConj` already
exist TWICE — `Corpus/Lookup/ListDriver.lean` and `Corpus/Primer/StabArm.lean`.  Importing either
would drag a whole corpus lane in for four 2×2 facts, so they are re-proved here.  ◻ They belong
next to `resetAt` in `QParamMeaning`; consolidating is a separate change and is deliberately NOT
done here, because that file is shared with other work in this tree. -/

theorem pad_sandwich (dim w : Nat) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMat dim) :
    pad_u dim w A * (pad_u dim w B * ρ * pad_u dim w C) * pad_u dim w D
      = pad_u dim w (A * B) * ρ * pad_u dim w (C * D) := by
  rw [← pad_u_mul_pad_u dim w B A, ← pad_u_mul_pad_u dim w D C]
  simp only [Matrix.mul_assoc]

theorem sx_projT_sx :
    σx * BaseUCom.bool_to_matrix true * σx = (BaseUCom.bool_to_matrix false : Square 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BaseUCom.bool_to_matrix, σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

theorem projF_sx_eq :
    BaseUCom.bool_to_matrix false * σx = σx * (BaseUCom.bool_to_matrix true : Square 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BaseUCom.bool_to_matrix, σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

theorem sx_projF_eq :
    σx * BaseUCom.bool_to_matrix false = (BaseUCom.bool_to_matrix true : Square 1) * σx := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BaseUCom.bool_to_matrix, σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

/-- `X` at a wire, as a padded `σx`.  ⚠ Local copy — see the §9 header. -/
theorem uc_eval_X_pad (dim w : Nat) :
    uc_eval (BaseUCom.X w : BaseUCom dim) = pad_u dim w σx := by
  show ueval_r dim w BaseUCom.U_X = _
  simp only [BaseUCom.U_X, ueval_r]
  rw [rotation_X]

/-- The reset, as an explicit two-Kraus channel.  ⚠ Local copy — see the §9 header. -/
theorem c_eval_resetAt (dim w : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) ρ
      = pad_u dim w (σx * BaseUCom.bool_to_matrix true) * ρ
          * pad_u dim w (BaseUCom.bool_to_matrix true * σx)
        + pad_u dim w (BaseUCom.bool_to_matrix false) * ρ
          * pad_u dim w (BaseUCom.bool_to_matrix false) := by
  have hPh : ∀ b : Bool, (BaseUCom.proj w dim b)ᴴ = BaseUCom.proj w dim b := by
    intro b
    show (pad_u dim w (BaseUCom.bool_to_matrix b))ᴴ = _
    rw [pad_u_conjTranspose]
    congr 1
    cases b <;>
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [BaseUCom.bool_to_matrix, proj0, proj1, Matrix.conjTranspose_apply]
  have hsx : (σx : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = σx := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  have hproj : ∀ b : Bool,
      BaseUCom.proj w dim b = pad_u dim w (BaseUCom.bool_to_matrix b) := fun _ => rfl
  show c_eval (Com.embedU (BaseUCom.X w))
        (BaseUCom.proj w dim true * ρ * (BaseUCom.proj w dim true)ᴴ)
      + c_eval (Com.cskip : BaseCom dim)
        (BaseUCom.proj w dim false * ρ * (BaseUCom.proj w dim false)ᴴ) = _
  rw [FormalRV.Framework.BaseCom.c_eval_embedU, FormalRV.Framework.BaseCom.c_eval_skip,
      hPh, hPh, uc_eval_X_pad, pad_u_conjTranspose, hsx]
  simp only [hproj]
  rw [pad_sandwich]

/-- ★★★★★ **THE RESET IS ADDITIVE** — so it distributes over the four branches. -/
theorem c_eval_resetAt_add (dim w : Nat) (ρ τ : DensityMat dim) :
    c_eval (resetAt dim w) (ρ + τ)
      = c_eval (resetAt dim w) ρ + c_eval (resetAt dim w) τ := by
  rw [c_eval_resetAt, c_eval_resetAt, c_eval_resetAt]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-- ★★★★★★ **THE RESET IS BLIND TO AN `X` ON ITS OWN WIRE** — this is what makes a record flip
invisible once the record has been forgotten. -/
theorem resetAt_blind_to_X (dim w : Nat) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) (pad_u dim w σx * ρ * pad_u dim w σx)
      = c_eval (resetAt dim w) ρ := by
  have hs : σx * (BaseUCom.bool_to_matrix true * σx)
      = (BaseUCom.bool_to_matrix false : Square 1) := by
    rw [← Matrix.mul_assoc]; exact sx_projT_sx
  rw [c_eval_resetAt, c_eval_resetAt, pad_sandwich, pad_sandwich, sx_projT_sx, hs,
      projF_sx_eq, sx_projF_eq, add_comm]

/-- ★★★★★ **A RESET ON ONE WIRE COMMUTES WITH A FLIP ON ANOTHER.** -/
theorem resetAt_comm_xConj (dim v w : Nat) (hvw : w ≠ v) (ρ : DensityMat dim) :
    c_eval (resetAt dim v) (pad_u dim w σx * ρ * pad_u dim w σx)
      = pad_u dim w σx * c_eval (resetAt dim v) ρ * pad_u dim w σx := by
  have hmove : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim v M * pad_u dim w σx = pad_u dim w σx * pad_u dim v M :=
    fun M => pad_u_disjoint_comm' dim v w M σx (Ne.symm hvw)
  have hmove' : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim w σx * pad_u dim v M = pad_u dim v M * pad_u dim w σx :=
    fun M => pad_u_disjoint_comm' dim w v σx M hvw
  rw [c_eval_resetAt, c_eval_resetAt, Matrix.mul_add, Matrix.add_mul]
  congr 1 <;>
  · simp only [← Matrix.mul_assoc, hmove]
    simp only [Matrix.mul_assoc, hmove']

/-- ★ A `recFlip` is either a flip or the identity, so blindness and commutation lift to it. -/
theorem resetAt_blind_to_recFlip (dim w : Nat) (b : Bool) (ρ : DensityMat dim) :
    c_eval (resetAt dim w) (recFlip dim w b * ρ * recFlip dim w b)
      = c_eval (resetAt dim w) ρ := by
  cases b
  · rw [recFlip_false, Matrix.one_mul, Matrix.mul_one]
  · rw [recFlip_true]; exact resetAt_blind_to_X dim w ρ

theorem resetAt_comm_recFlip (dim v w : Nat) (hvw : w ≠ v) (b : Bool) (ρ : DensityMat dim) :
    c_eval (resetAt dim v) (recFlip dim w b * ρ * recFlip dim w b)
      = recFlip dim w b * c_eval (resetAt dim v) ρ * recFlip dim w b := by
  cases b
  · rw [recFlip_false, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  · rw [recFlip_true]; exact resetAt_comm_xConj dim v w hvw ρ

/-- ★★★★★★ **FORGETTING BOTH RECORDS ERASES BOTH FLIPS** — uniformly in the outcome pair.  ★ This is
the step that makes the four branches indistinguishable once the records are gone, which is exactly
what lets §11's collapse apply. -/
theorem forget_two_blind (dim R0 R1 : Nat) (hR : R1 ≠ R0) (b0 b1 : Bool) (τ : DensityMat dim) :
    forgetRest dim [R0, R1]
        ((recFlip dim R1 b1 * recFlip dim R0 b0) * τ * (recFlip dim R0 b0 * recFlip dim R1 b1))
      = forgetRest dim [R0, R1] τ := by
  have hregroup : (recFlip dim R1 b1 * recFlip dim R0 b0) * τ
        * (recFlip dim R0 b0 * recFlip dim R1 b1)
      = recFlip dim R1 b1 * (recFlip dim R0 b0 * τ * recFlip dim R0 b0) * recFlip dim R1 b1 := by
    simp only [Matrix.mul_assoc]
  rw [forgetRest, forgetRest, hregroup]
  show c_eval (Com.useq (resetAt dim R0) (resetChain dim [R1])) _
      = c_eval (Com.useq (resetAt dim R0) (resetChain dim [R1])) _
  rw [FormalRV.Framework.BaseCom.c_eval_useq, FormalRV.Framework.BaseCom.c_eval_useq,
      resetAt_comm_recFlip dim R0 R1 hR b1, resetAt_blind_to_recFlip]
  show c_eval (Com.useq (resetAt dim R1) (resetChain dim [])) _
      = c_eval (Com.useq (resetAt dim R1) (resetChain dim [])) _
  rw [FormalRV.Framework.BaseCom.c_eval_useq, FormalRV.Framework.BaseCom.c_eval_useq,
      resetAt_blind_to_recFlip]

#print axioms resetAt_blind_to_X
#print axioms forget_two_blind

/-! ## §10 ★★★★★★ **THE GADGET, ENCAPSULATED — one equation, no outcomes, no records**

★★★ THIS IS THE STATEMENT EVERY LATER LAYER CITES.  Seen through `forgetRest` on the two record
wires — the ket arm's own notion of "the wires the `ensures` does not name" — the whole gadget is

    S on the data wire, and the resource ancilla dephased.

No `b₀`, no `b₁`, no `branchScalar`, no `corrZ`, no `recFlip`.  ★ `hGate_channel` composes three of
these into a Hadamard; the loop cites that once per trip.  Nothing above this line ever reopens a
measurement.

⚠ `dephaseX` IS STILL THERE AND MUST BE.  The gadget burns its ancilla (`QuarterRotGadget` §12), and
the NEXT rotation's emitted reset is what clears it.  Dropping it would make composition look free
and be wrong about the artifact. -/

theorem forget_two_eq (dim R0 R1 : Nat) (ρ : DensityMat dim) :
    forgetRest dim [R0, R1] ρ = c_eval (resetAt dim R1) (c_eval (resetAt dim R0) ρ) := by
  show c_eval (Com.useq (resetAt dim R0) (resetChain dim [R1])) ρ = _
  rw [FormalRV.Framework.BaseCom.c_eval_useq]
  show c_eval (Com.useq (resetAt dim R1) (resetChain dim [])) _ = _
  rw [FormalRV.Framework.BaseCom.c_eval_useq]
  rfl

theorem forget_two_add (dim R0 R1 : Nat) (ρ τ : DensityMat dim) :
    forgetRest dim [R0, R1] (ρ + τ)
      = forgetRest dim [R0, R1] ρ + forgetRest dim [R0, R1] τ := by
  rw [forget_two_eq, forget_two_eq, forget_two_eq, c_eval_resetAt_add, c_eval_resetAt_add]

/-- ★★★★★★ **THE ENCAPSULATION.** -/
theorem gadget_forgets_to_S (dim Q A R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hR : R1 ≠ R0)
    (T : BaseCom dim) (σ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hZ2 : pad_u dim Q σz * pad_u dim Q σz = 1)
    (hY : (padY dim A hA).proj false * σ = σ) (hσh : σᴴ = σ)
    (hσ0 : CleanAt dim R0 σ) (hσ1 : CleanAt dim R1 σ)
    (hP0R0 : ∀ b : Bool, BaseUCom.proj R0 dim false * (padZZ dim Q A hQ hA hQA).proj b
        = (padZZ dim Q A hQ hA hQA).proj b * BaseUCom.proj R0 dim false)
    (hP1R0 : ∀ b : Bool, BaseUCom.proj R0 dim false * (padX dim A hA).proj b
        = (padX dim A hA).proj b * BaseUCom.proj R0 dim false)
    (hF1R0 : BaseUCom.proj R0 dim false * pad_u dim R1 σx
        = pad_u dim R1 σx * BaseUCom.proj R0 dim false)
    (hP0R1 : ∀ b : Bool, BaseUCom.proj R1 dim false * (padZZ dim Q A hQ hA hQA).proj b
        = (padZZ dim Q A hQ hA hQA).proj b * BaseUCom.proj R1 dim false)
    (hP1R1 : ∀ b : Bool, BaseUCom.proj R1 dim false * (padX dim A hA).proj b
        = (padX dim A hA).proj b * BaseUCom.proj R1 dim false)
    (hF0R1 : BaseUCom.proj R1 dim false * pad_u dim R0 σx
        = pad_u dim R0 σx * BaseUCom.proj R1 dim false)
    (hP1F0 : ∀ b : Bool, (padX dim A hA).proj b * pad_u dim R0 σx
        = pad_u dim R0 σx * (padX dim A hA).proj b)
    (hF1F0 : pad_u dim R1 σx * pad_u dim R0 σx = pad_u dim R0 σx * pad_u dim R1 σx)
    (hZR1t : BaseUCom.proj R1 dim true * pad_u dim Q σz
        = pad_u dim Q σz * BaseUCom.proj R1 dim true)
    (hZR1f : BaseUCom.proj R1 dim false * pad_u dim Q σz
        = pad_u dim Q σz * BaseUCom.proj R1 dim false)
    (hZF0 : pad_u dim Q σz * pad_u dim R0 σx = pad_u dim R0 σx * pad_u dim Q σz)
    (hZF1 : pad_u dim Q σz * pad_u dim R1 σx = pad_u dim R1 σx * pad_u dim Q σz) :
    forgetRest dim [R0, R1]
        (c_eval (Com.meas R1 T Com.cskip)
          (c_eval (Com.meas R0 T Com.cskip)
            (axisMeasWrite dim R1 (padX dim A hA)
              (axisMeasWrite dim R0 (padZZ dim Q A hQ hA hQA) σ))))
      = forgetRest dim [R0, R1]
          (pad_u dim Q sMatrix2 * dephaseX dim A hA σ * (pad_u dim Q sMatrix2)ᴴ) := by
  have hreorder :
      (branchTerm dim Q A hQ hA hQA true true σ + branchTerm dim Q A hQ hA hQA false true σ)
        + (branchTerm dim Q A hQ hA hQA true false σ
            + branchTerm dim Q A hQ hA hQA false false σ)
      = (branchTerm dim Q A hQ hA hQA false false σ + branchTerm dim Q A hQ hA hQA true false σ)
        + (branchTerm dim Q A hQ hA hQA false true σ
            + branchTerm dim Q A hQ hA hQA true true σ) := by abel
  rw [stage_eq_branchTerm_sum dim Q A R0 R1 hQ hA hQA hR0 hR1 T σ hT hZ2 hσ0 hσ1
        hP0R0 hP1R0 hF1R0 hP0R1 hP1R1 hF0R1 hP1F0 hF1F0 hZR1t hZR1f hZF0 hZF1,
      forget_two_add, forget_two_add, forget_two_add,
      forget_two_blind dim R0 R1 hR true true,
      forget_two_blind dim R0 R1 hR false true,
      forget_two_blind dim R0 R1 hR true false,
      forget_two_blind dim R0 R1 hR false false,
      ← forget_two_add, ← forget_two_add, ← forget_two_add,
      hreorder,
      quarterRot_four_branch_sum dim Q A hQ hA hQA σ hY hσh]

#print axioms forget_two_add
#print axioms gadget_forgets_to_S


/-! ## §11 ★★★★★★ **THE HYPOTHESES ARE SATISFIABLE — from wire-distinctness ALONE**

⚠⚠ THIS SECTION IS AN ANTI-VACUITY OBLIGATION, NOT A CONVENIENCE.  §10 carries EIGHTEEN commutation
hypotheses.  If even one of them were unsatisfiable, `gadget_forgets_to_S` would be a theorem about
nothing and would still typecheck, still print clean axioms, and still read as progress — the exact
failure recorded in `unsatisfiable-hypothesis-passes-every-gate`.

§11 discharges all eighteen from FOUR wire bounds and SIX distinctness facts, which is the honest
side condition: the data wire, the resource ancilla and the two record wires must be four different
wires.  A caller supplies distinctness; nothing else.  ★ That the discharge SUCCEEDS is the proof
that the hypothesis set is consistent. -/

/-- A padded operator commutes with the `Z_Q Z_A` axis when its wire is neither `Q` nor `A`. -/
theorem pad_comm_padZZ (dim W Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hWQ : W ≠ Q) (hWA : W ≠ A) :
    pad_u dim W M * (padZZ dim Q A hQ hA hQA).op
      = (padZZ dim Q A hQ hA hQA).op * pad_u dim W M := by
  show pad_u dim W M * (pad_u dim Q σz * pad_u dim A σz)
      = (pad_u dim Q σz * pad_u dim A σz) * pad_u dim W M
  rw [← Matrix.mul_assoc, pad_u_disjoint_comm' dim W Q M σz hWQ, Matrix.mul_assoc,
      pad_u_disjoint_comm' dim W A M σz hWA, ← Matrix.mul_assoc]

/-- ★★★★★★ **THE GADGET, WITH ONLY WIRE-DISTINCTNESS ASKED OF THE CALLER.** -/
theorem gadget_forgets_to_S_of_distinct (dim Q A R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hQA : Q ≠ A) (hQR0 : Q ≠ R0) (hQR1 : Q ≠ R1)
    (hAR0 : A ≠ R0) (hAR1 : A ≠ R1) (hR10 : R1 ≠ R0)
    (T : BaseCom dim) (σ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hY : (padY dim A hA).proj false * σ = σ) (hσh : σᴴ = σ)
    (hσ0 : CleanAt dim R0 σ) (hσ1 : CleanAt dim R1 σ) :
    forgetRest dim [R0, R1]
        (c_eval (Com.meas R1 T Com.cskip)
          (c_eval (Com.meas R0 T Com.cskip)
            (axisMeasWrite dim R1 (padX dim A hA)
              (axisMeasWrite dim R0 (padZZ dim Q A hQ hA hQA) σ))))
      = forgetRest dim [R0, R1]
          (pad_u dim Q sMatrix2 * dephaseX dim A hA σ * (pad_u dim Q sMatrix2)ᴴ) := by
  have hZ2 : pad_u dim Q σz * pad_u dim Q σz = (1 : Square dim) := by
    rw [pad_u_mul_pad_u, σz_mul_σz, pad_u_id hQ]
  have hP0R0 : ∀ b : Bool, BaseUCom.proj R0 dim false * (padZZ dim Q A hQ hA hQA).proj b
      = (padZZ dim Q A hQ hA hQA).proj b * BaseUCom.proj R0 dim false := by
    intro b
    refine proj_comm_of_op_comm _ R0 b ?_
    exact pad_comm_padZZ dim R0 Q A hQ hA hQA _ (Ne.symm hQR0) (Ne.symm hAR0)
  have hP1R0 : ∀ b : Bool, BaseUCom.proj R0 dim false * (padX dim A hA).proj b
      = (padX dim A hA).proj b * BaseUCom.proj R0 dim false := by
    intro b
    refine proj_comm_of_op_comm _ R0 b ?_
    exact MeasBridge.projA_comm_pad dim R0 A hR0 hA (Ne.symm hAR0) σx
  have hF1R0 : BaseUCom.proj R0 dim false * pad_u dim R1 σx
      = pad_u dim R1 σx * BaseUCom.proj R0 dim false :=
    MeasBridge.projA_comm_pad dim R0 R1 hR0 hR1 (Ne.symm hR10) σx
  have hP0R1 : ∀ b : Bool, BaseUCom.proj R1 dim false * (padZZ dim Q A hQ hA hQA).proj b
      = (padZZ dim Q A hQ hA hQA).proj b * BaseUCom.proj R1 dim false := by
    intro b
    refine proj_comm_of_op_comm _ R1 b ?_
    exact pad_comm_padZZ dim R1 Q A hQ hA hQA _ (Ne.symm hQR1) (Ne.symm hAR1)
  have hP1R1 : ∀ b : Bool, BaseUCom.proj R1 dim false * (padX dim A hA).proj b
      = (padX dim A hA).proj b * BaseUCom.proj R1 dim false := by
    intro b
    refine proj_comm_of_op_comm _ R1 b ?_
    exact MeasBridge.projA_comm_pad dim R1 A hR1 hA (Ne.symm hAR1) σx
  have hF0R1 : BaseUCom.proj R1 dim false * pad_u dim R0 σx
      = pad_u dim R0 σx * BaseUCom.proj R1 dim false :=
    MeasBridge.projA_comm_pad dim R1 R0 hR1 hR0 hR10 σx
  have hP1F0 : ∀ b : Bool, (padX dim A hA).proj b * pad_u dim R0 σx
      = pad_u dim R0 σx * (padX dim A hA).proj b := by
    intro b
    refine (comm_proj_of_comm_op (padX dim A hA) (pad_u dim R0 σx) b ?_).symm
    show pad_u dim R0 σx * pad_u dim A σx = pad_u dim A σx * pad_u dim R0 σx
    exact pad_u_disjoint_comm' dim R0 A σx σx (Ne.symm hAR0)
  have hF1F0 : pad_u dim R1 σx * pad_u dim R0 σx = pad_u dim R0 σx * pad_u dim R1 σx :=
    pad_u_disjoint_comm' dim R1 R0 σx σx hR10
  have hZR1t : BaseUCom.proj R1 dim true * pad_u dim Q σz
      = pad_u dim Q σz * BaseUCom.proj R1 dim true := by
    show pad_u dim R1 (BaseUCom.bool_to_matrix true) * pad_u dim Q σz = _
    exact pad_u_disjoint_comm' dim R1 Q _ σz (Ne.symm hQR1)
  have hZR1f : BaseUCom.proj R1 dim false * pad_u dim Q σz
      = pad_u dim Q σz * BaseUCom.proj R1 dim false := by
    show pad_u dim R1 (BaseUCom.bool_to_matrix false) * pad_u dim Q σz = _
    exact pad_u_disjoint_comm' dim R1 Q _ σz (Ne.symm hQR1)
  have hZF0 : pad_u dim Q σz * pad_u dim R0 σx = pad_u dim R0 σx * pad_u dim Q σz :=
    pad_u_disjoint_comm' dim Q R0 σz σx hQR0
  have hZF1 : pad_u dim Q σz * pad_u dim R1 σx = pad_u dim R1 σx * pad_u dim Q σz :=
    pad_u_disjoint_comm' dim Q R1 σz σx hQR1
  exact gadget_forgets_to_S dim Q A R0 R1 hQ hA hQA hR0 hR1 hR10 T σ hT hZ2 hY hσh hσ0 hσ1
    hP0R0 hP1R0 hF1R0 hP0R1 hP1R1 hF0R1 hP1F0 hF1F0 hZR1t hZR1f hZF0 hZF1

#print axioms gadget_forgets_to_S_of_distinct


/-! ## §12 ★★★★★★ **THE GADGET INCLUDING ITS OWN OPENING — the boundary drawn where it composes**

⚠⚠ §10 DREW THE ENCAPSULATION BOUNDARY ONE STEP TOO LATE, AND CHAINING IS WHERE THAT SHOWS.
`gadget_forgets_to_S` starts from an ALREADY-PREPARED `σ` and asks the caller for `hY` — the
resource ancilla is in the `Y = +1` eigenstate.  Try to chain two of them and that hypothesis cannot
be met: gadget `k` hands on `dephaseX_A (…)`, whose ancilla is dephased in `X`, i.e. exactly NOT
`Y`-invariant.  §12 fixes the boundary rather than the proof: the encapsulated unit swallows the
`reset ; prepare` the compiler already emits, so **each gadget establishes its own precondition**
and a caller never has to.

★ WHAT A CALLER NOW SUPPLIES: `ρ` Hermitian, and the three record wires clean.  NOTHING about the
ancilla — which is the point, because the previous gadget left it wrecked.

★ This is what makes the composition mirror the artifact: the `.qppm` writes `prepare |Y+> -> anc[0]`
at the head of every rotation, and §12 is that instruction doing its job inside the abstraction. -/

/-- Conjugation preserves Hermiticity. -/
theorem conj_preserves_herm {dim : Nat} (U : Square dim) (ρ : DensityMat dim) (h : ρᴴ = ρ) :
    (U * ρ * Uᴴ)ᴴ = U * ρ * Uᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h]
  simp only [Matrix.mul_assoc]

/-- ★★★★★ **EVERY `Com` PRESERVES HERMITICITY.**  ⚠ No such lemma existed anywhere in the tree; the
four arms of `c_eval` are conjugations and sums, so it is a four-case induction and it is reusable
far beyond this file. -/
theorem c_eval_preserves_herm {dim : Nat} (C : BaseCom dim) :
    ∀ ρ : DensityMat dim, ρᴴ = ρ → (c_eval C ρ)ᴴ = c_eval C ρ := by
  induction C with
  | cskip => intro ρ h; exact h
  | useq c1 c2 ih1 ih2 => intro ρ h; exact ih2 _ (ih1 ρ h)
  | embedU u => intro ρ h; exact conj_preserves_herm (uc_eval u) ρ h
  | meas n c1 c2 ih1 ih2 =>
      intro ρ h
      show (c_eval c1 (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ)
            + c_eval c2 (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ))ᴴ = _
      rw [Matrix.conjTranspose_add,
          ih1 _ (conj_preserves_herm (BaseUCom.proj n dim true) ρ h),
          ih2 _ (conj_preserves_herm (BaseUCom.proj n dim false) ρ h)]
      rfl

/-- Two record projectors on different wires commute. -/
theorem projW_comm_projV (dim W V : Nat) (hW : W < dim) (hV : V < dim) (hWV : W ≠ V) (b : Bool) :
    BaseUCom.proj W dim false * BaseUCom.proj V dim b
      = BaseUCom.proj V dim b * BaseUCom.proj W dim false := by
  show _ * pad_u dim V (BaseUCom.bool_to_matrix b) = _
  exact MeasBridge.projA_comm_pad dim W V hW hV hWV _

theorem projW_comm_X (dim W V : Nat) (hW : W < dim) (hV : V < dim) (hWV : W ≠ V) :
    BaseUCom.proj W dim false * uc_eval (BaseUCom.X V : BaseUCom dim)
      = uc_eval (BaseUCom.X V : BaseUCom dim) * BaseUCom.proj W dim false := by
  rw [uc_eval_X_pad]
  exact MeasBridge.projA_comm_pad dim W V hW hV hWV σx

/-- The emitted RESET leaves every disjoint wire clean. -/
theorem cleanAt_resetCom (dim A Rr W : Nat) (hW : W < dim) (hA : A < dim) (hRr : Rr < dim)
    (hWA : W ≠ A) (hWRr : W ≠ Rr) (ρ : DensityMat dim) (h : CleanAt dim W ρ) :
    CleanAt dim W (c_eval (resetCom dim A Rr) ρ) := by
  refine cleanAt_useq dim W _ _ ?_ ?_ ρ h
  · intro σ hσ
    refine cleanAt_meas dim W A _ _ (fun b => projW_comm_projV dim W A hW hA hWA b) ?_ ?_ σ hσ
    · intro τ hτ; exact cleanAt_embedU dim W _ (projW_comm_X dim W Rr hW hRr hWRr) τ hτ
    · intro τ hτ; exact hτ
  · intro σ hσ
    refine cleanAt_meas dim W Rr _ _ (fun b => projW_comm_projV dim W Rr hW hRr hWRr b) ?_ ?_ σ hσ
    · intro τ hτ; exact cleanAt_embedU dim W _ (projW_comm_X dim W A hW hA hWA) τ hτ
    · intro τ hτ; exact hτ

/-- The emitted PREPARATION leaves every disjoint wire clean. -/
theorem cleanAt_prepCom (dim A W : Nat) (hW : W < dim) (hA : A < dim) (hWA : W ≠ A)
    (ρ : DensityMat dim) (h : CleanAt dim W ρ) :
    CleanAt dim W (c_eval (prepCom dim A) ρ) := by
  have hcH : BaseUCom.proj W dim false * uc_eval (BaseUCom.H A : BaseUCom dim)
      = uc_eval (BaseUCom.H A : BaseUCom dim) * BaseUCom.proj W dim false := by
    rw [uc_eval_H_pad]
    exact MeasBridge.projA_comm_pad dim W A hW hA hWA hMatrix
  have hcR : ∀ lam : ℝ, BaseUCom.proj W dim false * uc_eval (BaseUCom.Rz lam A : BaseUCom dim)
      = uc_eval (BaseUCom.Rz lam A : BaseUCom dim) * BaseUCom.proj W dim false := by
    intro lam
    rw [uc_eval_Rz_pad]
    exact MeasBridge.projA_comm_pad dim W A hW hA hWA _
  refine cleanAt_useq dim W _ _ (fun σ hσ => cleanAt_embedU dim W _ hcH σ hσ) ?_ ρ h
  intro σ hσ
  exact cleanAt_useq dim W _ _ (fun τ hτ => cleanAt_embedU dim W _ (hcR _) τ hτ)
    (fun τ hτ => cleanAt_embedU dim W _ (hcR _) τ hτ) σ hσ

/-- ★★★★★★ **THE COMPOSABLE GADGET.**  The caller supplies `ρ` Hermitian and three clean record
wires — and NOTHING about the resource ancilla, because the gadget resets it itself. -/
theorem gadget_opened_forgets_to_S (dim Q A Rr R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hRr : Rr < dim) (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hQA : Q ≠ A) (hQR0 : Q ≠ R0) (hQR1 : Q ≠ R1)
    (hAR0 : A ≠ R0) (hAR1 : A ≠ R1) (hR10 : R1 ≠ R0)
    (hARr : A ≠ Rr) (hR0Rr : R0 ≠ Rr) (hR1Rr : R1 ≠ Rr)
    (T : BaseCom dim) (ρ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hρh : ρᴴ = ρ)
    (hρr : CleanAt dim Rr ρ) (hρ0 : CleanAt dim R0 ρ) (hρ1 : CleanAt dim R1 ρ) :
    forgetRest dim [R0, R1]
        (c_eval (Com.meas R1 T Com.cskip)
          (c_eval (Com.meas R0 T Com.cskip)
            (axisMeasWrite dim R1 (padX dim A hA)
              (axisMeasWrite dim R0 (padZZ dim Q A hQ hA hQA)
                (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ))))))
      = forgetRest dim [R0, R1]
          (pad_u dim Q sMatrix2
            * dephaseX dim A hA (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ))
            * (pad_u dim Q sMatrix2)ᴴ) := by
  refine gadget_forgets_to_S_of_distinct dim Q A R0 R1 hQ hA hR0 hR1 hQA hQR0 hQR1 hAR0 hAR1 hR10
    T _ hT ?_ ?_ ?_ ?_
  · exact opening_gives_Yproj dim A Rr hA hRr hARr ρ hρr
  · exact c_eval_preserves_herm _ _ (c_eval_preserves_herm _ _ hρh)
  · exact cleanAt_prepCom dim A R0 hR0 hA (Ne.symm hAR0) _
      (cleanAt_resetCom dim A Rr R0 hR0 hA hRr (Ne.symm hAR0) hR0Rr ρ hρ0)
  · exact cleanAt_prepCom dim A R1 hR1 hA (Ne.symm hAR1) _
      (cleanAt_resetCom dim A Rr R1 hR1 hA hRr (Ne.symm hAR1) hR1Rr ρ hρ1)

#print axioms c_eval_preserves_herm
#print axioms gadget_opened_forgets_to_S


/-! ## §13 ★★★★★★ **FORGETTING COMMUTES WITH A CHANNEL ON OTHER WIRES — the chaining rule**

★★★ §12 made ONE gadget self-contained.  Chaining two needs one more thing, and it is the only
thing left: gadget `k` states its result under `forgetRest [R₀,R₁]`, but gadget `k+1` runs on the
UNFORGOTTEN state.  To use gadget `k` inside gadget `k+1`'s premise, the forgetting has to slide
past everything gadget `k+1` does — which it may, because gadget `k+1` never touches `R₀` or `R₁`.

★ STATED AS A META RULE, NOT PER GADGET.  `AvoidsWire` is a structural predicate over `Com`, so the
commutation is proved ONCE by induction over the four constructors and every caller discharges it
by walking its own program.  A per-gadget version would have to be re-proved for each rotation, for
each axis, and again inside the loop.

⚠ `AvoidsWire`'s `embedU` arm quantifies over ALL `M`, not just the projectors.  That is what the
reset's Kraus operators actually need: they are `pad_u w (σx · P₁)` and `pad_u w P₀`, neither of
which is a `BaseUCom.proj`. -/

/-- "This program never touches wire `w`", structurally. -/
def AvoidsWire (dim w : Nat) : BaseCom dim → Prop
  | Com.cskip        => True
  | Com.useq c1 c2   => AvoidsWire dim w c1 ∧ AvoidsWire dim w c2
  | Com.embedU u     => ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim w M * uc_eval u = uc_eval u * pad_u dim w M
  | Com.meas n c1 c2 => n ≠ w ∧ AvoidsWire dim w c1 ∧ AvoidsWire dim w c2

/-- A conjugation by an operator that avoids `w` slides through the reset at `w`. -/
theorem resetAt_comm_conj (dim w : Nat) (U : Square dim)
    (hU : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, pad_u dim w M * U = U * pad_u dim w M)
    (ρ : DensityMat dim) :
    c_eval (resetAt dim w) (U * ρ * Uᴴ) = U * c_eval (resetAt dim w) ρ * Uᴴ := by
  have hU' : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * pad_u dim w M = pad_u dim w M * Uᴴ := by
    intro M
    have h := congrArg Matrix.conjTranspose (hU Mᴴ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, pad_u_conjTranspose,
        Matrix.conjTranspose_conjTranspose] at h
    exact h
  rw [c_eval_resetAt, c_eval_resetAt, Matrix.mul_add, Matrix.add_mul]
  congr 1 <;>
  · simp only [← Matrix.mul_assoc, hU]
    simp only [Matrix.mul_assoc, hU']

/-- ★★★★★★ **THE CHAINING RULE.**  A reset at `w` commutes with any program that avoids `w`. -/
theorem resetAt_comm_avoids (dim w : Nat) :
    ∀ (C : BaseCom dim), AvoidsWire dim w C → ∀ ρ : DensityMat dim,
      c_eval (resetAt dim w) (c_eval C ρ) = c_eval C (c_eval (resetAt dim w) ρ) := by
  intro C
  induction C with
  | cskip => intro _ ρ; rfl
  | useq c1 c2 ih1 ih2 =>
      intro h ρ
      show c_eval (resetAt dim w) (c_eval c2 (c_eval c1 ρ)) = c_eval c2 (c_eval c1 _)
      rw [ih2 h.2, ih1 h.1]
  | embedU u =>
      intro h ρ
      exact resetAt_comm_conj dim w (uc_eval u) h ρ
  | meas n c1 c2 ih1 ih2 =>
      intro h ρ
      have hcomm : ∀ b : Bool, ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
          pad_u dim w M * BaseUCom.proj n dim b = BaseUCom.proj n dim b * pad_u dim w M := by
        intro b M
        show _ * pad_u dim n (BaseUCom.bool_to_matrix b) = _
        exact pad_u_disjoint_comm' dim w n M _ (Ne.symm h.1)
      show c_eval (resetAt dim w)
            (c_eval c1 (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ)
              + c_eval c2 (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ))
          = c_eval c1 (BaseUCom.proj n dim true * c_eval (resetAt dim w) ρ
                * (BaseUCom.proj n dim true)ᴴ)
            + c_eval c2 (BaseUCom.proj n dim false * c_eval (resetAt dim w) ρ
                * (BaseUCom.proj n dim false)ᴴ)
      rw [c_eval_resetAt_add, ih1 h.2.1, ih2 h.2.2,
          resetAt_comm_conj dim w (BaseUCom.proj n dim true) (hcomm true),
          resetAt_comm_conj dim w (BaseUCom.proj n dim false) (hcomm false)]

/-- ★★★★★★ **FORGETTING BOTH RECORDS SLIDES PAST A GADGET THAT USES NEITHER.**  This is what lets
gadget `k`'s conclusion be substituted inside gadget `k+1`'s premise. -/
theorem forget_two_comm_avoids (dim R0 R1 : Nat) (C : BaseCom dim)
    (h0 : AvoidsWire dim R0 C) (h1 : AvoidsWire dim R1 C) (ρ : DensityMat dim) :
    forgetRest dim [R0, R1] (c_eval C ρ) = c_eval C (forgetRest dim [R0, R1] ρ) := by
  rw [forget_two_eq, forget_two_eq, resetAt_comm_avoids dim R0 C h0,
      resetAt_comm_avoids dim R1 C h1]

/-- ★ The emitted RESET avoids every wire it is not aimed at. -/
theorem avoidsWire_resetCom (dim A Rr w : Nat) (hAw : A ≠ w) (hRw : Rr ≠ w) :
    AvoidsWire dim w (resetCom dim A Rr) := by
  have hX : ∀ (v : Nat), v ≠ w → ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim w M * uc_eval (BaseUCom.X v : BaseUCom dim)
        = uc_eval (BaseUCom.X v : BaseUCom dim) * pad_u dim w M := by
    intro v hv M
    rw [uc_eval_X_pad]
    exact pad_u_disjoint_comm' dim w v M σx (Ne.symm hv)
  exact ⟨⟨hAw, hX Rr hRw, trivial⟩, ⟨hRw, hX A hAw, trivial⟩⟩

/-- ★ The emitted PREPARATION avoids every wire but its own ancilla. -/
theorem avoidsWire_prepCom (dim A w : Nat) (hAw : A ≠ w) :
    AvoidsWire dim w (prepCom dim A) := by
  have hH : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim w M * uc_eval (BaseUCom.H A : BaseUCom dim)
        = uc_eval (BaseUCom.H A : BaseUCom dim) * pad_u dim w M := by
    intro M
    rw [uc_eval_H_pad]
    exact pad_u_disjoint_comm' dim w A M hMatrix (Ne.symm hAw)
  have hR : ∀ (lam : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      pad_u dim w M * uc_eval (BaseUCom.Rz lam A : BaseUCom dim)
        = uc_eval (BaseUCom.Rz lam A : BaseUCom dim) * pad_u dim w M := by
    intro lam M
    rw [uc_eval_Rz_pad]
    exact pad_u_disjoint_comm' dim w A M _ (Ne.symm hAw)
  exact ⟨hH, ⟨hR _, hR _⟩⟩

#print axioms resetAt_comm_avoids
#print axioms forget_two_comm_avoids
#print axioms avoidsWire_resetCom
#print axioms avoidsWire_prepCom


/-! ## §14 ★★★★★★ **THE GADGET AS ONE `Com` — the form that actually composes**

★★★ Everything up to §13 states the gadget over `axisMeasWrite`, which is a MATRIX EXPRESSION, not
a program.  `forget_two_comm_avoids` needs a `Com` (it walks the syntax), so the chaining rule and
the gadget theorem could not meet.  §14 closes that: `quarterRotZCom` is the whole rotation as the
compiler emits it — reset, prepare, the two joint measurements, the two conditionals — and the
theorem is about `c_eval` of THAT.

★ `MeasPChannel.measP_pair_channel` is the bridge, and its side condition is the one physical fact
the ladder needs: the PARITY ancilla `M` starts clean.  It is preserved through the opening because
the opening touches only `A` and `Rr`.

⚠ SIX WIRES, ALL DISTINCT: data `Q`, resource ancilla `A`, parity ancilla `M`, the reset record `Rr`
and the two measurement records `R0`, `R1`.  Every hypothesis below is one of those inequalities. -/

/-- One `Z`-axis quarter rotation, exactly as the lowering emits it. -/
noncomputable def quarterRotZCom (dim Q A M Rr R0 R1 : Nat) (T : BaseCom dim) : BaseCom dim :=
  Com.useq (resetCom dim A Rr)
    (Com.useq (prepCom dim A)
      (Com.useq (Com.useq (measP2Com dim Q A M R0) (measP1Com dim A M R1))
        (Com.useq (Com.meas R0 T Com.cskip) (Com.meas R1 T Com.cskip))))

/-- ★★★★★★ **THE EMITTED ROTATION, AS A CHANNEL.**  `S` on the data wire, once the records are
forgotten. -/
theorem quarterRotZCom_forgets_to_S (dim Q A M Rr R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hRr : Rr < dim)
    (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hQRr : Q ≠ Rr) (hQR0 : Q ≠ R0) (hQR1 : Q ≠ R1)
    (hAM : A ≠ M) (hARr : A ≠ Rr) (hAR0 : A ≠ R0) (hAR1 : A ≠ R1)
    (hMRr : M ≠ Rr) (hMR0 : M ≠ R0) (hMR1 : M ≠ R1)
    (hR0Rr : R0 ≠ Rr) (hR1Rr : R1 ≠ Rr) (hR10 : R1 ≠ R0)
    (T : BaseCom dim) (ρ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hρh : ρᴴ = ρ)
    (hρM : CleanAt dim M ρ) (hρr : CleanAt dim Rr ρ)
    (hρ0 : CleanAt dim R0 ρ) (hρ1 : CleanAt dim R1 ρ) :
    forgetRest dim [R0, R1] (c_eval (quarterRotZCom dim Q A M Rr R0 R1 T) ρ)
      = forgetRest dim [R0, R1]
          (pad_u dim Q sMatrix2
            * dephaseX dim A hA (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ))
            * (pad_u dim Q sMatrix2)ᴴ) := by
  -- ★ the parity ancilla survives the opening, which is `measP_pair_channel`'s side condition
  have hMσ : CleanAt dim M (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ)) :=
    cleanAt_prepCom dim A M hM hA (Ne.symm hAM) _
      (cleanAt_resetCom dim A Rr M hM hA hRr (Ne.symm hAM) hMRr ρ hρM)
  show forgetRest dim [R0, R1]
      (c_eval (Com.meas R1 T Com.cskip)
        (c_eval (Com.meas R0 T Com.cskip)
          (c_eval (Com.useq (measP2Com dim Q A M R0) (measP1Com dim A M R1))
            (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ))))) = _
  rw [measP_pair_channel dim Q A M R0 R1 hQ hA hM hR0 hR1 hQA hQM hAM
        (Ne.symm hQR0) (Ne.symm hAR0) (Ne.symm hMR0) (Ne.symm hAR1) (Ne.symm hMR1) _ hMσ]
  exact gadget_opened_forgets_to_S dim Q A Rr R0 R1 hQ hA hRr hR0 hR1
    hQA hQR0 hQR1 hAR0 hAR1 hR10 hARr hR0Rr hR1Rr T ρ hT hρh hρr hρ0 hρ1

#print axioms quarterRotZCom_forgets_to_S


/-! ## §15 ★★★★★ **THE EMITTED ROTATION AVOIDS EVERY WIRE IT DOES NOT NAME**

★ This is what `forget_two_comm_avoids` consumes, and it is the last thing needed before two
rotations can be chained: rotation `k+1` has to be shown to leave rotation `k`'s records alone.

★★ The proof is a WALK OVER THE EMITTED SYNTAX, not an argument about what the gadget means — which
is the point of making `AvoidsWire` structural.  Each leaf is one disjointness fact about the wires
that leaf names, and `pad_u_pad_ctrl_disjoint_comm` handles the `CNOT`s of the parity ladder. -/

theorem avoidsWire_embedU_CNOT (dim a b w : Nat) (hwa : w ≠ a) (hwb : w ≠ b) :
    AvoidsWire dim w (Com.embedU (BaseUCom.CNOT a b)) := by
  intro M'
  show pad_u dim w M' * ueval_cnot dim a b = ueval_cnot dim a b * pad_u dim w M'
  exact pad_u_pad_ctrl_disjoint_comm dim w a b M' σx hwa hwb

theorem avoidsWire_embedU_X (dim v w : Nat) (hwv : w ≠ v) :
    AvoidsWire dim w (Com.embedU (BaseUCom.X v)) := by
  intro M'
  rw [uc_eval_X_pad]
  exact pad_u_disjoint_comm' dim w v M' σx hwv

theorem avoidsWire_embedU_H (dim v w : Nat) (hwv : w ≠ v) :
    AvoidsWire dim w (Com.embedU (BaseUCom.H v)) := by
  intro M'
  rw [uc_eval_H_pad]
  exact pad_u_disjoint_comm' dim w v M' hMatrix hwv

/-- The joint `Z_Q Z_A` measurement avoids every wire but its own four. -/
theorem avoidsWire_measP2Com (dim Q A M R w : Nat)
    (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M) (hwR : w ≠ R) :
    AvoidsWire dim w (measP2Com dim Q A M R) :=
  ⟨⟨⟨trivial, trivial⟩, trivial⟩,
   ⟨⟨⟨trivial, avoidsWire_embedU_CNOT dim Q M w hwQ hwM⟩,
      avoidsWire_embedU_CNOT dim A M w hwA hwM⟩,
    ⟨⟨Ne.symm hwM, avoidsWire_embedU_X dim R w hwR, trivial⟩,
     ⟨⟨⟨trivial, avoidsWire_embedU_CNOT dim A M w hwA hwM⟩,
        avoidsWire_embedU_CNOT dim Q M w hwQ hwM⟩,
      ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩⟩⟩

/-- The `X_A` measurement avoids every wire but its own three. -/
theorem avoidsWire_measP1Com (dim A M R w : Nat)
    (hwA : w ≠ A) (hwM : w ≠ M) (hwR : w ≠ R) :
    AvoidsWire dim w (measP1Com dim A M R) :=
  ⟨⟨trivial, avoidsWire_embedU_H dim A w hwA⟩,
   ⟨⟨trivial, avoidsWire_embedU_CNOT dim A M w hwA hwM⟩,
    ⟨⟨Ne.symm hwM, avoidsWire_embedU_X dim R w hwR, trivial⟩,
     ⟨⟨trivial, avoidsWire_embedU_CNOT dim A M w hwA hwM⟩,
      ⟨trivial, avoidsWire_embedU_H dim A w hwA⟩⟩⟩⟩⟩

/-- ★★★★★★ **THE WHOLE EMITTED ROTATION AVOIDS EVERY WIRE IT DOES NOT NAME.** -/
theorem avoidsWire_quarterRotZCom (dim Q A M Rr R0 R1 w : Nat) (T : BaseCom dim)
    (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M) (hwRr : w ≠ Rr)
    (hwR0 : w ≠ R0) (hwR1 : w ≠ R1) (hwT : AvoidsWire dim w T) :
    AvoidsWire dim w (quarterRotZCom dim Q A M Rr R0 R1 T) :=
  ⟨avoidsWire_resetCom dim A Rr w (Ne.symm hwA) (Ne.symm hwRr),
   ⟨avoidsWire_prepCom dim A w (Ne.symm hwA),
    ⟨⟨avoidsWire_measP2Com dim Q A M R0 w hwQ hwA hwM hwR0,
      avoidsWire_measP1Com dim A M R1 w hwA hwM hwR1⟩,
     ⟨⟨Ne.symm hwR0, hwT, trivial⟩, ⟨Ne.symm hwR1, hwT, trivial⟩⟩⟩⟩⟩

/-- ★ The correction itself: a `Z` frame on the data wire. -/
theorem avoidsWire_frameZ (dim Q w : Nat) (hwQ : w ≠ Q) :
    AvoidsWire dim w (Com.embedU (BaseUCom.Rz 0 Q)) := by
  intro M'
  rw [uc_eval_Rz_pad]
  exact pad_u_disjoint_comm' dim w Q M' _ hwQ

#print axioms avoidsWire_measP2Com
#print axioms avoidsWire_measP1Com
#print axioms avoidsWire_quarterRotZCom


/-! ## §16 ★★★★★★ **THE RESET ANNIHILATES THE ANCILLA RESIDUE**

★★★ §14 leaves `dephaseX_A` sitting on the ideal side.  It is REAL (§12 of `QuarterRotGadget`
proves the ancilla is genuinely wrecked), but it is also INVISIBLE once the ancilla is forgotten,
because forgetting is a reset and a reset destroys whatever the wire held.  §16 is that fact:

    reset_A ( dephaseX_A tau )  =  reset_A ( tau )

★★ WHY IT MATTERS FOR COMPOSITION.  Without it, chaining two rotations leaves the second gadget's
ideal side wrapped around the first gadget's residue, and the nesting grows with the chain.  With
it, the residue collapses at every step and the ideal side stays flat.

★ THE ARGUMENT IS BILINEAR CANCELLATION, NOT A TRACE IDENTITY.  Both reset Kraus operators, composed
with either `X`-projector, land in the span of `P0` and `E01`; the cross terms appear with opposite
signs on the two outcomes and cancel, leaving exactly the two reset terms back. -/

theorem resetAt_kills_dephaseX (dim A : Nat) (hA : A < dim) (τ : DensityMat dim) :
    c_eval (resetAt dim A) (dephaseX dim A hA τ) = c_eval (resetAt dim A) τ := by
  set P0 : Matrix (Fin 2) (Fin 2) ℂ := BaseUCom.bool_to_matrix false with hP0
  set E01 : Matrix (Fin 2) (Fin 2) ℂ := σx * BaseUCom.bool_to_matrix true with hE01
  set E10 : Matrix (Fin 2) (Fin 2) ℂ := BaseUCom.bool_to_matrix true * σx with hE10
  -- ★ the eight 2x2 products, all in the span of `P0` and the two off-diagonal units
  have e1 : E01 * projXb false = (1/2 : ℂ) • (P0 + E01) := by
    rw [hP0, hE01]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projXb, BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
  have e2 : E01 * projXb true = (1/2 : ℂ) • (E01 - P0) := by
    rw [hP0, hE01]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projXb, BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
  have e3 : P0 * projXb false = (1/2 : ℂ) • (P0 + E01) := by
    rw [hP0, hE01]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projXb, BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
  have e4 : P0 * projXb true = (1/2 : ℂ) • (P0 - E01) := by
    rw [hP0, hE01]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projXb, BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
  have e5 : projXb false * E10 = (1/2 : ℂ) • (P0 + E10) := by
    rw [hP0, hE10]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projXb, BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
  have e6 : projXb true * E10 = (1/2 : ℂ) • (E10 - P0) := by
    rw [hP0, hE10]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projXb, BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
  have e7 : projXb false * P0 = (1/2 : ℂ) • (P0 + E10) := by
    rw [hP0, hE10]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projXb, BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
  have e8 : projXb true * P0 = (1/2 : ℂ) • (P0 - E10) := by
    rw [hP0, hE10]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projXb, BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply,
            Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring
  -- ★ fuse each pad pair, then distribute; the cross terms carry opposite signs and cancel
  rw [dephaseX, ← padXb_eq dim A hA false, ← padXb_eq dim A hA true,
      c_eval_resetAt, c_eval_resetAt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_mul]
  rw [pad_sandwich, pad_sandwich, pad_sandwich, pad_sandwich, e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [pad_u_smul, pad_u_add, pad_u_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
             Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
  module

#print axioms resetAt_kills_dephaseX


/-! ## §17 ★★★★★ **FORGETTING THE ANCILLA UNDOES THE OPENING**

★★ The last thing standing between §14 and a clean "this IS the S gate": the opening
(`reset ; prepare`) has to become invisible once the resource ancilla is forgotten.  It does, and
for the reason a physicist would give — the preparation is a unitary on that wire alone, so
resetting the wire afterwards cannot tell it happened.

★ THE PROOF IS THE SAME BILINEAR MOVE AS §16.  Both reset Kraus operators, composed with the
preparation and then with the cleanliness projector, collapse to a SCALAR multiple of `P0`; the two
scalars have squared moduli `1/2` each and sum to one. -/

/-- A reset on a wire that is already clean is the identity. -/
theorem resetAt_id_on_clean (dim w : Nat) (ρ : DensityMat dim) (h : CleanAt dim w ρ) :
    c_eval (resetAt dim w) ρ = ρ := by
  have hP0 : BaseUCom.proj w dim false = pad_u dim w (BaseUCom.bool_to_matrix false) := rfl
  have hkill : (σx * BaseUCom.bool_to_matrix true) * BaseUCom.bool_to_matrix false
      = (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : pad_u dim w (σx * BaseUCom.bool_to_matrix true) * ρ = 0 := by
    conv_lhs => rw [← h.1]
    rw [hP0, ← Matrix.mul_assoc, pad_u_mul_pad_u, hkill, pad_u_zero, Matrix.zero_mul]
  rw [c_eval_resetAt, h1, Matrix.zero_mul, zero_add, ← hP0, h.1, h.2]

/-- ★★★★★ **FORGETTING THE ANCILLA UNDOES THE PREPARATION** — when the wire started clean. -/
theorem forget_prep_of_clean (dim A : Nat) (ρ : DensityMat dim) (h : CleanAt dim A ρ) :
    c_eval (resetAt dim A) (c_eval (prepCom dim A) ρ) = ρ := by
  have hP0 : BaseUCom.proj A dim false = pad_u dim A (BaseUCom.bool_to_matrix false) := rfl
  have hs : ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = 1 / 2 := by
    have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      have hr : ((Real.sqrt 2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      exact_mod_cast hr
    field_simp
    linear_combination h2
  -- ★ every Kraus operator, once the cleanliness projector is inserted, is a SCALAR times `P0`
  have term : ∀ (Mm Nn : Matrix (Fin 2) (Fin 2) ℂ) (c d : ℂ),
      Mm * BaseUCom.bool_to_matrix false = c • BaseUCom.bool_to_matrix false →
      BaseUCom.bool_to_matrix false * Nn = d • BaseUCom.bool_to_matrix false →
      pad_u dim A Mm * ρ * pad_u dim A Nn = (c * d) • ρ := by
    intro Mm Nn c d hc hd
    calc pad_u dim A Mm * ρ * pad_u dim A Nn
        = pad_u dim A Mm * (pad_u dim A (BaseUCom.bool_to_matrix false) * ρ
              * pad_u dim A (BaseUCom.bool_to_matrix false)) * pad_u dim A Nn := by
          rw [← hP0, h.1, h.2]
      _ = pad_u dim A (Mm * BaseUCom.bool_to_matrix false) * ρ
              * pad_u dim A (BaseUCom.bool_to_matrix false * Nn) :=
          pad_sandwich dim A Mm _ _ Nn ρ
      _ = pad_u dim A (c • BaseUCom.bool_to_matrix false) * ρ
              * pad_u dim A (d • BaseUCom.bool_to_matrix false) := by rw [hc, hd]
      _ = (d * c) • (pad_u dim A (BaseUCom.bool_to_matrix false) * ρ
              * pad_u dim A (BaseUCom.bool_to_matrix false)) := by
          simp only [pad_u_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (c * d) • (pad_u dim A (BaseUCom.bool_to_matrix false) * ρ
              * pad_u dim A (BaseUCom.bool_to_matrix false)) := by rw [mul_comm]
      _ = (c * d) • ρ := by rw [← hP0, h.1, h.2]
  have hc2 : (starRingEnd ℂ) 2 = 2 := by
    rw [show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have q1 : ((σx * BaseUCom.bool_to_matrix true) * prepY) * BaseUCom.bool_to_matrix false
      = (I * ((Real.sqrt 2 : ℂ) / 2)) • BaseUCom.bool_to_matrix false := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [prepY, sMatrix2, hMatrix, BaseUCom.bool_to_matrix, proj0, proj1, σx,
            Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;> ring
  have q2 : BaseUCom.bool_to_matrix false * (prepYᴴ * (BaseUCom.bool_to_matrix true * σx))
      = (-(I * ((Real.sqrt 2 : ℂ) / 2))) • BaseUCom.bool_to_matrix false := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [prepY, sMatrix2, hMatrix, BaseUCom.bool_to_matrix, proj0, proj1, σx,
            Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
            Matrix.conjTranspose_apply, hc2] <;> ring
  have q3 : (BaseUCom.bool_to_matrix false * prepY) * BaseUCom.bool_to_matrix false
      = ((Real.sqrt 2 : ℂ) / 2) • BaseUCom.bool_to_matrix false := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [prepY, sMatrix2, hMatrix, BaseUCom.bool_to_matrix, proj0, proj1, σx,
            Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;> ring
  have q4 : BaseUCom.bool_to_matrix false * (prepYᴴ * BaseUCom.bool_to_matrix false)
      = ((Real.sqrt 2 : ℂ) / 2) • BaseUCom.bool_to_matrix false := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [prepY, sMatrix2, hMatrix, BaseUCom.bool_to_matrix, proj0, proj1, σx,
            Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
            Matrix.conjTranspose_apply, hc2] <;> ring
  have hcoef : (I * ((Real.sqrt 2 : ℂ) / 2)) * (-(I * ((Real.sqrt 2 : ℂ) / 2)))
      + ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = 1 := by
    have hI : (I : ℂ) * I = -1 := Complex.I_mul_I
    have e : (I * ((Real.sqrt 2 : ℂ) / 2)) * (-(I * ((Real.sqrt 2 : ℂ) / 2)))
        = -(I * I) * (((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2)) := by ring
    rw [e, hI, hs]
    norm_num
  rw [prepCom_channel, pad_u_conjTranspose, c_eval_resetAt, pad_sandwich, pad_sandwich,
      term _ _ _ _ q1 q2, term _ _ _ _ q3 q4, ← add_smul, hcoef, one_smul]

#print axioms resetAt_id_on_clean
#print axioms forget_prep_of_clean


/-! ## §18 ★★★★★★★ **THE S GATE IS CORRECTLY COMPILED TO PPM**

★★★ THE HEADLINE.  `quarterRotZCom` is the `.qppm` text

    prepare |Y+> -> anc[0]
    measure Z q Z anc[0] -> m[0]
    measure X anc[0]     -> m[1]
    when m[0]: frame Z q
    when m[1]: frame Z q

as the compiler emits it — the reset the fix added, the preparation, the two joint Pauli
measurements with their parity ladders, and the two conditional frames.  §18 proves that channel IS
the `S` gate on the data wire:

    forgetRest [R0, R1, A] ( c_eval (emitted circuit) rho )  =  S rho S†

Not a branch.  Not an operator identity up to residue.  Not "equal on a basis state".  The compiled
channel, applied to an ARBITRARY input, equals the ideal gate.

★ WHAT THE HYPOTHESES SAY IN WORDS: six distinct wires, and the four scratch wires start at |0>.
That is the allocator's own contract.  NOTHING is assumed about the data wire — no basis state, no
purity, no dimension bound beyond the wires being in range.

⚠ THE ANCILLA IS FORGOTTEN AND THAT IS NOT A LOOPHOLE.  The gadget genuinely wrecks its resource
ancilla (`QuarterRotGadget` §12 proves the wreckage is real); §16 proves the wreckage is
unobservable once the wire is reset, which is what the NEXT rotation does anyway and what the
spec's own ket arm does at the end.  Forgetting the records is likewise the ket arm's `forgetRest`,
not a convenience introduced here. -/

theorem quarterRotZCom_is_S (dim Q A M Rr R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hRr : Rr < dim)
    (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hQRr : Q ≠ Rr) (hQR0 : Q ≠ R0) (hQR1 : Q ≠ R1)
    (hAM : A ≠ M) (hARr : A ≠ Rr) (hAR0 : A ≠ R0) (hAR1 : A ≠ R1)
    (hMRr : M ≠ Rr) (hMR0 : M ≠ R0) (hMR1 : M ≠ R1)
    (hR0Rr : R0 ≠ Rr) (hR1Rr : R1 ≠ Rr) (hR10 : R1 ≠ R0)
    (T : BaseCom dim) (ρ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hρh : ρᴴ = ρ)
    (hρA : CleanAt dim A ρ) (hρM : CleanAt dim M ρ) (hρr : CleanAt dim Rr ρ)
    (hρ0 : CleanAt dim R0 ρ) (hρ1 : CleanAt dim R1 ρ) :
    forgetRest dim [R0, R1, A] (c_eval (quarterRotZCom dim Q A M Rr R0 R1 T) ρ)
      = pad_u dim Q sMatrix2 * ρ * (pad_u dim Q sMatrix2)ᴴ := by
  -- ★ the data-wire operator slides past a reset on any other wire
  have hSpad : ∀ (w : Nat), w ≠ Q → ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim w Mm * pad_u dim Q sMatrix2 = pad_u dim Q sMatrix2 * pad_u dim w Mm :=
    fun w hw Mm => pad_u_disjoint_comm' dim w Q Mm sMatrix2 hw
  have hav : ∀ w : Nat, A ≠ w → AvoidsWire dim A (resetAt dim w) :=
    fun w hAw => ⟨Ne.symm hAw, avoidsWire_embedU_X dim w A hAw, trivial⟩
  -- ★ §1: the outer reset moves through the two record resets
  have hcommA : ∀ X : DensityMat dim,
      c_eval (resetAt dim A) (forgetRest dim [R0, R1] X)
        = forgetRest dim [R0, R1] (c_eval (resetAt dim A) X) := by
    intro X
    rw [forget_two_eq, forget_two_eq,
        resetAt_comm_avoids dim A (resetAt dim R1) (hav R1 hAR1),
        resetAt_comm_avoids dim A (resetAt dim R0) (hav R0 hAR0)]
  -- ★ §2: the three-wire forget is the two-wire forget followed by the ancilla reset
  have forget3 : ∀ X : DensityMat dim,
      forgetRest dim [R0, R1, A] X = c_eval (resetAt dim A) (forgetRest dim [R0, R1] X) := by
    intro X
    show c_eval (Com.useq (resetAt dim R0) (resetChain dim [R1, A])) X = _
    rw [FormalRV.Framework.BaseCom.c_eval_useq]
    show c_eval (Com.useq (resetAt dim R1) (resetChain dim [A])) _ = _
    rw [FormalRV.Framework.BaseCom.c_eval_useq, forget_two_eq]
    rfl
  -- ★ §3: the CORE — reset the ancilla and the whole opening collapses
  have core : c_eval (resetAt dim A)
        (pad_u dim Q sMatrix2
          * dephaseX dim A hA (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ))
          * (pad_u dim Q sMatrix2)ᴴ)
      = pad_u dim Q sMatrix2 * ρ * (pad_u dim Q sMatrix2)ᴴ := by
    rw [resetAt_comm_conj dim A (pad_u dim Q sMatrix2) (hSpad A (Ne.symm hQA)),
        resetAt_kills_dephaseX dim A hA,
        MeasPChannel.reset_id_on_clean dim A Rr ρ hρA hρr,
        forget_prep_of_clean dim A ρ hρA]
  -- ★ §4: the ideal output is already clean on both records, so forgetting them does nothing
  have hcl : ∀ (w : Nat), w < dim → w ≠ Q → CleanAt dim w ρ →
      CleanAt dim w (pad_u dim Q sMatrix2 * ρ * (pad_u dim Q sMatrix2)ᴴ) := by
    intro w hw hwQ hc
    exact MeasBridge.cleanAt_conj dim w (pad_u dim Q sMatrix2)
      (MeasBridge.projA_comm_pad dim w Q hw hQ hwQ sMatrix2) ρ hc
  rw [forget3, quarterRotZCom_forgets_to_S dim Q A M Rr R0 R1 hQ hA hM hRr hR0 hR1
        hQA hQM hQRr hQR0 hQR1 hAM hARr hAR0 hAR1 hMRr hMR0 hMR1 hR0Rr hR1Rr hR10
        T ρ hT hρh hρM hρr hρ0 hρ1,
      hcommA, core, forget_two_eq,
      resetAt_id_on_clean dim R0 _ (hcl R0 hR0 (Ne.symm hQR0) hρ0),
      resetAt_id_on_clean dim R1 _ (hcl R1 hR1 (Ne.symm hQR1) hρ1)]

#print axioms quarterRotZCom_is_S


/-! ## §19 ★★★★★ **TOWARD A DIRTY-ANCILLA ROTATION — the composition blocker**

⚠⚠ `quarterRotZCom_is_S` REQUIRES `CleanAt dim A ρ`, SO IT APPLIES ONLY TO THE FIRST ROTATION.
After rotation 1 the resource ancilla is dephased (§12 of `QuarterRotGadget` proves it is genuinely
wrecked), so rotation 2's hypothesis cannot be met and three rotations do not compose.

★ THE NUMERICS ALREADY SAID WHAT THE FIX IS.  `.recycle_design/validate_quarterrot_is_S.py`
measured: with a DIRTY ancilla the comparison fails at `6.09e-01` when only `[R0,R1,A]` is
forgotten, and succeeds at `5.55e-16` when `Rr` — the reset's OWN record — is forgotten too.  The
reset works by measuring `A` into `Rr` and flipping `A` on that outcome, so it does clean a dirty
ancilla, and it leaves the old value in `Rr`.

★★ THE ROUTE, and every step is a lemma this file already has or §19 adds:

    forget[A,Rr] ∘ resetCom
      = forget[A,Rr] ∘ (measA→X_Rr ; measRr→X_A)
      = …  resetAt A is BLIND to X_A            (`resetAt_blind_to_X`)
      = …  resetAt Rr is BLIND to X_Rr          (`resetAt_blind_to_X`)
      = …  a reset KILLS ITS OWN Z-dephasing    (§19 below)
      = forget[A,Rr]

§19 supplies the last of those. -/

/-- The `Z`-dephasing a measurement leaves on its own wire. -/
noncomputable def dephaseZ (dim w : Nat) (σ : DensityMat dim) : DensityMat dim :=
  BaseUCom.proj w dim true * σ * BaseUCom.proj w dim true
    + BaseUCom.proj w dim false * σ * BaseUCom.proj w dim false

/-- ★★★★★ **A RESET KILLS ITS OWN `Z`-DEPHASING.**  The reset already measures in `Z`, so a prior
`Z`-measurement of the same wire is invisible to it. -/
theorem resetAt_kills_dephaseZ (dim w : Nat) (σ : DensityMat dim) :
    c_eval (resetAt dim w) (dephaseZ dim w σ) = c_eval (resetAt dim w) σ := by
  have hP : ∀ b : Bool, BaseUCom.proj w dim b = pad_u dim w (BaseUCom.bool_to_matrix b) :=
    fun _ => rfl
  -- ★ every 2×2 product the goal actually contains, in the association it contains it in
  have e1 : σx * BaseUCom.bool_to_matrix true * BaseUCom.bool_to_matrix true
      = σx * BaseUCom.bool_to_matrix true := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : (BaseUCom.bool_to_matrix true : Matrix (Fin 2) (Fin 2) ℂ)
        * (BaseUCom.bool_to_matrix true * σx)
      = BaseUCom.bool_to_matrix true * σx := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : σx * BaseUCom.bool_to_matrix true * BaseUCom.bool_to_matrix false = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two]
  have e4 : (BaseUCom.bool_to_matrix false : Matrix (Fin 2) (Fin 2) ℂ)
        * (BaseUCom.bool_to_matrix true * σx) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two]
  have e5 : (BaseUCom.bool_to_matrix false : Matrix (Fin 2) (Fin 2) ℂ)
        * BaseUCom.bool_to_matrix true = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]
  have e6 : (BaseUCom.bool_to_matrix true : Matrix (Fin 2) (Fin 2) ℂ)
        * BaseUCom.bool_to_matrix false = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]
  have e7 : (BaseUCom.bool_to_matrix false : Matrix (Fin 2) (Fin 2) ℂ)
        * BaseUCom.bool_to_matrix false = BaseUCom.bool_to_matrix false := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, Matrix.mul_apply, Fin.sum_univ_two]
  rw [dephaseZ, c_eval_resetAt, c_eval_resetAt, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.add_mul]
  simp only [hP, pad_sandwich, e1, e2, e3, e4, e5, e6, e7, pad_u_zero, Matrix.zero_mul,
             Matrix.mul_zero, add_zero, zero_add]

#print axioms resetAt_kills_dephaseZ


/-! ## §20 ★★★★★★ **FORGETTING `A` AND `Rr` UNDOES THE RESET — no cleanliness assumed**

★★★ The four steps §19 named, chained.  This is what lets rotation `k+1` accept rotation `k`'s
DIRTY ancilla: the emitted reset genuinely cleans it, and the only trace it leaves is in its own
record `Rr`, which the forgetting removes. -/

theorem projb_herm (dim w : Nat) (b : Bool) :
    (BaseUCom.proj w dim b)ᴴ = BaseUCom.proj w dim b := by
  show (pad_u dim w (BaseUCom.bool_to_matrix b))ᴴ = _
  rw [pad_u_conjTranspose]
  congr 1
  cases b <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [BaseUCom.bool_to_matrix, proj0, proj1, Matrix.conjTranspose_apply]

theorem avoidsWire_resetAt (dim w v : Nat) (hvw : v ≠ w) :
    AvoidsWire dim v (resetAt dim w) :=
  ⟨Ne.symm hvw, avoidsWire_embedU_X dim w v hvw, trivial⟩

/-- ★★★★★ **A RESET ABSORBS A CONDITIONAL FLIP OF ITS OWN WIRE.**  `meas v → X_w` followed by a
reset of `w` is just the `Z`-dephasing of `v` followed by that reset: the flip is invisible. -/
theorem resetAt_absorbs_cond (dim w v : Nat) (σ : DensityMat dim) :
    c_eval (resetAt dim w) (c_eval (Com.meas v (Com.embedU (BaseUCom.X w)) Com.cskip) σ)
      = c_eval (resetAt dim w) (dephaseZ dim v σ) := by
  have hstep : c_eval (Com.meas v (Com.embedU (BaseUCom.X w)) Com.cskip) σ
      = pad_u dim w σx * (BaseUCom.proj v dim true * σ * BaseUCom.proj v dim true)
          * pad_u dim w σx
        + BaseUCom.proj v dim false * σ * BaseUCom.proj v dim false := by
    show c_eval (Com.embedU (BaseUCom.X w))
          (BaseUCom.proj v dim true * σ * (BaseUCom.proj v dim true)ᴴ)
        + c_eval (Com.cskip : BaseCom dim)
          (BaseUCom.proj v dim false * σ * (BaseUCom.proj v dim false)ᴴ) = _
    rw [FormalRV.Framework.BaseCom.c_eval_embedU, FormalRV.Framework.BaseCom.c_eval_skip,
        projb_herm, projb_herm, uc_eval_X_pad, padX_op_herm]
  rw [hstep, c_eval_resetAt_add, resetAt_blind_to_X, dephaseZ, c_eval_resetAt_add]

/-- ★★★★★★ **THE DIRTY-ANCILLA RESET.**  `rho` is arbitrary — nothing is assumed clean. -/
theorem forget_AR_reset (dim A Rr : Nat) (hARr : A ≠ Rr) (ρ : DensityMat dim) :
    forgetRest dim [A, Rr] (c_eval (resetCom dim A Rr) ρ) = forgetRest dim [A, Rr] ρ := by
  have hcommRA : ∀ X : DensityMat dim,
      c_eval (resetAt dim Rr) (c_eval (resetAt dim A) X)
        = c_eval (resetAt dim A) (c_eval (resetAt dim Rr) X) :=
    fun X => resetAt_comm_avoids dim Rr (resetAt dim A)
      (avoidsWire_resetAt dim A Rr (Ne.symm hARr)) X
  rw [forget_two_eq, forget_two_eq]
  show c_eval (resetAt dim Rr) (c_eval (resetAt dim A)
      (c_eval (Com.meas Rr (Com.embedU (BaseUCom.X A)) Com.cskip)
        (c_eval (Com.meas A (Com.embedU (BaseUCom.X Rr)) Com.cskip) ρ))) = _
  rw [resetAt_absorbs_cond dim A Rr, hcommRA, resetAt_kills_dephaseZ,
      resetAt_absorbs_cond dim Rr A, ← hcommRA, resetAt_kills_dephaseZ]

#print axioms resetAt_absorbs_cond
#print axioms forget_AR_reset


/-! ## §21 ★★★★★★★ **THE COMPOSABLE ROTATION — no cleanliness assumed on the ancilla**

★★★ `quarterRotZCom_is_S` needs `CleanAt A` on its input, so it fires only on the FIRST rotation.
§21 removes that: forget the reset's own record `Rr` as well, and the hypothesis is not needed —
because §20 shows the emitted reset absorbs whatever the previous rotation left on `A`.

    forgetRest [R0,R1,A,Rr] (c_eval G rho)  =  forgetRest [R0,R1,A,Rr] (S rho S†)

★ THIS IS THE FORM THREE ROTATIONS COMPOSE IN, and it is the form the numerical probe validated
(dirty ancilla, all four wires forgotten: 5.55e-16). -/

theorem forget_four_eq (dim R0 R1 A Rr : Nat) (ρ : DensityMat dim) :
    forgetRest dim [R0, R1, A, Rr] ρ
      = c_eval (resetAt dim Rr) (c_eval (resetAt dim A) (forgetRest dim [R0, R1] ρ)) := rfl

/-- The two outer resets slide inside the record forgetting -- distinct wires throughout. -/
theorem resets_push_through_forget (dim R0 R1 A Rr : Nat)
    (hAR0 : A ≠ R0) (hAR1 : A ≠ R1) (hR0Rr : R0 ≠ Rr) (hR1Rr : R1 ≠ Rr)
    (X : DensityMat dim) :
    c_eval (resetAt dim Rr) (c_eval (resetAt dim A) (forgetRest dim [R0, R1] X))
      = forgetRest dim [R0, R1] (c_eval (resetAt dim Rr) (c_eval (resetAt dim A) X)) := by
  rw [forget_two_eq, forget_two_eq,
      resetAt_comm_avoids dim A (resetAt dim R1) (avoidsWire_resetAt dim R1 A hAR1),
      resetAt_comm_avoids dim A (resetAt dim R0) (avoidsWire_resetAt dim R0 A hAR0),
      resetAt_comm_avoids dim Rr (resetAt dim R1) (avoidsWire_resetAt dim R1 Rr (Ne.symm hR1Rr)),
      resetAt_comm_avoids dim Rr (resetAt dim R0) (avoidsWire_resetAt dim R0 Rr (Ne.symm hR0Rr))]

/-! ### ★ THE ELABORATION BLOCKER, AND WHAT FIXED IT

An earlier monolithic `quarterRotZCom_is_S_dirty` exceeded 1e6 heartbeats at `whnf` -- every
mathematical ingredient was present and proved, but the assembled rewrite chain would not
elaborate. Splitting `hpush` out did not help.

★ WHAT FIXED IT: naming the INNER equality as its own lemma (`inner_collapse`, §21b) that mentions
neither `quarterRotZCom` nor `forgetRest [R0,R1]`, so its goal stays small. The row theorem is then
three rewrites over a shallow term. ⚠ The lesson generalises: in this layer, rewriting inside a
deeply nested `c_eval` is what costs -- name the sub-equality, do not rewrite in place. -/

#print axioms forget_four_eq


/-! ### §21b ★★★★★ **THE INNER COLLAPSE, ON ITS OWN**

★ The decomposition the elaboration blocker asked for: this mentions neither `quarterRotZCom` nor
`forgetRest [R0,R1]`, so its goal stays small.  Everything the failed monolith needed is here, and
the row theorem becomes three rewrites. -/

theorem inner_collapse (dim Q A Rr : Nat) (hA : A < dim) (hRr : Rr < dim)
    (hARr : A ≠ Rr) (hQA : Q ≠ A) (hQRr : Q ≠ Rr)
    (ρ : DensityMat dim) (hρr : CleanAt dim Rr ρ) :
    c_eval (resetAt dim Rr) (c_eval (resetAt dim A)
        (pad_u dim Q sMatrix2
          * dephaseX dim A hA (c_eval (prepCom dim A) (c_eval (resetCom dim A Rr) ρ))
          * (pad_u dim Q sMatrix2)ᴴ))
      = c_eval (resetAt dim Rr) (c_eval (resetAt dim A)
        (pad_u dim Q sMatrix2 * ρ * (pad_u dim Q sMatrix2)ᴴ)) := by
  have hSA : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim A Mm * pad_u dim Q sMatrix2 = pad_u dim Q sMatrix2 * pad_u dim A Mm :=
    fun Mm => pad_u_disjoint_comm' dim A Q Mm sMatrix2 (Ne.symm hQA)
  have hSR : ∀ Mm : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim Rr Mm * pad_u dim Q sMatrix2 = pad_u dim Q sMatrix2 * pad_u dim Rr Mm :=
    fun Mm => pad_u_disjoint_comm' dim Rr Q Mm sMatrix2 (Ne.symm hQRr)
  have hcleanA : CleanAt dim A (c_eval (resetCom dim A Rr) ρ) :=
    MeasPChannel.reset_gives_cleanAt dim A Rr hA hRr hARr ρ hρr
  have hfinal : c_eval (resetAt dim Rr) (c_eval (resetCom dim A Rr) ρ)
      = c_eval (resetAt dim Rr) (c_eval (resetAt dim A) ρ) := by
    have h2 := forget_AR_reset dim A Rr hARr ρ
    rw [forget_two_eq, forget_two_eq, resetAt_id_on_clean dim A _ hcleanA] at h2
    exact h2
  rw [resetAt_comm_conj dim A _ hSA, resetAt_kills_dephaseX dim A hA,
      forget_prep_of_clean dim A _ hcleanA, resetAt_comm_conj dim Rr _ hSR,
      resetAt_comm_conj dim A _ hSA, resetAt_comm_conj dim Rr _ hSR, hfinal]

/-- ★★★★★★★ **THE COMPOSABLE ROTATION** — no `CleanAt A`, so it fires on EVERY rotation, not just
the first.  By `forget_four_eq` both sides are `forgetRest [R0,R1,A,Rr]`. -/
theorem quarterRotZCom_is_S_dirty (dim Q A M Rr R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hRr : Rr < dim)
    (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hQRr : Q ≠ Rr) (hQR0 : Q ≠ R0) (hQR1 : Q ≠ R1)
    (hAM : A ≠ M) (hARr : A ≠ Rr) (hAR0 : A ≠ R0) (hAR1 : A ≠ R1)
    (hMRr : M ≠ Rr) (hMR0 : M ≠ R0) (hMR1 : M ≠ R1)
    (hR0Rr : R0 ≠ Rr) (hR1Rr : R1 ≠ Rr) (hR10 : R1 ≠ R0)
    (T : BaseCom dim) (ρ : DensityMat dim)
    (hT : ∀ τ : DensityMat dim, c_eval T τ = pad_u dim Q σz * τ * pad_u dim Q σz)
    (hρh : ρᴴ = ρ)
    (hρM : CleanAt dim M ρ) (hρr : CleanAt dim Rr ρ)
    (hρ0 : CleanAt dim R0 ρ) (hρ1 : CleanAt dim R1 ρ) :
    c_eval (resetAt dim Rr) (c_eval (resetAt dim A)
        (forgetRest dim [R0, R1] (c_eval (quarterRotZCom dim Q A M Rr R0 R1 T) ρ)))
      = c_eval (resetAt dim Rr) (c_eval (resetAt dim A)
        (forgetRest dim [R0, R1] (pad_u dim Q sMatrix2 * ρ * (pad_u dim Q sMatrix2)ᴴ))) := by
  rw [quarterRotZCom_forgets_to_S dim Q A M Rr R0 R1 hQ hA hM hRr hR0 hR1
        hQA hQM hQRr hQR0 hQR1 hAM hARr hAR0 hAR1 hMRr hMR0 hMR1 hR0Rr hR1Rr hR10
        T ρ hT hρh hρM hρr hρ0 hρ1,
      resets_push_through_forget dim R0 R1 A Rr hAR0 hAR1 hR0Rr hR1Rr,
      resets_push_through_forget dim R0 R1 A Rr hAR0 hAR1 hR0Rr hR1Rr,
      inner_collapse dim Q A Rr hA hRr hARr hQA hQRr ρ hρr]

#print axioms inner_collapse
#print axioms quarterRotZCom_is_S_dirty

end FormalRV.PPM.Proofs.QuarterRotAssembly
