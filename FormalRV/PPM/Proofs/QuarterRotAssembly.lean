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
open FormalRV.Framework.BaseCom (c_eval)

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

end FormalRV.PPM.Proofs.QuarterRotAssembly
