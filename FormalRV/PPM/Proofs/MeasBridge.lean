/-
  FormalRV.PPM.Proofs.MeasBridge
  ──────────────────────────────
  **MEASURING THROUGH A FRESH ANCILLA IS MEASURING DIRECTLY — THE PPM COMPILER'S MEASUREMENT ARM.**

  ★★★★★★ THIS IS THE FIRST MEASUREMENT IDENTITY ON THE PPM PROOF RAIL.  Rungs 1–5 (`SmallPauli`)
  are pure-frame and close with unconditional channel equality; every gadget in the ORIGINAL twelve
  `PPM/Examples` measures, and this is the identity they all bottom out in.

  ## WHAT THE COMPILER EMITS

  `measure Z q[q0] -> c[cb]` does NOT lower to a direct `Com.meas`.  Measured against the real
  artifact (`01_primer.qppm`, gadget `mz`), `toCircFresh` emits

      CX q0 a  ⨾  measure a cb  ⨾  CX q0 a

  — the outcome is copied onto a fresh ancilla `a`, `a` is measured, and the second `CX` RESTORES
  `a` to `|0⟩` so it can be reused.  The `.prog` side writes the direct form, `Circ.mzInto`
  (`QParam/GateLang.lean:522` = `measure q rec ⨾ cif rec (X q)`).  Bridging the two is what this
  file does.

  ## ⚠⚠ THE IDENTITY IS FALSE WITHOUT THE ANCILLA PRECONDITION

  On an `a` that starts in `|1⟩` the first `CX` makes the ancilla hold `q ⊕ 1`, so the RECORDED BIT
  IS COMPLEMENTED and every downstream `cif` takes the wrong branch.  So this is a `CEqOn`
  (`ExactLowering` §6) statement — agreement on the states with `a` clean — and NOT a `CEq` one.
  `cleanAt_proj_false` is the anti-vacuity end of that: the precondition is inhabited.

  ## THE ALGEBRA, IN ONE LINE

  Conjugating the ancilla projector by the copy gate spreads it over both wires,

      CNOT(q→a) · Pᵃ_b · CNOT(q→a)  =  Pᵠ₀·Pᵃ_b + Pᵠ₁·Pᵃ_(!b)          (`cnot_conj_projA`)

  and on a state with `Pᵃ₀ρ = ρ = ρPᵃ₀` the second summand of the `b = 1` branch and the first of
  the `b = 0` branch are killed by `P₁P₀ = 0`, leaving exactly `Pᵠ_b ρ Pᵠ_b` — the direct
  measurement of `q`.  **The second `CX` is load-bearing**: it is what turns the conjugation into a
  two-sided one and returns `a` to `|0⟩`; dropping it as "redundant" breaks ancilla reuse.
-/
import FormalRV.PPM.Proofs.ExactLowering

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.MeasBridge

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo
open Matrix
open FormalRV.PPM.Proofs.ExactLowering

/-! ## §1 THE GATE ALGEBRA — CNOT conjugation of the TARGET projector -/

/-- `σx · proj0 · σx = proj1` — the companion of `σx_proj1_σx`, which the repo has but this one
it does not.  ⚠ Both directions are needed: the `b = 0` and `b = 1` branches of the ancilla
measurement produce one each. -/
theorem σx_proj0_σx : σx * proj0 * σx = proj1 := by
  unfold σx proj0 proj1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- ★ `σx · (BaseUCom.bool_to_matrix b) · σx = BaseUCom.bool_to_matrix (!b)` — the two branches in one statement, so
§1b below does not have to case-split twice. -/
theorem σx_conj_bool (b : Bool) : σx * BaseUCom.bool_to_matrix b * σx = BaseUCom.bool_to_matrix (!b) := by
  cases b with
  | false => simpa using σx_proj0_σx
  | true  => simpa using σx_proj1_σx

/-- ★★★★ **THE ONE ASSOCIATIVITY LEMMA.**  A product of two two-wire factors collapses
wire-by-wire.  ⚠ Writing the four cross terms of §1b by hand instead is a rewrite chain that
breaks on every re-association; this states the normal form ONCE and the rest is `proj` algebra. -/
theorem padQA_mul (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (M₁ N₁ M₂ N₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (pad_u dim Q M₁ * pad_u dim A N₁) * (pad_u dim Q M₂ * pad_u dim A N₂)
      = pad_u dim Q (M₁ * M₂) * pad_u dim A (N₁ * N₂) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pad_u dim A N₁),
      ← pad_u_disjoint_comm dim Q A M₂ N₁ hQ hA hQA,
      Matrix.mul_assoc, ← Matrix.mul_assoc, pad_u_mul_pad_u, pad_u_mul_pad_u]

/-- The identity padding, so a single-wire factor can be written in the two-wire normal form. -/
theorem pad_u_sigma_i (dim n : Nat) (hn : n < dim) : pad_u dim n σi = 1 := pad_u_id hn

/-- ★★★ **CONJUGATING THE TARGET PROJECTOR BY THE COPY GATE SPREADS IT OVER BOTH WIRES.**

This is the whole content of "the ancilla now holds `q ⊕ a`".  ⚠ The statement uses `CNOT` on
BOTH sides rather than `CNOTᴴ` — legitimate because CNOT is self-adjoint, and written this way so
it matches the `c_eval` goal without a transpose rewrite in between. -/
theorem cnot_conj_projA (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) (b : Bool) :
    ueval_cnot dim Q A * BaseUCom.proj A dim b * ueval_cnot dim Q A
      = BaseUCom.proj Q dim false * BaseUCom.proj A dim b
        + BaseUCom.proj Q dim true * BaseUCom.proj A dim (!b) := by
  have hI : pad_u dim A σi = 1 := pad_u_sigma_i dim A hA
  have hIQ : pad_u dim Q σi = 1 := pad_u_sigma_i dim Q hQ
  have hQ1 : pad_u dim Q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← σi_eq_one]; exact hIQ
  -- ★ EVERY FACTOR IN THE TWO-WIRE NORMAL FORM `pad_u Q _ * pad_u A _`
  have hU : ueval_cnot dim Q A
      = pad_u dim Q proj0 * pad_u dim A σi + pad_u dim Q proj1 * pad_u dim A σx := by
    simp [ueval_cnot, pad_ctrl, hI]
  have hP : BaseUCom.proj A dim b = pad_u dim Q σi * pad_u dim A (BaseUCom.bool_to_matrix b) := by
    simp [BaseUCom.proj, hIQ]
  rw [hU, hP]
  simp only [Matrix.add_mul, Matrix.mul_add, padQA_mul dim Q A hQ hA hQA]
  simp only [σi_eq_one, Matrix.mul_one, Matrix.one_mul,
             proj0_mul_proj0, proj1_mul_proj0, proj0_mul_proj1, proj1_mul_proj1,
             pad_u_zero, Matrix.zero_mul, add_zero, zero_add,
             σx_conj_bool, hQ1, BaseUCom.proj,
             BaseUCom.bool_to_matrix_false, BaseUCom.bool_to_matrix_true]


/-! ## §2 ★★★★★★ **THE CHANNEL IDENTITY — MEASURING THROUGH A CLEAN ANCILLA IS MEASURING DIRECTLY** -/

/-- The ancilla precondition, TWO-SIDED.  ⚠ The repo's `ZeroAt` is the LEFT equation only; the
conjugation here is two-sided, so both are needed and stating only one would not close.  For a
Hermitian `ρ` the right follows from the left, but `DensityMat` carries no Hermiticity field, so
the honest hypothesis names both. -/
def CleanAt (dim A : Nat) (ρ : DensityMat dim) : Prop :=
  BaseUCom.proj A dim false * ρ = ρ ∧ ρ * BaseUCom.proj A dim false = ρ

/-- ★ On a clean ancilla the OPPOSITE projector annihilates — `P₁P₀ = 0`.  This is the step that
kills one summand in each branch. -/
theorem projA_true_kill (dim A : Nat) (ρ : DensityMat dim) (h : CleanAt dim A ρ) :
    BaseUCom.proj A dim true * ρ = 0 := by
  conv_lhs => rw [← h.1]
  rw [← Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne A dim true false (by simp), Matrix.zero_mul]

theorem projA_true_kill_right (dim A : Nat) (ρ : DensityMat dim) (h : CleanAt dim A ρ) :
    ρ * BaseUCom.proj A dim true = 0 := by
  conv_lhs => rw [← h.2]
  rw [Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne A dim false true (by simp), Matrix.mul_zero]

/-- ★★★★ **THE SPREAD PROJECTOR COLLAPSES TO THE CONTROL WIRE'S** — uniformly in `b`.

For `b = 1` the surviving summand is `Pᵠ₁·Pᵃ₀` (the ancilla copied a `1`); for `b = 0` it is
`Pᵠ₀·Pᵃ₀`.  The other summand dies on `Pᵃ₁ρ = 0`.  ★ That the two branches unify is exactly the
statement "the ancilla faithfully carries `q`". -/
theorem spread_collapse (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) (b : Bool)
    (ρ : DensityMat dim) (h : CleanAt dim A ρ) :
    (BaseUCom.proj Q dim false * BaseUCom.proj A dim b
      + BaseUCom.proj Q dim true * BaseUCom.proj A dim (!b)) * ρ
      = BaseUCom.proj Q dim b * ρ := by
  have hcomm : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim Q M * pad_u dim A N = pad_u dim A N * pad_u dim Q M :=
    fun M N => pad_u_disjoint_comm dim Q A M N hQ hA hQA
  have hkill : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      pad_u dim Q M * BaseUCom.proj A dim true * ρ = 0 := by
    intro M
    rw [Matrix.mul_assoc, projA_true_kill dim A ρ h, Matrix.mul_zero]
  have hkeep : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      pad_u dim Q M * BaseUCom.proj A dim false * ρ = pad_u dim Q M * ρ := by
    intro M
    rw [Matrix.mul_assoc, h.1]
  cases b with
  | true =>
      simp only [Bool.not_true, Matrix.add_mul]
      rw [show (BaseUCom.proj Q dim false : Matrix _ _ ℂ) = pad_u dim Q proj0 from by
            simp [BaseUCom.proj],
          show (BaseUCom.proj Q dim true : Matrix _ _ ℂ) = pad_u dim Q proj1 from by
            simp [BaseUCom.proj],
          hkill proj0, hkeep proj1, zero_add]
  | false =>
      simp only [Bool.not_false, Matrix.add_mul]
      rw [show (BaseUCom.proj Q dim false : Matrix _ _ ℂ) = pad_u dim Q proj0 from by
            simp [BaseUCom.proj],
          show (BaseUCom.proj Q dim true : Matrix _ _ ℂ) = pad_u dim Q proj1 from by
            simp [BaseUCom.proj],
          hkill proj1, hkeep proj0, add_zero]

/-- The mirror on the right-hand factor. -/
theorem spread_collapse_right (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (b : Bool) (ρ : DensityMat dim) (h : CleanAt dim A ρ) :
    ρ * (BaseUCom.proj Q dim false * BaseUCom.proj A dim b
      + BaseUCom.proj Q dim true * BaseUCom.proj A dim (!b))
      = ρ * BaseUCom.proj Q dim b := by
  have hcomm : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ,
      pad_u dim Q M * pad_u dim A N = pad_u dim A N * pad_u dim Q M :=
    fun M N => pad_u_disjoint_comm dim Q A M N hQ hA hQA
  have hQ0 : (BaseUCom.proj Q dim false : Matrix _ _ ℂ) = pad_u dim Q proj0 := by
    simp [BaseUCom.proj]
  have hQ1 : (BaseUCom.proj Q dim true : Matrix _ _ ℂ) = pad_u dim Q proj1 := by
    simp [BaseUCom.proj]
  have hkill : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      ρ * (pad_u dim Q M * BaseUCom.proj A dim true) = 0 := by
    intro M
    rw [show (BaseUCom.proj A dim true : Matrix _ _ ℂ) = pad_u dim A proj1 from by
          simp [BaseUCom.proj],
        hcomm, ← Matrix.mul_assoc,
        show ρ * pad_u dim A proj1 = ρ * BaseUCom.proj A dim true from by simp [BaseUCom.proj],
        projA_true_kill_right dim A ρ h, Matrix.zero_mul]
  have hkeep : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      ρ * (pad_u dim Q M * BaseUCom.proj A dim false) = ρ * pad_u dim Q M := by
    intro M
    rw [show (BaseUCom.proj A dim false : Matrix _ _ ℂ) = pad_u dim A proj0 from by
          simp [BaseUCom.proj],
        hcomm, ← Matrix.mul_assoc,
        show ρ * pad_u dim A proj0 = ρ * BaseUCom.proj A dim false from by simp [BaseUCom.proj],
        h.2]
  cases b with
  | true =>
      simp only [Bool.not_true, Matrix.mul_add, hQ0, hQ1]
      rw [hkill proj0, hkeep proj1, zero_add]
  | false =>
      simp only [Bool.not_false, Matrix.mul_add, hQ0, hQ1]
      rw [hkill proj1, hkeep proj0, add_zero]


/-- CNOT is self-adjoint — needed because the conjugation in `c_eval` is by `Uᴴ` while
`cnot_conj_projA` is stated with `U` on both sides. -/
theorem cnot_herm (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) :
    (ueval_cnot dim Q A)ᴴ = ueval_cnot dim Q A := by
  have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
  have hp1 : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
  have hsx : (σx : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = σx := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  unfold ueval_cnot pad_ctrl
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, pad_u_conjTranspose,
      pad_u_conjTranspose, pad_u_conjTranspose, hp0, hp1, hsx,
      pad_u_disjoint_comm dim A Q σx proj1 hA hQ (Ne.symm hQA)]

/-- ★★ **THE CONJUGATED ANCILLA PROJECTOR *IS* THE CONTROL PROJECTOR, ON A CLEAN ANCILLA.**
§1's spread plus §2's two collapses, in the exact `P ρ P` shape `c_eval`'s measurement arm produces. -/
theorem conj_branch (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) (b : Bool)
    (ρ : DensityMat dim) (h : CleanAt dim A ρ) :
    (ueval_cnot dim Q A * BaseUCom.proj A dim b * ueval_cnot dim Q A) * ρ
      * (ueval_cnot dim Q A * BaseUCom.proj A dim b * ueval_cnot dim Q A)
      = BaseUCom.proj Q dim b * ρ * BaseUCom.proj Q dim b := by
  rw [cnot_conj_projA dim Q A hQ hA hQA b, spread_collapse dim Q A hQ hA hQA b ρ h,
      Matrix.mul_assoc, spread_collapse_right dim Q A hQ hA hQA b ρ h, ← Matrix.mul_assoc]

/-- ★★★★★★ **MEASURING THROUGH A CLEAN FRESH ANCILLA IS MEASURING DIRECTLY.**

This is the identity the PPM compiler's measurement arm needs, and the first one on this rail that
is not pure-frame.  ⚠⚠ IT IS A `CEqOn` AND NOT A `CEq`, AND THE HYPOTHESIS IS LOAD-BEARING: on an ancilla starting in
`|1⟩` the copy makes it hold `q ⊕ 1`, so the recorded bit is COMPLEMENTED and every downstream
`cif` takes the wrong branch.  ◻ OWED: that refutation is an ARGUMENT here, not a machine-checked
negative control — exhibiting a concrete `ρ` on which the two channels differ is not yet done.
What IS proved is that the precondition is inhabited by a nonzero state (`cleanAt_proj_false`), so
the theorem is not vacuous.

★ THE CORRECTION `F` IS ABSTRACT ON PURPOSE.  The compiler puts `X` on the record wire there, but
nothing in the argument uses that; what is used is `hFU` — that `F` commutes with conjugation by
the copy gate, which any command on wires disjoint from `Q` and `A` satisfies.  Keeping it abstract
means the SAME theorem serves the record-write, a phase correction, or a deferred fixup. -/
theorem cEqOn_meas_through_ancilla (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (F : BaseCom dim)
    (hFU : ∀ σ : DensityMat dim,
      c_eval F (ueval_cnot dim Q A * σ * ueval_cnot dim Q A)
        = ueval_cnot dim Q A * c_eval F σ * ueval_cnot dim Q A) :
    CEqOn (CleanAt dim A)
      (Com.useq (Com.embedU (BaseUCom.CNOT Q A))
        (Com.useq (Com.meas A F Com.cskip) (Com.embedU (BaseUCom.CNOT Q A))))
      (Com.meas Q F Com.cskip) := by
  intro ρ hρ
  have hUC : uc_eval (BaseUCom.CNOT Q A : BaseUCom dim) = ueval_cnot dim Q A := rfl
  have hH : (ueval_cnot dim Q A)ᴴ = ueval_cnot dim Q A := cnot_herm dim Q A hQ hA hQA
  have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
  have hp1 : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
  have hPh : ∀ (q : Nat) (b : Bool),
      (BaseUCom.proj q dim b)ᴴ = BaseUCom.proj q dim b := by
    intro q b; cases b <;> simp [BaseUCom.proj, pad_u_conjTranspose, hp0, hp1]
  show c_eval (Com.embedU (BaseUCom.CNOT Q A) : BaseCom dim)
        (c_eval (Com.meas A F Com.cskip)
          (c_eval (Com.embedU (BaseUCom.CNOT Q A) : BaseCom dim) ρ))
      = c_eval F (BaseUCom.proj Q dim true * ρ * (BaseUCom.proj Q dim true)ᴴ)
        + c_eval Com.cskip (BaseUCom.proj Q dim false * ρ * (BaseUCom.proj Q dim false)ᴴ)
  simp only [c_eval, hUC, hH, hPh]
  -- the copy gate distributes over the two branches
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · -- the |1⟩ branch: `hFU` pulls the copy INSIDE `F`, then §2's collapse fires on the argument.
    --   ⚠ `congr 1` then normalising associativity is the robust move: writing the intermediate
    --   product out by hand breaks on every re-association `simp` chooses.
    rw [← hFU]
    congr 1
    rw [← conj_branch dim Q A hQ hA hQA true ρ hρ]
    simp only [Matrix.mul_assoc]
  · -- the |0⟩ branch: no correction runs, so the collapse alone closes it
    rw [← conj_branch dim Q A hQ hA hQA false ρ hρ]
    simp only [Matrix.mul_assoc]


/-- ⚠⚠ **ANTI-VACUITY — THE PRECONDITION IS INHABITED.**  Without this, `cEqOn_meas_through_ancilla`
could be a theorem about the EMPTY set of states and would say nothing.  The witness is the ancilla
projector itself, which is exactly "the ancilla is in `|0⟩`" — the state the compiler's freshening
actually produces — and it is idempotent, so both sides of `CleanAt` hold by `proj_mul_proj`. -/
theorem cleanAt_proj_false (dim A : Nat) : CleanAt dim A (BaseUCom.proj A dim false) :=
  ⟨BaseUCom.proj_mul_proj A dim false, BaseUCom.proj_mul_proj A dim false⟩

#print axioms cnot_conj_projA
#print axioms cEqOn_meas_through_ancilla


/-! ## §3 ★★★★★ **DISCHARGING `hFU` FOR THE CORRECTION THE COMPILER ACTUALLY EMITS**

§2 keeps the correction abstract behind `hFU`.  That is the right modularity, but a theorem whose
hypothesis is never discharged proves nothing about the artifact.  The compiler's correction is the
record write `X R`, on a wire disjoint from both the data qubit and the ancilla — and for THAT the
hypothesis is a pure commutation fact. -/

/-- `uc_eval (BaseUCom.X R)` is the padded `σx`.  ⚠ `BaseUCom.X` is `UCom.app1 U_X` with
`U_X = R π 0 π`, so this needs `rotation_X`; it is NOT `rfl`. -/
theorem uc_eval_X_pad (dim R : Nat) :
    uc_eval (BaseUCom.X R : BaseUCom dim) = pad_u dim R σx := by
  show ueval_r dim R BaseUCom.U_X = _
  simp only [BaseUCom.U_X, ueval_r, rotation_X]

/-- ★★★ **A GATE ON A THIRD WIRE COMMUTES WITH THE COPY GATE.**  Both summands of the copy gate
live on `Q` and `A`, so `R ∉ {Q, A}` moves `σx` past each. -/
theorem padX_comm_cnot (dim Q A R : Nat) (hQ : Q < dim) (hA : A < dim) (hR : R < dim)
    (hRQ : R ≠ Q) (hRA : R ≠ A) :
    pad_u dim R σx * ueval_cnot dim Q A = ueval_cnot dim Q A * pad_u dim R σx := by
  unfold ueval_cnot pad_ctrl
  rw [Matrix.mul_add, Matrix.add_mul,
      pad_u_disjoint_comm dim R Q σx proj0 hR hQ hRQ,
      ← Matrix.mul_assoc, pad_u_disjoint_comm dim R Q σx proj1 hR hQ hRQ,
      Matrix.mul_assoc, pad_u_disjoint_comm dim R A σx σx hR hA hRA, ← Matrix.mul_assoc]

/-- ★★★★ **`hFU` FOR THE RECORD WRITE.**  Conjugation by a disjoint-wire `X` and conjugation by
the copy gate commute as OPERATIONS — which is precisely what §2 asks of its correction. -/
theorem hFU_embedX (dim Q A R : Nat) (hQ : Q < dim) (hA : A < dim) (hR : R < dim)
    (hRQ : R ≠ Q) (hRA : R ≠ A) (σ : DensityMat dim) :
    c_eval (Com.embedU (BaseUCom.X R) : BaseCom dim)
        (ueval_cnot dim Q A * σ * ueval_cnot dim Q A)
      = ueval_cnot dim Q A
          * c_eval (Com.embedU (BaseUCom.X R) : BaseCom dim) σ * ueval_cnot dim Q A := by
  have hcomm := padX_comm_cnot dim Q A R hQ hA hR hRQ hRA
  have hXh : (pad_u dim R σx)ᴴ = pad_u dim R σx := by
    rw [pad_u_conjTranspose]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  simp only [c_eval, uc_eval_X_pad, hXh]
  calc pad_u dim R σx * (ueval_cnot dim Q A * σ * ueval_cnot dim Q A) * pad_u dim R σx
      = ((pad_u dim R σx * ueval_cnot dim Q A) * σ) * (ueval_cnot dim Q A * pad_u dim R σx) := by
        simp only [Matrix.mul_assoc]
    _ = ((ueval_cnot dim Q A * pad_u dim R σx) * σ) * (ueval_cnot dim Q A * pad_u dim R σx) := by
        rw [hcomm]
    _ = ((ueval_cnot dim Q A * pad_u dim R σx) * σ) * (pad_u dim R σx * ueval_cnot dim Q A) := by
        congr 1
        exact hcomm.symm
    _ = ueval_cnot dim Q A * (pad_u dim R σx * σ * pad_u dim R σx) * ueval_cnot dim Q A := by
        simp only [Matrix.mul_assoc]

/-- ★★★★★★ **THE COMPILER'S MEASUREMENT ARM, WITH NOTHING LEFT ASSUMED.**

§2 at the concrete correction.  Every hypothesis is a wire-distinctness side condition of the kind
the parser's own `checkFile` enforces — there is no residual `hFU` for a caller to discharge. -/
theorem cEqOn_meas_through_ancilla_X (dim Q A R : Nat) (hQ : Q < dim) (hA : A < dim) (hR : R < dim)
    (hQA : Q ≠ A) (hRQ : R ≠ Q) (hRA : R ≠ A) :
    CEqOn (CleanAt dim A)
      (Com.useq (Com.embedU (BaseUCom.CNOT Q A))
        (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
                  (Com.embedU (BaseUCom.CNOT Q A))))
      (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip) :=
  cEqOn_meas_through_ancilla dim Q A hQ hA hQA _ (hFU_embedX dim Q A R hQ hA hR hRQ hRA)

#print axioms cEqOn_meas_through_ancilla_X


/-! ## §4 ★★★★★★ **WHERE `CleanAt` COMES FROM — THE SPEC'S OWN `assumes`**

★★ THIS IS THE STEP THAT MAKES §2–§3 USABLE, AND IT IS A DESIGN CLAIM ABOUT `QParamSpecPPM`, NOT
A CONVENIENCE.  `specTriple` runs the channel on `ρin = v · vᴴ` where `v = Assertion.toVec … assumes`
— a RANK-ONE state built from the block's own `assumes` ket.  `Ket.toVec` gives every wire the ket
does not name the ambient `|0⟩` (`fun _ => false`).  So a measurement ancilla, which no `assumes`
ever names, is `|0⟩` in the input state **as a consequence of the spec language's semantics** — the
obligation does not have to assume it, and a `.qppm` author does not have to write it.

⚠ THE WHOLE THING REDUCES TO ONE VECTOR FACT, `P₀ᵃ v = v`.  Both sides of `CleanAt` follow, the
right one through Hermiticity of the projector.  That is worth isolating: it means the per-gadget
work is a statement about the ASSUMES KET, not about density matrices. -/

/-- ★★★★ **A RANK-ONE STATE IS CLEAN AT `A` EXACTLY WHEN ITS VECTOR IS.**  ⚠ The right-hand
equation is not a second assumption: it is the left one transported through `(P₀)ᴴ = P₀`. -/
theorem cleanAt_of_vec (dim A : Nat) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h : BaseUCom.proj A dim false * v = v) :
    CleanAt dim A (v * vᴴ) := by
  have hPh : (BaseUCom.proj A dim false)ᴴ = BaseUCom.proj A dim false := by
    have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
    simp [BaseUCom.proj, pad_u_conjTranspose, hp0]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, h]
  · rw [Matrix.mul_assoc,
        show vᴴ * BaseUCom.proj A dim false
            = (BaseUCom.proj A dim false * v)ᴴ from by
          rw [Matrix.conjTranspose_mul, hPh],
        h]

/-- ★★★★★★ **THE MEASUREMENT ARM, ON A STATE THE SPEC LANGUAGE ITSELF PRODUCES.**

§3's identity with its precondition discharged from the shape of `specTriple`'s input state.  A
caller supplies only `P₀ᵃ v = v` — "the assumes ket leaves the ancilla at `|0⟩`" — which for a
band-shaped ket that never mentions the ancilla is a property of `Ket.toVec`, not an assumption
about the program. -/
theorem meas_through_ancilla_on_assumes (dim Q A R : Nat) (hQ : Q < dim) (hA : A < dim)
    (hR : R < dim) (hQA : Q ≠ A) (hRQ : R ≠ Q) (hRA : R ≠ A)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (hv : BaseUCom.proj A dim false * v = v) :
    c_eval
      (Com.useq (Com.embedU (BaseUCom.CNOT Q A))
        (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
                  (Com.embedU (BaseUCom.CNOT Q A)))) (v * vᴴ)
      = c_eval (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip) (v * vᴴ) :=
  cEqOn_meas_through_ancilla_X dim Q A R hQ hA hR hQA hRQ hRA _ (cleanAt_of_vec dim A v hv)

#print axioms cleanAt_of_vec
#print axioms meas_through_ancilla_on_assumes


/-! ## §5 ★★★★★★ **`CleanAt` IS AN INVARIANT, NOT JUST A PRECONDITION**

★★ MEASURED IN `ToCirc`: `measAnc` is threaded UNCHANGED through every constructor of `toCircAt`.
It is not a counter — it is ONE wire that every measurement in the program borrows, and the unlatch
ladder returns it to `|0⟩`.  So a gadget with 58 measurements uses the same ancilla 58 times.

⚠⚠ THAT MAKES PRESERVATION LOAD-BEARING.  §2–§4 give the identity for ONE measurement on a clean
ancilla.  Chaining them needs to know the ancilla is STILL clean afterwards — which is exactly
`ExactLowering.cEqOn_useq`'s `hstep`.  Without §5 the bridge composes zero times.

★ THE ARGUMENT IS MODULAR AND SAYS NOTHING ABOUT MEASUREMENT: conjugation by anything commuting
with the ancilla projector preserves `CleanAt`, and `CleanAt` is closed under sums.  A measurement
is then just "two conjugations, added". -/

/-- ★★★ **CONJUGATION BY A COMMUTING OPERATOR PRESERVES `CleanAt`.** -/
theorem cleanAt_conj (dim A : Nat) (U : Square dim)
    (hU : BaseUCom.proj A dim false * U = U * BaseUCom.proj A dim false)
    (ρ : DensityMat dim) (h : CleanAt dim A ρ) :
    CleanAt dim A (U * ρ * U.conjTranspose) := by
  have hPh : (BaseUCom.proj A dim false).conjTranspose = BaseUCom.proj A dim false := by
    have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = proj0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
    simp [BaseUCom.proj, pad_u_conjTranspose, hp0]
  have hU' : U.conjTranspose * BaseUCom.proj A dim false
      = BaseUCom.proj A dim false * U.conjTranspose := by
    have := congrArg Matrix.conjTranspose hU
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh] at this
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU,
        Matrix.mul_assoc U (BaseUCom.proj A dim false) ρ, h.1]
  · rw [Matrix.mul_assoc, hU', ← Matrix.mul_assoc, Matrix.mul_assoc U ρ, h.2]

/-- `CleanAt` is closed under sums — the two measurement branches recombine. -/
theorem cleanAt_add (dim A : Nat) (ρ σ : DensityMat dim)
    (hρ : CleanAt dim A ρ) (hσ : CleanAt dim A σ) : CleanAt dim A (ρ + σ) :=
  ⟨by rw [Matrix.mul_add, hρ.1, hσ.1], by rw [Matrix.add_mul, hρ.2, hσ.2]⟩

/-- The ancilla projector commutes with any padded operator on a DIFFERENT wire. -/
theorem projA_comm_pad (dim A W : Nat) (hA : A < dim) (hW : W < dim) (hAW : A ≠ W)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    BaseUCom.proj A dim false * pad_u dim W M = pad_u dim W M * BaseUCom.proj A dim false := by
  show pad_u dim A (BaseUCom.bool_to_matrix false) * _ = _
  exact pad_u_disjoint_comm dim A W _ M hA hW hAW

/-- ★★★★★★ **A MEASUREMENT ON OTHER WIRES LEAVES THE ANCILLA CLEAN.**  This is `cEqOn_useq`'s
`hstep` for the measurement bridge, and therefore what lets a chain of measurements compose. -/
theorem cleanAt_meas_preserved (dim Q A R : Nat) (hQ : Q < dim) (hA : A < dim) (hR : R < dim)
    (hAQ : A ≠ Q) (hAR : A ≠ R) (ρ : DensityMat dim) (h : CleanAt dim A ρ) :
    CleanAt dim A (c_eval (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip) ρ) := by
  have hcQ : ∀ b : Bool, BaseUCom.proj A dim false * BaseUCom.proj Q dim b
      = BaseUCom.proj Q dim b * BaseUCom.proj A dim false := by
    intro b
    show _ * pad_u dim Q (BaseUCom.bool_to_matrix b) = _
    exact projA_comm_pad dim A Q hA hQ hAQ _
  have hcR : BaseUCom.proj A dim false * uc_eval (BaseUCom.X R : BaseUCom dim)
      = uc_eval (BaseUCom.X R : BaseUCom dim) * BaseUCom.proj A dim false := by
    rw [uc_eval_X_pad]
    exact projA_comm_pad dim A R hA hR hAR _
  show CleanAt dim A (c_eval (Com.embedU (BaseUCom.X R) : BaseCom dim) _ + c_eval Com.cskip _)
  refine cleanAt_add dim A _ _ ?_ ?_
  · exact cleanAt_conj dim A _ hcR _ (cleanAt_conj dim A _ (hcQ true) ρ h)
  · exact cleanAt_conj dim A _ (hcQ false) ρ h

#print axioms cleanAt_meas_preserved


/-- ★★★★★★ **AND THE COMPILED FORM PRESERVES IT TOO** — which is the statement
`ExactLowering.cEqOn_useq` consumes as `hstep`.

★ THE PROOF IS ONE REWRITE: §3 says the compiled head IS the direct measurement on clean states,
and §5 says the direct measurement leaves the ancilla clean.  Nothing new is computed — which is
the point of having stated the bridge as an equality of channels. -/
theorem cleanAt_compiled_meas_preserved (dim Q A R : Nat) (hQ : Q < dim) (hA : A < dim)
    (hR : R < dim) (hQA : Q ≠ A) (hRQ : R ≠ Q) (hRA : R ≠ A)
    (ρ : DensityMat dim) (h : CleanAt dim A ρ) :
    CleanAt dim A
      (c_eval
        (Com.useq (Com.embedU (BaseUCom.CNOT Q A))
          (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
                    (Com.embedU (BaseUCom.CNOT Q A)))) ρ) := by
  rw [cEqOn_meas_through_ancilla_X dim Q A R hQ hA hR hQA hRQ hRA ρ h]
  exact cleanAt_meas_preserved dim Q A R hQ hA hR (Ne.symm hQA) (Ne.symm hRA) ρ h

#print axioms cleanAt_compiled_meas_preserved

end FormalRV.PPM.Proofs.MeasBridge
