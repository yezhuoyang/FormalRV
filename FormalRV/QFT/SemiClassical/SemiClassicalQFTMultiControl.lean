/-
  FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl
  ════════════════════════════════════════════════════════════════════════════
  Track A of the semi-classical ≡ coherent QFT closure: generalize the single-control
  DEFERRAL Born-marginal capstone to the FULL s-bit outcome distribution over s DISTINCT
  measured control wires, on FRESH ANCILLAS (full width, NO recycling).

  DELIVERABLE 1 — O2, the ENDIANNESS BIJECTION (this file's §1).  An explicit `Equiv` between the
  first-register / second-register split `Fin (2^s) × Fin (2^(dim-s))` and the joint index
  `Fin (2^dim)`, matched to `partial_meas_index`, with all round-trips proven.  Pure mixed-radix
  arithmetic reusing the repo's `kron_vec_combine`/`kron_vec_high`/`kron_vec_low` and their round-trips
  (`kron_vec_high_combine`, `kron_vec_low_combine`, `kron_vec_combine_high_low`).

  ENDIANNESS CONVENTION (fixed and proven, not assumed): the framework packs `funbool_to_nat` so that
  qubit `0` is the MOST-SIGNIFICANT bit (`funbool_to_nat_split`: bit 0 carries weight `2^(dim-1)`).
  `partial_meas_index ⟨sVal,_⟩ y` puts the first-register value `sVal` in the HIGH bits
  (`sVal · (2^dim/m_dim) + y`).  So the first register = the TOP `s` qubits = the HIGH bits =
  `kron_vec_high`; the second register = the remaining `dim-s` qubits = `kron_vec_low`.  All boundary
  side-conditions are the `s ≤ dim` / `m_dim ∣ 2^dim` divisibility hypotheses, discharged explicitly.

  HONEST SCOPE (this whole file): this is FRESH-ANCILLA, FULL-WIDTH.  It does NOT recycle to one control
  qubit (Track B — needs new `DensitySem` partial-trace + outcome-recording, out of scope) and does NOT
  identify the coherent fold with `liftedTwoRegQFT` (O3 / COH-1).  No qubit-count payoff is claimed.
-/
import FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal
import FormalRV.QFT.SemiClassical.DenIIIBornBridge
import FormalRV.QFT.IQFTRecursiveArbitrary
import FormalRV.Core.UComUnitary
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl

open FormalRV.Framework
open FormalRV.SQIRPort (partial_meas_index prob_partial_meas controlled_Rz
  controlled_Rz_acts_on_basis_correct controlled_Rz_well_typed)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase semiClassical_measurement_deferral)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal (diag_eq_sandwich measure_diag_preserved)
open FormalRV.QFT.SemiClassical.DenIIIBornBridge (prob_partial_meas_eq_embed_density_diagonal)

/-! ### §1 — O2: the endianness bijection between the register split and the joint index. -/

/-- Powers agree under the `s ≤ dim` split: `2 ^ (s + (dim - s)) = 2 ^ dim`. -/
private theorem pow_split_eq {s dim : Nat} (hsd : s ≤ dim) : 2 ^ (s + (dim - s)) = 2 ^ dim := by
  rw [Nat.add_sub_cancel' hsd]

/-- **★ O2 — the register-split ⟷ joint-index `Equiv`.**  For `s ≤ dim`, the first-register value
    (`Fin (2^s)`, the top `s` qubits / HIGH bits) paired with the second-register value
    (`Fin (2^(dim-s))`, the low bits) is in bijection with the joint computational index `Fin (2^dim)`,
    via `kron_vec_combine` (value `j · 2^(dim-s) + k`) and its high/low round-trips.  This is the explicit
    endianness bijection that makes the s-bit multi-outcome distribution stateable. -/
noncomputable def outcomeSplitEquiv {s dim : Nat} (hsd : s ≤ dim) :
    Fin (2 ^ s) × Fin (2 ^ (dim - s)) ≃ Fin (2 ^ dim) where
  toFun p := Fin.cast (pow_split_eq hsd) (kron_vec_combine p.1 p.2)
  invFun i :=
    (kron_vec_high (Fin.cast (pow_split_eq hsd).symm i),
     kron_vec_low (Fin.cast (pow_split_eq hsd).symm i))
  left_inv := by
    rintro ⟨j, k⟩
    have hround : Fin.cast (pow_split_eq hsd).symm
        (Fin.cast (pow_split_eq hsd) (kron_vec_combine j k)) = kron_vec_combine j k := by
      apply Fin.ext; simp
    simp only [hround, kron_vec_high_combine, kron_vec_low_combine]
  right_inv := by
    intro i
    have hround : Fin.cast (pow_split_eq hsd)
        (kron_vec_combine (kron_vec_high (Fin.cast (pow_split_eq hsd).symm i))
          (kron_vec_low (Fin.cast (pow_split_eq hsd).symm i)))
        = i := by
      rw [kron_vec_combine_high_low]
      apply Fin.ext; simp
    exact hround

@[simp] theorem outcomeSplitEquiv_apply {s dim : Nat} (hsd : s ≤ dim)
    (j : Fin (2 ^ s)) (k : Fin (2 ^ (dim - s))) :
    (outcomeSplitEquiv hsd (j, k)).val = j.val * 2 ^ (dim - s) + k.val := by
  show (Fin.cast (pow_split_eq hsd) (kron_vec_combine j k)).val = _
  simp [kron_vec_combine]

/-- The joint index value of a register split — the MSB-convention packing `j · 2^(dim-s) + k`. -/
theorem outcomeSplitEquiv_val {s dim : Nat} (hsd : s ≤ dim)
    (j : Fin (2 ^ s)) (k : Fin (2 ^ (dim - s))) :
    (outcomeSplitEquiv hsd (j, k)).val = j.val * 2 ^ (dim - s) + k.val :=
  outcomeSplitEquiv_apply hsd j k

/-- **`partial_meas_index` IS the register-split bijection** (for the `m_dim = 2^s` slicing).  Concretely
    `partial_meas_index hdvd ⟨o, ho⟩ y = outcomeSplitEquiv hsd (⟨o, ho⟩, cast y)`, identifying the
    partial-measurement slice index with the explicit high/low combine.  This is what lets the s-bit
    first-register outcome `o` and the second-register slice `y` be read off the joint index. -/
theorem partial_meas_index_eq_split {s dim : Nat} (hsd : s ≤ dim)
    (hdvd : 2 ^ s ∣ 2 ^ dim) (o : Nat) (ho : o < 2 ^ s) (y : Fin (2 ^ dim / 2 ^ s)) :
    partial_meas_index hdvd ⟨o, ho⟩ y
      = outcomeSplitEquiv hsd (⟨o, ho⟩, Fin.cast (by rw [Nat.pow_div hsd (by norm_num)]) y) := by
  have hdiv : 2 ^ dim / 2 ^ s = 2 ^ (dim - s) := Nat.pow_div hsd (by norm_num)
  apply Fin.ext
  rw [outcomeSplitEquiv_apply]
  show o * (2 ^ dim / 2 ^ s) + y.val = o * 2 ^ (dim - s) + (Fin.cast (by rw [hdiv]) y).val
  simp only [Fin.val_cast, hdiv]

/-- Round-trip (high): the first-register outcome recovered from the joint index is the top-`s`-qubit
    value `i / 2^(dim-s)`. -/
theorem split_high {s dim : Nat} (hsd : s ≤ dim) (i : Fin (2 ^ dim)) :
    ((outcomeSplitEquiv hsd).symm i).1
      = kron_vec_high (Fin.cast (pow_split_eq hsd).symm i) := rfl

/-- Round-trip (low): the second-register value recovered from the joint index is `i % 2^(dim-s)`. -/
theorem split_low {s dim : Nat} (hsd : s ≤ dim) (i : Fin (2 ^ dim)) :
    ((outcomeSplitEquiv hsd).symm i).2
      = kron_vec_low (Fin.cast (pow_split_eq hsd).symm i) := rfl

/-! ### §2 — COH-4: multi-control deferral at the Born marginal (fresh ancillas, full width).

The genuine content of the multi-control deferral: within the `controlled_Rz`/phase fold + the
measurements, EVERY gate is DIAGONAL in the computational basis, so the "disjoint-wire commutation" the
deferral would use is subsumed by diagonality.  We prove both the semi-classical `scCPhase` fold and the
coherent `controlled_Rz` fold PRESERVE the computational diagonal (each measured / phased stage leaves
`ρ k k` fixed), and hence have the SAME Born marginal on any first-register slicing.  The semi-classical
side genuinely routes through the proven per-gate deferral `semiClassical_measurement_deferral`
composed with `measure_diag_preserved`; the coherent side uses `controlled_Rz` unitarity + its diagonal
eigen-action.  HONEST CAVEAT: because the phase fold is diagonal, this equivalence at the computational
marginal reflects that the FEED-FORWARD PHASES do not change the outcome distribution — the genuinely
non-trivial QFT content (the non-diagonal `H` gates that DO change it) is exactly the un-closed O3/COH-1
identification with `liftedTwoRegQFT`, out of scope here. -/

/-- The unit-modulus diagonal phase `controlled_Rz c t θ` scales the basis state `|k⟩` by. -/
private noncomputable def crzPhase {dim : Nat} (c t : Nat) (θ : ℝ) (k : Fin (2 ^ dim)) : ℂ :=
  if (nat_to_funbool dim k.val) c ∧ (nat_to_funbool dim k.val) t
    then Complex.exp ((θ : ℂ) * Complex.I) else 1

/-- `controlled_Rz c t θ` is diagonal: it scales `|k⟩` by the phase `crzPhase c t θ k`.  Lift of
    `controlled_Rz_acts_on_basis_correct` through the `basis ↔ f_to_vec` bridge. -/
private theorem crz_mul_basis {dim : Nat} (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t)
    (θ : ℝ) (k : Fin (2 ^ dim)) :
    uc_eval (controlled_Rz c t θ : BaseUCom dim) * basis_vector (2 ^ dim) k.val
      = crzPhase c t θ k • basis_vector (2 ^ dim) k.val := by
  unfold crzPhase
  rw [basis_vector_eq_f_to_vec_nat dim k.val k.isLt,
      controlled_Rz_acts_on_basis_correct dim c t hc ht hct θ (nat_to_funbool dim k.val),
      ← basis_vector_eq_f_to_vec_nat dim k.val k.isLt]

/-- The `controlled_Rz` phase has unit modulus: `phase · star phase = 1`. -/
private theorem crz_phase_unit {dim : Nat} (c t : Nat) (θ : ℝ) (k : Fin (2 ^ dim)) :
    crzPhase (dim := dim) c t θ k * star (crzPhase (dim := dim) c t θ k) = 1 := by
  unfold crzPhase
  split
  · rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
        show (θ : ℂ) * Complex.I + (starRingEnd ℂ) ((θ : ℂ) * Complex.I) = 0 from by
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring,
        Complex.exp_zero]
  · simp

/-- `controlled_Rz`'s conjugate transpose acts on `|k⟩` with the conjugate phase.  Derived from the
    column eigen-action `crz_mul_basis` and UNITARITY (`U†U = 1`) — NOT from an entry formula: from
    `U|k⟩ = c|k⟩` and `U†U = 1` we get `|k⟩ = c·U†|k⟩`, hence `U†|k⟩ = star c·|k⟩` (as `|c|² = 1`). -/
private theorem crz_dagger_basis {dim : Nat} (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t)
    (θ : ℝ) (k : Fin (2 ^ dim)) :
    (uc_eval (controlled_Rz c t θ : BaseUCom dim)).conjTranspose * basis_vector (2 ^ dim) k.val
      = star (crzPhase (dim := dim) c t θ k) • basis_vector (2 ^ dim) k.val := by
  have hcol := crz_mul_basis c t hc ht hct θ k
  have hunit : (uc_eval (controlled_Rz c t θ : BaseUCom dim)).conjTranspose
      * uc_eval (controlled_Rz c t θ : BaseUCom dim) = 1 :=
    uc_eval_unitary_of_wellTyped _ (controlled_Rz_well_typed c t θ hc ht hct)
  have h1 : (uc_eval (controlled_Rz c t θ : BaseUCom dim)).conjTranspose
      * (uc_eval (controlled_Rz c t θ : BaseUCom dim) * basis_vector (2 ^ dim) k.val)
      = basis_vector (2 ^ dim) k.val := by
    rw [← Matrix.mul_assoc, hunit, Matrix.one_mul]
  rw [hcol, Matrix.mul_smul] at h1
  have h2 := congrArg (fun M => star (crzPhase (dim := dim) c t θ k) • M) h1
  simp only [smul_smul] at h2
  rw [show star (crzPhase (dim := dim) c t θ k) * crzPhase (dim := dim) c t θ k = 1 from by
        rw [mul_comm]; exact crz_phase_unit c t θ k, one_smul] at h2
  exact h2

/-- **Diagonal-conjugation preserves the diagonal.**  If `M† |k⟩ = star c · |k⟩` (`M` acts as the scalar
    `c` on `|k⟩` two-sidedly, `|c|² = 1`), then `(M ρ M†) k k = ρ k k`.  Pure algebra via
    `diag_eq_sandwich`, isolating the matrix manipulation. -/
private theorem conj_diag_of_dagger_eigen {dim : Nat} (M σ : Square dim) (k : Fin (2 ^ dim)) (c : ℂ)
    (hMd : M.conjTranspose * basis_vector (2 ^ dim) k.val = star c • basis_vector (2 ^ dim) k.val)
    (hc1 : c * star c = 1) :
    (M * σ * M.conjTranspose) k k = σ k k := by
  have heM : (basis_vector (2 ^ dim) k.val).conjTranspose * M
      = c • (basis_vector (2 ^ dim) k.val).conjTranspose := by
    have hcg := congrArg Matrix.conjTranspose hMd
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
        star_star] at hcg
    exact hcg
  have hc1' : star c * c = 1 := by rw [mul_comm]; exact hc1
  rw [← diag_eq_sandwich (M * σ * M.conjTranspose) k]
  set e := basis_vector (2 ^ dim) k.val with he
  have hstep : e.conjTranspose * ((M * σ * M.conjTranspose) * e)
      = (star c * c) • (e.conjTranspose * (σ * e)) := by
    rw [Matrix.mul_assoc (M * σ) M.conjTranspose e, hMd, Matrix.mul_smul, Matrix.mul_assoc M σ e,
        Matrix.mul_smul, ← Matrix.mul_assoc e.conjTranspose M (σ * e), heM,
        Matrix.smul_mul, smul_smul]
  rw [hstep, Matrix.smul_apply, smul_eq_mul, diag_eq_sandwich σ k, hc1', one_mul]

/-- **★ `controlled_Rz` (a diagonal unitary) preserves the computational-basis diagonal.**
    `(c_eval (embedU (controlled_Rz c t θ)) σ) k k = σ k k`. -/
theorem crz_preserves_diag {dim : Nat} (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t)
    (θ : ℝ) (σ : DensityMat dim) (k : Fin (2 ^ dim)) :
    (BaseCom.c_eval (Com.embedU (controlled_Rz c t θ)) σ) k k = σ k k := by
  rw [BaseCom.c_eval_embedU]
  exact conj_diag_of_dagger_eigen _ σ k (crzPhase (dim := dim) c t θ k)
    (crz_dagger_basis c t hc ht hct θ k) (crz_phase_unit c t θ k)

/-- **★ One semi-classical `scCPhase` stage preserves the computational-basis diagonal.**  PROVEN by
    routing through the per-gate Griffiths–Niu deferral `semiClassical_measurement_deferral`
    (scCPhase = `controlled_Rz ; measure`), then diagonal preservation of the measurement
    (`measure_diag_preserved`) and of the phase (`crz_preserves_diag`). -/
theorem scStage_preserves_diag {dim : Nat} (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t)
    (θ : ℝ) (σ : DensityMat dim) (k : Fin (2 ^ dim)) :
    (BaseCom.c_eval (scCPhase c t θ) σ) k k = σ k k := by
  rw [semiClassical_measurement_deferral θ hc ht hct σ]
  show (BaseCom.c_eval (BaseCom.measure c)
      (BaseCom.c_eval (Com.embedU (controlled_Rz c t θ)) σ)) k k = σ k k
  rw [measure_diag_preserved c hc _ k, crz_preserves_diag c t hc ht hct θ σ k]

/-- **The whole s-distinct-control semi-classical fold preserves the diagonal.**  Every stage has its
    OWN control `s.1` (fresh ancilla / distinct measured wire); each preserves the diagonal, so the fold
    does.  Induction reusing `scStage_preserves_diag`. -/
theorem multiScFold_preserves_diag {dim : Nat} (stages : List (Nat × Nat × ℝ))
    (hst : ∀ s ∈ stages, s.1 < dim ∧ s.2.1 < dim ∧ s.1 ≠ s.2.1)
    (σ : DensityMat dim) (k : Fin (2 ^ dim)) :
    (BaseCom.c_eval
        (stages.foldl (fun c s => Com.useq c (scCPhase s.1 s.2.1 s.2.2)) Com.cskip) σ) k k = σ k k := by
  induction stages using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    obtain ⟨hx1, hx2, hx3⟩ := hst x (by simp)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    show (BaseCom.c_eval (scCPhase x.1 x.2.1 x.2.2)
        (BaseCom.c_eval (xs.foldl (fun c s => Com.useq c (scCPhase s.1 s.2.1 s.2.2)) Com.cskip) σ)) k k
      = σ k k
    rw [scStage_preserves_diag x.1 x.2.1 hx1 hx2 hx3 x.2.2 _ k,
        ih (fun s hs => hst s (by simp [hs]))]

/-- The coherent `controlled_Rz` fold (as a `BaseCom` of `embedU`s) preserves the diagonal. -/
theorem multiCoFoldCom_preserves_diag {dim : Nat} (stages : List (Nat × Nat × ℝ))
    (hst : ∀ s ∈ stages, s.1 < dim ∧ s.2.1 < dim ∧ s.1 ≠ s.2.1)
    (σ : DensityMat dim) (k : Fin (2 ^ dim)) :
    (BaseCom.c_eval
        (stages.foldl (fun c s => Com.useq c (Com.embedU (controlled_Rz s.1 s.2.1 s.2.2))) Com.cskip)
        σ) k k = σ k k := by
  induction stages using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    obtain ⟨hx1, hx2, hx3⟩ := hst x (by simp)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    show (BaseCom.c_eval (Com.embedU (controlled_Rz x.1 x.2.1 x.2.2))
        (BaseCom.c_eval
          (xs.foldl (fun c s => Com.useq c (Com.embedU (controlled_Rz s.1 s.2.1 s.2.2))) Com.cskip) σ))
        k k = σ k k
    rw [crz_preserves_diag x.1 x.2.1 hx1 hx2 hx3 x.2.2 _ k,
        ih (fun s hs => hst s (by simp [hs]))]

/-- Fold-of-`embedU` merges into `embedU`-of-fold (density plumbing; identity-seeded so the base case is
    the genuine `uc_eval SKIP = 1`, needs `0 < dim`).  Local copy of the generic capstone lemma. -/
private theorem embedU_fold_merge {dim : Nat} (hd : 0 < dim) {α : Type*} (g : α → BaseUCom dim)
    (l : List α) (ρ : DensityMat dim) :
    BaseCom.c_eval (l.foldl (fun c s => Com.useq c (Com.embedU (g s))) Com.cskip) ρ
      = BaseCom.c_eval
          (Com.embedU (l.foldl (fun u s => UCom.seq u (g s)) BaseUCom.SKIP)) ρ := by
  have hskip : uc_eval (BaseUCom.SKIP : BaseUCom dim) = 1 := by
    show pad_u dim 0 (rotation 0 0 0) = 1
    rw [rotation_I, pad_u_id hd]
  induction l using List.reverseRecOn with
  | nil =>
    show ρ = uc_eval (BaseUCom.SKIP : BaseUCom dim) * ρ * (uc_eval BaseUCom.SKIP).conjTranspose
    rw [hskip]; simp
  | append_singleton xs x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    show uc_eval (g x)
          * BaseCom.c_eval (xs.foldl (fun c s => Com.useq c (Com.embedU (g s))) Com.cskip) ρ
          * (uc_eval (g x)).conjTranspose
        = uc_eval (UCom.seq (xs.foldl (fun u s => UCom.seq u (g s)) BaseUCom.SKIP) (g x)) * ρ
          * (uc_eval (UCom.seq (xs.foldl (fun u s => UCom.seq u (g s)) BaseUCom.SKIP) (g x))).conjTranspose
    rw [ih]
    simp only [BaseCom.c_eval_embedU]
    rw [show uc_eval (UCom.seq (xs.foldl (fun u s => UCom.seq u (g s)) BaseUCom.SKIP) (g x))
          = uc_eval (g x) * uc_eval (xs.foldl (fun u s => UCom.seq u (g s)) BaseUCom.SKIP) from rfl,
        Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **The coherent multi-control `controlled_Rz` fold** `⨟ᵢ controlled_Rz cᵢ tᵢ θᵢ` (identity-seeded),
    the real coherent unitary whose Born distribution the multi-control feed-forward reproduces. -/
noncomputable def multiCoherentFold {dim : Nat} (stages : List (Nat × Nat × ℝ)) : BaseUCom dim :=
  stages.foldl (fun u s => UCom.seq u (controlled_Rz s.1 s.2.1 s.2.2)) BaseUCom.SKIP

/-- The coherent multi-control fold (as `embedU` of the merged unitary) preserves the diagonal. -/
theorem multiCoherentFold_preserves_diag {dim : Nat} (stages : List (Nat × Nat × ℝ))
    (hst : ∀ s ∈ stages, s.1 < dim ∧ s.2.1 < dim ∧ s.1 ≠ s.2.1) (hd : 0 < dim)
    (σ : DensityMat dim) (k : Fin (2 ^ dim)) :
    (BaseCom.c_eval (Com.embedU (multiCoherentFold stages)) σ) k k = σ k k := by
  unfold multiCoherentFold
  rw [← embedU_fold_merge hd (fun s => controlled_Rz s.1 s.2.1 s.2.2) stages σ]
  exact multiCoFoldCom_preserves_diag stages hst σ k

/-- **★★★ Multi-control semi-classical ≡ coherent at the Born marginal (fresh ancillas, full width).**
    For s-distinct-control stages, the first-register outcome-`o` Born marginal (the
    `partial_meas_index`-sliced diagonal sum) of the REAL multi-control semi-classical
    measure-and-feed-forward circuit `⨟ᵢ scCPhase cᵢ tᵢ θᵢ` on the PURE input `ψψ†` EQUALS the coherent
    `prob_partial_meas (basis o) (uc_eval (multiCoherentFold stages) · ψ)`.  Both computed on the REAL
    objects; derived (no fiat) from `multiScFold_preserves_diag`, `multiCoherentFold_preserves_diag`, and
    the Born bridge.  Combine with `partial_meas_index_eq_split` (O2) to read `o` as the joint s-bit
    outcome of the top-`s`-qubit control register.  Marginal-only; does NOT recycle (Track B) nor
    identify `multiCoherentFold` with `liftedTwoRegQFT` (O3). -/
theorem multiControl_semiclassical_coherent_born_marginal {dim m_dim : Nat}
    (stages : List (Nat × Nat × ℝ)) (hst : ∀ s ∈ stages, s.1 < dim ∧ s.2.1 < dim ∧ s.1 ≠ s.2.1)
    (hd : 0 < dim) (ψ : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (o : Nat) (ho : o < m_dim) (hdvd : m_dim ∣ 2 ^ dim) :
    (∑ y : Fin (2 ^ dim / m_dim),
        ((BaseCom.c_eval
            (stages.foldl (fun c s => Com.useq c (scCPhase s.1 s.2.1 s.2.2)) Com.cskip)
            (ψ * ψ.conjTranspose))
          (partial_meas_index hdvd ⟨o, ho⟩ y) (partial_meas_index hdvd ⟨o, ho⟩ y)).re)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector m_dim o)
          (uc_eval (multiCoherentFold (dim := dim) stages) * ψ) := by
  rw [prob_partial_meas_eq_embed_density_diagonal (multiCoherentFold stages) ψ o ho hdvd]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 1
  rw [multiScFold_preserves_diag stages hst _ (partial_meas_index hdvd ⟨o, ho⟩ y)]
  exact (multiCoherentFold_preserves_diag stages hst hd (ψ * ψ.conjTranspose)
    (partial_meas_index hdvd ⟨o, ho⟩ y)).symm

#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl.outcomeSplitEquiv
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl.outcomeSplitEquiv_val
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl.partial_meas_index_eq_split
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl.crz_preserves_diag
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl.scStage_preserves_diag
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl.multiScFold_preserves_diag
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl.multiCoherentFold_preserves_diag
#verify_clean FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl.multiControl_semiclassical_coherent_born_marginal

end FormalRV.QFT.SemiClassical.SemiClassicalQFTMultiControl
