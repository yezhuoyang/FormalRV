/-
  FormalRV.Shor — SelectedCosetFootprintSuperposition: the FULL-SUPERPOSITION control-front reindex.

  `SelectedCosetFootprintFront.footprint_full_to_controlBasis` factors ONE physical footprint branch
  `f_to_vec (twoBaseExpInputOfAsym v e₁ e₂ ∘ controlFrontPerm)` into `controlBasis a b e₁ e₂ ⊗ dataFactor`.
  This file LIFTS that, by pure LINEARITY (`Matrix.mul_sum` + `Matrix.mul_smul` + `Finset.sum_congr`), to the
  actual coset-window SUPERPOSITION `∑_{y∈cosetWindow} ∑_{e₁} ∑_{e₂} c e₁ e₂ y · |…⟩` — the state the asymmetric
  selected-coset circuit acts on (`WindowedExpAsymCosetState.twoBaseWindowedExpGateAsym_on_cosetWindowState`).

  The result exposes the compact two-register shape the QFT/off-bad route consumes:
      `∑_{y,e₁,e₂} c e₁ e₂ y · (controlBasis a b e₁ e₂) ⊗ dataFactor(e₁,e₂,y)`   (up to the `kron_vec_assoc` cast).
  `yval` is left generic; instantiate `yval = finalY` (the accumulator the circuit produces) to talk about the
  ACTUAL post-oracle state.  NO assumed `DataRelabelAgreeOff` / `σ` / `badY`: this is a genuine equality, proved
  from the syntactic per-branch factorization by linearity.

  HONEST SCOPE: coherent coordinate-reindex / two-register-shape layer only.  This is the control-front reindex
  for the full superposition (the reviewer's Deliverable B) — NOT yet the coset-vs-coset off-bad pivot on the
  data factor (Deliverable C), NOT the wrap deviation, NOT the resource weld.  Kernel-clean: no `sorry`,
  no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.SelectedCosetFootprintFront
import FormalRV.Shor.WindowedExpAsymCosetState
import FormalRV.Shor.GidneyInPlace.Primitives.Def.CosetClass
import FormalRV.Shor.GidneyInPlace.Gate.Def.GatePerm
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.SelectedCosetFootprintSuperposition

open scoped BigOperators
open FormalRV.Framework (uc_eval f_to_vec kron_vec basis_vector basis_vector_apply f_to_vec_apply
  funbool_to_nat funbool_to_nat_testBit funbool_to_nat_congr)
open FormalRV.SQIRPort (bit_reversal_swaps map_qubits)
open FormalRV.Shor.WindowedCircuit (twoBaseExpInputOfAsym twoBaseExpDimAsym eBaseDefault expTopIdx
  twoBaseAsymCosetInputState)
open FormalRV.Shor.SelectedCosetFootprintFront (controlFrontPerm dwFull footprint_full_to_controlBasis
  controlFrontWireEquiv controlFrontWireEquiv_apply controlFront_dim_weld)
open FormalRV.QFT.TwoRegisterQFT (controlBasis)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.GidneyInPlace.GatePerm (funboolNat funboolEquiv extendBool funboolEquiv_val)

/-- **The control-front-REINDEXED coset-window input superposition.**  Each physical footprint branch (residue
    representative `y`, exponents `e₁ < 2^a`, `e₂ < 2^b`, accumulator `yval e₁ e₂ y`) read THROUGH the
    control-front coordinate permutation `controlFrontPerm`.  The semantic (funbool-composed) reindex that
    `footprint_full_to_controlBasis` consumes, summed over the whole coset window. -/
noncomputable def cosetInputReindexed (wE wM bits numWin nE1 nE2 N cm eBase2 a b : Nat)
    (c : ℕ → ℕ → ℕ → ℂ) (yval : ℕ → ℕ → ℕ → ℕ) :
    Matrix (Fin (2 ^ (a + (b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b)))) (Fin 1) ℂ :=
  ∑ y ∈ cosetWindow (2 ^ bits) N cm 1,
    ∑ e1 ∈ Finset.range (2 ^ a), ∑ e2 ∈ Finset.range (2 ^ b),
      c e1 e2 (y : Nat) • f_to_vec (a + (b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b))
        (fun p => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 (yval e1 e2 (y : Nat)) e1 e2 eBase2
          (controlFrontPerm wE wM bits numWin a b eBase2 p))

/-- The per-branch two-register data factor `controlBasis ⊗ dataFactor` (`Matrix`-typed so the superposition
    sum/scalar-multiply resolve; the body is exactly `footprint_full_to_controlBasis`'s RHS). -/
noncomputable def controlBasisTerm (wE wM bits numWin nE1 nE2 eBase2 a b v e1 e2 : Nat) :
    Matrix (Fin (2 ^ (a + (b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b)))) (Fin 1) ℂ :=
  FormalRV.SQIRPort.QState.cast (by rw [Nat.add_assoc])
    (kron_vec (controlBasis a b e1 e2)
      (f_to_vec (dwFull wE wM bits numWin nE1 nE2 eBase2 a b)
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
          (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j)))))

/-- **★★ FULL-SUPERPOSITION control-front factorization.**  After the real bit-reversal adapters, the
    control-front-reindexed coset-window superposition equals the two-register sum
    `∑_{y,e₁,e₂} c e₁ e₂ y · (controlBasis a b e₁ e₂) ⊗ dataFactor(e₁,e₂,y)` (up to the `kron_vec_assoc` cast).
    Proof: distribute both adapter products through the triple sum and each scalar (`Matrix.mul_sum`,
    `Matrix.mul_smul`), then apply `footprint_full_to_controlBasis` branchwise (`e₁ < 2^a`, `e₂ < 2^b` from the
    sum ranges). -/
theorem cosetInputReindexed_to_controlBasis (wE wM bits numWin nE1 nE2 N cm eBase2 a b : Nat)
    (c : ℕ → ℕ → ℕ → ℂ) (yval : ℕ → ℕ → ℕ → ℕ)
    (ha0 : 0 < a) (hb0 : 0 < b) (ha1 : a ≤ nE1 * wE) (hb1 : b ≤ nE2 * wE)
    (hgeb : a + b ≤ eBaseDefault wE wM bits numWin)
    (hd2 : eBaseDefault wE wM bits numWin + a ≤ eBase2)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2) :
    uc_eval (map_qubits (fun q => a + q)
          (map_qubits (fun q => q) (bit_reversal_swaps b)
            : FormalRV.Framework.BaseUCom (b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b))
          : FormalRV.Framework.BaseUCom (a + (b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b)))
        * (uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a)
              : FormalRV.Framework.BaseUCom (a + (b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b)))
            * cosetInputReindexed wE wM bits numWin nE1 nE2 N cm eBase2 a b c yval)
      = ∑ y ∈ cosetWindow (2 ^ bits) N cm 1,
          ∑ e1 ∈ Finset.range (2 ^ a), ∑ e2 ∈ Finset.range (2 ^ b),
            c e1 e2 (y : Nat) • controlBasisTerm wE wM bits numWin nE1 nE2 eBase2 a b
              (yval e1 e2 (y : Nat)) e1 e2 := by
  unfold cosetInputReindexed
  simp only [Matrix.mul_sum, Matrix.mul_smul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Finset.sum_congr rfl (fun e1 he1 => ?_)
  refine Finset.sum_congr rfl (fun e2 he2 => ?_)
  congr 1
  exact footprint_full_to_controlBasis wE wM bits numWin nE1 nE2 (yval e1 e2 (y : Nat)) e1 e2 eBase2 a b
    ha0 hb0 ha1 hb1 (Finset.mem_range.mp he1) (Finset.mem_range.mp he2) hgeb hd2 heB2

/-! ### The wire-permutation → basis-index bridge (Deliverable B core)

  `cosetInputReindexed` reads each footprint funbool as `footprint ∘ controlFrontPerm`, while the ACTUAL state
  `twoBaseAsymCosetInputState` reads it directly.  Relating the two as a `permState` requires the BASIS-INDEX
  permutation induced by the WIRE permutation `controlFrontPerm` — a type-level gap: `controlFrontWireEquiv`
  lives on `Fin (twoBaseExpDimAsym)` (qubit indices), while `ApproxOp.permState` needs an
  `Equiv.Perm (Fin (2^twoBaseExpDimAsym))` (basis indices).

  The arithmetic HEART of that bridge is the following: composing a funbool with a wire permutation `σ`
  (self-map of `[0,n)`) permutes the bits of its encoded value.  This is the load-bearing fact from which the
  induced `Fin (2^n)` permutation (and hence the `permState` weld to `twoBaseAsymCosetInputState`) is built. -/

/-- **★ funbool encoding under a wire permutation.**  For a self-map `σ` of `[0,n)`, bit `i` of the value
    `funbool_to_nat n (f ∘ σ)` equals bit `n-1-σ(n-1-i)` of `funbool_to_nat n f`.  (Both sides are
    `f (σ (n-1-i))`.)  This is the per-bit action of the wire permutation on the encoded footprint value — the
    core of the still-open induced basis-index permutation that welds `cosetInputReindexed` to the actual
    `twoBaseAsymCosetInputState`. -/
theorem funbool_to_nat_comp_testBit (n : Nat) (f : Nat → Bool) (σ : Nat → Nat)
    (hσ : ∀ p, p < n → σ p < n) (i : Nat) (hi : i < n) :
    (funbool_to_nat n (fun p => f (σ p))).testBit i
      = (funbool_to_nat n f).testBit (n - 1 - σ (n - 1 - i)) := by
  have hσi : σ (n - 1 - i) < n := hσ (n - 1 - i) (by omega)
  rw [funbool_to_nat_testBit n (fun p => f (σ p)) i hi,
      funbool_to_nat_testBit n f (n - 1 - σ (n - 1 - i)) (by omega)]
  congr 1
  omega

/-! ### Deliverable A — the induced wire→basis permutation (reusing `funboolEquiv`) -/

/-- **Wire permutation on bool-functions** (precomposition): `φ ↦ φ ∘ π`. -/
def wireBoolPerm (dim : Nat) (π : Equiv.Perm (Fin dim)) : Equiv.Perm (Fin dim → Bool) where
  toFun := fun φ => φ ∘ π
  invFun := fun φ => φ ∘ π.symm
  left_inv := fun φ => by funext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  right_inv := fun φ => by funext i; simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- **The basis-index permutation induced by a wire permutation**, in the funbool coordinatization
    `funboolEquiv` (the SAME encoding `uc_eval`/`f_to_vec` use).  Bridges the type gap: `π` acts on WIRE
    indices `Fin dim`, `wireBasisPerm π` acts on BASIS indices `Fin (2^dim)` (what `permState` consumes). -/
noncomputable def wireBasisPerm (dim : Nat) (π : Equiv.Perm (Fin dim)) : Equiv.Perm (Fin (2 ^ dim)) :=
  (funboolEquiv dim).permCongr (wireBoolPerm dim π)

/-- `permState σ` sends a basis vector `|k⟩` to `|σ⁻¹ k⟩` (`permState σ s i = s (σ i)`). -/
theorem permState_basis_vector (dim : Nat) (σ : Equiv.Perm (Fin (2 ^ dim))) (k : Fin (2 ^ dim)) :
    permState σ (basis_vector (2 ^ dim) k.val) = basis_vector (2 ^ dim) (σ.symm k).val := by
  funext i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  show basis_vector (2 ^ dim) k.val (σ i) 0 = basis_vector (2 ^ dim) (σ.symm k).val i 0
  rw [basis_vector_apply, basis_vector_apply]
  congr 1
  apply propext
  constructor
  · intro h; have : σ i = k := Fin.ext h; rw [← this, σ.symm_apply_apply]
  · intro h; have : i = σ.symm k := Fin.ext h; rw [this, σ.apply_symm_apply]

/-- `f_to_vec` in the `funboolEquiv` coordinatization: `f_to_vec dim F = |funboolEquiv dim (F↾)⟩`. -/
theorem f_to_vec_eq_basis_funboolEquiv (dim : Nat) (F : Nat → Bool) :
    f_to_vec dim F = basis_vector (2 ^ dim) (funboolEquiv dim (fun i => F i.val)).val := by
  unfold f_to_vec
  congr 1
  rw [funboolEquiv_val]
  exact funbool_to_nat_congr dim F (extendBool dim (fun i => F i.val))
    (fun i hi => by simp only [extendBool, dif_pos hi])

/-! ### Deliverable B — branch-level `f_to_vec` transport under the induced permutation -/

/-- **★ Branch-level transport.**  Applying `permState (wireBasisPerm dim π).symm` to `f_to_vec dim F`
    reindexes the wires by `π`: the result is `f_to_vec dim` of `F` precomposed with `π` (extended to `ℕ`).
    Orientation: `permState σ s i = s (σ i)`, so pushing `|k⟩ ↦ |wireBasisPerm k⟩` uses the `.symm`. -/
theorem permState_wireBasisPerm_f_to_vec (dim : Nat) (π : Equiv.Perm (Fin dim)) (F : Nat → Bool) :
    permState (wireBasisPerm dim π).symm (f_to_vec dim F)
      = f_to_vec dim (extendBool dim ((fun i => F i.val) ∘ π)) := by
  rw [f_to_vec_eq_basis_funboolEquiv dim F, permState_basis_vector,
      f_to_vec_eq_basis_funboolEquiv dim (extendBool dim ((fun i => F i.val) ∘ π))]
  congr 2
  rw [Equiv.symm_symm]
  show (funboolEquiv dim).permCongr (wireBoolPerm dim π) (funboolEquiv dim (fun i => F i.val))
      = funboolEquiv dim (fun i => extendBool dim ((fun i => F i.val) ∘ π) i.val)
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  congr 1
  funext i
  simp only [wireBoolPerm, Equiv.coe_fn_mk, Function.comp_apply, extendBool, dif_pos i.isLt]

/-! ### Deliverable — the ACTUAL-STATE reindex weld (full window `a = nE1·wE`, `b = nE2·wE`) -/

/-- The dimension identity `a + (b + dwFull) = twoBaseExpDimAsym` (`controlFront_dim_weld` + associativity). -/
theorem reindex_dim_eq (wE wM bits numWin nE1 nE2 eBase2 : Nat)
    (hab : nE1 * wE + nE2 * wE ≤ twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2) :
    nE1 * wE + (nE2 * wE + dwFull wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE))
      = twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2 := by
  rw [← Nat.add_assoc]
  exact controlFront_dim_weld wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE) hab

/-- **★★ ACTUAL-STATE reindex weld.**  Applying the induced basis permutation of the control-front WIRE
    permutation to the ACTUAL coset-window state `twoBaseAsymCosetInputState` gives the reindexed state
    `cosetInputReindexed` (up to the `controlFront_dim_weld` `QState.cast`), at the FULL allocated window
    ranges `a = nE1·wE`, `b = nE2·wE`.  Proved ENTRYWISE (`funext`; unfold `permState`/`QState.cast` to plain
    application; `Matrix.sum_apply`/`smul_apply` reduce to scalar sums) + the branch transport
    `permState_wireBasisPerm_f_to_vec` + `funbool_to_nat_congr` with `controlFrontWireEquiv_apply`; the ranges
    match by `pow_mul` (`2^(nE1·wE) = (2^wE)^nE1`).  This is the first theorem mentioning BOTH the actual
    `twoBaseAsymCosetInputState` and `cosetInputReindexed`. -/
theorem twoBaseAsymCosetInputState_reindex_weld
    (wE wM bits numWin nE1 nE2 N cm eBase2 : Nat) (c : ℕ → ℕ → ℕ → ℂ) (yval : ℕ → ℕ → ℕ → ℕ)
    (h1 : nE1 * wE ≤ eBaseDefault wE wM bits numWin) (h2 : nE1 * wE + nE2 * wE ≤ eBase2)
    (hd2 : eBaseDefault wE wM bits numWin + nE1 * wE ≤ eBase2) (hbw : nE2 * wE ≤ nE2 * wE)
    (hab : nE1 * wE + nE2 * wE ≤ twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2) :
    permState (wireBasisPerm (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
        (controlFrontWireEquiv wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE) h1 h2 hd2 hbw)).symm
        (twoBaseAsymCosetInputState wE wM bits numWin nE1 nE2 N cm eBase2 c yval)
      = FormalRV.SQIRPort.QState.cast
          (congrArg (fun n => 2 ^ n) (reindex_dim_eq wE wM bits numWin nE1 nE2 eBase2 hab))
          (cosetInputReindexed wE wM bits numWin nE1 nE2 N cm eBase2 (nE1 * wE) (nE2 * wE) c yval) := by
  have hr1 : (2 ^ wE) ^ nE1 = 2 ^ (nE1 * wE) := by rw [← pow_mul, Nat.mul_comm]
  have hr2 : (2 ^ wE) ^ nE2 = 2 ^ (nE2 * wE) := by rw [← pow_mul, Nat.mul_comm]
  have hdd := reindex_dim_eq wE wM bits numWin nE1 nE2 eBase2 hab
  funext i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  simp only [permState, FormalRV.SQIRPort.QState.cast]
  unfold twoBaseAsymCosetInputState cosetInputReindexed
  rw [hr1, hr2]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl
    (fun e1 _ => Finset.sum_congr rfl (fun e2 _ => ?_)))
  congr 1
  -- per-branch scalar equality; transport the LHS f_to_vec by the induced permutation (Deliverable B)
  rw [show f_to_vec (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
          (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 (yval e1 e2 (y : Nat)) e1 e2 eBase2)
          ((wireBasisPerm (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
            (controlFrontWireEquiv wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE) h1 h2 hd2 hbw)).symm i) 0
        = f_to_vec (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
            (extendBool (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
              ((fun k => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 (yval e1 e2 (y : Nat)) e1 e2 eBase2 k.val)
                ∘ controlFrontWireEquiv wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE) h1 h2 hd2 hbw)) i 0
      from congrFun (congrFun (permState_wireBasisPerm_f_to_vec
        (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
        (controlFrontWireEquiv wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE) h1 h2 hd2 hbw)
        (twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 (yval e1 e2 (y : Nat)) e1 e2 eBase2)) i) 0]
  rw [f_to_vec_apply, f_to_vec_apply, Fin.val_cast]
  congr 2
  rw [hdd]
  refine funbool_to_nat_congr _ _ _ (fun p hp => ?_)
  simp only [extendBool, dif_pos hp, Function.comp_apply, controlFrontWireEquiv_apply]

#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.cosetInputReindexed_to_controlBasis
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.funbool_to_nat_comp_testBit
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.permState_basis_vector
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.f_to_vec_eq_basis_funboolEquiv
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.permState_wireBasisPerm_f_to_vec
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.twoBaseAsymCosetInputState_reindex_weld

end FormalRV.Shor.SelectedCosetFootprintSuperposition
