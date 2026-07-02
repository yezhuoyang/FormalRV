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
  funbool_to_nat funbool_to_nat_testBit funbool_to_nat_congr Gate)
open FormalRV.BQAlgo (Gate.toUCom cuccaroAdder ulookup_ctrl_idx)
open FormalRV.SQIRPort (bit_reversal_swaps map_qubits)
open FormalRV.Shor.WindowedCircuit (twoBaseExpInputOfAsym twoBaseExpDimAsym eBaseDefault expTopIdx
  twoBaseAsymCosetInputState twoBaseWindowedExpGateAsym twoBaseWindowedExpGateAsym_on_cosetWindowState
  expMulInputOf encodeReg blockSwap blockSwap_fix_outside)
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

/-- `Matrix`-typed wrapper for `permState` (so the adapter matrix products resolve; defeq to `permState`). -/
noncomputable def permStateM {dim : Nat} (σ : Equiv.Perm (Fin (2 ^ dim)))
    (s : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  permState σ s

/-- `Matrix`-typed wrapper for `QState.cast` (defeq to `QState.cast`). -/
noncomputable def castM {p q : Nat} (h : p = q) (s : Matrix (Fin p) (Fin 1) ℂ) :
    Matrix (Fin q) (Fin 1) ℂ :=
  FormalRV.SQIRPort.QState.cast h s

/-- Local cast round-trip `QState.cast h.symm (QState.cast h s) = s` (avoids importing `QPEStageDecomp`). -/
theorem qstate_cast_cast_local {p q : Nat} (h : p = q) (s : Matrix (Fin p) (Fin 1) ℂ) :
    FormalRV.SQIRPort.QState.cast h.symm (FormalRV.SQIRPort.QState.cast h s) = s := by
  funext i col
  have hcol : col = 0 := Subsingleton.elim _ _
  subst hcol
  show s (Fin.cast h.symm (Fin.cast h.symm.symm i)) 0 = s i 0
  have hi : (Fin.cast h.symm (Fin.cast h.symm.symm i)) = i := by apply Fin.ext; rfl
  rw [hi]

/-! ### Deliverable — the ACTUAL post-oracle control-front factorization -/

/-- **★★ POST-ORACLE control-front factorization.**  The ACTUAL asymmetric selected-coset syntactic circuit
    `uc_eval (Gate.toUCom … (twoBaseWindowedExpGateAsym …))` applied to the coset-window input, then the
    control-front induced reindex (`permState (wireBasisPerm … controlFrontWireEquiv).symm`, undone dimension
    cast), then the two real bit-reversal adapter layers, equals the compact two-register sum
    `∑_{y,e₁,e₂} c e₁ e₂ y • (controlBasis a b e₁ e₂) ⊗ dataFactor(finalY e₁ e₂ y)` — the shape the QFT/off-bad
    route consumes.  Composes `twoBaseWindowedExpGateAsym_on_cosetWindowState` (physical output),
    `twoBaseAsymCosetInputState_reindex_weld` (actual-state reindex), the cast round-trip, and
    `cosetInputReindexed_to_controlBasis`.  Full allocated window (`a = nE1·wE`, `b = nE2·wE`).

    HONEST SCOPE: this closes the post-oracle COORDINATE / two-register-shape layer only.  It does NOT discharge
    `selectedCoset_accumulator_wrap_offBad`, the coset/runway off-bad deviation, the EH restricted support
    (`e₁ < 2^(ℓ+m)`, `e₂ < 2^ℓ`), or the resource/schedule weld. -/
theorem postOracle_controlFront_factorization
    (wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv N cm eBase2 : Nat) (c : ℕ → ℕ → ℕ → ℂ)
    (hwE : 0 < wE) (hwM : 0 < wM) (hnE1 : 0 < nE1) (hnE2 : 0 < nE2) (hnE12 : nE2 ≤ nE1)
    (hbits : numWin * wM = bits) (hb1 : 1 ≤ bits) (hN : 0 < N)
    (hg : g * ginv % 2 ^ bits = 1) (hyi : y_inv * y_inv_inv % 2 ^ bits = 1)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2)
    (hnowrap1 : ∀ y ∈ cosetWindow (2 ^ bits) N cm 1, ∀ e1, e1 < (2 ^ wE) ^ nE1 →
      g ^ e1 * (y : Nat) < 2 ^ bits)
    (hnowrap2 : ∀ y ∈ cosetWindow (2 ^ bits) N cm 1, ∀ e1 e2, e1 < (2 ^ wE) ^ nE1 →
      e2 < (2 ^ wE) ^ nE2 → y_inv ^ e2 * (g ^ e1 * (y : Nat) % 2 ^ bits) < 2 ^ bits)
    (h1 : nE1 * wE ≤ eBaseDefault wE wM bits numWin) (h2 : nE1 * wE + nE2 * wE ≤ eBase2)
    (hd2 : eBaseDefault wE wM bits numWin + nE1 * wE ≤ eBase2) (hbw : nE2 * wE ≤ nE2 * wE)
    (hab : nE1 * wE + nE2 * wE ≤ twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
    (hgeb : nE1 * wE + nE2 * wE ≤ eBaseDefault wE wM bits numWin) :
    uc_eval (map_qubits (fun q => nE1 * wE + q)
          (map_qubits (fun q => q) (bit_reversal_swaps (nE2 * wE))
            : FormalRV.Framework.BaseUCom (nE2 * wE
                + dwFull wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE)))
          : FormalRV.Framework.BaseUCom (nE1 * wE
              + (nE2 * wE + dwFull wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE))))
        * (uc_eval (map_qubits (fun q => q) (bit_reversal_swaps (nE1 * wE))
              : FormalRV.Framework.BaseUCom (nE1 * wE
                  + (nE2 * wE + dwFull wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE))))
            * castM
                  (congrArg (fun n => 2 ^ n) (reindex_dim_eq wE wM bits numWin nE1 nE2 eBase2 hab)).symm
                  (permStateM (wireBasisPerm (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
                      (controlFrontWireEquiv wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE)
                        h1 h2 hd2 hbw)).symm
                    (uc_eval (Gate.toUCom (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
                        (twoBaseWindowedExpGateAsym wE wM bits numWin g ginv y_inv y_inv_inv nE1 nE2 eBase2))
                      * twoBaseAsymCosetInputState wE wM bits numWin nE1 nE2 N cm eBase2 c (fun _ _ y => y))))
      = ∑ y ∈ cosetWindow (2 ^ bits) N cm 1,
          ∑ e1 ∈ Finset.range (2 ^ (nE1 * wE)), ∑ e2 ∈ Finset.range (2 ^ (nE2 * wE)),
            c e1 e2 (y : Nat) • controlBasisTerm wE wM bits numWin nE1 nE2 eBase2 (nE1 * wE) (nE2 * wE)
              (y_inv ^ e2 * (g ^ e1 * (y : Nat) % 2 ^ bits) % 2 ^ bits) e1 e2 := by
  simp only [permStateM, castM]
  rw [twoBaseWindowedExpGateAsym_on_cosetWindowState wE wM bits numWin nE1 nE2 g ginv y_inv y_inv_inv
        N cm eBase2 c hwE hwM hnE1 hnE2 hnE12 hbits hb1 hN hg hyi heB2 hnowrap1 hnowrap2,
      twoBaseAsymCosetInputState_reindex_weld wE wM bits numWin nE1 nE2 N cm eBase2 c
        (fun e1 e2 y => y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits) h1 h2 hd2 hbw hab,
      qstate_cast_cast_local (congrArg (fun n => 2 ^ n) (reindex_dim_eq wE wM bits numWin nE1 nE2 eBase2 hab))]
  exact cosetInputReindexed_to_controlBasis wE wM bits numWin nE1 nE2 N cm eBase2 (nE1 * wE) (nE2 * wE) c
    (fun e1 e2 y => y_inv ^ e2 * (g ^ e1 * y % 2 ^ bits) % 2 ^ bits)
    (Nat.mul_pos hnE1 hwE) (Nat.mul_pos hnE2 hwE) (le_refl _) (le_refl _) hgeb hd2 heB2

/-! ### Deliverable A — accumulator-value isolation in the data factor

  The trailing data factor `f_to_vec dwFull (fun j => twoBaseExpInputOfAsym … v e₁ e₂ … (controlFrontPerm …))`
  hides the whole data region.  The FIRST concrete step to relate it to `cosetState` is to isolate the
  ACCUMULATOR value `v`: it lives ONLY in the accumulator register `[accBase, accBase + numWin·wM)`
  (`accBase = 1 + 2(wE+wM) + span`), via `encodeReg`.  Everywhere else (control qubit, low scratch, exponent
  blocks `e₁`/`e₂`, gap) the footprint is INDEPENDENT of `v`.  Entrywise/funbool-based, no `IsCosetRep`. -/

/-- **`expMulInputOf` is independent of the accumulator value off its register.**  Off `[accBase, accBase +
    numWin·wM)`, `expMulInputOf … v e p` does not depend on `v`. -/
theorem expMulInputOf_acc_indep (A : FormalRV.BQAlgo.Adder) (wE wM bits numWin numExpWin v v' e p : Nat)
    (hp : ¬ (1 + 2 * (wE + wM) + A.span bits ≤ p
             ∧ p < 1 + 2 * (wE + wM) + A.span bits + numWin * wM)) :
    expMulInputOf A wE wM bits numWin numExpWin v e p
      = expMulInputOf A wE wM bits numWin numExpWin v' e p := by
  unfold expMulInputOf
  by_cases hc : p = ulookup_ctrl_idx
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]
    by_cases hlt : p < 1 + 2 * (wE + wM) + A.span bits + numWin * wM
    · rw [if_pos hlt, if_pos hlt]
      unfold encodeReg
      rw [if_neg hp, if_neg hp]
    · rw [if_neg hlt, if_neg hlt]

/-- **★ ACCUMULATOR ISOLATION.**  The asymmetric selected-coset footprint is INDEPENDENT of the accumulator
    value `v` off the accumulator register `[accBase, accBase + numWin·wM)` (`accBase = 1 + 2(wE+wM) +
    cuccaroAdder.span bits`).  So the only `v`-dependence in the data factor is the accumulator sub-register —
    the concrete first step toward isolating the coset-window accumulator from the full data region. -/
theorem twoBaseExpInputOfAsym_acc_indep (wE wM bits numWin nE1 nE2 v v' e1 e2 eBase2 p : Nat)
    (hp : ¬ (1 + 2 * (wE + wM) + cuccaroAdder.span bits ≤ p
             ∧ p < 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM)) :
    twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2 p
      = twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v' e1 e2 eBase2 p := by
  unfold twoBaseExpInputOfAsym
  by_cases h1 : p < expTopIdx wE wM bits numWin nE1
  · rw [if_pos h1, if_pos h1]
    exact expMulInputOf_acc_indep cuccaroAdder wE wM bits numWin nE1 v v' e1 p hp
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : eBase2 ≤ p ∧ p < eBase2 + nE2 * wE
    · rw [if_pos h2, if_pos h2]
      refine expMulInputOf_acc_indep cuccaroAdder wE wM bits numWin nE2 v v' e2 _ ?_
      have heDef : eBaseDefault wE wM bits numWin
          = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
      omega
    · rw [if_neg h2, if_neg h2]

/-! ### Deliverable A — control-front accumulator LAYOUT (the accumulator is contiguous & fixed) -/

/-- **`controlFrontPerm` FIXES the mid-region `[a+b, eBaseDefault)`.**  Both block-swaps leave `p` untouched:
    `p ≥ a+b > a` so not in the first swapped block `[0,a)`; `p < eBaseDefault` so not in `[eBaseDefault,
    eBaseDefault+a)` nor (since `eBaseDefault ≤ eBase2`) in the second block `[eBase2, eBase2+b)`. -/
theorem controlFrontPerm_fix_mid (wE wM bits numWin a b eBase2 p : Nat)
    (hab : a + b ≤ p) (hlt : p < eBaseDefault wE wM bits numWin)
    (heB2 : eBaseDefault wE wM bits numWin ≤ eBase2) :
    controlFrontPerm wE wM bits numWin a b eBase2 p = p := by
  unfold controlFrontPerm
  rw [blockSwap_fix_outside 0 (eBaseDefault wE wM bits numWin) a p (by omega) (by omega),
      blockSwap_fix_outside a eBase2 b p (by omega) (by omega)]

/-- **★ ACCUMULATOR LAYOUT.**  A trailing data coordinate `a+b+j` hitting the accumulator register
    `[accBase, accBase+bits)` (`accBase = 1 + 2(wE+wM) + cuccaroAdder.span bits`; `accBase+bits = eBaseDefault`
    via `hbits`) is FIXED by `controlFrontPerm`.  So the accumulator is a CONTIGUOUS sub-block of the data
    region at data-offset `[accBase-(a+b), accBase+bits-(a+b))`, read directly (no scatter) — exactly the shape
    an `f_to_vec` kron-split needs, and (with `twoBaseExpInputOfAsym_acc_indep`) it carries the only
    accumulator-value dependence.  The coordinate lands NEITHER exponent block (`a+b+j < eBaseDefault ≤ eBase2`,
    and `< eBaseDefault` so not in `[eBaseDefault, eBaseDefault+a)`). -/
theorem controlFrontPerm_acc_fixed (wE wM bits numWin a b eBase2 j : Nat)
    (hbits : numWin * wM = bits) (heB2 : eBaseDefault wE wM bits numWin ≤ eBase2)
    (hjacc : 1 + 2 * (wE + wM) + cuccaroAdder.span bits ≤ a + b + j
             ∧ a + b + j < 1 + 2 * (wE + wM) + cuccaroAdder.span bits + bits) :
    controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j) = a + b + j := by
  have heDef : eBaseDefault wE wM bits numWin
      = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
  refine controlFrontPerm_fix_mid wE wM bits numWin a b eBase2 (a + b + j) (Nat.le_add_right _ _) ?_ heB2
  omega

/-! ### Deliverable B — the state-level ACCUMULATOR PROJECTION (data factor kron-split)

  This is the culmination the reviewer asked for: NOT another isolated bit-independence lemma, but a
  state-level factorization of the data factor `f_to_vec dwFull …` in `controlBasisTerm`.  Using the layout
  facts above (the accumulator register `[accBase, accBase+bits)` is CONTIGUOUS and FIXED by `controlFrontPerm`,
  `controlFrontPerm_acc_fixed`), the data factor splits as a `kron_vec` in which the ACCUMULATOR sub-register is
  isolated as the clean basis state `f_to_vec bits (fun i => v.testBit i)` — the funbool encoding of the
  accumulator value `v` (in the consumer, `v = ehModexpGroupTarget`-style residue
  `y_inv^e₂·(g^e₁·y % 2^bits) % 2^bits`).  The two complement factors carry no accumulator dependence.

  This directly sets up Deliverable C: for the y-sum over `cosetWindow`, the accumulator factor becomes
  `∑_y c·|v(e₁,e₂,y)⟩`, to be matched off-bad against `cosetState` (in the funbool bit-order convention — the
  data register carries NO bit-reversal adapter, unlike the QFT'd exponent controls). -/

/-- **General interior three-way `f_to_vec` split** (two boundary splits, no casts): the value on
    `[0, lo) ⊕ [lo, lo+mid) ⊕ [lo+mid, lo+mid+hi)` factors as `kron_vec` of the three sub-blocks. -/
theorem f_to_vec_mid_split (lo mid hi : Nat) (f : Nat → Bool) :
    f_to_vec (lo + (mid + hi)) f
      = kron_vec (f_to_vec lo f)
          (kron_vec (f_to_vec mid (fun j => f (lo + j)))
                    (f_to_vec hi (fun j => f (lo + mid + j)))) := by
  rw [FormalRV.Framework.f_to_vec_kron_split lo (mid + hi) f,
      FormalRV.Framework.f_to_vec_kron_split mid hi (fun j => f (lo + j))]
  congr 2
  funext j
  simp only [Nat.add_assoc]

/-- **`twoBaseExpInputOfAsym` reads bit `p-accBase` of the accumulator value.**  On the accumulator register
    `[accBase, accBase+numWin·wM)` (`accBase = 1 + 2(wE+wM) + cuccaroAdder.span bits`), the footprint equals
    `v.testBit (p - accBase)` (it is below `expTopIdx nE1`, off the control qubit, inside the y-register). -/
theorem twoBaseExpInputOfAsym_acc_eval (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 p : Nat)
    (hlo : 1 + 2 * (wE + wM) + cuccaroAdder.span bits ≤ p)
    (hhi : p < 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM) :
    twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2 p
      = v.testBit (p - (1 + 2 * (wE + wM) + cuccaroAdder.span bits)) := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have htopEq : expTopIdx wE wM bits numWin nE1
      = 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + nE1 * wE := rfl
  have hc0 : ulookup_ctrl_idx = 0 := rfl
  unfold twoBaseExpInputOfAsym
  rw [if_pos (by omega : p < expTopIdx wE wM bits numWin nE1)]
  unfold expMulInputOf encodeReg
  rw [if_neg (by omega : ¬ p = ulookup_ctrl_idx),
      if_pos (by omega : p < 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM),
      if_pos (⟨hlo, hhi⟩ : 1 + 2 * (wE + wM) + cuccaroAdder.span bits ≤ p
                ∧ p < 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM)]

/-- **★ ACCUMULATOR BASIS FACTOR.**  The accumulator sub-block of the control-front-reindexed data factor
    (offset `accOff = accBase - (a+b)`, width `bits`) is EXACTLY the funbool basis state of the accumulator
    value `v`: `f_to_vec bits (fun i => v.testBit i)`.  Proof: `controlFrontPerm` fixes each accumulator wire
    (`controlFrontPerm_fix_mid`), then `twoBaseExpInputOfAsym_acc_eval` reads bit `j` of `v`. -/
theorem dataFactor_mid_is_accVector (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 a b accOff : Nat)
    (hbits : numWin * wM = bits)
    (heB2 : eBaseDefault wE wM bits numWin ≤ eBase2)
    (haccge : a + b ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hoff : accOff = 1 + 2 * (wE + wM) + cuccaroAdder.span bits - (a + b)) :
    f_to_vec bits
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
          (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + (accOff + j))))
      = f_to_vec bits (fun i => v.testBit i) := by
  have hed : eBaseDefault wE wM bits numWin
      = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
  unfold f_to_vec
  congr 1
  refine funbool_to_nat_congr bits _ _ (fun j hj => ?_)
  have hacc : a + b + (accOff + j) = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + j := by omega
  rw [hacc,
      controlFrontPerm_fix_mid wE wM bits numWin a b eBase2
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits + j) (by omega) (by omega) heB2,
      twoBaseExpInputOfAsym_acc_eval wE wM bits numWin nE1 nE2 v e1 e2 eBase2
        (1 + 2 * (wE + wM) + cuccaroAdder.span bits + j) (by omega) (by omega)]
  congr 1
  omega

/-- **★★ DATA-FACTOR ACCUMULATOR PROJECTION (Deliverable B).**  The control-front-reindexed data factor of
    `controlBasisTerm` (at the honest split dimension `accOff + (bits + rest)`, equal to `dwFull` via
    `dataFactor_split_dim`) factors as a `kron_vec` isolating the accumulator register as the clean basis state
    `f_to_vec bits (fun i => v.testBit i)` — the funbool encoding of the accumulator value `v`.  Composes the
    interior three-way split `f_to_vec_mid_split` with the accumulator-basis identification
    `dataFactor_mid_is_accVector`.  No `sorry`, no assumed `σ`/`badY`/`hagree`; a genuine equality on the actual
    reindexed data factor.  This is the STATE-LEVEL projection that turns the opaque data factor into an
    accumulator tensor factor, the object the y-sum (Deliverable C) collapses to `cosetState`. -/
theorem dataFactor_acc_kron_split
    (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 a b accOff rest : Nat)
    (hbits : numWin * wM = bits)
    (heB2 : eBaseDefault wE wM bits numWin ≤ eBase2)
    (haccge : a + b ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hoff : accOff = 1 + 2 * (wE + wM) + cuccaroAdder.span bits - (a + b)) :
    f_to_vec (accOff + (bits + rest))
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
          (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j)))
      = kron_vec
          (f_to_vec accOff
            (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
              (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j))))
          (kron_vec
            (f_to_vec bits (fun i => v.testBit i))
            (f_to_vec rest
              (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
                (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + (accOff + bits + j)))))) := by
  rw [f_to_vec_mid_split accOff bits rest
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
          (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j)))]
  congr 2
  exact dataFactor_mid_is_accVector wE wM bits numWin nE1 nE2 v e1 e2 eBase2 a b accOff
    hbits heB2 haccge hoff

/-- **Split-dimension bridge.**  `dwFull = accOff + (bits + rest)` for the accumulator offset/complement widths,
    so `dataFactor_acc_kron_split` applies to the actual `controlBasisTerm` data factor (dimension `dwFull`). -/
theorem dataFactor_split_dim (wE wM bits numWin nE1 nE2 eBase2 a b accOff rest : Nat)
    (hbits : numWin * wM = bits)
    (heB2 : eBaseDefault wE wM bits numWin ≤ eBase2)
    (hEd : eBaseDefault wE wM bits numWin ≤ twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)
    (haccge : a + b ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hoff : accOff = 1 + 2 * (wE + wM) + cuccaroAdder.span bits - (a + b))
    (hrest : rest = dwFull wE wM bits numWin nE1 nE2 eBase2 a b - accOff - bits) :
    dwFull wE wM bits numWin nE1 nE2 eBase2 a b = accOff + (bits + rest) := by
  have hed : eBaseDefault wE wM bits numWin
      = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
  have hdw : dwFull wE wM bits numWin nE1 nE2 eBase2 a b
      = twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2 - (a + b) := rfl
  omega

#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.cosetInputReindexed_to_controlBasis
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.funbool_to_nat_comp_testBit
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.expMulInputOf_acc_indep
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.twoBaseExpInputOfAsym_acc_indep
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.controlFrontPerm_fix_mid
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.controlFrontPerm_acc_fixed
/-! ### Deliverable C setup — pulling the y-sum through the kron (accumulator superposition as a factor)

  The complement factors of the kron-split are ACCUMULATOR-VALUE-INDEPENDENT: `controlFrontPerm` maps every wire
  OFF the accumulator register to a wire off it (`controlFrontPerm_off_acc`, from injectivity + the fixed
  mid-region), so `twoBaseExpInputOfAsym_acc_indep` makes the complements constant in `v`.  Therefore the y-sum
  `∑_y c_y · dataFactor(v(y))` collapses entirely into the ACCUMULATOR factor
  `∑_y c_y · f_to_vec bits (fun i => (v y).testBit i)` — the physical accumulator superposition, isolated as a
  clean tensor factor of the actual reindexed data state.  This is the object Deliverable C matches off-bad
  against `cosetState` (in the funbool bit-order — no data-register bit-reversal adapter). -/

/-- **`controlFrontPerm` preserves being OFF the accumulator register.**  If `p` is not in
    `[accBase, eBaseDefault)` then neither is `controlFrontPerm p`.  Proof: were `q := controlFrontPerm p` in
    that block, it is in the fixed mid-region `[a+b, eBaseDefault)` (`a+b ≤ accBase`), so `controlFrontPerm q = q`
    = `controlFrontPerm p`; injectivity forces `p = q`, contradicting `p ∉` the block. -/
theorem controlFrontPerm_off_acc (wE wM bits numWin a b eBase2 p : Nat)
    (h1 : a ≤ eBaseDefault wE wM bits numWin) (h2 : a + b ≤ eBase2)
    (heB2 : eBaseDefault wE wM bits numWin ≤ eBase2)
    (haccge : a + b ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hp : ¬ (1 + 2 * (wE + wM) + cuccaroAdder.span bits ≤ p
             ∧ p < eBaseDefault wE wM bits numWin)) :
    ¬ (1 + 2 * (wE + wM) + cuccaroAdder.span bits ≤ controlFrontPerm wE wM bits numWin a b eBase2 p
       ∧ controlFrontPerm wE wM bits numWin a b eBase2 p < eBaseDefault wE wM bits numWin) := by
  intro hq
  apply hp
  set q := controlFrontPerm wE wM bits numWin a b eBase2 p with hqdef
  have hfixq : controlFrontPerm wE wM bits numWin a b eBase2 q = q :=
    controlFrontPerm_fix_mid wE wM bits numWin a b eBase2 q (by omega) hq.2 heB2
  have hpq : p = q :=
    FormalRV.Shor.SelectedCosetFootprintFront.controlFrontPerm_injective wE wM bits numWin a b eBase2 h1 h2
      (hqdef.symm.trans hfixq.symm)
  rw [hpq]; exact hq

/-- **Complement factors are accumulator-value-independent.**  A block `f_to_vec w (…v… ∘ controlFrontPerm ∘
    (a+b+(off+·)))` whose wires all lie OFF the accumulator register is unchanged when `v` is replaced by `v'`. -/
theorem dataFactor_offBlock_acc_indep
    (wE wM bits numWin nE1 nE2 v v' e1 e2 eBase2 a b w : Nat) (g : Nat → Nat)
    (h1 : a ≤ eBaseDefault wE wM bits numWin) (h2 : a + b ≤ eBase2)
    (heB2 : eBaseDefault wE wM bits numWin ≤ eBase2)
    (haccge : a + b ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hoffbnd : ∀ j, j < w → ¬ (1 + 2 * (wE + wM) + cuccaroAdder.span bits ≤ g j
                              ∧ g j < eBaseDefault wE wM bits numWin)) :
    f_to_vec w (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
        (controlFrontPerm wE wM bits numWin a b eBase2 (g j)))
      = f_to_vec w (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v' e1 e2 eBase2
        (controlFrontPerm wE wM bits numWin a b eBase2 (g j))) := by
  have hed : eBaseDefault wE wM bits numWin
      = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
  unfold f_to_vec
  congr 1
  refine funbool_to_nat_congr w _ _ (fun j hj => ?_)
  have hoac := controlFrontPerm_off_acc wE wM bits numWin a b eBase2 (g j)
    h1 h2 heB2 haccge (hoffbnd j hj)
  exact twoBaseExpInputOfAsym_acc_indep wE wM bits numWin nE1 nE2 v v' e1 e2 eBase2 _ (by
    rw [hed] at hoac; exact hoac)

/-- Sum-through-kron: pull a scalar-weighted `Finset` sum into the MIDDLE factor of a nested `kron_vec`
    (the outer/inner complement factors are constant).  Bilinearity of `kron_vec` (`kron_vec_add/smul_*`). -/
theorem kron_smul_sum_mid {la lm lr : Nat} {ι : Type*} [DecidableEq ι] (S : Finset ι) (cf : ι → ℂ)
    (L : Matrix (Fin (2 ^ la)) (Fin 1) ℂ) (M : ι → Matrix (Fin (2 ^ lm)) (Fin 1) ℂ)
    (R : Matrix (Fin (2 ^ lr)) (Fin 1) ℂ) :
    ∑ y ∈ S, cf y • kron_vec L (kron_vec (M y) R)
      = kron_vec L (kron_vec (∑ y ∈ S, cf y • M y) R) := by
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, FormalRV.Framework.kron_vec_zero_left,
      FormalRV.Framework.kron_vec_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih,
        FormalRV.Framework.kron_vec_add_left, FormalRV.Framework.kron_vec_smul_left,
        FormalRV.Framework.kron_vec_add_right, FormalRV.Framework.kron_vec_smul_right]

/-- **★★ ACCUMULATOR SUPERPOSITION AS A TENSOR FACTOR (Deliverable C setup).**  For a fixed control pair, the
    y-superposition of the reindexed data factor (with accumulator value `v y` per branch) collapses into the
    accumulator factor: it equals `L ⊗ (∑_y c_y·|v y⟩) ⊗ R`, where `|v y⟩ = f_to_vec bits ((v y).testBit)` and
    the complements `L`, `R` are evaluated at ANY fixed reference value `v0` (they carry no accumulator
    dependence, `dataFactor_offBlock_acc_indep`).  The physical accumulator superposition `∑_y c_y·|v y⟩` is now
    an isolated tensor factor of the ACTUAL reindexed data state — the object Deliverable C matches off-bad
    against `cosetState` (funbool bit-order; the data register carries no bit-reversal adapter). -/
theorem dataFactor_ySum_acc_factor
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (cf : ι → ℂ) (vy : ι → ℕ)
    (wE wM bits numWin nE1 nE2 e1 e2 eBase2 a b accOff rest v0 : Nat)
    (hbits : numWin * wM = bits)
    (h1 : a ≤ eBaseDefault wE wM bits numWin) (h2 : a + b ≤ eBase2)
    (heB2 : eBaseDefault wE wM bits numWin ≤ eBase2)
    (haccge : a + b ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hoff : accOff = 1 + 2 * (wE + wM) + cuccaroAdder.span bits - (a + b)) :
    ∑ y ∈ S, cf y • f_to_vec (accOff + (bits + rest))
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 (vy y) e1 e2 eBase2
          (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j)))
      = kron_vec
          (f_to_vec accOff
            (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v0 e1 e2 eBase2
              (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j))))
          (kron_vec
            (∑ y ∈ S, cf y • f_to_vec bits (fun i => (vy y).testBit i))
            (f_to_vec rest
              (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v0 e1 e2 eBase2
                (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + (accOff + bits + j)))))) := by
  have hed : eBaseDefault wE wM bits numWin
      = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
  rw [← kron_smul_sum_mid S cf
        (f_to_vec accOff
          (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v0 e1 e2 eBase2
            (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j))))
        (fun y => f_to_vec bits (fun i => (vy y).testBit i))
        (f_to_vec rest
          (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v0 e1 e2 eBase2
            (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + (accOff + bits + j)))))]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 1
  rw [dataFactor_acc_kron_split wE wM bits numWin nE1 nE2 (vy y) e1 e2 eBase2 a b accOff rest
        hbits heB2 haccge hoff]
  congr 1
  · -- left complement: v y ↦ v0 (wires a+b+j < accBase are off the accumulator)
    exact dataFactor_offBlock_acc_indep wE wM bits numWin nE1 nE2 (vy y) v0 e1 e2 eBase2 a b accOff
      (fun j => a + b + j) h1 h2 heB2 haccge (fun j hj => by dsimp only; omega)
  · congr 1
    -- right complement: wires a+b+(accOff+bits+j) = eBaseDefault+j are off the accumulator
    exact dataFactor_offBlock_acc_indep wE wM bits numWin nE1 nE2 (vy y) v0 e1 e2 eBase2 a b rest
      (fun j => a + b + (accOff + bits + j)) h1 h2 heB2 haccge (fun j hj => by dsimp only; omega)

#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.f_to_vec_mid_split
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.twoBaseExpInputOfAsym_acc_eval
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.dataFactor_mid_is_accVector
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.dataFactor_acc_kron_split
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.dataFactor_split_dim
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.controlFrontPerm_off_acc
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.dataFactor_offBlock_acc_indep
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.kron_smul_sum_mid
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.dataFactor_ySum_acc_factor
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.permState_basis_vector
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.f_to_vec_eq_basis_funboolEquiv
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.permState_wireBasisPerm_f_to_vec
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.twoBaseAsymCosetInputState_reindex_weld
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.postOracle_controlFront_factorization

end FormalRV.Shor.SelectedCosetFootprintSuperposition
