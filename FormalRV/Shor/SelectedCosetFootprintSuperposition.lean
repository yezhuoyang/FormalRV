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

  HONEST SCOPE: coherent coordinate-reindex / two-register-shape layer, PLUS (round 15) the CONTROL-CLEAN
  constant data shape at full windows — `dataFactor_const_shape`: the reindexed data factor is
  `L0 ⊗ f_to_vec bits (v.testBit) ⊗ R0` with CLOSED constant complements (`L0` = clean scratch, `R0` = the
  relocated ulookup control bit), no `e₁`/`e₂` dependence — and the EXPLICIT fixed data-register permutation
  `sigmaData` (induced basis permutation of the accumulator wire reversal) welding the funbool bit-order to the
  VALUE-ordered accumulator (`physDataFactor_ySum_sigmaData_weld`).  NOT the coset-vs-coset off-bad pivot on
  the data factor (see `SelectedCosetAccumulatorBridge`: positive engine for the lookup-add window-shift map +
  the separated-dilation guardrail for this gate's exact/no-wrap semantics), NOT the wrap deviation, NOT the
  resource weld.  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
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
  expMulInputOf encodeReg blockSwap blockSwap_fix_outside blockSwap_fix_lt blockSwap_second)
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

/-! ### Round 15, Deliverable A — the complement factors are CONSTANT (control-clean data shape)

  At the FULL allocated windows `a = nE1·wE`, `b = nE2·wE`, the control-front-reindexed data funbool is the
  CANONICAL control-clean pattern `canonDataF`: `false` scratch below the accumulator, the accumulator value's
  LSB bits on `[accOff, accOff+bits)`, the relocated `ulookup` control qubit (`true`) at data offset
  `accOff + bits`, and `false` beyond — NO dependence on `e₁`/`e₂` (the full windows moved BOTH exponent
  registers into the control front) and no `v`-dependence off the accumulator.  This is the fixed data shape
  `L0 ⊗ |v-bits⟩ ⊗ R0` with CLOSED constant complements, which is what makes a control-INDEPENDENT data
  relabel (`σ_data`, Deliverable B below) possible at all. -/

/-- The canonical control-clean data funbool: `false` on `[0, accOff)` (scratch below the accumulator),
    bit `p - accOff` of `v` on `[accOff, accOff + bits)` (the accumulator, LSB-first), `true` exactly at
    `accOff + bits` (the relocated `ulookup` control qubit), `false` beyond. -/
def canonDataF (accOff bits v : Nat) : Nat → Bool := fun p =>
  if p < accOff then false
  else if p < accOff + bits then v.testBit (p - accOff)
  else decide (p - (accOff + bits) = 0)

/-- **★ The reindexed data funbool IS the canonical control-clean pattern — at EVERY wire, unconditionally.**
    Full allocated windows `a = nE1·wE`, `b = nE2·wE`.  Case analysis on the data offset `j`: below the
    accumulator (fixed wire, clean scratch, `false`); accumulator (fixed wire, `v.testBit`); the relocated-e₁
    image block `[eBaseDefault, eBaseDefault + nE1·wE)` (maps back to old wires `[0, nE1·wE)`: the control
    qubit at `0`, clean scratch above); the gap (fixed, `false`); the relocated-e₂ image block (maps back to
    old wires `[nE1·wE, nE1·wE + nE2·wE)`: clean scratch); beyond (fixed, `false`). -/
theorem dataFactor_funbool_canonical (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 accOff j : Nat)
    (hbits : numWin * wM = bits)
    (h1 : nE1 * wE ≤ eBaseDefault wE wM bits numWin)
    (h2 : nE1 * wE + nE2 * wE ≤ eBase2)
    (hd2 : eBaseDefault wE wM bits numWin + nE1 * wE ≤ eBase2)
    (haccge : nE1 * wE + nE2 * wE ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hne1 : 0 < nE1 * wE)
    (hoff : accOff = 1 + 2 * (wE + wM) + cuccaroAdder.span bits - (nE1 * wE + nE2 * wE)) :
    twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
        (controlFrontPerm wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2 (nE1 * wE + nE2 * wE + j))
      = canonDataF accOff bits v j := by
  have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
  have hed : eBaseDefault wE wM bits numWin
      = 1 + 2 * (wE + wM) + cuccaroAdder.span bits + numWin * wM := rfl
  have htop : expTopIdx wE wM bits numWin nE1
      = 1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + nE1 * wE := rfl
  have hc0 : ulookup_ctrl_idx = 0 := rfl
  have heB2 : eBaseDefault wE wM bits numWin ≤ eBase2 := by omega
  unfold canonDataF
  by_cases hjA : j < accOff
  · -- low scratch: fixed wire in [a+b, accBase), reads false
    rw [if_pos hjA,
        controlFrontPerm_fix_mid wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2
          (nE1 * wE + nE2 * wE + j) (Nat.le_add_right _ _) (by omega) heB2]
    unfold twoBaseExpInputOfAsym
    rw [if_pos (by omega : nE1 * wE + nE2 * wE + j < expTopIdx wE wM bits numWin nE1)]
    unfold expMulInputOf encodeReg
    rw [if_neg (by omega : ¬ nE1 * wE + nE2 * wE + j = ulookup_ctrl_idx),
        if_pos (by omega), if_neg (by omega)]
  · by_cases hjB : j < accOff + bits
    · -- accumulator: fixed wire in [accBase, eBaseDefault), reads bit (j - accOff) of v
      rw [if_neg hjA, if_pos hjB,
          controlFrontPerm_fix_mid wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2
            (nE1 * wE + nE2 * wE + j) (Nat.le_add_right _ _) (by omega) heB2,
          twoBaseExpInputOfAsym_acc_eval wE wM bits numWin nE1 nE2 v e1 e2 eBase2
            (nE1 * wE + nE2 * wE + j) (by omega) (by omega)]
      congr 1
      omega
    · rw [if_neg hjA, if_neg hjB]
      obtain ⟨k, rfl⟩ : ∃ k, j = accOff + bits + k := ⟨j - (accOff + bits), by omega⟩
      rw [show accOff + bits + k - (accOff + bits) = k from by omega]
      have hw : nE1 * wE + nE2 * wE + (accOff + bits + k)
          = eBaseDefault wE wM bits numWin + k := by omega
      rw [hw]
      by_cases hk1 : k < nE1 * wE
      · -- relocated-e1 image block: perm sends eBaseDefault + k back to the old low wire k
        rw [show controlFrontPerm wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2
              (eBaseDefault wE wM bits numWin + k) = k from by
            unfold controlFrontPerm
            rw [blockSwap_second 0 (eBaseDefault wE wM bits numWin) (nE1 * wE) k (by omega) hk1,
                Nat.zero_add,
                blockSwap_fix_lt (nE1 * wE) eBase2 (nE2 * wE) k (by omega) hk1]]
        by_cases hk0 : k = 0
        · -- the relocated ulookup control qubit
          subst hk0
          unfold twoBaseExpInputOfAsym
          rw [if_pos (by omega : (0 : Nat) < expTopIdx wE wM bits numWin nE1)]
          unfold expMulInputOf
          rw [if_pos hc0.symm]
          rfl
        · unfold twoBaseExpInputOfAsym
          rw [if_pos (by omega : k < expTopIdx wE wM bits numWin nE1)]
          unfold expMulInputOf encodeReg
          rw [if_neg (by omega : ¬ k = ulookup_ctrl_idx), if_pos (by omega), if_neg (by omega)]
          exact (decide_eq_false hk0).symm
      · by_cases hk2 : eBaseDefault wE wM bits numWin + k < eBase2
        · -- gap [expTopIdx₁, eBase2): fixed wire, reads false
          rw [show controlFrontPerm wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2
                (eBaseDefault wE wM bits numWin + k) = eBaseDefault wE wM bits numWin + k from by
              unfold controlFrontPerm
              rw [blockSwap_fix_outside 0 (eBaseDefault wE wM bits numWin) (nE1 * wE) _
                    (by omega) (by omega),
                  blockSwap_fix_outside (nE1 * wE) eBase2 (nE2 * wE) _ (by omega) (by omega)]]
          unfold twoBaseExpInputOfAsym
          rw [if_neg (by omega), if_neg (by omega)]
          exact (decide_eq_false (by omega)).symm
        · by_cases hk3 : eBaseDefault wE wM bits numWin + k < eBase2 + nE2 * wE
          · -- relocated-e2 image block: perm sends eBase2 + t back to the old low wire nE1·wE + t
            obtain ⟨t, ht⟩ : ∃ t, eBaseDefault wE wM bits numWin + k = eBase2 + t :=
              ⟨eBaseDefault wE wM bits numWin + k - eBase2, by omega⟩
            rw [ht,
                show controlFrontPerm wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2 (eBase2 + t)
                  = nE1 * wE + t from by
                unfold controlFrontPerm
                rw [blockSwap_fix_outside 0 (eBaseDefault wE wM bits numWin) (nE1 * wE) _
                      (by omega) (by omega),
                    blockSwap_second (nE1 * wE) eBase2 (nE2 * wE) t h2 (by omega)]]
            unfold twoBaseExpInputOfAsym
            rw [if_pos (by omega : nE1 * wE + t < expTopIdx wE wM bits numWin nE1)]
            unfold expMulInputOf encodeReg
            rw [if_neg (by omega : ¬ nE1 * wE + t = ulookup_ctrl_idx),
                if_pos (by omega), if_neg (by omega)]
            exact (decide_eq_false (by omega)).symm
          · -- beyond the allocated footprint: fixed wire, reads false
            rw [show controlFrontPerm wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2
                  (eBaseDefault wE wM bits numWin + k) = eBaseDefault wE wM bits numWin + k from by
                unfold controlFrontPerm
                rw [blockSwap_fix_outside 0 (eBaseDefault wE wM bits numWin) (nE1 * wE) _
                      (by omega) (by omega),
                    blockSwap_fix_outside (nE1 * wE) eBase2 (nE2 * wE) _ (by omega) (by omega)]]
            unfold twoBaseExpInputOfAsym
            rw [if_neg (by omega), if_neg (by omega)]
            exact (decide_eq_false (by omega)).symm

/-- Function-level corollary: the whole reindexed data factor IS `f_to_vec` of `canonDataF`. -/
theorem dataFactor_eq_canonical (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 accOff rest : Nat)
    (hbits : numWin * wM = bits)
    (h1 : nE1 * wE ≤ eBaseDefault wE wM bits numWin)
    (h2 : nE1 * wE + nE2 * wE ≤ eBase2)
    (hd2 : eBaseDefault wE wM bits numWin + nE1 * wE ≤ eBase2)
    (haccge : nE1 * wE + nE2 * wE ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hne1 : 0 < nE1 * wE)
    (hoff : accOff = 1 + 2 * (wE + wM) + cuccaroAdder.span bits - (nE1 * wE + nE2 * wE)) :
    f_to_vec (accOff + (bits + rest))
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
          (controlFrontPerm wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2 (nE1 * wE + nE2 * wE + j)))
      = f_to_vec (accOff + (bits + rest)) (canonDataF accOff bits v) := by
  congr 1
  funext j
  exact dataFactor_funbool_canonical wE wM bits numWin nE1 nE2 v e1 e2 eBase2 accOff j
    hbits h1 h2 hd2 haccge hne1 hoff

/-- **★★ Deliverable A HEADLINE — the FIXED data shape `L0 ⊗ |v-bits⟩ ⊗ R0`.**  At the full allocated
    windows, the reindexed data factor equals a kron of CLOSED constants around the accumulator basis factor:
    `L0 = f_to_vec accOff (fun _ => false)` (clean scratch) and `R0 = f_to_vec rest (fun j => decide (j = 0))`
    (the relocated control qubit) — NO dependence on `v`, `e₁`, `e₂`, or the control outcome.  The only
    control-dependent factor is the accumulator `f_to_vec bits (v.testBit)`. -/
theorem dataFactor_const_shape (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 accOff rest : Nat)
    (hbits : numWin * wM = bits)
    (h1 : nE1 * wE ≤ eBaseDefault wE wM bits numWin)
    (h2 : nE1 * wE + nE2 * wE ≤ eBase2)
    (hd2 : eBaseDefault wE wM bits numWin + nE1 * wE ≤ eBase2)
    (haccge : nE1 * wE + nE2 * wE ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hne1 : 0 < nE1 * wE)
    (hoff : accOff = 1 + 2 * (wE + wM) + cuccaroAdder.span bits - (nE1 * wE + nE2 * wE)) :
    f_to_vec (accOff + (bits + rest))
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
          (controlFrontPerm wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2 (nE1 * wE + nE2 * wE + j)))
      = kron_vec (f_to_vec accOff (fun _ => false))
          (kron_vec (f_to_vec bits (fun i => v.testBit i))
            (f_to_vec rest (fun j => decide (j = 0)))) := by
  rw [dataFactor_eq_canonical wE wM bits numWin nE1 nE2 v e1 e2 eBase2 accOff rest
        hbits h1 h2 hd2 haccge hne1 hoff,
      f_to_vec_mid_split accOff bits rest (canonDataF accOff bits v)]
  congr 1
  · unfold f_to_vec
    congr 1
    refine funbool_to_nat_congr accOff _ _ (fun p hp => ?_)
    unfold canonDataF
    rw [if_pos hp]
  · congr 1
    · unfold f_to_vec
      congr 1
      refine funbool_to_nat_congr bits _ _ (fun p hp => ?_)
      unfold canonDataF
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1
      omega
    · unfold f_to_vec
      congr 1
      refine funbool_to_nat_congr rest _ _ (fun p hp => ?_)
      unfold canonDataF
      rw [if_neg (by omega), if_neg (by omega),
          show accOff + bits + p - (accOff + bits) = p from by omega]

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

/-- **★★ Deliverable A, y-sum form.**  The y-superposition of the reindexed data factor equals
    `L0 ⊗ (∑_y c_y·|bits of (vy y)⟩) ⊗ R0` with the complements CLOSED CONSTANTS (no `v0` reference value,
    no `e₁`/`e₂`) — strengthens `dataFactor_ySum_acc_factor` to the fully control-clean shape. -/
theorem dataFactor_ySum_acc_factor_const {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (cf : ι → ℂ) (vy : ι → ℕ)
    (wE wM bits numWin nE1 nE2 e1 e2 eBase2 accOff rest : Nat)
    (hbits : numWin * wM = bits)
    (h1 : nE1 * wE ≤ eBaseDefault wE wM bits numWin)
    (h2 : nE1 * wE + nE2 * wE ≤ eBase2)
    (hd2 : eBaseDefault wE wM bits numWin + nE1 * wE ≤ eBase2)
    (haccge : nE1 * wE + nE2 * wE ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hne1 : 0 < nE1 * wE)
    (hoff : accOff = 1 + 2 * (wE + wM) + cuccaroAdder.span bits - (nE1 * wE + nE2 * wE)) :
    ∑ y ∈ S, cf y • f_to_vec (accOff + (bits + rest))
        (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 (vy y) e1 e2 eBase2
          (controlFrontPerm wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2 (nE1 * wE + nE2 * wE + j)))
      = kron_vec (f_to_vec accOff (fun _ => false))
          (kron_vec (∑ y ∈ S, cf y • f_to_vec bits (fun i => (vy y).testBit i))
            (f_to_vec rest (fun j => decide (j = 0)))) := by
  rw [← kron_smul_sum_mid S cf (f_to_vec accOff (fun _ => false))
        (fun y => f_to_vec bits (fun i => (vy y).testBit i))
        (f_to_vec rest (fun j => decide (j = 0)))]
  exact Finset.sum_congr rfl (fun y _ => by
    rw [dataFactor_const_shape wE wM bits numWin nE1 nE2 (vy y) e1 e2 eBase2 accOff rest
          hbits h1 h2 hd2 haccge hne1 hoff])

/-! ### Round 15, Deliverable B — the bit-order weld: an EXPLICIT fixed data-register permutation σ_data

  The accumulator factor is `f_to_vec bits (v.testBit)` = `|bitReverseVal bits v⟩` (the funbool encoding is
  MSB-first while `testBit` is LSB-first — `f_to_vec_lsb_testBit_eq_basis_bitReverse`).  The weld to the
  value-ordered `|v⟩` (the `cosetState` convention) is the ACCUMULATOR-WIRE REVERSAL: an explicit involutive
  wire permutation (reverse wires `[accOff, accOff+bits)`, fix the rest), whose induced basis permutation
  `sigmaData` (via the existing `wireBasisPerm`) is a FIXED data-register permutation independent of
  `v`/`e₁`/`e₂`/control — exactly the `σ_data` shape `DataRelabelAgreeOff` consumes. -/

/-- MSB-read of an LSB value: `funbool_to_nat n (fun j => v.testBit (n-1-j)) = v` for `v < 2^n`. -/
theorem funbool_to_nat_msb_testBit (n v : Nat) (hv : v < 2 ^ n) :
    funbool_to_nat n (fun j => v.testBit (n - 1 - j)) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [funbool_to_nat_testBit n _ i hi]
    show v.testBit (n - 1 - (n - 1 - i)) = v.testBit i
    congr 1
    omega
  · have h1 : funbool_to_nat n (fun j => v.testBit (n - 1 - j)) < 2 ^ i :=
      lt_of_lt_of_le (FormalRV.Framework.funbool_to_nat_lt n _)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : v < 2 ^ i :=
      lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- The accumulator-block wire reversal (reverses `[accOff, accOff+bits)`, fixes everything else). -/
def accWireRevFun (accOff bits : Nat) : Nat → Nat := fun p =>
  if accOff ≤ p ∧ p < accOff + bits then accOff + (bits - 1 - (p - accOff)) else p

theorem accWireRevFun_involutive (accOff bits p : Nat) :
    accWireRevFun accOff bits (accWireRevFun accOff bits p) = p := by
  unfold accWireRevFun
  by_cases hp : accOff ≤ p ∧ p < accOff + bits
  · rw [if_pos hp, if_pos (by omega)]
    omega
  · rw [if_neg hp, if_neg hp]

/-- The wire reversal on `Fin dim` (`accOff + bits ≤ dim`). -/
def accWireRevFin (dim accOff bits : Nat) (hfit : accOff + bits ≤ dim) : Fin dim → Fin dim :=
  fun i => ⟨accWireRevFun accOff bits i.val, by
    unfold accWireRevFun
    split_ifs with h
    · omega
    · exact i.isLt⟩

theorem accWireRevFin_involutive (dim accOff bits : Nat) (hfit : accOff + bits ≤ dim) :
    Function.Involutive (accWireRevFin dim accOff bits hfit) := by
  intro i
  apply Fin.ext
  exact accWireRevFun_involutive accOff bits i.val

/-- The accumulator wire reversal as a WIRE permutation (involution). -/
noncomputable def accWireRevPerm (dim accOff bits : Nat) (hfit : accOff + bits ≤ dim) :
    Equiv.Perm (Fin dim) :=
  Function.Involutive.toPerm _ (accWireRevFin_involutive dim accOff bits hfit)

/-- **★ σ_data — THE fixed data-register basis permutation** (Deliverable B): the induced basis-index
    permutation (`wireBasisPerm`) of the accumulator wire reversal.  EXPLICITLY constructed, involution-
    induced, and INDEPENDENT of `v`/`e₁`/`e₂`/control outcome. -/
noncomputable def sigmaData (dim accOff bits : Nat) (hfit : accOff + bits ≤ dim) :
    Equiv.Perm (Fin (2 ^ dim)) :=
  wireBasisPerm dim (accWireRevPerm dim accOff bits hfit)

/-- **★★ Deliverable B HEADLINE — σ_data turns the canonical data state into the VALUE-ordered form.**
    Applying `sigmaData` (as `permState (·).symm`, the push-forward orientation) to the canonical data state
    exposes the accumulator as the value-ordered basis vector `|v⟩` — the `cosetState` bit convention —
    tensored with the SAME closed constants `L0`/`R0`. -/
theorem sigmaData_canonical_weld (accOff bits rest v : Nat) (hv : v < 2 ^ bits) :
    permStateM (sigmaData (accOff + (bits + rest)) accOff bits
        (Nat.add_le_add_left (Nat.le_add_right bits rest) accOff)).symm
        (f_to_vec (accOff + (bits + rest)) (canonDataF accOff bits v))
      = kron_vec (f_to_vec accOff (fun _ => false))
          (kron_vec (basis_vector (2 ^ bits) v)
            (f_to_vec rest (fun j => decide (j = 0)))) := by
  simp only [permStateM, sigmaData]
  rw [permState_wireBasisPerm_f_to_vec (accOff + (bits + rest))
        (accWireRevPerm (accOff + (bits + rest)) accOff bits
          (Nat.add_le_add_left (Nat.le_add_right bits rest) accOff))
        (canonDataF accOff bits v),
      f_to_vec_mid_split accOff bits rest]
  congr 1
  · -- left complement: wires < accOff are fixed by the reversal and read false
    unfold f_to_vec
    congr 1
    refine funbool_to_nat_congr accOff _ _ (fun p hp => ?_)
    simp only [extendBool, Function.comp_apply,
      dif_pos (show p < accOff + (bits + rest) by omega)]
    show canonDataF accOff bits v (accWireRevFun accOff bits p) = false
    rw [show accWireRevFun accOff bits p = p from by
          unfold accWireRevFun; rw [if_neg (by omega)]]
    unfold canonDataF
    rw [if_pos hp]
  · congr 1
    · -- accumulator: the wire reversal turns the LSB read into the MSB read, whose funbool value is v
      unfold f_to_vec
      congr 1
      refine (funbool_to_nat_congr bits _ (fun j => v.testBit (bits - 1 - j))
          (fun p hp => ?_)).trans (funbool_to_nat_msb_testBit bits v hv)
      simp only [extendBool, Function.comp_apply,
        dif_pos (show accOff + p < accOff + (bits + rest) by omega)]
      show canonDataF accOff bits v (accWireRevFun accOff bits (accOff + p))
          = v.testBit (bits - 1 - p)
      rw [show accWireRevFun accOff bits (accOff + p) = accOff + (bits - 1 - p) from by
            unfold accWireRevFun
            rw [if_pos (by omega)]
            congr 1
            omega]
      unfold canonDataF
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1
      omega
    · -- right complement: wires ≥ accOff + bits are fixed and read the ctrl indicator
      unfold f_to_vec
      congr 1
      refine funbool_to_nat_congr rest _ _ (fun p hp => ?_)
      simp only [extendBool, Function.comp_apply,
        dif_pos (show accOff + bits + p < accOff + (bits + rest) by omega)]
      show canonDataF accOff bits v (accWireRevFun accOff bits (accOff + bits + p))
          = decide (p = 0)
      rw [show accWireRevFun accOff bits (accOff + bits + p) = accOff + bits + p from by
            unfold accWireRevFun; rw [if_neg (by omega)]]
      unfold canonDataF
      rw [if_neg (by omega), if_neg (by omega),
          show accOff + bits + p - (accOff + bits) = p from by omega]

/-- `permStateM` is linear over weighted `Finset` sums (entrywise). -/
theorem permStateM_sum_smul {dim : Nat} {ι : Type*} (S : Finset ι)
    (σ : Equiv.Perm (Fin (2 ^ dim))) (c : ι → ℂ) (f : ι → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    permStateM σ (∑ y ∈ S, c y • f y) = ∑ y ∈ S, c y • permStateM σ (f y) := by
  funext i z
  simp only [permStateM, permState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **★★ Deliverable B, full-chain y-sum weld.**  σ_data applied to the ACTUAL reindexed data-factor
    y-superposition (the physical object from the kron-split pipeline) exposes the VALUE-ordered accumulator
    superposition `∑_y c_y·|vy y⟩` between the closed constants `L0`/`R0`.  One fixed, explicitly constructed,
    control-independent data-register permutation — no abstract σ. -/
theorem physDataFactor_ySum_sigmaData_weld {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (cf : ι → ℂ) (vy : ι → ℕ)
    (wE wM bits numWin nE1 nE2 e1 e2 eBase2 accOff rest : Nat)
    (hbits : numWin * wM = bits)
    (h1 : nE1 * wE ≤ eBaseDefault wE wM bits numWin)
    (h2 : nE1 * wE + nE2 * wE ≤ eBase2)
    (hd2 : eBaseDefault wE wM bits numWin + nE1 * wE ≤ eBase2)
    (haccge : nE1 * wE + nE2 * wE ≤ 1 + 2 * (wE + wM) + cuccaroAdder.span bits)
    (hne1 : 0 < nE1 * wE)
    (hoff : accOff = 1 + 2 * (wE + wM) + cuccaroAdder.span bits - (nE1 * wE + nE2 * wE))
    (hvy : ∀ y ∈ S, vy y < 2 ^ bits) :
    permStateM (sigmaData (accOff + (bits + rest)) accOff bits
        (Nat.add_le_add_left (Nat.le_add_right bits rest) accOff)).symm
        (∑ y ∈ S, cf y • f_to_vec (accOff + (bits + rest))
          (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 (vy y) e1 e2 eBase2
            (controlFrontPerm wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2
              (nE1 * wE + nE2 * wE + j))))
      = kron_vec (f_to_vec accOff (fun _ => false))
          (kron_vec (∑ y ∈ S, cf y • basis_vector (2 ^ bits) (vy y))
            (f_to_vec rest (fun j => decide (j = 0)))) := by
  rw [show (∑ y ∈ S, cf y • f_to_vec (accOff + (bits + rest))
          (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 (vy y) e1 e2 eBase2
            (controlFrontPerm wE wM bits numWin (nE1 * wE) (nE2 * wE) eBase2
              (nE1 * wE + nE2 * wE + j))))
        = ∑ y ∈ S, cf y • f_to_vec (accOff + (bits + rest)) (canonDataF accOff bits (vy y)) from
      Finset.sum_congr rfl (fun y _ => by
        rw [dataFactor_eq_canonical wE wM bits numWin nE1 nE2 (vy y) e1 e2 eBase2 accOff rest
              hbits h1 h2 hd2 haccge hne1 hoff]),
      permStateM_sum_smul,
      ← kron_smul_sum_mid S cf (f_to_vec accOff (fun _ => false))
        (fun y => basis_vector (2 ^ bits) (vy y)) (f_to_vec rest (fun j => decide (j = 0)))]
  refine Finset.sum_congr rfl (fun y hy => ?_)
  congr 1
  exact sigmaData_canonical_weld accOff bits rest (vy y) (hvy y hy)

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
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.dataFactor_funbool_canonical
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.dataFactor_eq_canonical
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.dataFactor_const_shape
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.dataFactor_ySum_acc_factor_const
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.funbool_to_nat_msb_testBit
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.accWireRevFun_involutive
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.sigmaData_canonical_weld
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.permStateM_sum_smul
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.physDataFactor_ySum_sigmaData_weld
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.permState_basis_vector
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.f_to_vec_eq_basis_funboolEquiv
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.permState_wireBasisPerm_f_to_vec
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.twoBaseAsymCosetInputState_reindex_weld
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.postOracle_controlFront_factorization

end FormalRV.Shor.SelectedCosetFootprintSuperposition
