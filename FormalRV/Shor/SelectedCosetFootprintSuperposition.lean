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
import FormalRV.Shor.GidneyInPlace.Primitives.Def.CosetClass
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.SelectedCosetFootprintSuperposition

open scoped BigOperators
open FormalRV.Framework (uc_eval f_to_vec kron_vec funbool_to_nat funbool_to_nat_testBit)
open FormalRV.SQIRPort (bit_reversal_swaps map_qubits)
open FormalRV.Shor.WindowedCircuit (twoBaseExpInputOfAsym twoBaseExpDimAsym eBaseDefault expTopIdx)
open FormalRV.Shor.SelectedCosetFootprintFront (controlFrontPerm dwFull footprint_full_to_controlBasis)
open FormalRV.QFT.TwoRegisterQFT (controlBasis)
open FormalRV.Shor.GidneyInPlace.CosetClass (cosetWindow)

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

#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.cosetInputReindexed_to_controlBasis
#verify_clean FormalRV.Shor.SelectedCosetFootprintSuperposition.funbool_to_nat_comp_testBit

end FormalRV.Shor.SelectedCosetFootprintSuperposition
