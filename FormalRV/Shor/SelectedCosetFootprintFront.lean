/-
  FormalRV.Shor — SelectedCosetFootprintFront: the SEMANTIC coordinate reindex from the physical asymmetric
  selected-coset footprint to the control-front shape `cfFun`, and its composition to `controlBasis ⊗ data`.

  `controlFrontPerm` is a BIJECTION of wire indices (a composition of two proven-injective `blockSwap`s), NOT a
  resource circuit — it moves the logical `e1` block to `[0,a)`, the logical `e2` block to `[a,a+b)`, and leaves
  everything else (padding, accumulator, scratch, gaps) permuted into the trailing data region.  Reading the
  footprint funbool THROUGH this reindex gives exactly `cfFun a b e1 e2 (footprint∘perm on data)`, so — via
  `cf_to_controlBasis` — the reindexed physical selected-coset basis vector, after the real bit-reversal
  adapters, is `controlBasis a b e1 e2 ⊗ dataFactor`.

  HONEST SCOPE: coherent ideal-QFT semantic bridge ONLY.  `controlFrontPerm` is a coordinate/state reindex
  (bijection), explicitly not a semi-classical-QFT / lookup-address resource circuit.  No sorry / axioms /
  native_decide.
-/
import FormalRV.Shor.SelectedCosetControlFront
import FormalRV.Arithmetic.Windowed.WindowedExpAsymFactor
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.SelectedCosetFootprintFront

open FormalRV.Framework (uc_eval f_to_vec basis_vector kron_vec)
open FormalRV.Shor.WindowedCircuit (twoBaseExpInputOfAsym twoBaseExpDimAsym eBaseDefault expTopIdx blockSwap
  blockSwap_default blockSwap_fix_lt blockSwap_fix_outside blockSwap_injective twoBaseExpInputOfAsym_e1bit
  twoBaseExpInputOfAsym_e2bit)
open FormalRV.Shor.SelectedCosetControlFront (cfFun cf_to_controlBasis)
open FormalRV.SQIRPort (bit_reversal_swaps map_qubits)
open FormalRV.QFT.TwoRegisterQFT (controlBasis)

/-- **The control-front coordinate reindex** (a bijection of wire indices; NOT a circuit).  Composition of two
    `blockSwap`s: first move the `e1` logical block `[eBaseDefault, eBaseDefault+a)` to `[0,a)`, then the `e2`
    logical block `[eBase2, eBase2+b)` to `[a,a+b)`.  Everything else is permuted into the data region. -/
def controlFrontPerm (wE wM bits numWin a b eBase2 : Nat) : Nat → Nat :=
  fun p => blockSwap a eBase2 b (blockSwap 0 (eBaseDefault wE wM bits numWin) a p)

/-- **The reindex is injective** (bijection): composition of two `blockSwap` injections. -/
theorem controlFrontPerm_injective (wE wM bits numWin a b eBase2 : Nat)
    (h1 : a ≤ eBaseDefault wE wM bits numWin) (h2 : a + b ≤ eBase2) :
    Function.Injective (controlFrontPerm wE wM bits numWin a b eBase2) :=
  (blockSwap_injective a eBase2 b (by omega)).comp
    (blockSwap_injective 0 (eBaseDefault wE wM bits numWin) a (by omega))

/-- The reindex sends control-front slot `p < a` to the `e1` logical position `eBaseDefault + p`. -/
theorem controlFrontPerm_e1 (wE wM bits numWin a b eBase2 p : Nat)
    (hp : p < a) (hgeb : a + b ≤ eBaseDefault wE wM bits numWin)
    (hgap : eBaseDefault wE wM bits numWin + a ≤ eBase2) :
    controlFrontPerm wE wM bits numWin a b eBase2 p = eBaseDefault wE wM bits numWin + p := by
  unfold controlFrontPerm
  have h0 : blockSwap 0 (eBaseDefault wE wM bits numWin) a p = eBaseDefault wE wM bits numWin + p := by
    have := blockSwap_default 0 (eBaseDefault wE wM bits numWin) a p hp
    simpa using this
  rw [h0]
  exact blockSwap_fix_outside a eBase2 b _ (by omega) (by omega)

/-- The reindex sends control-front slot `a ≤ p < a+b` to the `e2` logical position `eBase2 + (p-a)`. -/
theorem controlFrontPerm_e2 (wE wM bits numWin a b eBase2 p : Nat)
    (hpa : a ≤ p) (hpab : p < a + b)
    (hgap : a + b ≤ eBaseDefault wE wM bits numWin) :
    controlFrontPerm wE wM bits numWin a b eBase2 p = eBase2 + (p - a) := by
  unfold controlFrontPerm
  have h0 : blockSwap 0 (eBaseDefault wE wM bits numWin) a p = p :=
    blockSwap_fix_outside 0 (eBaseDefault wE wM bits numWin) a p (by omega) (by omega)
  rw [h0]
  have := blockSwap_default a eBase2 b (p - a) (by omega)
  rwa [Nat.add_sub_cancel' hpa] at this

/-- **★★ Physical footprint reindexed = control-front funbool.**  Reading the actual asymmetric selected-coset
    footprint through the bijection `controlFrontPerm` yields exactly `cfFun a b e1 e2 (data)`, where the data
    function is the footprint read through the reindex on the trailing region.  Control cases via
    `_e1bit`/`_e2bit`; data case definitional. -/
theorem footprint_reindex_eq_cfFun (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 a b : Nat)
    (ha1 : a ≤ nE1 * wE) (hb1 : b ≤ nE2 * wE)
    (hgap : a + b ≤ eBaseDefault wE wM bits numWin)
    (hd2 : eBaseDefault wE wM bits numWin + a ≤ eBase2)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2) (p : Nat) :
    twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
        (controlFrontPerm wE wM bits numWin a b eBase2 p)
      = cfFun a b e1 e2
          (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
            (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j))) p := by
  unfold cfFun
  by_cases hpa : p < a
  · rw [if_pos hpa, controlFrontPerm_e1 wE wM bits numWin a b eBase2 p hpa hgap hd2]
    exact twoBaseExpInputOfAsym_e1bit wE wM bits numWin nE1 nE2 v e1 e2 eBase2 p (by omega)
  · by_cases hpab : p < a + b
    · rw [if_neg hpa, if_pos hpab,
          controlFrontPerm_e2 wE wM bits numWin a b eBase2 p (by omega) hpab hgap]
      exact twoBaseExpInputOfAsym_e2bit wE wM bits numWin nE1 nE2 v e1 e2 eBase2 (p - a) (by omega) heB2
    · rw [if_neg hpa, if_neg hpab]
      congr 2
      omega

/-- **★★ Physical selected-coset footprint (reindexed) → `controlBasis ⊗ data`.**  Reading the actual
    asymmetric selected-coset footprint through the bijection `controlFrontPerm` and applying the real
    bit-reversal adapters, the state factors as `controlBasis a b e1 e2 ⊗ dataFactor` (up to the `kron_vec_assoc`
    `QState.cast`), with `dataFactor = f_to_vec dw (footprint ∘ perm on the data region)`.  The exact per-term
    shape `twoRegOracleState` consumes — for the physical footprint, via a coordinate reindex (not a circuit). -/
theorem footprint_reindexed_to_controlBasis (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 a b dw : Nat)
    (ha0 : 0 < a) (hb0 : 0 < b) (ha1 : a ≤ nE1 * wE) (hb1 : b ≤ nE2 * wE) (he1 : e1 < 2 ^ a) (he2 : e2 < 2 ^ b)
    (hgeb : a + b ≤ eBaseDefault wE wM bits numWin)
    (hd2 : eBaseDefault wE wM bits numWin + a ≤ eBase2)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2) :
    uc_eval (map_qubits (fun q => a + q)
          (map_qubits (fun q => q) (bit_reversal_swaps b) : FormalRV.Framework.BaseUCom (b + dw))
          : FormalRV.Framework.BaseUCom (a + (b + dw)))
        * (uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a)
              : FormalRV.Framework.BaseUCom (a + (b + dw)))
            * f_to_vec (a + (b + dw))
                (fun p => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
                  (controlFrontPerm wE wM bits numWin a b eBase2 p)))
      = FormalRV.SQIRPort.QState.cast (by rw [Nat.add_assoc])
          (kron_vec (controlBasis a b e1 e2)
            (f_to_vec dw (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
              (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j))))) := by
  rw [show (fun p => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
            (controlFrontPerm wE wM bits numWin a b eBase2 p))
        = cfFun a b e1 e2 (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
            (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j))) from by
      funext p
      exact footprint_reindex_eq_cfFun wE wM bits numWin nE1 nE2 v e1 e2 eBase2 a b
        ha1 hb1 hgeb hd2 heB2 p]
  exact cf_to_controlBasis a b dw e1 e2 ha0 hb0 he1 he2
    (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
      (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j)))

/-- The data width filling the physical footprint beyond the two logical control blocks. -/
def dwFull (wE wM bits numWin nE1 nE2 eBase2 a b : Nat) : Nat :=
  twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2 - (a + b)

/-- **Dimension weld** — `a + b + dwFull = twoBaseExpDimAsym` (the two control blocks + data cover the whole
    physical footprint), under `a + b ≤ dim`. -/
theorem controlFront_dim_weld (wE wM bits numWin nE1 nE2 eBase2 a b : Nat)
    (h : a + b ≤ twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2) :
    a + b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b
      = twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2 := by
  unfold dwFull; omega

/-- **`controlFrontPerm` stays in range** `[0, twoBaseExpDimAsym)` — it is a self-map of the footprint index
    set (a prerequisite for the finite wire equivalence). -/
theorem controlFrontPerm_lt (wE wM bits numWin nE1 nE2 eBase2 a b p : Nat)
    (hd2 : eBaseDefault wE wM bits numWin + a ≤ eBase2) (hbw : b ≤ nE2 * wE)
    (hp : p < twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2) :
    controlFrontPerm wE wM bits numWin a b eBase2 p
      < twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2 := by
  unfold controlFrontPerm blockSwap twoBaseExpDimAsym at *
  split_ifs <;> omega

/-- **★★ FULL physical-footprint factorization.**  Instantiates `footprint_reindexed_to_controlBasis` at
    `dw = dwFull` so the reindexed state spans the ENTIRE footprint (`a + b + dwFull = twoBaseExpDimAsym`, see
    `controlFront_dim_weld`), not an arbitrary front slice: the whole physical selected-coset footprint, after
    the finite control-front reindex and bit-reversal adapters, is `controlBasis a b e1 e2 ⊗ dataFactor`. -/
theorem footprint_full_to_controlBasis (wE wM bits numWin nE1 nE2 v e1 e2 eBase2 a b : Nat)
    (ha0 : 0 < a) (hb0 : 0 < b) (ha1 : a ≤ nE1 * wE) (hb1 : b ≤ nE2 * wE)
    (he1 : e1 < 2 ^ a) (he2 : e2 < 2 ^ b) (hgeb : a + b ≤ eBaseDefault wE wM bits numWin)
    (hd2 : eBaseDefault wE wM bits numWin + a ≤ eBase2)
    (heB2 : expTopIdx wE wM bits numWin nE1 ≤ eBase2) :
    uc_eval (map_qubits (fun q => a + q)
          (map_qubits (fun q => q) (bit_reversal_swaps b)
            : FormalRV.Framework.BaseUCom (b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b))
          : FormalRV.Framework.BaseUCom (a + (b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b)))
        * (uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a)
              : FormalRV.Framework.BaseUCom (a + (b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b)))
            * f_to_vec (a + (b + dwFull wE wM bits numWin nE1 nE2 eBase2 a b))
                (fun p => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
                  (controlFrontPerm wE wM bits numWin a b eBase2 p)))
      = FormalRV.SQIRPort.QState.cast (by rw [Nat.add_assoc])
          (kron_vec (controlBasis a b e1 e2)
            (f_to_vec (dwFull wE wM bits numWin nE1 nE2 eBase2 a b)
              (fun j => twoBaseExpInputOfAsym wE wM bits numWin nE1 nE2 v e1 e2 eBase2
                (controlFrontPerm wE wM bits numWin a b eBase2 (a + b + j))))) :=
  footprint_reindexed_to_controlBasis wE wM bits numWin nE1 nE2 v e1 e2 eBase2 a b
    (dwFull wE wM bits numWin nE1 nE2 eBase2 a b) ha0 hb0 ha1 hb1 he1 he2 hgeb hd2 heB2

#verify_clean FormalRV.Shor.SelectedCosetFootprintFront.controlFrontPerm_injective
#verify_clean FormalRV.Shor.SelectedCosetFootprintFront.controlFrontPerm_e1
#verify_clean FormalRV.Shor.SelectedCosetFootprintFront.controlFrontPerm_e2
#verify_clean FormalRV.Shor.SelectedCosetFootprintFront.footprint_reindex_eq_cfFun
#verify_clean FormalRV.Shor.SelectedCosetFootprintFront.footprint_reindexed_to_controlBasis
/-- **★ The control-front reindex packaged as a finite wire permutation** `Equiv.Perm (Fin dim)`.  Built from
    `controlFrontPerm_lt` (self-map of `[0,dim)`) + `controlFrontPerm_injective` (injective ⇒ bijective on the
    finite index set).  HONEST: this is a semantic WIRE-COORDINATE permutation, NOT a resource circuit — it is
    the finite object needed before making probability/state-reindex claims. -/
noncomputable def controlFrontWireEquiv (wE wM bits numWin nE1 nE2 eBase2 a b : Nat)
    (h1 : a ≤ eBaseDefault wE wM bits numWin) (h2 : a + b ≤ eBase2)
    (hd2 : eBaseDefault wE wM bits numWin + a ≤ eBase2) (hbw : b ≤ nE2 * wE) :
    Equiv.Perm (Fin (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)) :=
  Equiv.ofBijective
    (fun i => ⟨controlFrontPerm wE wM bits numWin a b eBase2 i.val,
      controlFrontPerm_lt wE wM bits numWin nE1 nE2 eBase2 a b i.val hd2 hbw i.isLt⟩)
    (Finite.injective_iff_bijective.mp (fun _ _ hij =>
      Fin.ext (controlFrontPerm_injective wE wM bits numWin a b eBase2 h1 h2 (Fin.mk.inj hij))))

/-- The finite wire equivalence agrees with `controlFrontPerm` on the underlying index. -/
theorem controlFrontWireEquiv_apply (wE wM bits numWin nE1 nE2 eBase2 a b : Nat)
    (h1 : a ≤ eBaseDefault wE wM bits numWin) (h2 : a + b ≤ eBase2)
    (hd2 : eBaseDefault wE wM bits numWin + a ≤ eBase2) (hbw : b ≤ nE2 * wE)
    (i : Fin (twoBaseExpDimAsym wE wM bits numWin nE1 nE2 eBase2)) :
    (controlFrontWireEquiv wE wM bits numWin nE1 nE2 eBase2 a b h1 h2 hd2 hbw i : Nat)
      = controlFrontPerm wE wM bits numWin a b eBase2 i.val := rfl

#verify_clean FormalRV.Shor.SelectedCosetFootprintFront.controlFront_dim_weld
#verify_clean FormalRV.Shor.SelectedCosetFootprintFront.controlFrontPerm_lt
#verify_clean FormalRV.Shor.SelectedCosetFootprintFront.footprint_full_to_controlBasis
#verify_clean FormalRV.Shor.SelectedCosetFootprintFront.controlFrontWireEquiv_apply

end FormalRV.Shor.SelectedCosetFootprintFront
