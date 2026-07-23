/-
  FormalRV.Audit.GidneyEkera2021.EHFoldTightConcrete — the CONCRETE instantiation of the abstract
  hybrid agree-off / fold-tight engine (`EHFoldHybridAgreeOff`) at the ACTUAL GE2021 multiplicative
  fold gate `ehWindowInPlaceReducedFoldAtMul`.
  ════════════════════════════════════════════════════════════════════════════════════════════════

  The abstract engine `EHFoldHybridAgreeOff.foldTight_pmDist_le_of_framePreserved` takes
    • `perms  : Nat → Equiv.Perm (Fin (2^dim))`,
    • `ideal  : Nat → QState (2^dim)`,
    • `bad    : Nat → Finset (Fin (2^dim))`,
  and produces the TIGHT `pmDist (physFold perms t (ideal 0)) (ideal t) ≤ √(4·(t·cε))` — the √-of-SUM
  form — modulo the per-pass `hstep`, the ideal-norm residue-invariance `hnorm_ideal`, the (carried)
  `FoldFramePreserved`, and the per-pass deviation `hpp`.

  This file supplies the CONCRETE instances at the literal folded gate and proves the two GATE-SPECIFIC
  glue lemmas that only THIS file can prove:
    • `concretePerms`   — the per-pass permutation `(gateToPerm (concretePass k) dim …).symm`
                          (guarded by the window-fit condition, `1` off-window),
    • `concreteIdeal`   — `foldIdealStateAtMul … k` (the exp-superposition residue trajectory),
    • `concreteBad`     — the k-INDEPENDENT union-over-e wrap set,
    • `concreteCε`      — `(∑ₑ‖c e‖²)·(2·mulNumWin/2^cm)`,
    • **GLUE #1** `uc_eval_fold_eq_physFold` — the LOAD-BEARING fold identity: the physical `uc_eval`
      of the literal folded gate acting on `concreteIdeal 0` IS `physFold concretePerms t (concreteIdeal 0)`
      (induction on `t` via `ehWindowInPlaceReducedFoldAtMul_uc_eval_succ` + `uc_eval_eq_permState`),
    • **GLUE #4** `concreteIdeal_norm_invariant` — the ideal total Born weight is residue-INDEPENDENT
      (`bornWeightOn (concreteIdeal 0) univ = bornWeightOn (concreteIdeal t) univ`, both `= ∑ₑ‖c e‖²`
      via `pmNorm_cosetBandStateTwoExpSuperRAtMul_sq`).

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulFoldTwoBase
import FormalRV.Audit.GidneyEkera2021.Modexp.MulFold.EHMulSuccess
import FormalRV.Audit.GidneyEkera2021.Deviation.Fold.EHFoldHybridAgreeOff
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHFoldTightConcrete

open scoped BigOperators
open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Shor.Approx (pmNorm)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Shor.GidneyInPlace.GatePerm (gateToPerm)
open FormalRV.Shor.GidneyInPlace.UCEvalBridge (uc_eval_eq_permState)
open FormalRV.Audit.GidneyEkera2021.EHMulInPlace (ehWindowInPlaceReducedAtMul)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceTwoCoset (jointWrapBad2)
open FormalRV.Audit.GidneyEkera2021.EHMulSuccess (pmNorm_cosetBandStateTwoExpSuperRAtMul_sq)
open FormalRV.Audit.GidneyEkera2021.EHMulPartialWindow (mulNumWin)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW mulResidueV)
open FormalRV.Audit.GidneyEkera2021.EHWindowInPlaceFoldAt (mulResidueV_lt)
open FormalRV.Audit.GidneyEkera2021.EHMulFoldTwoBase
open FormalRV.Audit.GidneyEkera2021.EHFoldHybridAgreeOff (physFold physFold_succ)

/-! ## §1. The concrete instances (section variables + noncomputable defs). -/

section Concrete

variable (wEmax wMmax bits N Le cm : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) (c : ℕ → ℂ)

/-- The pass gate at window `k` (no fold). -/
noncomputable def concretePass (k : Nat) : Gate :=
  ehWindowInPlaceReducedAtMul wEmax wMmax bits (gSchedule k) (ginvSchedule k) N w k

/-- The per-pass permutation on `Fin (2^dim)`, `dim := expTopIdxVMul wEmax wMmax bits Le`.  When the
    window-`k` fit conditions hold (`w k ≤ wEmax` and `prefixW w k + w k ≤ Le`) it is the `.symm` of the
    gate's classical permutation, so that `permState (concretePerms k) = uc_eval(concretePass k)·`
    (via `uc_eval_eq_permState`); off-window (guard false) it is the identity. -/
noncomputable def concretePerms (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)
    (k : Nat) : Equiv.Perm (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) :=
  if h : w k ≤ wEmax ∧ prefixW w k + w k ≤ Le then
    (gateToPerm (concretePass wEmax wMmax bits N w gSchedule ginvSchedule k)
      (expTopIdxVMul wEmax wMmax bits Le)
      (ehWindowInPlaceReducedAtMul_wellTyped wEmax wMmax bits (gSchedule k) (ginvSchedule k) N Le
        (expTopIdxVMul wEmax wMmax bits Le) w k hwEM hb1 h.1 h.2 hwMmax
        (by have hspan : cuccaroAdder.span bits = 2 * bits + 1 := rfl
            rw [expTopIdxVMul, hspan]))).symm
  else 1

/-- The ideal exp-superposition residue trajectory after `k` passes. -/
noncomputable def concreteIdeal (k : Nat) :
    Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) (Fin 1) ℂ :=
  foldIdealStateAtMul wEmax wMmax bits Le N cm w gSchedule c k

/-- The k-INDEPENDENT accumulated wrap set: the union over exponent branches `e` of the joint wrap set,
    embedded into the footprint by `bandEmbed2AtMul`. -/
noncomputable def concreteBad : Finset (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) :=
  (Finset.range (2 ^ Le)).biUnion (fun e =>
    (jointWrapBad2 bits N cm (mulNumWin bits wMmax)).image (bandEmbed2AtMul wEmax wMmax bits Le e))

/-- The per-pass deviation budget `cε`. -/
noncomputable def concreteCε : ℝ :=
  (∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e)) * (2 * (mulNumWin bits wMmax : ℝ) / 2 ^ cm)

end Concrete

/-! ## §2. GLUE #1 — the fold identity (the load-bearing one). -/

section Glue1

variable (wEmax wMmax bits N Le cm : Nat) (w gSchedule ginvSchedule : ℕ → ℕ) (c : ℕ → ℂ)
variable (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)

/-- **★ Per-pass permutation action = pass `uc_eval`, under the window-fit guard.**  When the window-`k`
    fit conditions hold, `permState (concretePerms k) s = uc_eval(toUCom dim (concretePass k))·s` — the
    bridge `uc_eval_eq_permState` (permState of `(gateToPerm …).symm` is the gate action). -/
theorem permState_concretePerms_eq_uc_eval
    (s : Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) (Fin 1) ℂ) (k : Nat)
    (hk1 : w k ≤ wEmax) (hk2 : prefixW w k + w k ≤ Le) :
    permState (concretePerms wEmax wMmax bits N Le w gSchedule ginvSchedule hwEM hb1 hwMmax k) s
      = uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
          (concretePass wEmax wMmax bits N w gSchedule ginvSchedule k)) * s := by
  unfold concretePerms
  rw [dif_pos ⟨hk1, hk2⟩]
  rw [uc_eval_eq_permState]

/-- **★★★ GLUE #1 — the fold identity.**  The physical `uc_eval` of the literal folded gate acting on
    the initial ideal state IS `physFold concretePerms t (concreteIdeal 0)`.  Proved by induction on the
    number of passes, using `ehWindowInPlaceReducedFoldAtMul_uc_eval_succ` (right-to-left `Gate.seq`
    orientation) and `permState_concretePerms_eq_uc_eval` at each `k < t` (the guard holds from
    `hwk`/`hkfit`).  The base case `t = 0` is `fold 0 = Gate.I` ⇒ `uc_eval = 1`. -/
theorem uc_eval_fold_eq_physFold (t : Nat)
    (hwk : ∀ k, k < t → w k ≤ wEmax) (hkfit : ∀ k, k < t → prefixW w k + w k ≤ Le) :
    uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
        (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N t w gSchedule ginvSchedule))
      * concreteIdeal wEmax wMmax bits N Le cm w gSchedule c 0
      = physFold (concretePerms wEmax wMmax bits N Le w gSchedule ginvSchedule hwEM hb1 hwMmax) t
          (concreteIdeal wEmax wMmax bits N Le cm w gSchedule c 0) := by
  induction t with
  | zero =>
      show uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
          (ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N 0 w gSchedule ginvSchedule))
        * concreteIdeal wEmax wMmax bits N Le cm w gSchedule c 0
          = concreteIdeal wEmax wMmax bits N Le cm w gSchedule c 0
      rw [show ehWindowInPlaceReducedFoldAtMul wEmax wMmax bits N 0 w gSchedule ginvSchedule = Gate.I from rfl,
        Gate.toUCom_I, uc_eval_ID_eq_one (by unfold expTopIdxVMul; omega), Matrix.one_mul]
  | succ n ih =>
      have IH := ih (fun k hk => hwk k (Nat.lt_succ_of_lt hk))
        (fun k hk => hkfit k (Nat.lt_succ_of_lt hk))
      rw [ehWindowInPlaceReducedFoldAtMul_uc_eval_succ, IH, physFold_succ,
        permState_concretePerms_eq_uc_eval wEmax wMmax bits N Le w gSchedule ginvSchedule hwEM hb1 hwMmax
          _ n (hwk n (Nat.lt_succ_self n)) (hkfit n (Nat.lt_succ_self n))]
      rfl

end Glue1

/-! ## §3. GLUE #4 — the ideal-norm residue-invariance. -/

section Glue4

variable (wEmax wMmax bits N Le cm : Nat) (w gSchedule : ℕ → ℕ) (c : ℕ → ℂ)

/-- Total Born weight of the exp-superposition = `pmNorm² = ∑ₑ‖c e‖²` (residue-independent). -/
theorem bornWeightOn_concreteIdeal_univ (t : Nat) (hN : 0 < N) (hN1 : 1 < N)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits) :
    bornWeightOn (concreteIdeal wEmax wMmax bits N Le cm w gSchedule c t) Finset.univ
      = ∑ e ∈ Finset.range (2 ^ Le), Complex.normSq (c e) := by
  have hfit : ∀ ee, mulResidueV w gSchedule N ee t + (2 ^ cm - 1) * N < 2 ^ bits := fun ee => by
    have := mulResidueV_lt w gSchedule N ee t hN1; omega
  have hsq := pmNorm_cosetBandStateTwoExpSuperRAtMul_sq wEmax wMmax bits Le N cm
    (fun e => mulResidueV w gSchedule N e t) c hN hfit
  rw [← hsq]
  unfold bornWeightOn pmNorm concreteIdeal foldIdealStateAtMul
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _))]

/-- **★★★ GLUE #4 — ideal-norm residue-invariance.**  `bornWeightOn (concreteIdeal 0) univ =
    bornWeightOn (concreteIdeal t) univ` — both equal `∑ₑ‖c e‖²`, the coset-band norm being
    residue-independent (`pmNorm_cosetBandStateTwoExpSuperRAtMul_sq`).  This discharges the
    `hnorm_ideal` obligation of `foldTight_pmDist_le_of_framePreserved`. -/
theorem concreteIdeal_norm_invariant (t : Nat) (hN : 0 < N) (hN1 : 1 < N)
    (hbudget : N + (2 ^ cm - 1) * N + mulNumWin bits wMmax * N ≤ 2 ^ bits) :
    bornWeightOn (concreteIdeal wEmax wMmax bits N Le cm w gSchedule c 0) Finset.univ
      = bornWeightOn (concreteIdeal wEmax wMmax bits N Le cm w gSchedule c t) Finset.univ := by
  rw [bornWeightOn_concreteIdeal_univ wEmax wMmax bits N Le cm w gSchedule c 0 hN hN1 hbudget,
    bornWeightOn_concreteIdeal_univ wEmax wMmax bits N Le cm w gSchedule c t hN hN1 hbudget]

end Glue4

/-! ## §4. Verification. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightConcrete.permState_concretePerms_eq_uc_eval
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightConcrete.uc_eval_fold_eq_physFold
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightConcrete.bornWeightOn_concreteIdeal_univ
#verify_clean FormalRV.Audit.GidneyEkera2021.EHFoldTightConcrete.concreteIdeal_norm_invariant

end FormalRV.Audit.GidneyEkera2021.EHFoldTightConcrete
