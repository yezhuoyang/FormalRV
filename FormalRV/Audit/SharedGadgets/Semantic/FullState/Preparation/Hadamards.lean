import FormalRV.Audit.Semantic.Shared.FullState.Top.Amplitudes
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Arithmetic.MulFromLow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract

/-!
# Full-state row of the `hadamards` leaf: the part that reads no program

The declarations of `FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.Hadamards` that
read no program: `fullKet2Body`, `fullKet2_toVec`, `fullKet2_wires`, `had_pairAction`, `hadBinds`.
Beverland2022, CainXu2026, GidneyEkera2021, Jacinto2026 and Zhou2025 use them.
`FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.Hadamards` keeps the rows that read
`GE2021.prog`.
-/

set_option autoImplicit false

/-! ## The `hadamards` leaf under its full-state row: a uniform superposition output

`Σ z α(z)|setReg(z, base, n, 0)⟩ ↦ Σ z Σ e<2^n (α(z)/√2^n)|setReg(z, base, n, e)⟩`. The output
column is a double sum, read by `fullKet2_toVec`; the leaf's action is the band matrix on a clear
band. -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Audit.Shared.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParamSpec.DefCongr (evalF_defEnv_congr)
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-! ### Double-sum columns -/

/-- the inner column `Σ v < 2^N . A * |E⟩_q[0, dim)` -/
def fullKet2Body (v : String) (N A E : SExpr) : Ket :=
  .sum v ((SExpr.lit 2).pow N) (.smul A (.w (.ketE E (.range .q (.lit 0) (.var "dim")))))

theorem fullKet2_toVec (de : DefEnv) (fuel dim : Nat) (c : Ctx) (v : String) (N A E : SExpr)
    (m : Nat) (s : ℂ) (e : Nat → Nat → Nat) (hvd : v ≠ "dim")
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hN : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) N = (m : ℂ))
    (hA : ∀ z j : Nat, SExpr.evalF de fuel ((c.withVar "z" (z : ℂ)).withVar v (j : ℂ)) A =
      c.lookupAmp "α" z * s)
    (hE : ∀ z j : Nat, SExpr.evalF de fuel ((c.withVar "z" (z : ℂ)).withVar v (j : ℂ)) E =
      (e z j : ℂ)) :
    Ket.toVec de fuel c dim (.sum "z" ((SExpr.lit 2).pow (.var "dim")) (fullKet2Body v N A E)) =
      ∑ z ∈ Finset.range (2 ^ dim),
        c.lookupAmp "α" z • (s • ∑ j ∈ Finset.range (2 ^ m), word dim (e z j)) := by
  rw [FormalRV.QParamSpec.Hoare.FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ (2 ^ dim)
    (valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hd))]
  apply Finset.sum_congr rfl
  intro z _
  rw [fullKet2Body, FormalRV.QParamSpec.Hoare.FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ (2 ^ m)
      (valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _) (hN z)),
    Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [toVec_smul, hA z j, smul_smul, toVec_of_isBasis de fuel _ dim _ rfl]
  congr 1
  apply f_to_vec_congr
  intro q hq
  have hd' : ((c.withVar "z" (z : ℂ)).withVar v (j : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ hvd, lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  rw [FormalRV.Audit.Shared.HoareLookupAddWriters.rangeValue_at de fuel _ E
    (.lit 0) (.var "dim") (e z j) 0 dim q _ (hE z j) (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hd'), ite_eq_left (by omega), Nat.sub_zero]

theorem fullKet2_wires (de : DefEnv) (fuel dim : Nat) (c : Ctx) (v : String) (N A E : SExpr)
    (m : Nat) (hvd : v ≠ "dim") (hd : c.lookupVar "dim" = (dim : ℂ))
    (hN : SExpr.evalF de fuel (c.withVar "z" (0 : ℂ)) N = (m : ℂ)) :
    restWires dim
      (Ket.wires de fuel c (.sum "z" ((SExpr.lit 2).pow (.var "dim")) (fullKet2Body v N A E))) =
      [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
  apply hq.2
  have hd' : ((c.withVar "z" (0 : ℂ)).withVar v (0 : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ hvd, lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  have hb := valN_pow de fuel c (.lit 2) (.var "dim") 2 dim (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hd)
  have hb2 := valN_pow de fuel (c.withVar "z" (0 : ℂ)) (.lit 2) N 2 m (evalF_lit_any _ _ _ _) hN
  simp only [fullKet2Body, Ket.wires, List.mem_flatMap]
  refine ⟨(0 : ℂ), ?_, (0 : ℂ), ?_, ?_⟩
  · simp only [valN_toN hb, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · simp only [valN_toN hb2, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · simp only [Writer.wires, wires_range_q de fuel _ _ _ 0 dim (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hd'), Nat.sub_zero, strideWires, List.mem_map, List.mem_range]
    exact ⟨q, hq.1, by simp⟩

/-! ### The band on a clear background -/

theorem bandOverW_setRegN (w base x : Nat) : ∀ n,
    FormalRV.QParam.Ex1W.bandOverW (Nat.testBit w) (fun i ↦ base + i) n x =
      Nat.testBit (setRegN w base n x) := by
  intro n
  induction n with
  | zero =>
    funext q
    rw [FormalRV.QParam.Ex1W.bandOverW_zero, testBit_setRegN,
      ite_eq_right (show ¬(base ≤ q ∧ q < base + 0) by omega)]
  | succ n ih =>
    funext q
    rw [FormalRV.QParam.Ex1W.bandOverW_succ, ih]
    by_cases hq : q = base + n
    · subst hq
      rw [FormalRV.Core.update_eq, testBit_setRegN,
        ite_eq_left (show base ≤ base + n ∧ base + n < base + (n + 1) by omega),
        Nat.add_sub_cancel_left]
    · rw [FormalRV.Core.update_neq _ _ _ _ hq, testBit_setRegN, testBit_setRegN]
      split_ifs <;> first | rfl | (exfalso; omega)

/-- The leaf's own band: every clear-band word goes to the uniform superposition over the band. -/
theorem had_pairAction (dim base n : Nat) (hfit : base + n ≤ dim) :
    PairAction (FormalRV.QParam.Ex1.hBandCom dim base n) (fun z ↦ setRegN z base n 0)
      (fun z ↦ hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z base n x)) := by
  have hvec : ∀ z, FormalRV.QParam.Ex1.bandMat dim base n * word dim (setRegN z base n 0) =
      hadS n • ∑ x ∈ Finset.range (2 ^ n), word dim (setRegN z base n x) := by
    intro z
    rw [word, FormalRV.QParam.Ex1.bandMat_on_band_zero dim base _ n hfit (fun i hi ↦ by
      rw [testBit_setRegN, ite_eq_left (show base ≤ base + i ∧ base + i < base + n by omega)]
      exact Nat.zero_testBit _)]
    unfold hadS
    congr 1
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [bandOverW_setRegN, setRegN_setRegN_same]
    rfl
  intro z z' _ _
  rw [FormalRV.QParam.Ex1.c_eval_hBandCom, conj_pair, hvec, hvec]

/-! ### The row -/

abbrev hadBinds (dim base n : Nat) : List (String × Nat) :=
  [("dim", dim), ("base", base), ("n", n)]

end FormalRV.Audit.SharedGadgets.FullState
