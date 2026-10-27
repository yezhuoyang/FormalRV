import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareCompareSweep
import FormalRV.QParamSpec.Basis.RecordStateValidity

/-!
# The adder's AND-NOT release is not the comparator's inverse

This module shows that the adder's AND-NOT release is not the inverse of the comparator's AND computation:
the measured-release pair rule exposes a residual record-dependent phase (`andnPhase`, `andn_phase_pair`,
`andn_on_and`). It defines the legacy command (`legacyCommand`, `legacy_lower`), proves that after
forgetting the records it loses the pair (`legacy_loses_pair`), and gives an explicit counterexample input
whose output differs (`output_differs`, `legacy_counterex`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareCompareRelease

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare
open FormalRV.Shor.ProgramAdapters.CircPairRail
open PPRelease (lamCZ)
open FormalRV.Examples.MeasAdder
open HoareCompareSweep

noncomputable def andnPhase (dim a b : Nat) : BaseCom dim :=
  .useq (.embedU (BaseUCom.X b))
    (.useq (.embedU (BaseUCom.controlled_Rz a b lamCZ)) (.embedU (BaseUCom.X b)))

def sign (f : Nat → Bool) (a b : Nat) : ℂ := if f a && !f b then -1 else 1

theorem andn_phase_pair (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b)
    (f g : Nat → Bool) :
    c_eval (andnPhase dim a b) (outerOf dim f g) =
      (sign f a b * star (sign g a b)) • outerOf dim f g := by
  have hcz (u v : Nat → Bool) :
      c_eval (.embedU (BaseUCom.controlled_Rz a b lamCZ) : BaseCom dim) (outerOf dim u v) =
        ((if u a && u b then (-1 : ℂ) else 1) *
          star (if v a && v b then (-1 : ℂ) else 1)) • outerOf dim u v :=
    conj_outerOf_of_scaledBasisAction dim
      (uc_eval (FormalRV.QParamSpec.BasisCZ.czUCom dim a b))
      (fun h ↦ if h a && h b then (-1 : ℂ) else 1)
      (FormalRV.QParamSpec.BasisCZ.f_to_vec_cz dim a b ha hb hab) u v
  have undo (u : Nat → Bool) :
      update (update u b (!u b)) b (!(update u b (!u b) b)) = u := by
    funext q
    by_cases he : q = b <;> simp [update, he]
  change c_eval (.embedU (BaseUCom.X b))
    (c_eval (.embedU (BaseUCom.controlled_Rz a b lamCZ))
      (c_eval (.embedU (BaseUCom.X b)) (outerOf dim f g))) = _
  rw [embedU_X_pair dim b hb, one_smul, hcz, c_eval_smul,
    embedU_X_pair dim b hb, one_smul, undo, undo]
  simp only [sign, update_neq _ _ _ _ hab, update_eq]

/-- On an AND input, the adder release leaves a relative sign in the outcome-one branch.
It cancels only when the two coherent labels agree on the read bit. -/
theorem andn_on_and (dim a b q r : Nat)
    (ha : a < dim) (hb : b < dim) (hq : q < dim) (hr : r < dim)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q)
    (har : a ≠ r) (hbr : b ≠ r) (hqr : q ≠ r)
    (f g : Nat → Bool) (hfr : f r = false) (hgr : g r = false)
    (hfv : f q = (f a && f b)) (hgv : g q = (g a && g b)) :
    c_eval (relCom dim a b q r lamCZ) (outerOf dim f g) =
      (1 / 2 : ℂ) • outerOf dim (update (update f q false) r false)
        (update (update g q false) r false) +
      ((if f a = g a then (1 : ℂ) else -1) * (1 / 2)) •
        outerOf dim (update (update f q false) r true)
          (update (update g q false) r true) := by
  have h := phaseRelease_pair dim q r hq hr hqr (andnPhase dim a b)
    (fun f ↦ sign f a b) (andn_phase_pair dim a b ha hb hab) f g hfr hgr
  change c_eval (relCom dim a b q r lamCZ) (outerOf dim f g) = _ at h
  rw [h]
  simp only [sign, update_neq _ _ _ _ har, update_neq _ _ _ _ hbr,
    update_neq _ _ _ _ haq, update_neq _ _ _ _ hbq, hfv, hgv]
  cases f a <;> cases f b <;> cases g a <;> cases g b <;> norm_num

/-- Two clean two-bit operands: a is either zero or two, and b is zero.
The final two arguments describe the fresh record wires after the releases. -/
def witness (a r s : Bool) (q : Nat) : Bool :=
  if q = 3 then a else if q = 9 then r else if q = 10 then s else false

theorem witness_update (a r s : Bool) :
    update (witness a r s) 9 false = witness a false s ∧
    update (witness a r s) 9 true = witness a true s ∧
    update (witness a r s) 10 false = witness a r false ∧
    update (witness a r s) 10 true = witness a r true := by
  and_intros <;> funext q <;>
    by_cases h3 : q = 3 <;> by_cases h9 : q = 9 <;> by_cases h10 : q = 10 <;>
    simp_all [witness, update]

theorem witness_clear (a r s : Bool) (q : Nat) (hq : q ≠ 3 ∧ q ≠ 9 ∧ q ≠ 10) :
    update (witness a r s) q false = witness a r s := by
  have hz : witness a r s q = false := by simp [witness, hq.1, hq.2.1, hq.2.2]
  simpa only [hz] using FormalRV.Examples.MeasAdder.Spec.update_self (witness a r s) q

theorem cx_inert (dim c t : Nat) (hc : c < dim) (ht : t < dim) (hne : c ≠ t)
    (f g : Nat → Bool) (hf : f c = false) (hg : g c = false) :
    c_eval (.embedU (BaseUCom.CNOT c t) : BaseCom dim) (outerOf dim f g) = outerOf dim f g := by
  rw [embedU_CNOT_pair dim c t hc ht hne, one_smul]
  simp only [hf, hg, Bool.xor_false, FormalRV.Examples.MeasAdder.Spec.update_self]

theorem first_release_pair (a b r : Bool) :
    c_eval (maFirstRevComAt 11 0 10) (outerOf 11 (witness a r false) (witness b r false)) =
      (1 / 2 : ℂ) • outerOf 11 (witness a r false) (witness b r false) +
      (1 / 2 : ℂ) • outerOf 11 (witness a r true) (witness b r true) := by
  simp only [maFirstRevComAt, Nat.zero_add, pow_zero, div_one]
  change c_eval (relCom 11 0 1 2 10 lamCZ)
    (c_eval (.embedU (BaseUCom.CNOT 2 3))
      (c_eval (.embedU (BaseUCom.CNOT 2 4))
        (outerOf 11 (witness a r false) (witness b r false)))) = _
  rw [cx_inert 11 2 4 (by decide) (by decide) (by decide) _ _ rfl rfl,
    cx_inert 11 2 3 (by decide) (by decide) (by decide) _ _ rfl rfl,
    andn_on_and 11 0 1 2 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ rfl rfl rfl rfl]
  simp only [witness_clear _ _ _ 2 (by decide), witness_update]
  norm_num [witness]

theorem last_release_pair (a b : Bool) :
    c_eval (maLastRevComAt 11 0 1 9)
        (outerOf 11 (witness a false false) (witness b false false)) =
      (1 / 2 : ℂ) • outerOf 11 (witness a false false) (witness b false false) +
      ((if a = b then (1 : ℂ) else -1) * (1 / 2)) •
        outerOf 11 (witness a true false) (witness b true false) := by
  simp only [maLastRevComAt, Nat.zero_add, pow_zero, div_one]
  change c_eval (relCom 11 3 4 5 9 lamCZ)
    (c_eval (.embedU (BaseUCom.CNOT 2 5))
      (outerOf 11 (witness a false false) (witness b false false))) = _
  rw [cx_inert 11 2 5 (by decide) (by decide) (by decide) _ _ rfl rfl,
    andn_on_and 11 3 4 5 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ _ rfl rfl (by simp [witness]) (by simp [witness])]
  simp only [witness_clear _ _ _ 5 (by decide), witness_update]
  norm_num [witness]

noncomputable def legacyCommand : BaseCom 11 :=
  .useq (.useq (.useq .cskip (fpCell 11 0 0)) (glCell 11 0 1))
    (.useq (.embedU (BaseUCom.CNOT 5 8))
      (.useq (.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) 8))
        (.useq (.embedU (BaseUCom.CNOT 5 8)) (maRevCom 11 0 9))))

/-- The old parsed body, retained only as a regression witness. The pre-repair source
hash and checked binding are recorded in `tmp/comparator-before-repair.json`. -/
def legacyBody : Circ :=
  Circ.seq
            (Circ.call "gidneyForward" [.var "n"] MapExpr.idM)
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "n") (.lit 1))) (.lit 2))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 2)))
              (Circ.seq
                (Circ.Rz (GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 2)) (.lit 0))
                (Circ.seq
                  (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (GExpr.sub (.var "n") (.lit 1)))
                                      (.lit 2))
                           (GExpr.add (GExpr.mul (.lit 3) (.var "n")) (.lit 2)))
                  (Circ.call "gidneyMeasReverse" [.var "n", .var "cb"] MapExpr.idM))))

theorem legacy_lower :
    (FormalRV.QParam.elabAt ResourceProof.gGadgets [] 40 [("n", 2), ("cb", 9)]
      legacyBody).toBaseCom
        [] 11 [("n", 2), ("cb", 9)] 0 = some legacyCommand := by
  simp only [legacyCommand, fpCell, glCell, maRevCom, maLastRevComAt, maFirstRevComAt]
  rfl

theorem witness_forward (a r s : Bool) :
    FormalRV.Arithmetic.Gate.applyNat (HoareForwardSource.forwardGate 0) (witness a r s) =
      witness a r s := by
  funext q
  by_cases h3 : q = 3 <;> by_cases h9 : q = 9 <;> by_cases h10 : q = 10 <;>
    simp_all [HoareForwardSource.forwardGate, HoareForwardSource.propGate,
      HoareForwardSource.propCellGate, HoareForwardSource.firstGate,
      HoareForwardSource.lastGate, FormalRV.QParamSpec.BasisRail.ascGate,
      FormalRV.Arithmetic.Gate.applyNat, witness, update]

theorem legacy_pair (a b : Bool) :
    c_eval legacyCommand (outerOf 11 (witness a false false) (witness b false false)) =
      (1 / 4 : ℂ) •
        (outerOf 11 (witness a false false) (witness b false false) +
          outerOf 11 (witness a false true) (witness b false true)) +
      ((if a = b then (1 : ℂ) else -1) * (1 / 4)) •
        (outerOf 11 (witness a true false) (witness b true false) +
          outerOf 11 (witness a true true) (witness b true true)) := by
  have hforward := FormalRV.QParamSpec.SeqBasisWriter.gateCom_pair 11
    (HoareForwardSource.forwardGate 0) (HoareForwardSource.forward_geometry 11 0 (by decide)).1
    (witness a false false) (witness b false false)
  rw [HoareForwardSource.forward_command, witness_forward, witness_forward, one_smul] at hforward
  norm_num only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
    List.foldl_nil, Nat.zero_add] at hforward
  change c_eval (maRevCom 11 0 9)
    (c_eval (.embedU (BaseUCom.CNOT 5 8))
      (c_eval (.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) 8))
        (c_eval (.embedU (BaseUCom.CNOT 5 8))
          (c_eval _ (outerOf 11 (witness a false false) (witness b false false)))))) = _
  rw [hforward, cx_inert 11 5 8 (by decide) (by decide) (by decide) _ _ rfl rfl,
    embedU_Rz_pair 11 8 (by decide)]
  simp only [witness, show (8 : Nat) ≠ 3 by decide, show (8 : Nat) ≠ 9 by decide,
    show (8 : Nat) ≠ 10 by decide, if_false, rzPhase, Bool.false_eq_true,
    star_one, mul_one, one_smul]
  rw [cx_inert 11 5 8 (by decide) (by decide) (by decide) _ _ rfl rfl]
  change c_eval (maFirstRevComAt 11 0 10)
    (c_eval (maLastRevComAt 11 0 1 9)
      (outerOf 11 (witness a false false) (witness b false false))) = _
  rw [last_release_pair, c_eval_add, c_eval_smul, c_eval_smul,
    first_release_pair, first_release_pair]
  simp only [smul_add, smul_smul]
  module

noncomputable def forgetRecords : BaseCom 11 :=
  .useq (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell 11 9)
    (FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell 11 10)

theorem forget_pair (a b r s : Bool) :
    c_eval forgetRecords (outerOf 11 (witness a r s) (witness b r s)) =
      outerOf 11 (witness a false false) (witness b false false) := by
  change c_eval _ (c_eval _ (outerOf 11 (witness a r s) (witness b r s))) = _
  rw [resetCell_pair 11 9 (by decide)]
  simp only [show witness a r s 9 = r from rfl, show witness b r s 9 = r from rfl,
    if_true, one_smul]
  rw [(witness_update a r s).1, (witness_update b r s).1,
    resetCell_pair 11 10 (by decide)]
  simp only [show witness a false s 10 = s from rfl, show witness b false s 10 = s from rfl,
    if_true, one_smul]
  rw [(witness_update a false s).2.2.1, (witness_update b false s).2.2.1]

/-- The actual two-bit comparator destroys the off-diagonal between (a,b)=(0,0) and (2,0).
Both intended carry phases are positive, and all data/record layout conditions hold. -/
theorem legacy_loses_pair :
    c_eval forgetRecords (c_eval legacyCommand
      (outerOf 11 (witness false false false) (witness true false false))) = 0 := by
  rw [legacy_pair]
  simp only [Bool.false_eq_true, if_false, neg_mul, one_mul,
    c_eval_add, c_eval_smul, forget_pair]
  module

theorem legacy_data_pair (a b : Bool) :
    c_eval forgetRecords (c_eval legacyCommand
      (outerOf 11 (witness a false false) (witness b false false))) =
      if a = b then outerOf 11 (witness a false false) (witness b false false) else 0 := by
  rw [legacy_pair]
  simp only [c_eval_add, c_eval_smul, forget_pair]
  split <;> module

noncomputable def inputKet : Matrix (Fin (2 ^ 11)) (Fin 1) ℂ :=
  (3 / 5 : ℂ) • f_to_vec 11 (witness false false false) +
    (4 / 5 : ℂ) • f_to_vec 11 (witness true false false)

noncomputable def input : DensityMat 11 := inputKet * inputKet.conjTranspose

theorem witness_vectors :
    f_to_vec 11 (witness false false false) = basis_vector 2048 0 ∧
    f_to_vec 11 (witness true false false) = basis_vector 2048 128 := by
  constructor <;> rfl

theorem input_physical : ValidState input := by
  apply FormalRV.QParamSpec.BasisRecordStateValidity.pure_validState
  have norm_entry (i : Fin (2 ^ 11)) : Complex.normSq (inputKet i 0) =
      (if i = 0 then (9 / 25 : ℝ) else 0) + (if i = 128 then (16 / 25 : ℝ) else 0) := by
    rw [inputKet, witness_vectors.1, witness_vectors.2]
    by_cases h0 : i = 0
    · subst i
      norm_num [Matrix.add_apply, Matrix.smul_apply, basis_vector, Complex.normSq_apply]
      decide
    by_cases h1 : i = 128
    · subst i
      norm_num [Matrix.add_apply, Matrix.smul_apply, basis_vector, Complex.normSq_apply]
      exact h0
    have hv0 : i.val ≠ 0 := by intro he; exact h0 (Fin.ext he)
    have hv1 : i.val ≠ 128 := by intro he; exact h1 (Fin.ext he)
    norm_num [Matrix.add_apply, Matrix.smul_apply, basis_vector, Complex.normSq_apply,
      h0, h1, hv0, hv1]
  simp_rw [norm_entry]
  norm_num [Finset.sum_add_distrib]

theorem input_expand : input =
    (9 / 25 : ℂ) • outerOf 11 (witness false false false) (witness false false false) +
    (12 / 25 : ℂ) • outerOf 11 (witness false false false) (witness true false false) +
    (12 / 25 : ℂ) • outerOf 11 (witness true false false) (witness false false false) +
    (16 / 25 : ℂ) • outerOf 11 (witness true false false) (witness true false false) := by
  simp only [input, inputKet, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  norm_num [outerOf]
  module

theorem output_after_forget : c_eval forgetRecords (c_eval legacyCommand input) =
    (9 / 25 : ℂ) • outerOf 11 (witness false false false) (witness false false false) +
    (16 / 25 : ℂ) • outerOf 11 (witness true false false) (witness true false false) := by
  rw [input_expand]
  simp only [c_eval_add, c_eval_smul, legacy_data_pair, Bool.false_eq_true, Bool.true_eq_false,
    if_true, if_false, smul_zero, add_zero]

theorem output_differs : c_eval forgetRecords (c_eval legacyCommand input) ≠ input := by
  intro he
  have hentry := congrArg (fun ρ : DensityMat 11 ↦ ρ 0 128) he
  rw [output_after_forget, input, inputKet] at hentry
  simp only [outerOf, witness_vectors.1, witness_vectors.2] at hentry
  norm_num [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, basis_vector] at hentry

/-- A normalized input at n=2, cb=9, dim=11 loses coherence in the pre-repair circuit.
The two supported operand pairs both have zero carry and satisfy fresh separated allocation. -/
theorem legacy_counterexample :
    (2 ≤ (2 : Nat) ∧ 3 * 2 + 3 ≤ (9 : Nat) ∧ 9 + 2 ≤ (11 : Nat)) ∧
      ValidState input ∧ ∃ C : BaseCom 11,
        (FormalRV.QParam.elabAt ResourceProof.gGadgets [] 40 [("n", 2), ("cb", 9)]
          legacyBody).toBaseCom
            [] 11 [("n", 2), ("cb", 9)] 0 = some C ∧
        c_eval forgetRecords (c_eval C input) ≠ input :=
  ⟨by decide, input_physical, legacyCommand, legacy_lower, output_differs⟩

noncomputable def correctedCommand : BaseCom 11 :=
  .useq (.useq (.useq .cskip (fpCell 11 0 0)) (glCell 11 0 1))
    (.useq (.embedU (BaseUCom.CNOT 5 8))
      (.useq (.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) 8))
        (.useq (.embedU (BaseUCom.CNOT 5 8))
          (.useq (.useq .cskip (compareCell 11 0 2 9 0)) (compareCell 11 0 2 9 1)))))

theorem corrected_source_lower :
    (FormalRV.QParam.elabAt ResourceProof.gGadgets [] 40 [("n", 2), ("cb", 9)]
      (.call "gidneyCompare" [.var "n", .var "cb"] .idM)).toBaseCom
        [] 11 [("n", 2), ("cb", 9)] 0 = some correctedCommand := by
  simp only [correctedCommand, compareCell, PPRelease.relCell, fpCell, glCell]
  rfl

theorem corrected_first_pair (a b r : Bool) :
    c_eval (compareCell 11 0 2 9 1) (outerOf 11 (witness a r false) (witness b r false)) =
      (1 / 2 : ℂ) • outerOf 11 (witness a r false) (witness b r false) +
      (1 / 2 : ℂ) • outerOf 11 (witness a r true) (witness b r true) := by
  simp only [compareCell, pow_zero, div_one]
  change c_eval (PPRelease.relCell 11 0 1 2 10 lamCZ)
    (c_eval (.embedU (BaseUCom.CNOT 2 3))
      (c_eval (.embedU (BaseUCom.CNOT 2 4))
        (outerOf 11 (witness a r false) (witness b r false)))) = _
  rw [cx_inert 11 2 4 (by decide) (by decide) (by decide) _ _ rfl rfl,
    cx_inert 11 2 3 (by decide) (by decide) (by decide) _ _ rfl rfl,
    FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh.release_cell_pair 11 0 1 2 10
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ rfl rfl rfl rfl]
  simp only [witness_clear _ _ _ 2 (by decide), witness_update]

theorem corrected_last_pair (a b : Bool) :
    c_eval (compareCell 11 0 2 9 0)
        (outerOf 11 (witness a false false) (witness b false false)) =
      (1 / 2 : ℂ) • outerOf 11 (witness a false false) (witness b false false) +
      (1 / 2 : ℂ) • outerOf 11 (witness a true false) (witness b true false) := by
  simp only [compareCell, pow_zero, div_one]
  change c_eval (PPRelease.relCell 11 3 4 5 9 lamCZ)
    (c_eval (.embedU (BaseUCom.CNOT 2 5))
      (outerOf 11 (witness a false false) (witness b false false))) = _
  rw [cx_inert 11 2 5 (by decide) (by decide) (by decide) _ _ rfl rfl,
    FormalRV.Audit.GidneyEkera2021.HoarePPReleaseCoh.release_cell_pair 11 3 4 5 9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) _ _ rfl rfl
      (by simp [witness]) (by simp [witness])]
  simp only [witness_clear _ _ _ 5 (by decide), witness_update]

theorem corrected_pair (a b : Bool) :
    c_eval correctedCommand (outerOf 11 (witness a false false) (witness b false false)) =
      (1 / 4 : ℂ) •
        (outerOf 11 (witness a false false) (witness b false false) +
          outerOf 11 (witness a false true) (witness b false true) +
          outerOf 11 (witness a true false) (witness b true false) +
          outerOf 11 (witness a true true) (witness b true true)) := by
  have hforward := FormalRV.QParamSpec.SeqBasisWriter.gateCom_pair 11
    (HoareForwardSource.forwardGate 0) (HoareForwardSource.forward_geometry 11 0 (by decide)).1
    (witness a false false) (witness b false false)
  rw [HoareForwardSource.forward_command, witness_forward, witness_forward, one_smul] at hforward
  norm_num only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
    List.foldl_nil, Nat.zero_add] at hforward
  change c_eval (compareCell 11 0 2 9 1) (c_eval (compareCell 11 0 2 9 0)
    (c_eval (.embedU (BaseUCom.CNOT 5 8))
      (c_eval (.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) 8))
        (c_eval (.embedU (BaseUCom.CNOT 5 8))
          (c_eval _ (outerOf 11 (witness a false false) (witness b false false))))))) = _
  rw [hforward, cx_inert 11 5 8 (by decide) (by decide) (by decide) _ _ rfl rfl,
    embedU_Rz_pair 11 8 (by decide)]
  simp only [witness, show (8 : Nat) ≠ 3 by decide, show (8 : Nat) ≠ 9 by decide,
    show (8 : Nat) ≠ 10 by decide, if_false, rzPhase, Bool.false_eq_true,
    star_one, mul_one, one_smul]
  rw [cx_inert 11 5 8 (by decide) (by decide) (by decide) _ _ rfl rfl,
    corrected_last_pair, c_eval_add, c_eval_smul, c_eval_smul,
    corrected_first_pair, corrected_first_pair]
  simp only [smul_add, smul_smul]
  module

theorem corrected_data_pair (a b : Bool) :
    c_eval forgetRecords (c_eval correctedCommand
      (outerOf 11 (witness a false false) (witness b false false))) =
        outerOf 11 (witness a false false) (witness b false false) := by
  rw [corrected_pair]
  simp only [c_eval_add, c_eval_smul, forget_pair, smul_add]
  module

theorem corrected_preserves_input :
    c_eval forgetRecords (c_eval correctedCommand input) = input := by
  rw [input_expand]
  simp only [c_eval_add, c_eval_smul, corrected_data_pair]

/-- The actual repaired source preserves the same normalized input that refutes the old body. -/
theorem corrected_source_regression : ValidState input ∧ ∃ C : BaseCom 11,
    (FormalRV.QParam.elabAt ResourceProof.gGadgets [] 40 [("n", 2), ("cb", 9)]
      (.call "gidneyCompare" [.var "n", .var "cb"] .idM)).toBaseCom
        [] 11 [("n", 2), ("cb", 9)] 0 = some C ∧
      c_eval forgetRecords (c_eval C input) = input :=
  ⟨input_physical, correctedCommand, corrected_source_lower, corrected_preserves_input⟩

#verify_clean andn_phase_pair
#verify_clean andn_on_and
#verify_clean witness_update
#verify_clean witness_clear
#verify_clean cx_inert
#verify_clean first_release_pair
#verify_clean last_release_pair
#verify_clean legacy_lower
#verify_clean witness_forward
#verify_clean legacy_pair
#verify_clean forget_pair
#verify_clean legacy_loses_pair
#verify_clean input_physical
#verify_clean input_expand
#verify_clean output_after_forget
#verify_clean output_differs
#verify_clean legacy_counterexample
#verify_clean corrected_source_lower
#verify_clean corrected_first_pair
#verify_clean corrected_last_pair
#verify_clean corrected_pair
#verify_clean corrected_data_pair
#verify_clean corrected_preserves_input
#verify_clean corrected_source_regression

end FormalRV.Audit.Gidney2025.HoareCompareRelease
