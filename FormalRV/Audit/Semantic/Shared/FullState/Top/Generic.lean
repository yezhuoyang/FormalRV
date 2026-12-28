import FormalRV.Audit.Semantic.Shared.FullState.Core.WordContract

/-!
# Composition tools for the top-level program

A program statement calls a gadget with expressions and the identity map; the callee's row is stated
for its literal arguments (`call_args_any`). A row's action on a finite superposition of its
admitted words follows from its pair action (`PairAction.on_sum`, `MargAction.on_sum`). A row whose
per-word output superposes one band, with coefficients read from that band (`BandSup`, the inverse
QFT's shape), commutes with forgetting wires off the band (`forget_comm_bandSup`); this uses the row
alone.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Shared.WordContract

open scoped ComplexOrder
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open Matrix

/-- a call with the identity map elaborates as the call at its evaluated literal arguments -/
theorem call_args_any (genv : GadgetEnv) (g : String) (hg : ∃ d, GadgetEnv.find genv g = some d)
    (hr : isRev g = false) (F : Nat) (aenv : ArrEnv) (env : VarEnv)
    (args : List GExpr) (m : MapExpr) (hm : m.isId = true) (vals : List Nat)
    (h : args.map (fun e ↦ GExpr.eval env aenv e) = vals) :
    elabAt genv aenv (F + 1) env (Circ.call g args m) =
      elabAt genv aenv (F + 1) env (Circ.call g (vals.map GExpr.lit) MapExpr.idM) := by
  obtain ⟨d, hd⟩ := hg
  rw [FormalRV.QParam.elab_call_idM (h := hd) (hm := hm) (hr := hr),
    FormalRV.QParam.elab_call_idM (h := hd) (hm := rfl) (hr := hr)]
  have e1 : args.map (fun e ↦ GExpr.lit (GExpr.eval env aenv e)) = vals.map GExpr.lit := by
    rw [← h, List.map_map]; rfl
  have e2 : (vals.map GExpr.lit).map (fun e ↦ GExpr.lit (GExpr.eval env aenv e)) =
      vals.map GExpr.lit := by
    rw [List.map_map]; rfl
  rw [e1, e2]

/-- a row's pair action on a finite superposition of its admitted words -/
theorem PairAction.on_sum {dim : Nat} {C : BaseCom dim} {inp : Nat → Nat} {out : Nat → Vec dim}
    (hC : PairAction C inp out) {ι : Type} (S : Finset ι) (β : ι → ℂ) (u : ι → Nat)
    (hu : ∀ i ∈ S, u i < 2 ^ dim ∧ inp (u i) = u i) :
    c_eval C ((∑ i ∈ S, β i • word dim (u i)) * (∑ i ∈ S, β i • word dim (u i))ᴴ) =
      (∑ i ∈ S, β i • out (u i)) * (∑ i ∈ S, β i • out (u i))ᴴ := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, c_eval_finset_sum, c_eval_smul]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  congr 1
  have h := hC (u j) (u i) (hu j hj).1 (hu i hi).1
  rw [(hu i hi).2, (hu j hj).2] at h
  exact h

/-- a measuring row's retained state on a finite superposition of its admitted words -/
theorem MargAction.on_sum {dim : Nat} {C : BaseCom dim} {inp g : Nat → Nat} {R : List Nat}
    (hC : MargAction C inp R g) (hR : ∀ w ∈ R, w < dim) {ι : Type} (S : Finset ι)
    (β : ι → ℂ) (u : ι → Nat) (hu : ∀ i ∈ S, u i < 2 ^ dim ∧ inp (u i) = u i)
    (hgR : ∀ i ∈ S, ∀ w ∈ R, (g (u i)).testBit w = false) :
    forgetRest dim R (c_eval C ((∑ i ∈ S, β i • word dim (u i)) *
      (∑ i ∈ S, β i • word dim (u i))ᴴ)) =
      (∑ i ∈ S, β i • word dim (g (u i))) * (∑ i ∈ S, β i • word dim (g (u i)))ᴴ := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, c_eval_finset_sum, c_eval_smul,
    forgetRest_sum', forgetRest_smul]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  congr 1
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  congr 1
  have h := hC (u j) (u i) (hu j hj).1 (hu i hi).1
  rw [(hu i hi).2, (hu j hj).2] at h
  rw [h, forgetRest_word_pair_clean dim R hR (hgR j hj) (hgR i hi)]

/-- a per-word output superposing the band `[E, E+M)`, coefficients read from that band -/
noncomputable def BandSup (dim E M : Nat) (κ : Nat → Nat → ℂ) (z : Nat) : Vec dim :=
  ∑ v ∈ Finset.range (2 ^ M), κ (getRegN z E M) v • word dim (setRegN z E M v)

theorem clrN_setRegN_off (B : List Nat) (x E M v : Nat) (hB : ∀ w ∈ B, w < E ∨ E + M ≤ w) :
    clrN B (setRegN x E M v) = setRegN (clrN B x) E M v := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [testBit_clrN, testBit_setRegN, testBit_setRegN, testBit_clrN]
  by_cases hq : E ≤ q ∧ q < E + M
  · rw [ite_eq_left hq, ite_eq_left hq]
    split_ifs with h1
    · exact absurd (hB q h1) (by omega)
    · rfl
  · rw [ite_eq_right hq, ite_eq_right hq]

theorem getRegN_clrN_off (B : List Nat) (x E M : Nat) (hB : ∀ w ∈ B, w < E ∨ E + M ≤ w) :
    getRegN (clrN B x) E M = getRegN x E M := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_getRegN, testBit_getRegN, testBit_clrN]
  by_cases hi : i < M
  · split_ifs with h1
    · exact absurd (hB _ h1) (by omega)
    · rfl
  · simp [hi]

/-- **Forgetting off-band wires commutes with a band-superposition row.** The row's pair
action on every word, and nothing about its command, is used. -/
theorem forget_comm_bandSup {dim E M : Nat} {C : BaseCom dim} (κ : Nat → Nat → ℂ)
    (hC : PairAction C id (BandSup dim E M κ)) (B : List Nat) (hB : ∀ w ∈ B, w < dim)
    (hBE : ∀ w ∈ B, w < E ∨ E + M ≤ w) (ρ : DensityMat dim) :
    forgetRest dim B (c_eval C ρ) = c_eval C (forgetRest dim B ρ) := by
  have hagree : ∀ x x' v v' : Nat,
      (∀ w ∈ B, (setRegN x E M v).testBit w = (setRegN x' E M v').testBit w) ↔
        (∀ w ∈ B, x.testBit w = x'.testBit w) := by
    intro x x' v v'
    have hoff : ∀ y u, ∀ w ∈ B, (setRegN y E M u).testBit w = y.testBit w := fun y u w hw ↦ by
      rw [testBit_setRegN, ite_eq_right (by have := hBE w hw; omega)]
    constructor
    · intro h w hw; rw [← hoff x v w hw, ← hoff x' v' w hw]; exact h w hw
    · intro h w hw; rw [hoff x v w hw, hoff x' v' w hw]; exact h w hw
  have hpair : ∀ x x', x < 2 ^ dim → x' < 2 ^ dim →
      forgetRest dim B (c_eval C (word dim x * (word dim x')ᴴ)) =
        c_eval C (forgetRest dim B (word dim x * (word dim x')ᴴ)) := by
    intro x x' hx hx'
    have hc := hC (clrN B x) (clrN B x') (clrN_lt B hx) (clrN_lt B hx')
    have h := hC x x' hx hx'
    simp only [id] at h hc
    rw [forgetRest_word_pair dim B hB x x', c_eval_smul, hc, h]
    simp only [BandSup, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, forgetRest_sum', forgetRest_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl (fun v _ ↦ Finset.sum_congr rfl (fun v' _ ↦ ?_))
    rw [forgetRest_word_pair dim B hB, clrN_setRegN_off B x E M _ hBE,
      clrN_setRegN_off B x' E M _ hBE]
    simp only [hagree, getRegN_clrN_off B _ E M hBE, smul_smul]
    congr 1
    ring
  rw [expand_outerOf dim ρ]
  simp only [c_eval_finset_sum, c_eval_smul, forgetRest_sum', forgetRest_smul]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  rw [outer_label_word]
  congr 1
  exact hpair _ _ (bitWord_lt _ dim) (bitWord_lt _ dim)

end FormalRV.Audit.Shared.WordContract

#verify_clean FormalRV.Audit.Shared.WordContract.call_args_any
#verify_clean FormalRV.Audit.Shared.WordContract.PairAction.on_sum
#verify_clean FormalRV.Audit.Shared.WordContract.MargAction.on_sum
#verify_clean FormalRV.Audit.Shared.WordContract.forget_comm_bandSup
