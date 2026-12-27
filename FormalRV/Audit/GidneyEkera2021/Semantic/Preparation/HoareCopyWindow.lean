import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.CopyWindow
import FormalRV.QParamSpec.Hoare.Frame.UnitaryFrame
import FormalRV.Examples.Lookup.SegCohGeneric
import FormalRV.Core.PadAction.CCXToffoliComplete
import FormalRV.QParamSpec.Basis.Arithmetic.MulConstBasis
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure

/-!
# Address copies preserve input coherences

This module proves that address copies preserve arbitrary input coherences at every window width, reusing
the cascade action, the canonical loop rule and record covariance. The cascade carries every off-diagonal
pair and finite superposition (`cascade_pair`, `cascade_superposition`), copying twice restores the
original address (`cascade_twice`), updates of other registers commute with copying
(`cascade_update_disjoint`, `cascade_update_sandwich`), earlier measured records pass through
(`cascade_record_cov`, `cascade_superposition_mix`), and the parsed copy-window call lowers to the same
stride-one cascade (`parsed_window_lower`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareCopyWindow

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParam
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame (satCells)
open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.QParamSpec.Basis
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open Matrix
open FormalRV.QParamSpec.BasisMulConst
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail

/-- The maintained cascade action carries every off-diagonal pair through the canonical loop rule. -/
theorem cascade_pair (dim src tgt w : Nat)
    (hs : src + w ≤ dim) (ht : tgt + w ≤ dim)
    (hne : ∀ i, i < w → src + i ≠ tgt + i) (f g : Nat → Bool) :
    c_eval (cascCom dim src tgt w) (outerOf dim f g) =
      outerOf dim (cascFold src tgt w f) (cascFold src tgt w g) := by
  apply Triple.range (fun i ↦ Com.embedU (BaseUCom.CNOT (src + i) (tgt + i)))
    (fun n ρ ↦ ρ = outerOf dim (cascFold src tgt n f) (cascFold src tgt n g)) w ?_ _ rfl
  intro i hi
  apply Triple.exactState
  rw [cascFold_succ, cascFold_succ]
  simpa only [one_smul] using!
    embedU_CNOT_pair dim (src + i) (tgt + i) (by omega) (by omega) (hne i hi) _ _

theorem cascade_superposition {ι : Type} (dim src tgt w : Nat)
    (hs : src + w ≤ dim) (ht : tgt + w ≤ dim)
    (hne : ∀ i, i < w → src + i ≠ tgt + i)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) :
    c_eval (cascCom dim src tgt w) (superOf dim S α F) =
      superOf dim S α (fun x ↦ cascFold src tgt w (F x)) := by
  classical
  simp only [superOf, c_eval_finset_sum, c_eval_smul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [cascade_pair dim src tgt w hs ht hne]

/-- Copying twice restores an arbitrary original address, using the existing cascade bit lemmas. -/
theorem cascade_twice (src tgt w : Nat)
    (hdisj : ∀ i j, i < w → j < w → src + i ≠ tgt + j) (f : Nat → Bool) :
    cascFold src tgt w (cascFold src tgt w f) = f := by
  funext q
  by_cases hq : ∃ j, j < w ∧ q = tgt + j
  · obtain ⟨j, hj, rfl⟩ := hq
    rw [cascFold_at src tgt _ w j hj hdisj, cascFold_at src tgt f w j hj hdisj,
      cascFold_off src tgt f w (src + j) (fun i hi ↦ hdisj j i hj hi)]
    cases f (tgt + j) <;> cases f (src + j) <;> rfl
  · have hoff : ∀ i, i < w → q ≠ tgt + i := by
      intro i hi he
      exact hq ⟨i, hi, he⟩
    rw [cascFold_off src tgt _ w q hoff, cascFold_off src tgt f w q hoff]

/-- Updating another register commutes with copying. This is the bit-level fact needed
to uncompute loaded addresses after the accumulator has changed. -/
theorem cascade_update_disjoint (src tgt w : Nat)
    (hdisj : ∀ i j, i < w → j < w → src + i ≠ tgt + j)
    (D : Nat → Prop) [DecidablePred D]
    (hs : ∀ i, i < w → ¬ D (src + i)) (ht : ∀ i, i < w → ¬ D (tgt + i))
    (v f : Nat → Bool) :
    cascFold src tgt w (fun q ↦ if D q then v q else f q) =
      (fun q ↦ if D q then v q else cascFold src tgt w f q) := by
  funext q
  by_cases hq : ∃ j, j < w ∧ q = tgt + j
  · obtain ⟨j, hj, rfl⟩ := hq
    rw [cascFold_at src tgt _ w j hj hdisj, cascFold_at src tgt _ w j hj hdisj]
    simp only [ht j hj, hs j hj, ite_false]
  · have hoff : ∀ i, i < w → q ≠ tgt + i := by
      intro i hi he
      exact hq ⟨i, hi, he⟩
    rw [cascFold_off src tgt _ w q hoff, cascFold_off src tgt _ w q hoff]

theorem cascade_update_sandwich (src tgt w : Nat)
    (hdisj : ∀ i j, i < w → j < w → src + i ≠ tgt + j)
    (D : Nat → Prop) [DecidablePred D]
    (hs : ∀ i, i < w → ¬ D (src + i)) (ht : ∀ i, i < w → ¬ D (tgt + i))
    (v f : Nat → Bool) :
    cascFold src tgt w (fun q ↦ if D q then v q else cascFold src tgt w f q) =
      (fun q ↦ if D q then v q else f q) := by
  rw [cascade_update_disjoint src tgt w hdisj D hs ht, cascade_twice src tgt w hdisj]

theorem cascade_record_cov (dim src tgt w record : Nat)
    (hs : src + w ≤ dim) (ht : tgt + w ≤ dim) (hr : record < dim)
    (hne : ∀ i, i < w → src + i ≠ tgt + i)
    (hrec : ∀ i, i < w → record ≠ src + i ∧ record ≠ tgt + i) :
    XCov dim record (cascCom dim src tgt w) := by
  suffices h : ∀ n, n ≤ w → XCov dim record (cascCom dim src tgt n) from h w le_rfl
  intro n
  induction n with
  | zero => intro _; exact XCov_skip dim record
  | succ n ih =>
      intro hn
      have he : cascCom dim src tgt (n + 1) =
          Com.useq (cascCom dim src tgt n) (Com.embedU (BaseUCom.CNOT (src + n) (tgt + n))) := by
        unfold cascCom
        rw [List.range_succ, List.foldl_append]
        rfl
      rw [he]
      exact XCov_useq dim record _ _ (ih (by omega))
        (XCov_CNOT dim record (src + n) (tgt + n) hr (by omega) (by omega)
          (hne n (by omega)) (hrec n (by omega)).1 (hrec n (by omega)).2)

/-- Earlier measured records are transported without assuming they form a pure input. -/
theorem cascade_superposition_mix {ι : Type} (dim src tgt w : Nat)
    (hs : src + w ≤ dim) (ht : tgt + w ≤ dim)
    (hne : ∀ i, i < w → src + i ≠ tgt + i)
    (ws : List Nat) (hws : ∀ r ∈ ws, r < dim ∧ ∀ i, i < w → r ≠ src + i ∧ r ≠ tgt + i)
    (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool) :
    c_eval (cascCom dim src tgt w) (mix dim ws (superOf dim S α F)) =
      mix dim ws (superOf dim S α (fun x ↦ cascFold src tgt w (F x))) := by
  apply cEval_mix
  · intro r hr
    exact cascade_record_cov dim src tgt w r hs ht (hws r hr).1 hne (hws r hr).2
  · exact cascade_superposition dim src tgt w hs ht hne S α F

/-- The parsed copy-window call lowers to the same maintained stride-one cascade. -/
theorem parsed_window_lower (dim w yBase j addrBase F : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) :
    (elabAt geGadgets aenv (F + 3) env
      (Circ.call "copyWindowTo" [.lit w, .lit yBase, .lit j, .lit addrBase] MapExpr.idM)).toBaseCom
        aenv dim venv 0 = some (cascCom dim (yBase + j * w) addrBase w) := by
  show (FormalRV.QParam.unrollAsc
    (fun i ↦ Circ.CX (.lit (yBase + j * w + (0 + i))) (.lit (addrBase + (0 + i))))
      (w - 0)).toBaseCom aenv dim venv 0 = _
  rw [Nat.sub_zero]
  exact toBaseCom_unrollAsc aenv dim venv 0 _ _ (fun i ↦ by
    simp [Circ.toBaseCom, nexpr_eval]) w

end FormalRV.Audit.GidneyEkera2021.HoareCopyWindow

#verify_clean FormalRV.Audit.GidneyEkera2021.HoareCopyWindow.cascade_pair
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareCopyWindow.cascade_superposition
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareCopyWindow.cascade_twice
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareCopyWindow.cascade_record_cov
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareCopyWindow.cascade_superposition_mix
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareCopyWindow.parsed_window_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareCopyWindow.cascade_update_disjoint
#verify_clean FormalRV.Audit.GidneyEkera2021.HoareCopyWindow.cascade_update_sandwich
