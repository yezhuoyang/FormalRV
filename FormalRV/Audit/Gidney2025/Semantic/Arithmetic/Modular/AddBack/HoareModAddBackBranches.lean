import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackRecord
import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareXReadoutBranches
import FormalRV.QParamSpec.Hoare.Record.RecordFrame

/-!
# Add-back flag release selects the X-readout branch

This module shows that the add-back's flag release selects the actual X-readout branch even when the
preceding callee gives only a marginal on its retained wires: `release_as_chain`, `release_avoids`,
`release_selected` and `release_selected_marginal`. Discarded scratch records stay disjoint from the flag
and its persistent record. This instrument bridge is not a conditional source row.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackBranches

open scoped BigOperators Classical
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec (BasisFn)
open FormalRV.QParamSpec.QParamSpec.Meaning (forgetRest)
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.BasisRail (strideWires)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open ModAddBackRow (releaseCell)
open HoareReadoutContracts (mxChain mxCell)
open MzOutcomes (mzCell)
open HoareXReadoutBranches (familyState)

theorem release_as_chain (dim flag rec : Nat) :
    c_eval (releaseCell dim flag rec) = c_eval (mxChain dim flag 1 rec 1) := by
  funext rho
  simp only [mxChain, FormalRV.QParam.ExE.comAsc, mxCell, mzCell, releaseCell,
    FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell,
    c_eval, Nat.mul_zero, Nat.add_zero]

theorem release_avoids (dim flag rec w : Nat) (hf : w ≠ flag) (hr : w ≠ rec) :
    ComAvoids w (releaseCell dim flag rec) := by
  exact .useq (.embedU _ ((BaseUCom.fresh_H _ _).mp hf))
    (.useq (.meas flag hf.symm (.embedU _ ((BaseUCom.fresh_X _ _).mp hr)) .cskip)
      (.meas rec hr.symm (.embedU _ ((BaseUCom.fresh_X _ _).mp hf)) .cskip))

theorem release_selected (dim flag rec : Nat) (hf : flag < dim) (hr : rec < dim)
    (hne : flag ≠ rec) {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hz : ∀ i ∈ S, f i rec = false) (m : Fin (2 ^ 1)) :
    RecordPartition.branch dim rec 1 m
        (c_eval (releaseCell dim flag rec) (superOf dim S a f)) =
      (1 / 2 : ℂ) • familyState dim flag 1 rec 1 S a f m := by
  rw [release_as_chain]
  have hdata : ∀ k < 1, flag + 1 * k < dim := by omega
  have hsep : ∀ i j, i < 1 → j < 1 → flag + 1 * i ≠ rec + j := by omega
  have hclean : ∀ i ∈ S, ∀ k < 1, f i (rec + k) = false := by
    intro i hi k hk
    have hk0 : k = 0 := by omega
    simpa only [hk0, Nat.add_zero] using! hz i hi
  simpa only [pow_one] using! HoareXReadoutBranches.chain_family_selected dim 1 flag 1 rec
    (by decide) hdata (by omega) hsep S a f hclean m

theorem release_selected_marginal (dim flag rec : Nat)
    (hf : flag < dim) (hr : rec < dim) (hne : flag ≠ rec)
    (rs : List Nat) (hrs : ∀ w ∈ rs, w ≠ flag ∧ w ≠ rec)
    {I : Type} (S : Finset I) (a : I → ℂ) (f : I → BasisFn)
    (hz : ∀ i ∈ S, f i rec = false) (rho : DensityMat dim)
    (row : forgetRest dim rs rho = forgetRest dim rs (superOf dim S a f))
    (m : Fin (2 ^ 1)) :
    forgetRest dim rs (RecordPartition.branch dim rec 1 m
        (c_eval (releaseCell dim flag rec) rho)) =
      forgetRest dim rs ((1 / 2 : ℂ) • familyState dim flag 1 rec 1 S a f m) := by
  have hc := fun w hw ↦ release_avoids dim flag rec w (hrs w hw).1 (hrs w hw).2
  have hm : forgetRest dim rs (c_eval (releaseCell dim flag rec) rho) =
      forgetRest dim rs (c_eval (releaseCell dim flag rec) (superOf dim S a f)) := by
    rw [← c_eval_forgetRest_comm rs hc, ← c_eval_forgetRest_comm rs hc, row]
  have hb := RecordPartition.branch_marginal_transport dim rec 1 rs (by
    intro w hw q hq
    have he : q = rec := by simpa [strideWires] using! hq
    subst q
    exact (hrs w hw).2.symm) m _ _ hm
  rw [release_selected dim flag rec hf hr hne S a f hz m] at hb
  exact hb

#verify_clean release_as_chain
#verify_clean release_avoids
#verify_clean release_selected
#verify_clean release_selected_marginal

end FormalRV.Audit.Gidney2025.HoareModAddBackBranches
