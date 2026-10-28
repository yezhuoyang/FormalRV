import FormalRV.Compile.Passes.Fuse.FusionL
import FormalRV.Compile.Passes.Readout.ReadoutPassL

/-!
# The `fuse-toffoli` program at the layout semantics

`toffV` (the program `fuse-toffoli` lays out) is a sequence of leaves; the layout semantics of a
sequence of leaves is the single-family semantics (`k = 1`) of the rewritten leaves
(`vLeafL_phi`), and `phiL` commutes with the pattern (`toffVLeaves_phi`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Select

theorem vevalBody_leavesV_phi (N : PLayout) (dc lw : Nat) (vcall : VCallAlgebra (Density lw))
    (ctx : VContext) :
    ∀ (ls : List VLeaf) (s : State (Density lw)),
      vevalBody (vLeafL N dc lw) vcall ctx (leavesV ls) s =
        vevalBody (vLeaf dc lw 1) vcall ctx (leavesV (ls.map (phiL N lw))) s
  | [], _ => rfl
  | l :: ls, s => by
      simp only [List.map_cons, leavesV, vevalBody, vLeafL_phi]
      congr 1
      funext s'
      exact vevalBody_leavesV_phi N dc lw vcall ctx ls s'

theorem negLeaves_phi (N : PLayout) (lw : Nat) (t : LFactor) (x : Quart) (o : Option Quart) :
    (negLeaves t x o).map (phiL N lw) = negLeaves (phiF N lw t) x o := by
  cases o with
  | some _ => rfl
  | none => simp [negLeaves, injectLeaves_phi, phiO]

theorem toffVLeaves_phi (N : PLayout) (lw : Nat) (a b t : LFactor) (pre : Option Quart) (x₁ : Quart)
    (us : List TUnit) (ns : List Quart) (x₂ : Quart) (post : Option Quart) :
    (toffVLeaves a b t pre x₁ us ns x₂ post).map (phiL N lw) =
      toffVLeaves (phiF N lw a) (phiF N lw b) (phiF N lw t) pre x₁ us ns x₂ post := by
  simp only [toffVLeaves, List.map_append, negLeaves_phi, List.map_cons, List.map_nil, phiL,
    phiF_asX]

/-- **`toffV` at the layout semantics is `toffV` of the rewritten factors at `k = 1`.** -/
theorem vevalBody_toffV_phi (N : PLayout) (dc lw : Nat) (vcall : VCallAlgebra (Density lw))
    (ctx : VContext) (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) (s : State (Density lw)) :
    vevalBody (vLeafL N dc lw) vcall ctx (toffV a b t pre x₁ us ns x₂ post) s =
      vevalBody (vLeaf dc lw 1) vcall ctx
        (toffV (phiF N lw a) (phiF N lw b) (phiF N lw t) pre x₁ us ns x₂ post) s := by
  simp only [toffV]
  rw [vevalBody_leavesV_phi, toffVLeaves_phi]

end FormalRV.Compile.Passes.LayoutM

#verify_clean FormalRV.Compile.Passes.LayoutM.vevalBody_toffV_phi
