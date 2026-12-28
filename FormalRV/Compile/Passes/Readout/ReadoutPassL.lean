import FormalRV.Compile.Passes.Readout.ReadoutPass
import FormalRV.Compile.Passes.Select.SelectLayout

/-!
# The readout pass is exact at the layout semantics

The layout form of `ReadoutPass.lean` (`vLeafL N dc lw` in place of `vLeaf dc lw k`).
The rewrite `measure [port e kind] -> readout e kind` changes no meaning at any layout: a readout
leaf means the measurement of its port factor, and a port operand does not depend on the layout.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.Readout
open FormalRV.QParamPPM.Instrument (Step)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.QEC.Parametric (IdxExpr)

variable (eligible : PKind → Bool) (N : PLayout) (dataCapacity logicalWidth : Nat)

/-- A rewritten leaf means what the leaf meant. -/
theorem vLeafL_readoutLeaf (L : List IdxExpr) (ctx : VContext) (l : VLeaf) :
    vLeafL N dataCapacity logicalWidth ctx (readoutLeaf eligible L l) =
      vLeafL N dataCapacity logicalWidth ctx l := by
  cases l with
  | measure ops dst =>
      simp only [readoutLeaf]
      split
      · split <;> rfl
      · rfl
  | _ => rfl

/-- **The pass is exact on a body**, from any prepared slots, for any call algebra. -/
theorem vevalBodyL_readoutIn (call : VCallAlgebra (Density logicalWidth)) :
    ∀ (L : List IdxExpr) (ctx : VContext) (p : VProg),
      vevalBody (vLeafL N dataCapacity logicalWidth) call ctx (readoutIn eligible L p).1 =
        vevalBody (vLeafL N dataCapacity logicalWidth) call ctx p
  | _, ctx, .skip => rfl
  | L, ctx, .leaf l => by
      funext s
      simp only [readoutIn, vevalBody, vLeafL_readoutLeaf]
  | L, ctx, .seq a b => by
      funext s
      simp only [readoutIn, vevalBody, vevalBodyL_readoutIn call L ctx a,
        vevalBodyL_readoutIn call _ ctx b]
  | L, ctx, .forRange v lo hi b => by
      funext s
      simp only [readoutIn, vevalBody, vevalBodyL_readoutIn call [] _ b]
  | L, ctx, .forDown v hi b => by
      funext s
      simp only [readoutIn, vevalBody, vevalBodyL_readoutIn call [] _ b]
  | L, ctx, .ite p a b => by
      funext s
      simp only [readoutIn, vevalBody, vevalBodyL_readoutIn call L ctx a,
        vevalBodyL_readoutIn call L ctx b]
  | L, ctx, .guard site b => by
      funext s
      simp only [readoutIn, vevalBody, vevalBodyL_readoutIn call L ctx b]
  | _, ctx, .call g args base => rfl

/-- **The pass is exact on a body**, for any call algebra. -/
theorem vevalBodyL_readoutPass (call : VCallAlgebra (Density logicalWidth)) (ctx : VContext)
    (p : VProg) :
    vevalBody (vLeafL N dataCapacity logicalWidth) call ctx (readoutPass eligible p) =
      vevalBody (vLeafL N dataCapacity logicalWidth) call ctx p :=
  vevalBodyL_readoutIn eligible N dataCapacity logicalWidth call [] ctx p

/-- The pass on leaves is exact. -/
theorem vevalBodyL_readoutLeaves (call : VCallAlgebra (Density logicalWidth)) :
    ∀ (L : List IdxExpr) (ctx : VContext) (ls : List VLeaf),
      vevalBody (vLeafL N dataCapacity logicalWidth) call ctx
      (leavesV (readoutLeaves eligible L ls)) =
        vevalBody (vLeafL N dataCapacity logicalWidth) call ctx (leavesV ls)
  | _, _, [] => rfl
  | L, ctx, l :: ls => by
      funext s
      simp only [readoutLeaves, leavesV, vevalBody, vLeafL_readoutLeaf,
        vevalBodyL_readoutLeaves call _ ctx ls]

/-- **The fused `CCX` with its quarters read out means what it meant.** -/
theorem vevalBodyL_toffVR (call : VCallAlgebra (Density logicalWidth)) (ctx : VContext)
    (a b t : FormalRV.QParamQEC.Syntax.LFactor) (pre : Option Quart) (x₁ : Quart)
    (us : List TUnit) (ns : List Quart) (x₂ : Quart) (post : Option Quart) :
    vevalBody (vLeafL N dataCapacity logicalWidth) call ctx
    (toffVR eligible a b t pre x₁ us ns x₂ post) =
      vevalBody (vLeafL N dataCapacity logicalWidth) call ctx (toffV a b t pre x₁ us ns x₂ post) :=
  vevalBodyL_readoutLeaves eligible N dataCapacity logicalWidth call [] ctx _

/-- **The pass is exact on programs**: the rewritten program against the rewritten gadgets runs
as the original against the originals, at every call budget. -/
theorem vevalL_readoutPass (gs : List VGadget) :
    ∀ (fuel : Nat) (ctx : VContext) (p : VProg),
      veval (vLeafL N dataCapacity logicalWidth) (gs.map (readoutGadget eligible)) fuel ctx
          (readoutPass eligible p) =
        veval (vLeafL N dataCapacity logicalWidth) gs fuel ctx p
  | 0, ctx, p => by
      simp only [veval]
      exact vevalBodyL_readoutPass eligible N dataCapacity logicalWidth _ ctx p
  | fuel + 1, ctx, p => by
      simp only [veval]
      rw [vevalBodyL_readoutPass eligible N dataCapacity logicalWidth _ ctx p]
      congr 1
      funext caller name args base s
      rw [List.find?_map]
      have hname : ((fun g : VGadget ↦ g.name == name) ∘ readoutGadget eligible) =
          fun g ↦ g.name == name := rfl
      rw [hname]
      cases gs.find? (fun g ↦ g.name == name) with
      | none => rfl
      | some g =>
          simp only [Option.map_some, readoutGadget, vevalL_readoutPass gs fuel]
          rfl

end FormalRV.Compile.Passes.LayoutM

#verify_clean FormalRV.Compile.Passes.LayoutM.vevalBodyL_readoutPass
#verify_clean FormalRV.Compile.Passes.LayoutM.vevalBodyL_toffVR
#verify_clean FormalRV.Compile.Passes.LayoutM.vevalL_readoutPass
