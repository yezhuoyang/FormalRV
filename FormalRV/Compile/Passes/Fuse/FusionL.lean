import FormalRV.Compile.Passes.Select.SelectLayoutBridge
import FormalRV.Compile.Passes.Fuse.FuseSteps
import FormalRV.Verifier.ProofGate

/-!
# Source-side fused-pattern theorems at the layout semantics

Design: `compiler/_scratch/l5-multifamily-20261003/DESIGN.md` §1.4.

Every theorem of `FuseSource`/`FuseSteps` is about `vLeaf dc lw k`, `runBase`, `vWords`.  At
`k = 1` and the rewritten factors `phiL N lw` these are the layout semantics
(`SelectLayoutBridge`).  This file adds the glue the fused-gate simulation lemmas use:

* `leafL_run`: a leaf of the layout semantics is the single-family leaf at the rewritten leaf;
* `vWords_phi_of`, `vWord_phi_of`, `vWord_phi_asX`: operand words of the layout semantics are
  operand words of the rewritten operands.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.Compile.CanonicalSourceExecution (Word)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.Select

theorem leafL_run (N : PLayout) (dc lw : Nat) (vcall : VCallAlgebra (Density lw)) (ctx : VContext)
    (l : VLeaf) (s : State (Density lw)) :
    vevalBody (vLeafL N dc lw) vcall ctx (.leaf l) s = vLeaf dc lw 1 ctx (phiL N lw l) s := by
  show vLeafL N dc lw ctx l s = _
  rw [vLeafL_phi]

theorem vWord_phi_of {N : PLayout} {dc lw : Nat} {ctx : VContext} {o : Operand} {w : Word}
    (h : vWordL N dc lw ctx o = some w) : vWord dc lw 1 ctx (phiO N lw o) = some w :=
  (vWord_phi N dc lw ctx o).trans h

theorem vWords_phi_of {N : PLayout} {dc lw : Nat} {ctx : VContext} {ops : List Operand}
    {w : List Word} (h : vWordsL N dc lw ctx ops = some w) :
    vWords dc lw 1 ctx (ops.map (phiO N lw)) = some w :=
  (vWords_phi N dc lw ctx ops).trans h

theorem vWord_phi_asX {N : PLayout} {dc lw : Nat} {ctx : VContext} {f : LFactor} {w : Word}
    (h : vWordL N dc lw ctx (.data f.asX) = some w) :
    vWord dc lw 1 ctx (.data (phiF N lw f).asX) = some w := by
  have := vWord_phi_of h
  rw [phiO, phiF_asX] at this
  exact this

theorem vWordsL_two {N : PLayout} {dc lw : Nat} {ctx : VContext} {o o' : Operand} {w w' : Word}
    (h : vWordL N dc lw ctx o = some w) (h' : vWordL N dc lw ctx o' = some w') :
    vWordsL N dc lw ctx [o, o'] = some [w, w'] := by
  simp [vWordsL, h, h']

theorem vWords_one_phi {N : PLayout} {dc lw : Nat} {ctx : VContext} {c : LFactor} {w : Word}
    (h : vWordL N dc lw ctx (.data c) = some w) :
    vWords dc lw 1 ctx [.data (phiF N lw c)] = some [w] :=
  FormalRV.Compile.Passes.Fusion.vWords_one (vWord_phi_of h)

theorem vWords_two_phi {N : PLayout} {dc lw : Nat} {ctx : VContext} {c c' : LFactor} {w w' : Word}
    (h : vWordL N dc lw ctx (.data c) = some w) (h' : vWordL N dc lw ctx (.data c') = some w') :
    vWords dc lw 1 ctx [.data (phiF N lw c), .data (phiF N lw c')] = some [w, w'] :=
  FormalRV.Compile.Passes.Fusion.vWords_two (vWord_phi_of h) (vWord_phi_of h')

theorem vWordsL_one {N : PLayout} {dc lw : Nat} {ctx : VContext} {o : Operand} {w : Word}
    (h : vWordL N dc lw ctx o = some w) : vWordsL N dc lw ctx [o] = some [w] := by
  simp [vWordsL, h]

theorem vWordsL_port {N : PLayout} {dc lw : Nat} (ctx : VContext) (a : FormalRV.Shor.Program.GateLang.GExpr) (kind : FormalRV.PPM.Prog.PKind)
    (hy : dc + ctx.eval a < lw) :
    vWordsL N dc lw ctx [.port a kind] = some [(kind, dc + ctx.eval a)] := by
  simp [vWordsL, vWordL, hy]

theorem vWordsL_append {N : PLayout} {dc lw : Nat} (ctx : VContext) (ops ops' : List Operand)
    (w w' : List Word) (h : vWordsL N dc lw ctx ops = some w)
    (h' : vWordsL N dc lw ctx ops' = some w') :
    vWordsL N dc lw ctx (ops ++ ops') = some (w ++ w') := by
  simp only [vWordsL, List.mapM_append] at *
  rw [h, h']
  rfl

theorem vWordsL_three {N : PLayout} {dc lw : Nat} {ctx : VContext} {o o' o'' : Operand}
    {w w' w'' : Word} (h : vWordL N dc lw ctx o = some w) (h' : vWordL N dc lw ctx o' = some w')
    (h'' : vWordL N dc lw ctx o'' = some w'') :
    vWordsL N dc lw ctx [o, o', o''] = some [w, w', w''] := by
  simp [vWordsL, h, h', h'']

end FormalRV.Compile.Passes.LayoutM

#verify_clean FormalRV.Compile.Passes.LayoutM.leafL_run
#verify_clean FormalRV.Compile.Passes.LayoutM.vWord_phi_asX
