import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings

/-!
# `holdCtrl` notes and the `hadamards` lowering

This module concerns the two GE2021 rows that are one gate or one driver instantiation, `holdCtrl` and
`hadamards`. It proves `hadamards_lower`: the parsed `hadamards` call lowers to the contiguous Hadamard band
`Ex1.hBandCom`. The canonical coherent `hadamards` contract is proved in `HoareCoherentPrepRows`, which
reuses this lowering. The `holdCtrl` sections record the parsed block, the fuel at which a one-gate gadget
lowers (`F+2`) and the row's basis action, and contain no theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
-- `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom

/-! ## §2 `holdCtrl` — one `X`, no binder

The whole block, as parsed:

    gadget holdCtrl[q: ctrl + 1](ctrl):
      X(ctrl)

    spec holdCtrl:
      requires  ctrl < dim
      assumes   {{ |0⟩_q[ctrl] }}
      ensures   {{ |1⟩_q[ctrl] }}

It is the smallest genuine triple in the three papers: no binder, one wire, one gate.  It is
here FIRST because everything above it in the difficulty order reuses this exact skeleton —
`_lower` by `rfl` at a stated fuel, then §4's driver fed one basis action. -/

/-! ### §2a THE CIRCUIT — the parsed CALL, lowered

THE FUEL IS PART OF THE STATEMENT, AND `F+1` IS NOT ENOUGH — measured, not guessed.  A `.call`
consumes one level and the LEAF consumes another (`Elab.elab_X` fires at `f+1`), so a one-gate
gadget lowers at `F+2`.  At `F+1` the body sits UN-ELABORATED at symbolic fuel and the `rfl` fails
with a metavariable mismatch that points at the call, not at the gate.  `CorpusArithCuccaro`'s
`ccMajCell_lower` is the same arithmetic at `F+4` (call + two `seq` + leaf). -/

/-! ### §2b THE ROW — §4's driver, fed one basis action

The action is `update _ cw true`: the `assumes` writes `false` on wire `cw`, `X` flips it, and
the `ensures` reads `true` there.  That is the ENTIRE content of the row; the driver discharges
the matrix algebra and the projector support. -/

/-! ## Hadamard source lowering

The canonical coherent contract is proved in HoareCoherentPrepRows, which reuses this
lowering and the existing band matrix. The former zero-background row has been retired.
-/

set_option maxHeartbeats 1000000 in
/-- the Hadamard layer, reached through a CALL.  `Ex1.hBandCom` is the CONTIGUOUS band, and
`hBandCom_eq_hBandComW` is what lets §14d′'s family-indexed bridge lower it. -/
theorem hadamards_lower {aenv : ArrEnv} (dim regBase cm F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (F + 3) env
        (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM)).toBaseCom
        aenv dim venv 0
      = some (FormalRV.QParam.Ex1.hBandCom dim regBase cm) := by
  have h : elabAt geGadgets aenv (F + 3) env
      (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun k => elabAt geGadgets aenv (F + 1) (("i", 0 + k) :: env)
          (Circ.H (GExpr.add (GExpr.lit regBase) (GExpr.var "i"))))
        (cm - 0) := rfl
  rw [h, Nat.sub_zero, FormalRV.QParam.Ex1.hBandCom_eq_hBandComW]
  rw [hBandComW_eq_foldl]
  refine toBaseCom_unrollAsc aenv dim venv 0 _ _ (fun k => ?_) cm
  show some (Com.embedU (BaseUCom.H (0 + (regBase + (0 + k)))))
     = some (Com.embedU (BaseUCom.H (regBase + k)))
  rw [show 0 + (regBase + (0 + k)) = regBase + k from by omega]

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
