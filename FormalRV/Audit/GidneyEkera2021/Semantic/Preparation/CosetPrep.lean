import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Multiplication.MulConst
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.SmallRows
import FormalRV.QParamSpec.Basis.Coset.CosetPrepBasis

/-!
# Lowerings of the GE2021 coset-preparation gadgets at `geGadgets`

This module pins the source lowerings of GE2021's coset preparation at `geGadgets`: `addConstInto_lower`
(prepare, add, unprepare) and `cosetPrepFromZero_lower`. The arithmetic and gate semantics are shared
with the coset backbone, and `HoareCoherentPrepRows` holds the coherent row.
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
open FormalRV.QParamSpec.BasisRelocAdder
open FormalRV.QParamSpec.BasisMulConst
open FormalRV.QParamSpec.BasisCosetPrep
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

/-! ## §1 The three lowerings, at `geGadgets` -/

set_option maxHeartbeats 1000000 in
/-- `addConstInto` — prep, add, unprep, unconditional. -/
theorem addConstInto_lower {aenv : ArrEnv} (dim bits cst accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (F + 12) env
        (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit cst, GExpr.lit accBase,
          GExpr.lit addBase] MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (gateCom dim (acGateAll bits cst accBase addBase)) := by
  have h : elabAt geGadgets aenv (F + 12) env
      (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit cst, GExpr.lit accBase,
        GExpr.lit addBase] MapExpr.idM)
    = Circ.seq
        (elabAt geGadgets aenv (F + 10) env
          (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit bits]
            MapExpr.idM))
        (Circ.seq
          (elabAt geGadgets aenv (F + 9) env
            (Circ.call "relocAdder" [GExpr.lit bits, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt geGadgets aenv (F + 9) env
            (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit bits]
              MapExpr.idM))) := rfl
  rw [h, ← acCom_eq_gateCom, acCom]
  exact toBaseCom_seq aenv venv 0 _ _ _ _
    (cPrepConst_lower dim addBase cst bits (F + 6) env venv)
    (toBaseCom_seq aenv venv 0 _ _ _ _ (relocAdder_lower dim bits accBase addBase F env venv)
      (cPrepConst_lower dim addBase cst bits (F + 5) env venv))

set_option maxHeartbeats 4000000 in
/-- **`cosetPrepFromZero`'s PARSE IS `cosetCom`.** -/
theorem cosetPrepFromZero_lower {aenv : ArrEnv} (dim bits cm N Ninv kOff regBase accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt geGadgets aenv (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit kOff, GExpr.lit regBase, GExpr.lit accBase,
          GExpr.lit addBase] MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (cosetCom dim bits cm N Ninv kOff regBase accBase addBase) := by
  have h : elabAt geGadgets aenv (F + 20) env
      (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
        GExpr.lit Ninv, GExpr.lit kOff, GExpr.lit regBase, GExpr.lit accBase,
        GExpr.lit addBase] MapExpr.idM)
    = Circ.seq
        (elabAt geGadgets aenv (F + 18) env
          (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM))
        (Circ.seq
          (elabAt geGadgets aenv (F + 17) env
            (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
              GExpr.lit Ninv, GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt geGadgets aenv (F + 17) env
            (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit kOff, GExpr.lit regBase,
              GExpr.lit addBase] MapExpr.idM))) := rfl
  rw [h, cosetCom, cosetGate, gateCom, ← mipCom_eq_gateCom]
  exact toBaseCom_seq aenv venv 0 _ _ _ _ (hadamards_lower dim regBase cm (F + 15) env venv)
    (toBaseCom_seq aenv venv 0 _ _ _ _
      (mulFromLowConst_lower dim bits cm N Ninv regBase accBase addBase F env venv)
      (addConstInto_lower dim bits kOff regBase addBase (F + 5) env venv))

-- The canonical coherent row is proved in HoareCoherentPrepRows. This module owns
-- the source lowering used by that proof and by the preparation implementation.

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
