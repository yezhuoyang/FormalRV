import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Multiplication.MulConst
import FormalRV.QParamSpec.Basis.Coset.CosetPrepBasis
import FormalRV.Audit.CainXu2026.Semantic.Composition.ProgramProof
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTRead
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCoherentPrepRows
import FormalRV.Audit.SharedGadgets.Semantic.Preparation.HoarePreparationRequires
import FormalRV.QParamSpec.Congr.BlockFieldCongr
import FormalRV.QParamSpec.Congr.RenameCongr
import FormalRV.Audit.GidneyEkera2021.Semantic.ModExp.HoareSourceLayoutValue

/-!
# Cain–Xu `cosetPrepFromZero` lowerings at `cxGadgets`

This module holds the Cain–Xu part of `cosetPrepFromZero`. `GE2021.prog` declares the same block over the
same body (it names the offset `k` where Cain–Xu names it `kOff`), so the shared module `CosetPrepBasis`
carries the algorithm and the row driver. What stays here are the three lowerings at `cxGadgets`:
`hadamards_lower` (the Hadamard layer, reached through a call), `addConstInto_lower` and
`cosetPrepFromZero_lower` (the parse is `cosetCom`). The row is the first in the lane whose `assumes` is a
superposition, which is why the shared module gives the multiplier a `Gate` form: the density bridge
`c_eval C (pureOf f) = pureOf (act f)` is phase-blind.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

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

/-! ## §1 The three lowerings, at `cxGadgets` -/

set_option maxHeartbeats 1000000 in
/-- the Hadamard layer, reached through a CALL.  `Ex1.hBandCom` is the CONTIGUOUS band, and
`hBandCom_eq_hBandComW` is what lets §14d′'s family-indexed bridge lower it. -/
theorem hadamards_lower (dim regBase cm F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F + 3) env
        (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM)).toBaseCom
        [] dim venv 0
      = some (FormalRV.QParam.Ex1.hBandCom dim regBase cm) := by
  have h : elabAt cxGadgets [] (F + 3) env
      (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun k => elabAt cxGadgets [] (F + 1) (("i", 0 + k) :: env)
          (Circ.H (GExpr.add (GExpr.lit regBase) (GExpr.var "i"))))
        (cm - 0) := rfl
  rw [h, Nat.sub_zero, FormalRV.QParam.Ex1.hBandCom_eq_hBandComW]
  refine toBaseCom_unrollAsc_HW venv (fun i => regBase + i) _ (fun k => ?_) cm
  show some (Com.embedU (BaseUCom.H (0 + (regBase + (0 + k)))))
     = some (Com.embedU (BaseUCom.H (regBase + k)))
  rw [show 0 + (regBase + (0 + k)) = regBase + k from by omega]

set_option maxHeartbeats 1000000 in
/-- `addConstInto` — prep, add, unprep, unconditional. -/
theorem addConstInto_lower (dim bits cst accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F + 12) env
        (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit cst, GExpr.lit accBase,
          GExpr.lit addBase] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (acGateAll bits cst accBase addBase)) := by
  have h : elabAt cxGadgets [] (F + 12) env
      (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit cst, GExpr.lit accBase,
        GExpr.lit addBase] MapExpr.idM)
    = Circ.seq
        (elabAt cxGadgets [] (F + 10) env
          (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit bits]
            MapExpr.idM))
        (Circ.seq
          (elabAt cxGadgets [] (F + 9) env
            (Circ.call "relocAdder" [GExpr.lit bits, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt cxGadgets [] (F + 9) env
            (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit bits]
              MapExpr.idM))) := rfl
  rw [h, ← acCom_eq_gateCom, acCom]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (cPrepConst_lower dim addBase cst bits (F + 6) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _ (relocAdder_lower dim bits accBase addBase F env venv)
      (cPrepConst_lower dim addBase cst bits (F + 5) env venv))

set_option maxHeartbeats 4000000 in
/-- **`cosetPrepFromZero`'s PARSE IS `cosetCom`.** -/
theorem cosetPrepFromZero_lower (dim bits cm N Ninv kOff regBase accBase addBase F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F + 20) env
        (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
          GExpr.lit Ninv, GExpr.lit kOff, GExpr.lit regBase, GExpr.lit accBase,
          GExpr.lit addBase] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (cosetCom dim bits cm N Ninv kOff regBase accBase addBase) := by
  have h : elabAt cxGadgets [] (F + 20) env
      (Circ.call "cosetPrepFromZero" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
        GExpr.lit Ninv, GExpr.lit kOff, GExpr.lit regBase, GExpr.lit accBase,
        GExpr.lit addBase] MapExpr.idM)
    = Circ.seq
        (elabAt cxGadgets [] (F + 18) env
          (Circ.call "hadamards" [GExpr.lit regBase, GExpr.lit cm] MapExpr.idM))
        (Circ.seq
          (elabAt cxGadgets [] (F + 17) env
            (Circ.call "mulFromLowConst" [GExpr.lit bits, GExpr.lit cm, GExpr.lit N,
              GExpr.lit Ninv, GExpr.lit regBase, GExpr.lit accBase, GExpr.lit addBase]
              MapExpr.idM))
          (elabAt cxGadgets [] (F + 17) env
            (Circ.call "addConstInto" [GExpr.lit bits, GExpr.lit kOff, GExpr.lit regBase,
              GExpr.lit addBase] MapExpr.idM))) := rfl
  rw [h, cosetCom, cosetGate, gateCom, ← mipCom_eq_gateCom]
  exact toBaseCom_seq [] venv 0 _ _ _ _ (hadamards_lower dim regBase cm (F + 15) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (mulFromLowConst_lower dim bits cm N Ninv regBase accBase addBase F env venv)
      (addConstInto_lower dim bits kOff regBase addBase (F + 5) env venv))

end FormalRV.Audit.CainXu2026.SemanticProof
