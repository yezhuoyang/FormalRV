import FormalRV.Audit.Gidney2025.Semantic.Composition.SemanticProof
import FormalRV.Audit.Gidney2025.Semantic.Preparation.HoarePrepLoops
import FormalRV.QParamSpec.Hoare.SourceRows
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureValues
import FormalRV.QParamSpec.Hoare.Parsed

/-!
# Parsed `scatterBand` gadget and its lowering

This module binds the mask gadget `scatterBand` to the program (`gScatterReq`), names its strided band
`sbBand` as parsed, and proves `scatterBand_lower`: the parsed call lowers to the band of Hadamards
`hBandComW` on the wires `accBase + 1 + 3*i`. The parsed row is the spectator-framed coherent family
(`∀α`, `sb_binders`); the row itself is proved in `ScatterBandFramed.block`, which shares this band and
lowering.

## The parsed gadget

    gadget scatterBand[q: accBase + 3*maskBits + 2]():
      for 0 ≤ b < maskBits:
        H(accBase + 3*b + 1)

## The strided band

`Gidney2025.prog` lays every register out at stride three, so no band in this lane is contiguous.
`QParam.Ex1_HBandWires` proves the band's linear algebra over an arbitrary distinct-wire family,
`Ex1_ParallelH` derives the contiguous case from it, and `BasisRail` §14d′ is the strided driver; this
module instantiates it with a lowering.

## Free names

The gadget takes no parameters: `accBase` and `maskBits` are free in its body and come from the caller's
environment, so the lowering is stated at an explicit `env` that binds them.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def gScatterReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "scatterBand"

/-- ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gScatterReq_is_a_full_triple :
    (gScatterReq.assumes.isSome && gScatterReq.ensures.isSome) = true := rfl

/-! ## §1 The band, as parsed -/

def sbLo : SExpr := (SExpr.var "accBase").add (.lit 1)
def sbHi : SExpr :=
  ((SExpr.var "accBase").add ((SExpr.lit 3).mul (.var "maskBits"))).add (.lit 1)
def sbBand : Band := .strided .q sbLo sbHi (.lit 3)

/-- 2026-09-30: the parsed row is now the spectator-framed coherent family (`∀α`); its row is
proved in `ScatterBandFramed.block`. The earlier basis-level pins and row theorems were
removed; the band, the lowering and the basis-level action below are shared with it. -/
theorem sb_binders : gScatterReq.binders = [("α", none)] := rfl

/-! ## §2 The lowering

The cell is a bare `H` at a computed wire, so its lowering names the family and §14d′'s bridge
does the rest.  The family is written `accBase + 1 + 3*i` (what the driver's `a + st*i` shape
wants) while the `.prog` writes `accBase + 3*b + 1`; they are the same wire and the `funext`/`omega`
below is where that is discharged rather than assumed. -/

theorem scatterBand_lower (dim accBase maskBits F : Nat) (env : List (String × Nat)) :
    (elabAt gGadgets [] (F + 3) (("accBase", accBase) :: ("maskBits", maskBits) :: env)
        (Circ.call "scatterBand" [] MapExpr.idM)).toBaseCom [] dim
        (("accBase", accBase) :: ("maskBits", maskBits) :: env) 0
      = some (FormalRV.QParam.Ex1W.hBandComW dim (fun i => accBase + 1 + 3 * i) maskBits) := by
  have h : elabAt gGadgets [] (F + 3)
      (("accBase", accBase) :: ("maskBits", maskBits) :: env)
      (Circ.call "scatterBand" [] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun k => elabAt gGadgets [] (F + 1)
          (("b", 0 + k) :: ("accBase", accBase) :: ("maskBits", maskBits) :: env)
          (Circ.H (GExpr.add
            (GExpr.add (GExpr.var "accBase") (GExpr.mul (GExpr.lit 3) (GExpr.var "b")))
            (GExpr.lit 1))))
        (maskBits - 0) := rfl
  rw [h, Nat.sub_zero]
  refine toBaseCom_unrollAsc_HW _ (fun i => accBase + 1 + 3 * i) _ (fun k => ?_) maskBits
  show some (Com.embedU (BaseUCom.H (0 + (accBase + 3 * (0 + k) + 1))))
     = some (Com.embedU (BaseUCom.H (accBase + 1 + 3 * k)))
  rw [show 0 + (accBase + 3 * (0 + k) + 1) = accBase + 1 + 3 * k from by omega]


#verify_clean scatterBand_lower

end FormalRV.Audit.Gidney2025.SemanticProof
