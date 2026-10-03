/-
  FormalRV.Audit.Gidney2025.Semantic.ScatterBand — `scatterBand`, and the FIRST Σ row in this lane.

  The whole block, as parsed:

      gadget scatterBand[q: accBase + 3*maskBits + 2]():
        for 0 ≤ b < maskBits:
          H(accBase + 3*b + 1)

      spec scatterBand:
        requires   0 < maskBits ∧ (∀ k < maskBits . accBase + 3*k + 1 < dim)
        assumes    {{ |0⟩_q[accBase+1, accBase + 3*maskBits + 1 : 3) }}
        ensures    {{ Σ s < 2^maskBits . (1/sqrt(2^maskBits)) * |s⟩_q[…same band…] }}

  ⚠⚠ **WHY THIS ROW NEEDED A RAIL CHANGE AND NOT A PROOF.**  `BasisRail` §14d's
  `specTriple_of_hband` closes exactly this shape — but only for a CONTIGUOUS band, because
  `Ex1_ParallelH`'s `bandAssign` reads membership as `base ≤ j ∧ j < base + n` and recovers the bit
  index as `j - base`.  `Gidney2025.prog` lays every register out at STRIDE THREE, so no block
  in this lane is contiguous and the whole file was unreachable from that rail.

  ★ `QParam.Ex1_HBandWires` now proves the band's linear algebra over an ARBITRARY distinct-wire
  family and `Ex1_ParallelH` §4a DERIVES the contiguous case from it — one rail, not two — and
  `BasisRail` §14d′ is the strided driver.  This file is the instantiation: a lowering and a row.

  ⚠ THE GADGET TAKES NO PARAMETERS.  `accBase` and `maskBits` are free in its body and come from
  the CALLER's environment, so the lowering below is stated at an explicit `env`
  (`gadget-body-free-names-are-silently-wrong-circuits` is about a free name with NO binding
  anywhere; here the binding is the caller's, which is what `hA`/`hM` pin).

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.Semantic.Composition.SemanticProof
import FormalRV.Audit.Gidney2025.Semantic.Preparation.HoarePrepLoops
import FormalRV.QParamSpec.Hoare.SourceRows
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureValues
import FormalRV.QParamSpec.Hoare.Parsed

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

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gScatterReq_is_a_full_triple :
    (gScatterReq.assumes.isSome && gScatterReq.ensures.isSome) = true := rfl

/-! ## §1 THE BAND, AS PARSED -/

def sbLo : SExpr := (SExpr.var "accBase").add (.lit 1)
def sbHi : SExpr :=
  ((SExpr.var "accBase").add ((SExpr.lit 3).mul (.var "maskBits"))).add (.lit 1)
def sbBand : Band := .strided .q sbLo sbHi (.lit 3)

/-- 2026-09-30: the parsed row is now the spectator-framed coherent family (`∀α`); its row is
proved in `ScatterBandFramed.block`. The earlier basis-level pins and row theorems were
removed; the band, the lowering and the basis-level action below are shared with it. -/
theorem sb_binders : gScatterReq.binders = [("α", none)] := rfl

/-! ## §2 THE LOWERING

★ The cell is a bare `H` at a computed wire, so its lowering names the family and §14d′'s bridge
does the rest.  ⚠ The family is written `accBase + 1 + 3*i` (what the driver's `a + st*i` shape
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
