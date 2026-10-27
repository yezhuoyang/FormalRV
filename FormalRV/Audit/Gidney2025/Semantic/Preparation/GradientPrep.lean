import FormalRV.Audit.Gidney2025.Semantic.Composition.SemanticProof
import FormalRV.Audit.Gidney2025.Semantic.Preparation.HoarePrepLoops
import FormalRV.QParamSpec.Hoare.SourceRows
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureValues
import FormalRV.QParamSpec.Hoare.Parsed
import FormalRV.QParamSpec.Basis.Phase.PhaseBandBasis

/-!
# `gGradientPrep`: the phase-gradient state, parsed and lowered

This module parses the contract of `gGradientPrep`, the gadget that prepares the phase-gradient state, as
`gGradReq`, checks that the contract carries both its assumption and its ensures clause
(`gGradReq_is_a_full_triple`), names the parsed band and coefficient (`gpBand`, `gpNorm`, `gpOmega`), and
proves that the gadget lowers to the Hadamard layer followed by the `Rz` layer (`gpCom`,
`gGradientPrep_lower`). The spectator-framed row of the gadget is proved in `GradientPrepFramed`.

## The gadget

    gadget gGradientPrep[q: gradBase + 3*g](g, gradBase):
      for 0 ≤ i < g:  H(gradBase + 3*i + 1)
      for 0 ≤ i < g:  Rz(gradBase + 3*i + 1, g - i - 1)

    ensures  {{ Σ k < 2^g . (1/sqrt(2^g)) * ω(-k, 2^g) * |k⟩_q[gradBase+1, … : 3) }}

The Hadamards make the uniform superposition; the `Rz` layer stamps each `|k⟩` with `ω(-k, 2^g)`.

## Phase arm

This is a different phase arm from `specTriple_of_phase_eigen`, which handles a global phase: there every
basis state picks up the same factor, so the state is an eigenvector. Here the factor depends on `k`, so
there is no eigenvalue to name and the row goes term by term, through the phase-band arm of
`FormalRV.QParamSpec.Basis.Phase.PhaseBandBasis`.

The angle's exponent counts down (`g - i - 1`), which gives wire `i` the weight `2^i`:
`2^(g-i-1) · 2^(i+1) = 2^g`. That identity needs `i < g`; at `i ≥ g` the `Nat` subtraction saturates and the
weight would be wrong, which is why `gradAngle_eq` carries the bound.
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
open FormalRV.QParamSpec.BasisPhaseBand
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def gGradReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gGradientPrep"

/-- ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gGradReq_is_a_full_triple :
    (gGradReq.assumes.isSome && gGradReq.ensures.isSome) = true := rfl

/-! ## §1 The band and the coefficient, as parsed -/

def gpLo : SExpr := (SExpr.var "gradBase").add (.lit 1)
def gpHi : SExpr := ((SExpr.var "gradBase").add ((SExpr.lit 3).mul (.var "g"))).add (.lit 1)
def gpBand : Band := .strided .q gpLo gpHi (.lit 3)
def gpNorm : SExpr := (SExpr.lit 1).div (((SExpr.lit 2).pow (.var "g")).sqrt)
def gpOmega : SExpr := SExpr.omega ((SExpr.var "k").neg) ((SExpr.lit 2).pow (.var "g"))

/-- 2026-09-30: the parsed row is now the spectator-framed coherent family (`∀α`); its row is
proved in `GradientPrepFramed.block`. The earlier basis-level pins and row theorems were
removed; the band, the coefficient, the lowering and the basis-level action are shared. -/
theorem gp_binders : gGradReq.binders = [("α", none)] := rfl

/-! ## §2 The lowering -/

/-- the wire family: `gradBase + 1 + 3*i`, which is the `.prog`'s `gradBase + 3*i + 1`. -/
def gpWire (gradBase : Nat) (i : Nat) : Nat := gradBase + 1 + 3 * i

noncomputable def gpCom (dim gradBase g : Nat) : BaseCom dim :=
  Com.useq (FormalRV.QParam.Ex1W.hBandComW dim (gpWire gradBase) g)
    (rzCom dim (gpWire gradBase) (gradAngle g) g)

set_option maxHeartbeats 2000000 in
theorem gGradientPrep_lower (dim gradBase g F : Nat) (env : List (String × Nat)) :
    (elabAt gGadgets [] (F + 4) (("g", g) :: ("gradBase", gradBase) :: env)
        (Circ.call "gGradientPrep" [.lit g, .lit gradBase] MapExpr.idM)).toBaseCom [] dim
        (("g", g) :: ("gradBase", gradBase) :: env) 0
      = some (gpCom dim gradBase g) := by
  set env' : List (String × Nat) := ("g", g) :: ("gradBase", gradBase) :: env with henv
  have h : elabAt gGadgets [] (F + 4) env'
      (Circ.call "gGradientPrep" [.lit g, .lit gradBase] MapExpr.idM)
    = Circ.seq
        (FormalRV.QParam.unrollAsc
          (fun i => elabAt gGadgets [] (F + 1) (("i", 0 + i) :: env')
            (Circ.H (GExpr.add
              (GExpr.add (GExpr.var "gradBase") (GExpr.mul (GExpr.lit 3) (GExpr.var "i")))
              (GExpr.lit 1))))
          (g - 0))
        (FormalRV.QParam.unrollAsc
          (fun i => elabAt gGadgets [] (F + 1) (("i", 0 + i) :: env')
            (Circ.Rz
              (GExpr.add
                (GExpr.add (GExpr.var "gradBase") (GExpr.mul (GExpr.lit 3) (GExpr.var "i")))
                (GExpr.lit 1))
              (GExpr.sub (GExpr.sub (GExpr.var "g") (GExpr.var "i")) (GExpr.lit 1))))
          (g - 0)) := rfl
  rw [h, Nat.sub_zero, gpCom]
  refine toBaseCom_seq [] env' 0 _ _ _ _ ?_ ?_
  · refine toBaseCom_unrollAsc_HW env' (gpWire gradBase) _ (fun k => ?_) g
    show some (Com.embedU (BaseUCom.H (0 + (gradBase + 3 * (0 + k) + 1))))
       = some (Com.embedU (BaseUCom.H (gpWire gradBase k)))
    rw [gpWire, show 0 + (gradBase + 3 * (0 + k) + 1) = gradBase + 1 + 3 * k from by omega]
  · refine toBaseCom_unrollAsc_Rz env' (gpWire gradBase) (gradAngle g) _ (fun k => ?_) g
    show some (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (g - (0 + k) - 1)))
        (0 + (gradBase + 3 * (0 + k) + 1))))
       = some (Com.embedU (BaseUCom.Rz (gradAngle g k) (gpWire gradBase k)))
    rw [gradAngle, gpWire,
      show 0 + (gradBase + 3 * (0 + k) + 1) = gradBase + 1 + 3 * k from by omega,
      show g - (0 + k) - 1 = g - k - 1 from by omega]


#verify_clean gGradientPrep_lower

end FormalRV.Audit.Gidney2025.SemanticProof
