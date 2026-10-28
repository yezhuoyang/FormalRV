import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Qft

/-!
# Gidney 2025 modular-adder leaf prices

This module prices the arithmetic leaves that the third loop's step calls, independently of the third loop's
body and its resource row: it pins and prices `gidneyModAddSub` (`gidneyModAddSub_defines`,
`gidneyModAddSub_elab_cost`) and `gidneyModAddBackRec` (`gidneyModAddBackRec_defines`,
`gidneyModAddBackRec_elab_cost`), and defines the step core's cost `l3StepCoreCost`. The declaration names
and proof terms are those of the third-loop resource module. `HoareLoop3A2Cost` builds on it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

theorem gidneyModAddSub_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyModAddSub" = some d
      ∧ d.params = ["bits", "cb"]
      ∧ d.body = Circ.call "gidneyAddNoCarry"
          [GExpr.add (.var "bits") (.lit 1), .var "cb"] MapExpr.idM :=
  ⟨_, rfl, rfl, rfl⟩

/-- a ONE-CALL wrapper: `gidneyModAddSub(bits)` IS `gidneyAddNoCarry(bits+1)`, so it costs
    `gidneyAddNoCarry`'s vector at `n = bits + 1` and needs exactly one more fuel level. -/
theorem gidneyModAddSub_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j : Nat)
    (hbE : bitsE.eval eenv aenv = j + 1) :
    (elabAt gGadgets aenv (f + 18) eenv
        (Circ.call "gidneyModAddSub" [bitsE, cbE] m)).costN? 0 lenv aenv
      = some { t := 7 * (j + 1), toff := j + 1, cliff := 14 * j + 13, meas := j + 1 } := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyModAddSub_defines
  rw [show f + 18 = f + 17 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 17) eenv hfind [bitsE, cbE] hm,
      hparams, hbody]
  exact gidneyAddNoCarry_elab_cost eenv lenv f _ _ MapExpr.idM rfl j
    (by show bitsE.eval eenv aenv + 1 = j + 2; rw [hbE])

theorem gidneyModAddBackRec_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gidneyModAddBackRec" = some d
      ∧ d.params = ["bits", "p", "rOff", "cb"]
      ∧ d.body =
          Circ.seq
            (Circ.CX (GExpr.add (GExpr.mul (.lit 3) (.var "bits")) (.lit 1))
                     (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2)))
            (Circ.seq
              (Circ.call "conditionalAddPNC"
                [GExpr.add (.var "bits") (.lit 1),
                 GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2),
                 .var "p", .var "cb"] MapExpr.idM)
              (Circ.seq
                (Circ.H (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1)))
                                   (.lit 2)))
                (Circ.seq
                  (Circ.measure
                    (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1))) (.lit 2))
                    (GExpr.add (.var "cb") (.var "rOff")))
                  (Circ.cif (GExpr.add (.var "cb") (.var "rOff"))
                    (Circ.X (GExpr.add (GExpr.mul (.lit 3) (GExpr.add (.var "bits") (.lit 1)))
                                       (.lit 2))))))) :=
  ⟨_, rfl, rfl, rfl⟩

/-! **THE PERSISTENT-SLOT TWIN COSTS WHAT THE LOCAL-SLOT ONE COSTS.**  `gidneyModAddBackRec`
differs from `gidneyModAddBack` in ONE place — the measurement lands at `c[cb + rOff]` instead of
`c[cb + bits]` — and `Circ.costN?` prices by CONSTRUCTOR, never by slot, so the vector is
`backCost` unchanged.  Said as a theorem, not as a remark: the two are different `.prog` units
and a shared price is a claim about the cost walk, not about the text. -/
set_option maxHeartbeats 1000000 in
theorem gidneyModAddBackRec_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (bitsE pE rOffE cbE : GExpr) (m : MapExpr) (hm : m.isId = true) (j pv : Nat)
    (hbE : bitsE.eval eenv aenv = j + 1) (hpE : pE.eval eenv aenv = pv) :
    (elabAt gGadgets aenv (f + 24) eenv
        (Circ.call "gidneyModAddBackRec" [bitsE, pE, rOffE, cbE] m)).costN? 0 lenv aenv
      = some (backCost (j + 1) pv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyModAddBackRec_defines
  rw [show f + 24 = f + 23 + 1 from by omega,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 23) eenv hfind
        [bitsE, pE, rOffE, cbE] hm,
      hparams, hbody, show f + 23 = f + 19 + 1 + 1 + 1 + 1 from by omega]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (gConditionalAddPNC_elab_cost eenv lenv (f + 1) _ _ _ _ _ rfl j pv ?_ hpE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
          (show Circ.costN? 0 lenv aenv
              (elabAt gGadgets aenv (f + 19) eenv
                (Circ.cif _ (Circ.X _))) = some ({ cliff := 1 } : Cost) from rfl))))) ?_
  · show (GExpr.add (.lit (bitsE.eval eenv aenv)) (.lit 1)).eval eenv aenv = j + 2
    simp only [nexpr_eval, hbE]
  · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq,
      backCost, condAddCost,
      Cost.mk.injEq, show j + 1 + 1 = j + 2 from rfl]
    and_intros <;> first | omega | trivial

#verify_clean gidneyModAddSub_defines
#verify_clean gidneyModAddSub_elab_cost
#verify_clean gidneyModAddBackRec_defines
#verify_clean gidneyModAddBackRec_elab_cost

/-- Cost expression before charging the explicit readout vent. -/
def l3StepCoreCost (w3 e tv md : Nat) (tb : Nat → Nat) : Cost :=
  { t     := 7 * ((2 ^ (2 * w3) - 2 * w3 - 1) + 2 * (e + 1))
  , toff  := (2 ^ (2 * w3) - 2 * w3 - 1) + 2 * (e + 1)
  , cliff := 4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff + (14 * e + 13)
             + 2 * (e + 2) + (2 * popCount md (e + 2) + 14 * (e + 1) + 2)
  , meas  := (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 2 }

end FormalRV.Audit.Gidney2025.ResourceProof
