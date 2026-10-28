import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2WriterAction
import FormalRV.QParamSpec.Hoare.SourceRows

/-!
# Exact physical state of the A2 candidate input

The source's full spectator input determines the complete physical state. `input_mem` and `family_mem` show
that the input writer and its amplitude family name every wire below `dim`, `input_rest` that no wire is left
unnamed, and `input_exact` that every density satisfying the row's `assumes` is the prepared state of that
family.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2InputExact

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3A2Family (row input family ampIdx context indices)
open ResourceProof (gDefs)

theorem input_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (q : Nat) (hq : q < v "dim") :
    q ∈ Writer.wires gDefs F c input := by
  have hm : q ∈ Band.wires gDefs F c (.range .q (.lit 0) (.var "dim")) := by
    rw [wires_range_q _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hv "dim")), Nat.sub_zero]
    exact List.mem_map.mpr ⟨q, List.mem_range.mpr hq, by simp⟩
  rw [HoareLoop3A2WriterAction.input_shape]
  simp only [Writer.wires, HoareLoop3A2PostWriter.prepend_wires, List.mem_append]
  tauto

theorem family_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (q : Nat) (hq : q < v "dim") :
    q ∈ Ket.wires gDefs F c (family (.amp "α" ampIdx) input) := by
  change q ∈ Ket.wires gDefs F c
    (HoareLoop3A2PostFamily.family (.amp "α" ampIdx) (.lit 1) input)
  apply (HoareLoop3A2Footprint.family_mem_const gDefs F c v hv _ _ input q True ?_).mpr trivial
  intro p _
  exact iff_true_intro (input_mem F (context c p) (HoareLoop3A2Contexts.values v p)
    (HoareLoop3A2Contexts.context_values c v p hv) q hq)

theorem input_rest (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    restWires (v "dim") (Ket.wires gDefs F c (family (.amp "α" ampIdx) input)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  have hh := FormalRV.QParamSpec.BasisForget.mem_restWires _ _ q hq
  exact hh.2 (family_mem F c v hv q hh.1)

theorem input_exact (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (rho : DensityMat (v "dim"))
    (hrho : StateAssertionHolds gDefs F c (v "dim") row.assumes rho) :
    rho = PreparedState gDefs F c (v "dim")
      (row.assumes.getD { ket := .w input }) := by
  have hh := hrho.1
  rw [HoareLoop3A2Family.source_shape] at hh ⊢
  change forgetRest (v "dim") (restWires (v "dim")
    (Ket.wires gDefs F c (family (.amp "α" ampIdx) input))) rho =
      forgetRest (v "dim") (restWires (v "dim")
        (Ket.wires gDefs F c (family (.amp "α" ampIdx) input)))
          (PreparedState gDefs F c (v "dim") { ket := family (.amp "α" ampIdx) input }) at hh
  rw [input_rest F c v hv] at hh
  exact hh

#verify_clean input_mem
#verify_clean family_mem
#verify_clean input_rest
#verify_clean input_exact

end FormalRV.Audit.Gidney2025.HoareLoop3A2InputExact
