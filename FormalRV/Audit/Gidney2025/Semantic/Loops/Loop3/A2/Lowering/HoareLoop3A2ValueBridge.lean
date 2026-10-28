import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Phase
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Lowering
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareAnfMiddleConsume

/-!
# Parsed A2 output arithmetic against the composed channel

This module shows that the parsed output arithmetic and phase equal the composed channel's values: the
phase's sum is the middle word (`sum_eq_word`), and the parsed result and phase evaluate to the channel's
(`result_value`, `phase_value`), also inside the family (`family_result`, `family_phase`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2ValueBridge

open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open HoareLoop3StepValue (fuel resultExpr)
open HoareLoop3A2PostFamily (phase)
open HoareLoop3A2Family (Index context)
open HoareLoop3A2Lowering (values)
open HoareModAddBackChain (wrap result)
open ResourceProof (gDefs)

theorem sum_eq_word (v : String → Nat) (aenv : ArrEnv) :
    HoareLoop3A2Phase.sumValue v aenv = HoareAnfMiddleConsume.word (values v) 0 aenv
      (HoareLoop3Address.copied v (v "x") (v "y") (v "addr")) (v "b") := by
  simp [HoareLoop3A2Phase.sumValue, HoareAnfMiddleConsume.word, values,
    HoareLoop3A2VentLowering.values, Nat.add_comm]

theorem result_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) :
    SExpr.evalF gDefs (fuel F v) c resultExpr =
      (result (v "ell") (v "modulus") (HoareAnfMiddleConsume.word (values v) 0 aenv
        (HoareLoop3Address.copied v (v "x") (v "y") (v "addr")) (v "b")) : ℂ) := by
  rw [HoareLoop3StepValue.result_value F c v hv aenv ht]
  unfold HoareLoop3Middle.result HoareLoop3LookupArithmetic.operand
  rw [HoareConstAddChain.xor_zero_mod,
    Nat.mod_eq_of_lt (HoareLoop3StepValue.fold_lt _ _ _ _ _ _)]
  simp [HoareAnfMiddleConsume.word, values, HoareLoop3A2VentLowering.values]

theorem phase_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) :
    SExpr.evalF gDefs (fuel F v) c phase =
      (-1 : ℂ) ^ (v "m" * wrap (v "ell") (HoareAnfMiddleConsume.word (values v) 0 aenv
        (HoareLoop3Address.copied v (v "x") (v "y") (v "addr")) (v "b"))) := by
  rw [HoareLoop3A2Phase.phase_value F c v hv aenv ht, sum_eq_word]

theorem family_result (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) (p : Index) :
    SExpr.evalF gDefs (fuel F v) (context c p) resultExpr =
      (result (v "ell") (v "modulus") (HoareAnfMiddleConsume.word (values v) 0 aenv
        (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2) : ℂ) :=
  result_value F (context c p) (HoareLoop3A2Contexts.values v p)
    (HoareLoop3A2Contexts.context_values c v p hv) aenv ht

theorem family_phase (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (aenv : ArrEnv) (ht : ∀ k, c.lookupArr "Tanf" k = (arrAt aenv "Tanf" k : ℂ)) (p : Index) :
    SExpr.evalF gDefs (fuel F v) (context c p) phase =
      (-1 : ℂ) ^ (v "m" * wrap (v "ell") (HoareAnfMiddleConsume.word (values v) 0 aenv
        (HoareLoop3Address.copied v p.2.2.1 p.2.2.2.1 p.2.1) p.2.2.2.2)) :=
  phase_value F (context c p) (HoareLoop3A2Contexts.values v p)
    (HoareLoop3A2Contexts.context_values c v p hv) aenv ht

#verify_clean sum_eq_word
#verify_clean result_value
#verify_clean phase_value
#verify_clean family_result
#verify_clean family_phase

end FormalRV.Audit.Gidney2025.HoareLoop3A2ValueBridge
