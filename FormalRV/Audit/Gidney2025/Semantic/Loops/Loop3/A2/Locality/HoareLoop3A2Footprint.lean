import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2PostWriter
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Contexts

/-!
# Footprint of the parsed A2 postcondition

This module shows that the parsed five-sum postcondition forgets exactly its local scratch band:
`sum_mem_const` and `family_mem_const` read the wires a constant sum family names, `target_mem` places
the target's wires, and `output_rest` identifies the unnamed wires of the output with the scratch band.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2Footprint

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3LookupContract (StepLayout)
open HoareLoop3A2Family (Index context indices)
open HoareLoop3A2PostFamily (family target output)
open HoareLoop3State (recordCount)
open ResourceProof (gDefs)

theorem sum_mem_const (defs : DefEnv) (F : Nat) (c : Ctx) (name : String)
    (bound : SExpr) (body : Ket) (n q : Nat) (P : Prop)
    (hn : SExpr.evalF defs F c bound = (n : ℂ)) (hpos : 0 < n)
    (hbody : ∀ i < n, q ∈ Ket.wires defs F (c.withVar name (i : ℂ)) body ↔ P) :
    q ∈ Ket.wires defs F c (.sum name bound body) ↔ P := by
  simp only [Ket.wires, valN_toN hn, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hq⟩
    simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    exact (hbody i hi).mp hq
  · intro hp
    refine ⟨0, ?_, ?_⟩
    · simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, hpos, by simp⟩
    · simpa only [Nat.cast_zero] using! (hbody 0 hpos).mpr hp

theorem family_mem_const (defs : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (coef phase : SExpr) (w : Writer) (q : Nat)
    (P : Prop) (hwriter : ∀ p ∈ indices v,
      q ∈ Writer.wires defs F (context c p) w ↔ P) :
    q ∈ Ket.wires defs F c (family coef phase w) ↔ P := by
  unfold family
  apply sum_mem_const defs F c "z" _ _ (2 ^ v "dim") q P
    (valN_pow _ _ _ _ _ 2 (v "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))
    (Nat.two_pow_pos _)
  intro z hz
  have hw0 : (c.withVar "z" (z : ℂ)).lookupVar "w3" = (v "w3" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "w3"
  apply sum_mem_const defs F _ "addr" _ _ (2 ^ (2 * v "w3")) q P
    (valN_pow _ _ _ _ _ 2 (2 * v "w3") (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw0)))
    (Nat.two_pow_pos _)
  intro ad had
  have hw1 : ((c.withVar "z" (z : ℂ)).withVar "addr" (ad : ℂ)).lookupVar "w3" =
      (v "w3" : ℂ) := by simpa [Ctx.withVar, Ctx.lookupVar] using! hv "w3"
  apply sum_mem_const defs F _ "x" _ _ (2 ^ v "w3") q P
    (valN_pow _ _ _ _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw1))
    (Nat.two_pow_pos _)
  intro x hx
  have hw2 : Ctx.lookupVar
      (((c.withVar "z" (z : ℂ)).withVar "addr" (ad : ℂ)).withVar "x" (x : ℂ))
      "w3" = (v "w3" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "w3"
  apply sum_mem_const defs F _ "y" _ _ (2 ^ v "w3") q P
    (valN_pow _ _ _ _ _ 2 (v "w3") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hw2))
    (Nat.two_pow_pos _)
  intro y hy
  have he : Ctx.lookupVar (Ctx.withVar
      (((c.withVar "z" (z : ℂ)).withVar "addr" (ad : ℂ)).withVar "x" (x : ℂ))
      "y" (y : ℂ)) "ell" = (v "ell" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "ell"
  apply sum_mem_const defs F _ "b" _ _ (2 ^ (v "ell" + 1)) q P
    (valN_pow _ _ _ _ _ 2 (v "ell" + 1) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ he) (evalF_lit_any _ _ _ _)))
    (Nat.two_pow_pos _)
  intro b hb
  exact hwriter (z, ad, x, y, b)
    ((HoareLoop3A2Contexts.mem_indices v _).mpr ⟨hz, had, hx, hy, hb⟩)

theorem target_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v) (q : Nat) :
    q ∈ Ket.wires gDefs F c target ↔
      q < v "dim" ∧ ¬(v "cb" ≤ q ∧ q < v "cb" + recordCount v) := by
  change q ∈ Ket.wires gDefs F c (family _ _ output) ↔ _
  apply family_mem_const gDefs F c v hv
  intro p hp
  exact HoareLoop3A2PostWriter.writer_mem F (context c p) (HoareLoop3A2Contexts.values v p)
    (HoareLoop3A2Contexts.context_values c v p hv) (HoareLoop3A2Contexts.layout v p h) q

theorem output_rest (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (h : StepLayout v) (q : Nat) :
    q ∈ restWires (v "dim") (Ket.wires gDefs F c target) ↔
      v "cb" ≤ q ∧ q < v "cb" + recordCount v := by
  have hs := h.arithmetic.scratch_before_slot
  rw [← HoareLoop3State.record_end] at hs
  have hf := h.arithmetic.slot_fit
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq,
    target_mem F c v hv h q]
  omega

#verify_clean sum_mem_const
#verify_clean family_mem_const
#verify_clean target_mem
#verify_clean output_rest

end FormalRV.Audit.Gidney2025.HoareLoop3A2Footprint
