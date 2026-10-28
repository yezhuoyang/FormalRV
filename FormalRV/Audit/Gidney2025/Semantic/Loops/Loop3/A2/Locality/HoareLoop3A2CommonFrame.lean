import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3WriterAlgebra

/-!
# Regions named by the common A2 source writer

This module shows that the common source writer names every region changed by the coherent channel:
`common_wires` reads its wires, `helper_mem`, `flag_mem`, `address_mem` and `product_mem` place the
helper, the flag, the address and the product band among them, and `frame` gives the resulting frame.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2CommonFrame

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareLoop3StepWriters
open ResourceProof (gDefs)

theorem common_wires (F : Nat) (c : Ctx) (e e' : SExpr) :
    Writer.wires gDefs F c (common e) = Writer.wires gDefs F c (common e') := rfl

theorem helper_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (e : SExpr)
    (r i : Nat) (hr : r < 3) (hi : i < v "ell" + 1) :
    v "helpBase" + (3 * i + r) ∈ Writer.wires gDefs F c (common e) := by
  have hm : v "helpBase" + (3 * i + r) ∈ Band.wires gDefs F c (helperBand r) := by
    rw [helper_wires F c v hv r]
    apply List.mem_map.mpr
    exact ⟨i, List.mem_range.mpr hi, by omega⟩
  interval_cases r <;> simp only [common, Writer.wires, List.mem_append] <;> tauto

theorem flag_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (e : SExpr) :
    v "helpBase" + ModAddBackRow.flagW (v "ell") ∈
      Writer.wires gDefs F c (common e) := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have he := evalF_add_nat gDefs F c _ _ _ 2 (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
    (evalF_mul_nat _ _ _ _ _ 3 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ 1 (vv "ell") (evalF_lit_any _ _ _ _)))) (evalF_lit_any _ _ _ _)
  have hm : v "helpBase" + ModAddBackRow.flagW (v "ell") ∈
      Band.wires gDefs F c (.one .q flagExpr) := by
    rw [flagExpr, wires_one_q _ _ _ _ _ he]
    simp only [ModAddBackRow.flagW, List.mem_singleton, Nat.add_assoc]
  simp only [common, Writer.wires, List.mem_append]
  tauto

theorem address_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (e : SExpr)
    (i : Nat) (hi : i < 2 * v "w3") :
    v "addrBase" + i ∈ Writer.wires gDefs F c (common e) := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have he := evalF_add_nat gDefs F c _ _ _ _ (vv "addrBase")
    (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv "w3"))
  have hm : v "addrBase" + i ∈ Band.wires gDefs F c addressBand := by
    rw [addressBand, wires_range_q _ _ _ _ _ _ _ (vv "addrBase") he,
      Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by simp⟩
  simp only [common, Writer.wires, List.mem_append]
  tauto

theorem product_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (e : SExpr)
    (i : Nat) (hi : i < 2 ^ (2 * v "w3")) :
    v "ppBase" + i ∈ Writer.wires gDefs F c (common e) := by
  have vv (s : String) := valN_var gDefs F c s (v s) (hv s)
  have he := evalF_add_nat gDefs F c _ _ _ _ (vv "ppBase")
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv "w3")))
  have hm : v "ppBase" + i ∈ Band.wires gDefs F c productBand := by
    rw [productBand, wires_range_q _ _ _ _ _ _ _ (vv "ppBase") he,
      Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by simp⟩
  simp only [common, Writer.wires, List.mem_append]
  tauto

theorem frame (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (e : SExpr) (q : Nat)
    (hq : q ∉ Writer.wires gDefs F c (common e)) :
    (q < v "helpBase" ∨ v "helpBase" + 3 * (v "ell" + 1) ≤ q) ∧
    q ≠ v "helpBase" + ModAddBackRow.flagW (v "ell") ∧
    (q < v "addrBase" ∨ v "addrBase" + 2 * v "w3" ≤ q) ∧
    (q < v "ppBase" ∨ v "ppBase" + 2 ^ (2 * v "w3") ≤ q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! hn
    have hm := helper_mem F c v hv e ((q - v "helpBase") % 3)
      ((q - v "helpBase") / 3) (Nat.mod_lt _ (by decide)) (by omega)
    have he : v "helpBase" +
        (3 * ((q - v "helpBase") / 3) + (q - v "helpBase") % 3) = q := by omega
    exact hq (he ▸ hm)
  · intro he
    exact hq (he ▸ flag_mem F c v hv e)
  · by_contra! hn
    have hm := address_mem F c v hv e (q - v "addrBase") (by omega)
    exact hq ((Nat.add_sub_of_le hn.1) ▸ hm)
  · by_contra! hn
    have hm := product_mem F c v hv e (q - v "ppBase") (by omega)
    exact hq ((Nat.add_sub_of_le hn.1) ▸ hm)

#verify_clean common_wires
#verify_clean helper_mem
#verify_clean flag_mem
#verify_clean address_mem
#verify_clean product_mem
#verify_clean frame

end FormalRV.Audit.Gidney2025.HoareLoop3A2CommonFrame
