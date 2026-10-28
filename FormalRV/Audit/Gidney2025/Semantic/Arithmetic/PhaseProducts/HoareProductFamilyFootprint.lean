import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.HoareProductReleaseFamily
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductSupport
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame

/-!
# Named-wire sets of the coherent product and release families

This module gives the exact named-wire sets of the coherent product and release families: `writer_wires`,
`family_mem`, `family_mem_bounded`, `release_input_mem`, `release_avoids_unnamed`, `spectator_wires`,
`spectator_input_mem` and `spectator_output_mem`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareProductFamilyFootprint

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare
open TransplantedLeafSpecs.Row (gDefsHere)
open HoareProductFamily
open HoareProductReleaseFamily (input recordBand record_wires)
open GidneyEkera2021.SemanticProof (pprAddrBand pprPPBand)

theorem stride_mem (base width q : Nat) :
    q ∈ strideWires base 1 width ↔ base ≤ q ∧ q < base + width := by
  simp only [strideWires, List.mem_map, List.mem_range, Nat.one_mul]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨hl, hh⟩
    exact ⟨q - base, by omega, by omega⟩

theorem writer_wires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String) (computed : Bool) :
    Writer.wires gDefsHere F c (writer scope computed) =
      (strideWires 0 1 (v scope) ++ strideWires (v "addrBase") 1 (v "k")) ++
        strideWires (v "ppBase") 1 (2 ^ v "k") := by
  have va (n : String) := valN_var gDefsHere F c n (v n) (hv n)
  cases computed <;>
    simp only [writer, Bool.false_eq_true, if_false, if_true, Writer.wires,
      pprAddrBand, pprPPBand,
      wires_range_q _ _ _ _ _ 0 (v scope) (valN_lit _ _ _ _) (va scope),
      wires_range_q _ _ _ _ _ (v "addrBase") (v "addrBase" + v "k") (va "addrBase")
        (valN_add _ _ _ _ _ _ _ (va "addrBase") (va "k")),
      wires_range_q _ _ _ _ _ (v "ppBase") (v "ppBase" + 2 ^ v "k") (va "ppBase")
        (valN_add _ _ _ _ _ _ _ (va "ppBase")
          (valN_pow _ _ _ _ _ 2 (v "k") (valN_lit _ _ _ _) (va "k"))),
      Nat.sub_zero, Nat.add_sub_cancel_left]

theorem family_mem_of_constant (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String) (w : Writer)
    (q : Nat) (P : Prop)
    (hW : ∀ z a : Nat, q ∈ Writer.wires gDefsHere F (context c (z, a)) w ↔ P) :
    q ∈ Ket.wires gDefsHere F c (family scope w) ↔ P := by
  simp only [family, Ket.wires, List.mem_flatMap]
  constructor
  · rintro ⟨z, hz, a, ha, hq⟩
    simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_singleton] at hz ha
    obtain ⟨z, _, rfl⟩ := hz
    obtain ⟨a, _, rfl⟩ := ha
    exact (hW z a).mp hq
  · intro hq
    refine ⟨0, ?_, 0, ?_, ?_⟩
    · rw [valN_pow _ _ _ _ _ 2 (v scope) (valN_lit _ _ _ _)
        (valN_var _ _ _ _ _ (hv scope)), toN_natCast]
      simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · have hk : (c.withVar "z" (0 : ℂ)).lookupVar "k" = (v "k" : ℂ) := by
        simpa [Ctx.withVar, Ctx.lookupVar] using hv "k"
      rw [valN_pow _ _ _ _ _ 2 (v "k") (valN_lit _ _ _ _)
        (valN_var _ _ _ _ _ hk), toN_natCast]
      simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · simpa only [context, Nat.cast_zero] using (hW 0 0).mpr hq

theorem family_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String)
    (hsz : scope ≠ "z") (hsa : scope ≠ "a") (computed : Bool) (q : Nat) :
    q ∈ Ket.wires gDefsHere F c (family scope (writer scope computed)) ↔
      (q < v scope ∨ (v "addrBase" ≤ q ∧ q < v "addrBase" + v "k")) ∨
        (v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ v "k") := by
  apply family_mem_of_constant F c v hv scope _ q
  intro z a
  rw [writer_wires F (context c (z, a)) (values v (z, a))
    (context_values c v (z, a) hv) scope computed]
  simp [List.mem_append, stride_mem, values, hsz, hsa, or_assoc]

theorem family_mem_bounded (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (scope : String)
    (hsz : scope ≠ "z") (hsa : scope ≠ "a") (computed : Bool)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hfit : v "ppBase" + 2 ^ v "k" ≤ v scope) (q : Nat) :
    q ∈ Ket.wires gDefsHere F c (family scope (writer scope computed)) ↔ q < v scope := by
  rw [family_mem F c v hv scope hsz hsa computed q]
  have hpow := Nat.two_pow_pos (v "k")
  omega

theorem release_input_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb") (q : Nat) :
    q ∈ Ket.wires gDefsHere F c (family "cb" input) ↔
      q < v "cb" + (2 ^ v "k" - v "k" - 1) := by
  apply family_mem_of_constant F c v hv "cb" _ q
  intro z a
  change q ∈ Writer.wires gDefsHere F (context c (z, a)) (writer "cb" true) ++
    recordBand.wires gDefsHere F (context c (z, a)) ↔ _
  rw [writer_wires F (context c (z, a)) (values v (z, a))
    (context_values c v (z, a) hv) "cb" true,
    record_wires F (context c (z, a)) (values v (z, a)) (context_values c v (z, a) hv)]
  simp [List.mem_append, stride_mem, values]
  have hpow := Nat.two_pow_pos (v "k")
  omega

theorem release_avoids_unnamed (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ v "cb") (q : Nat)
    (hq : q ∈ restWires (v "dim") (Ket.wires gDefsHere F c (family "cb" input))) :
    ComAvoids q (PPRelease.ppReleaseCom (v "dim") (v "k") (v "addrBase")
      (v "ppBase") (v "cb") PPRelease.lamCZ) := by
  have hn : q ∉ Ket.wires gDefsHere F c (family "cb" input) :=
    of_decide_eq_true (List.mem_filter.mp hq).2
  have hb : v "cb" + (2 ^ v "k" - v "k" - 1) ≤ q := by
    have := mt (release_input_mem F c v hv hsep hcb q).mpr hn
    omega
  have hpow := Nat.two_pow_pos (v "k")
  apply GidneyEkera2021.HoarePowerProductSupport.release_avoids
  · intro j hj; omega
  · intro j hj; omega
  · intro j hj; omega

#verify_clean stride_mem
#verify_clean writer_wires
#verify_clean family_mem_of_constant
#verify_clean family_mem
#verify_clean family_mem_bounded
#verify_clean release_input_mem
#verify_clean release_avoids_unnamed

theorem spectator_wires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (computed : Bool) :
    Writer.wires gDefsHere F c (HoareProductReleaseFamily.spectatorOutput computed) =
      ((strideWires 0 1 (HoareProductReleaseFamily.keepBase v) ++
        strideWires (HoareProductReleaseFamily.endRecord v) 1
          (v "dim" - HoareProductReleaseFamily.endRecord v)) ++
        strideWires (v "addrBase") 1 (v "k")) ++
        strideWires (v "ppBase") 1 (2 ^ v "k") := by
  have va (n : String) := valN_var gDefsHere F c n (v n) (hv n)
  have he := HoareProductReleaseFamily.end_value F c v hv
  cases computed <;>
    simp only [HoareProductReleaseFamily.spectatorOutput, HoareProductReleaseFamily.spectator,
      Bool.false_eq_true, if_false, if_true, Writer.wires, pprAddrBand, pprPPBand,
      wires_range_q _ _ _ _ _ 0 (HoareProductReleaseFamily.keepBase v) (valN_lit _ _ _ _)
        (HoareProductReleaseFamily.prefix_value F c v hv),
      wires_range_q _ _ _ _ _ (HoareProductReleaseFamily.endRecord v) (v "dim") he (va "dim"),
      wires_range_q _ _ _ _ _ (v "addrBase") (v "addrBase" + v "k") (va "addrBase")
        (valN_add _ _ _ _ _ _ _ (va "addrBase") (va "k")),
      wires_range_q _ _ _ _ _ (v "ppBase") (v "ppBase" + 2 ^ v "k") (va "ppBase")
        (valN_add _ _ _ _ _ _ _ (va "ppBase")
          (valN_pow _ _ _ _ _ 2 (v "k") (valN_lit _ _ _ _) (va "k"))),
      Nat.sub_zero, Nat.add_sub_cancel_left]

theorem spectator_output_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (computed : Bool)
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ HoareProductReleaseFamily.keepBase v)
    (hkeep : HoareProductReleaseFamily.keepBase v ≤ v "cb")
    (hfit : HoareProductReleaseFamily.endRecord v ≤ v "dim") (q : Nat) :
    q ∈ Ket.wires gDefsHere F c
      (family "dim" (HoareProductReleaseFamily.spectatorOutput computed)) ↔
      q < HoareProductReleaseFamily.keepBase v ∨
        (HoareProductReleaseFamily.endRecord v ≤ q ∧ q < v "dim") := by
  apply family_mem_of_constant F c v hv "dim" _ q
  intro z a
  rw [spectator_wires F (context c (z, a)) (values v (z, a))
    (context_values c v (z, a) hv) computed]
  simp [values, HoareProductReleaseFamily.keepBase, HoareProductReleaseFamily.endRecord,
    List.mem_append, stride_mem]
  have hp := Nat.two_pow_pos (v "k")
  unfold HoareProductReleaseFamily.keepBase at hcb hkeep
  unfold HoareProductReleaseFamily.endRecord at hfit
  omega

theorem spectator_input_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (hsep : v "addrBase" + v "k" ≤ v "ppBase")
    (hcb : v "ppBase" + 2 ^ v "k" ≤ HoareProductReleaseFamily.keepBase v)
    (hkeep : HoareProductReleaseFamily.keepBase v ≤ v "cb")
    (hfit : HoareProductReleaseFamily.endRecord v ≤ v "dim") (q : Nat) :
    q ∈ Ket.wires gDefsHere F c
      (family "dim" HoareProductReleaseFamily.spectatorInput) ↔
      q < HoareProductReleaseFamily.keepBase v ∨ (v "cb" ≤ q ∧ q < v "dim") := by
  apply family_mem_of_constant F c v hv "dim" _ q
  intro z a
  change q ∈ Writer.wires gDefsHere F (context c (z, a))
    (HoareProductReleaseFamily.spectatorOutput true) ++
      recordBand.wires gDefsHere F (context c (z, a)) ↔ _
  rw [spectator_wires F (context c (z, a)) (values v (z, a))
    (context_values c v (z, a) hv) true,
    record_wires F (context c (z, a)) (values v (z, a)) (context_values c v (z, a) hv)]
  simp [values, HoareProductReleaseFamily.keepBase, HoareProductReleaseFamily.endRecord,
    List.mem_append, stride_mem]
  have hp := Nat.two_pow_pos (v "k")
  unfold HoareProductReleaseFamily.keepBase at hcb hkeep
  unfold HoareProductReleaseFamily.endRecord at hfit
  omega

#verify_clean spectator_wires
#verify_clean spectator_output_mem
#verify_clean spectator_input_mem

end FormalRV.Audit.Gidney2025.HoareProductFamilyFootprint
