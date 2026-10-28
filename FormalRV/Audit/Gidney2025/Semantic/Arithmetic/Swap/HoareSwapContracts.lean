import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeContract
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Swap.HoareSwapChain

/-!
# Parsed swap rows proved from the three cascade contracts

This module proves the parsed swap rows by consuming all three parsed cascade contracts, with the
intermediate coherent states and unchanged amplitudes explicit. It parses `gidneySwapRow` from the
Gidney2025 program and proves `geometry_of_requires` (the parent `requires` gives every child's
cross-index separation, at arbitrary strides); `block_of_chain` interprets the source only after the
coherent child chain has been supplied. `gidney_lower` identifies the real parent body with the sequence
whose intermediate states `chain` proves, and `gidney_source_coverage` covers this two-gadget source
subgraph and no other reachable gadget. The Gidney2025 `accYSwapG` row is the full-register spectator
row; its proof from the three cascade rows and its caller readings are in `HoareSwapFullRow`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.HoareSwapContracts

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.Hoare
open Gidney2025.HoareCascadeContract (Geometry)
open scoped BigOperators Matrix
open Gidney2025.HoareCascadeCells (state)
open Gidney2025.HoareCascadeFamily (vector assertion source_family)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)

qparmspec_def gidneySwapRow from "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  for "accYSwapG"

def context (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("bits", (v "bits" : ℂ)),
    ("aBase", (v "aBase" : ℂ)), ("aStride", (v "aStride" : ℂ)),
    ("yBase", (v "yBase" : ℂ)), ("yStride", (v "yStride" : ℂ))] ++ c.vars }

/-- The parent requires proves every child's cross-index separation, at arbitrary strides. -/
theorem geometry_of_requires (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hr : SProp'.holds de F (context c v)
      gidneySwapRow.requires) : Geometry (forward v) := by
  unfold gidneySwapRow at hr
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
    evalF_add_any, evalF_mul_any, context, Ctx.withVar, Ctx.lookupVar,
    List.cons_append, List.nil_append, List.find?_cons, String.reduceBEq,
    Option.map_some, Option.getD_some, ← Nat.cast_mul, ← Nat.cast_add,
    toI_natCast, toN_natCast] at hr
  obtain ⟨ha, hy, hf, hs⟩ := hr
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hy,
    fun i hi ↦ by exact_mod_cast (hf i hi).1,
    fun i hi ↦ by exact_mod_cast (hf i hi).2,
    fun i j hi hj ↦ by exact_mod_cast hs i hi j hj⟩

def aBand : Band := .strided .q (.var "aBase")
  (.add (.var "aBase") (.mul (.var "aStride") (.var "bits"))) (.var "aStride")
def yBand : Band := .strided .q (.var "yBase")
  (.add (.var "yBase") (.mul (.var "yStride") (.var "bits"))) (.var "yStride")
theorem band_values (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Geometry (forward v)) (z : ℂ) :
    let cc := (context c v).withVar "z" z
    Band.wires de F cc aBand = strideWires (v "aBase") (v "aStride") (v "bits") ∧
    Band.wires de F cc yBand = strideWires (v "yBase") (v "yStride") (v "bits") := by
  constructor
  · rw [aBand, wires_strided_q _ _ _ _ _ _ (v "aBase")
      (v "aBase" + v "aStride" * v "bits") (v "aStride")
      (by simp [evalF_var_any, context, Ctx.withVar, Ctx.lookupVar])
      (by simp [evalF_var_any, evalF_add_any, evalF_mul_any, context, Ctx.withVar,
        Ctx.lookupVar, Nat.cast_add, Nat.cast_mul])
      (by simp [evalF_var_any, context, Ctx.withVar, Ctx.lookupVar]) h.control_stride,
      Nat.add_sub_cancel_left, stride_cells (v "bits") (v "aStride") h.control_stride]
  · rw [yBand, wires_strided_q _ _ _ _ _ _ (v "yBase")
      (v "yBase" + v "yStride" * v "bits") (v "yStride")
      (by simp [evalF_var_any, context, Ctx.withVar, Ctx.lookupVar])
      (by simp [evalF_var_any, evalF_add_any, evalF_mul_any, context, Ctx.withVar,
        Ctx.lookupVar, Nat.cast_add, Nat.cast_mul])
      (by simp [evalF_var_any, context, Ctx.withVar, Ctx.lookupVar]) h.target_stride,
      Nat.add_sub_cancel_left, stride_cells (v "bits") (v "yStride") h.target_stride]

def bound : SExpr := .pow (.lit 2) (.mul (.lit 2) (.var "bits"))
def low : SExpr := .mod (.var "z") (.pow (.lit 2) (.var "bits"))
def high : SExpr := .shr (.var "z") (.var "bits")
def family (left right : SExpr) : Ket :=
  .sum "z" bound (.smul (.amp "α" (.var "z"))
    (.w (.tensor (.ketE left aBand) (.ketE right yBand))))

theorem bound_value (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) :
    SExpr.evalF de F (context c v) bound = ((2 ^ (2 * v "bits") : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 (2 * v "bits") (valN_lit _ _ _ _)
    (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by simp [context, Ctx.lookupVar])))

theorem operand_values (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat) (z : Nat) :
    SExpr.evalF de F ((context c v).withVar "z" (z : ℂ)) low =
        ((z % 2 ^ v "bits" : Nat) : ℂ) ∧
    SExpr.evalF de F ((context c v).withVar "z" (z : ℂ)) high =
        ((z >>> v "bits" : Nat) : ℂ) := by
  let cc := (context c v).withVar "z" (z : ℂ)
  have vz : SExpr.evalF de F cc (.var "z") = (z : ℂ) := by
    simp [cc, context, Ctx.withVar, Ctx.lookupVar, evalF_var_any]
  have vn : SExpr.evalF de F cc (.var "bits") = (v "bits" : ℂ) := by
    simp [cc, context, Ctx.withVar, Ctx.lookupVar, evalF_var_any]
  constructor
  · exact valN_mod _ _ _ _ _ _ _ vz
      (valN_pow _ _ _ _ _ 2 (v "bits") (valN_lit _ _ _ _) vn) (Nat.two_pow_pos _)
  · simpa only [Nat.shiftRight_eq_div_pow] using valN_shr _ _ _ _ _ _ _ vz vn

theorem family_rest (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Geometry (forward v)) (left right : SExpr) :
    restWires (v "dim") (Ket.wires de F (context c v) (family left right)) =
      restWires (v "dim") (Gidney2025.HoareCascadeFamily.wires (forward v)) := by
  have hm (q : Nat) : q ∈ Ket.wires de F (context c v) (family left right) ↔
      q ∈ Gidney2025.HoareCascadeFamily.wires (forward v) := by
    simp only [family, Ket.wires, List.mem_flatMap]
    constructor
    · rintro ⟨z, _, hz⟩
      simpa only [Writer.wires, (band_values de F c v h z).1,
        (band_values de F c v h z).2, Gidney2025.HoareCascadeFamily.wires, forward] using hz
    · intro hq
      refine ⟨0, ?_, ?_⟩
      · simp only [bound_value, toN_natCast, List.bind_eq_flatMap, List.pure_def,
          List.mem_flatMap, List.mem_range, List.mem_singleton]
        exact ⟨0, Nat.two_pow_pos _, by simp⟩
      · simpa only [Writer.wires, (band_values de F c v h 0).1,
          (band_values de F c v h 0).2, Gidney2025.HoareCascadeFamily.wires, forward] using hq
  unfold restWires
  apply List.filter_congr
  intro q hq
  simp only [hm]

theorem family_vector (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Geometry (forward v)) (left right : SExpr) (x y : Nat → Nat)
    (hx : ∀ z : Nat, SExpr.evalF de F ((context c v).withVar "z" (z : ℂ)) left = (x z : ℂ))
    (hy : ∀ z : Nat, SExpr.evalF de F ((context c v).withVar "z" (z : ℂ)) right = (y z : ℂ)) :
    Ket.toVec de F (context c v) (v "dim") (family left right) =
      vector (forward v) (Finset.range (2 ^ (2 * v "bits"))) (c.lookupAmp "α") x y := by
  rw [family, sum_toVec _ _ _ _ _ _ _ _ (bound_value de F c v)]
  apply Finset.sum_congr rfl
  intro z hz
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl]
  have ha : SExpr.evalF de F ((context c v).withVar "z" (z : ℂ))
      (.amp "α" (.var "z")) = c.lookupAmp "α" z := by
    simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar, Ctx.lookupAmp, context, toN_natCast]
  rw [ha]
  congr 2
  simp only [basisOf, (band_values de F c v h (z : ℂ)).1,
    (band_values de F c v h (z : ℂ)).2, hx z, hy z, toN_natCast, state, forward]

theorem family_assertion (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (h : Geometry (forward v)) (left right : SExpr) (x y : Nat → Nat)
    (hx : ∀ z : Nat, SExpr.evalF de F ((context c v).withVar "z" (z : ℂ)) left = (x z : ℂ))
    (hy : ∀ z : Nat, SExpr.evalF de F ((context c v).withVar "z" (z : ℂ)) right = (y z : ℂ)) :
    satisfiesKetStab de F (context c v) (v "dim") (family left right) =
      assertion (forward v) (Finset.range (2 ^ (2 * v "bits"))) (c.lookupAmp "α") x y := by
  unfold satisfiesKetStab
  rw [family_rest de F c v h, family_vector de F c v h left right x y hx hy]
  rfl

/-- Interpret the source only after the coherent child chain has been supplied. -/
theorem block_of_chain (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (v : String → Nat)
    (hb : b.binders = gidneySwapRow.binders) (hr : b.requires = gidneySwapRow.requires)
    (ha : b.assumes = some { ket := family low high })
    (he : b.ensures = some { ket := family high low })
    (hchain : Geometry (forward v) → ∀ α : Nat → ℂ,
      Triple (assertion (forward v) (Finset.range (2 ^ (2 * v "bits"))) α
        (fun z ↦ z % 2 ^ v "bits") (fun z ↦ z >>> v "bits")) (command v)
        (assertion (forward v) (Finset.range (2 ^ (2 * v "bits"))) α
          (fun z ↦ z >>> v "bits") (fun z ↦ z % 2 ^ v "bits"))) :
    Block b de F (context c v) (v "dim") (command v) := by
  unfold Block
  rw [hb]
  change ∀ α : Nat → ℂ, _
  intro α hreq
  let ca : Ctx := { c with amps := ("α", α) :: c.amps }
  change SProp'.holds de F (context ca v) b.requires at hreq
  rw [hr] at hreq
  have h := geometry_of_requires de F ca v hreq
  have hp := family_assertion de F ca v h low high _ _
    (fun z ↦ (operand_values de F ca v z).1) (fun z ↦ (operand_values de F ca v z).2)
  have hq := family_assertion de F ca v h high low _ _
    (fun z ↦ (operand_values de F ca v z).2) (fun z ↦ (operand_values de F ca v z).1)
  have hamp : ca.lookupAmp "α" = α := by simp [ca, Ctx.lookupAmp]
  rw [hamp] at hp hq
  change BlockAt b de F (context ca v) (v "dim") (command v)
  intro ρ hρ
  rw [ha] at hρ
  change satisfiesKetStab de F (context ca v) _ (family low high) ρ at hρ
  rw [hp] at hρ
  have hout := hchain h α ρ hρ
  rw [he]
  change satisfiesKetStab de F (context ca v) _ (family high low) _
  rw [hq]
  exact hout

theorem high_lt (n z : Nat) (hz : z < 2 ^ (2 * n)) : z >>> n < 2 ^ n := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]
  simpa only [show 2 * n = n + n by omega, pow_add] using hz

def call (v : String → Nat) : Circ := .call "accYSwapG"
  [.lit (v "bits"), .lit (v "aBase"), .lit (v "aStride"),
    .lit (v "yBase"), .lit (v "yStride")] .idM

def forwardCall (v : String → Nat) : Circ := .call "cxCascade"
  [.lit (v "bits"), .lit (v "aStride"), .lit (v "aBase"),
    .lit (v "yStride"), .lit (v "yBase")] .idM
def reverseCall (v : String → Nat) : Circ := .call "cxCascade"
  [.lit (v "bits"), .lit (v "yStride"), .lit (v "yBase"),
    .lit (v "aStride"), .lit (v "aBase")] .idM

/-- The real parent body is the same sequence whose intermediate states `chain` proves. -/
theorem gidney_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt Gidney2025.ResourceProof.gGadgets aenv (G + 6) env (call v)).toBaseCom
      aenv (v "dim") env 0 = some (command v) := by
  have h : elabAt Gidney2025.ResourceProof.gGadgets aenv (G + 6) env (call v) =
      .seq (elabAt Gidney2025.ResourceProof.gGadgets aenv (G + 4) env (forwardCall v))
        (.seq (elabAt Gidney2025.ResourceProof.gGadgets aenv (G + 3) env (reverseCall v))
          (elabAt Gidney2025.ResourceProof.gGadgets aenv (G + 3) env (forwardCall v))) := rfl
  rw [h]
  apply toBaseCom_seq
  · exact Gidney2025.HoareCascadeContract.call_lower (G + 1) (forward v) aenv env _ rfl
  · apply toBaseCom_seq
    · exact Gidney2025.HoareCascadeContract.call_lower G (reverse v) aenv env _ rfl
    · exact Gidney2025.HoareCascadeContract.call_lower G (forward v) aenv env _ rfl

/-- Coverage of this two-gadget source subgraph, including nested calls and arity.
This deliberately makes no claim about the other reachable paper gadgets. -/
theorem gidney_source_coverage :
    let rows := [gidneySwapRow, Gidney2025.SemanticProof.gCxCascReq]
    let gs := Gidney2025.ResourceProof.gGadgets.filter
      (fun d ↦ rows.any (fun row ↦ row.unit == d.name))
    ∀ row ∈ rows, row.assumes.isSome = true ∧ row.ensures.isSome = true ∧
      ∃ d, GadgetEnv.find gs row.unit = some d ∧ d.body.callsWellFormed gs = true := by
  dsimp only
  intro row hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, _, rfl, rfl⟩

#verify_clean gidney_source_coverage

end FormalRV.Audit.HoareSwapContracts
