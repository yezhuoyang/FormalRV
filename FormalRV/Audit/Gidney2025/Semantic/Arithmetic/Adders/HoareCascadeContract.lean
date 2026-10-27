import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.CxCascade
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.PhaseProducts.AnfFoldValue
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter
import FormalRV.QParamSpec.Basis.BasisAct

/-!
# The parsed coherent cascade row at spectator scope

This module proves the parsed coherent `cxCascade` row at spectator scope: the family is
`Σ z < 2^dim . Σ x < 2^(2*n) . α(z + 2^dim*x)` with `|z⟩_q[0, dim)` first and the two bands after it, so
every wire is named (`names_all`) and a coherent parent can present its entangled superposition to the row.
The geometry is derived at the call context (`Geometry`, `geometry_iff`); the circuit action is
`ccEnc_step_on` (`action`), applied to the whole superposition through `superOf_map`. `block` is the row on
every admitted superposition, `call_lower` evaluates the caller's arguments before the cascade lowering, and
`parsed_call_contract` binds the contract to the parsed gadget and the evaluated call.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.HoareCascadeContract

open scoped BigOperators Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisCascade
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf superOf)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open SemanticProof

def context (c : Ctx) (v : String → Nat) : Ctx :=
  { c with vars := [("dim", (v "dim" : ℂ)), ("n", (v "n" : ℂ)),
    ("cBase", (v "cBase" : ℂ)), ("cStride", (v "cStride" : ℂ)),
    ("tBase", (v "tBase" : ℂ)), ("tStride", (v "tStride" : ℂ))] ++ c.vars }

structure Geometry (v : String → Nat) : Prop where
  control_stride : 0 < v "cStride"
  target_stride : 0 < v "tStride"
  control_fit : ∀ i < v "n", v "cBase" + v "cStride" * i < v "dim"
  target_fit : ∀ i < v "n", v "tBase" + v "tStride" * i < v "dim"
  separated : ∀ i j, i < v "n" → j < v "n" →
    v "cBase" + v "cStride" * i ≠ v "tBase" + v "tStride" * j

theorem geometry_iff (F : Nat) (c : Ctx) (v : String → Nat) :
    SProp'.holds gDefs F (context c v) gCxCascReq.requires ↔ Geometry v := by
  unfold gCxCascReq
  simp only [SProp'.holds, CmpOp.rel, evalF_var_any, evalF_lit_any,
    evalF_add_any, evalF_mul_any, context, Ctx.withVar, Ctx.lookupVar,
    List.cons_append, List.nil_append, List.find?_cons, String.reduceBEq,
    Option.map_some, Option.getD_some, ← Nat.cast_mul, ← Nat.cast_add,
    toI_natCast, toN_natCast]
  constructor
  · rintro ⟨hc, ht, hf, hs⟩
    exact ⟨by omega, by omega, fun i hi ↦ by exact_mod_cast (hf i hi).1,
      fun i hi ↦ by exact_mod_cast (hf i hi).2,
      fun i j hi hj ↦ by exact_mod_cast hs i hi j hj⟩
  · intro h
    exact ⟨by exact_mod_cast h.control_stride, by exact_mod_cast h.target_stride,
      fun i hi ↦ ⟨by exact_mod_cast h.control_fit i hi, by exact_mod_cast h.target_fit i hi⟩,
      fun i hi j hj ↦ by exact_mod_cast h.separated i j hi hj⟩

/-- the parsed family at a target expression: `ccFamily` under the module's name. -/
abbrev family (target : SExpr) : Ket := ccFamily target

noncomputable def command (v : String → Nat) : BaseCom (v "dim") :=
  gateCom (v "dim") (ascGate
    (cascGateS (v "cBase") (v "cStride") (v "tBase") (v "tStride")) (v "n"))

/-- the family's context at the member `(z, x)`. -/
abbrev ctxZX (c : Ctx) (v : String → Nat) (z x : ℂ) : Ctx :=
  ((context c v).withVar "z" z).withVar "x" x

theorem ctxZX_z (F : Nat) (c : Ctx) (v : String → Nat) (z x : ℂ) :
    SExpr.evalF gDefs F (ctxZX c v z x) (.var "z") = z := by
  simp [evalF_var_any, ctxZX, context, Ctx.withVar, Ctx.lookupVar]

theorem ctxZX_x (F : Nat) (c : Ctx) (v : String → Nat) (z x : ℂ) :
    SExpr.evalF gDefs F (ctxZX c v z x) (.var "x") = x := by
  simp [evalF_var_any, ctxZX, context, Ctx.withVar, Ctx.lookupVar]

theorem ctxZX_var (F : Nat) (c : Ctx) (v : String → Nat) (z x : ℂ) (s : String)
    (hs : s ∈ ["dim", "n", "cBase", "cStride", "tBase", "tStride"]) :
    SExpr.evalF gDefs F (ctxZX c v z x) (.var s) = (v s : ℂ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalF_var_any, ctxZX, context, Ctx.withVar, Ctx.lookupVar]

theorem band_values (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v) (z x : ℂ) :
    Band.wires gDefs F (ctxZX c v z x) ccCBand =
      strideWires (v "cBase") (v "cStride") (v "n") ∧
    Band.wires gDefs F (ctxZX c v z x) ccTBand =
      strideWires (v "tBase") (v "tStride") (v "n") ∧
    Band.wires gDefs F (ctxZX c v z x) (.range .q (.lit 0) (.var "dim")) =
      List.range (v "dim") := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ccCBand, wires_strided_q _ _ _ _ _ _ (v "cBase")
      (v "cBase" + v "cStride" * v "n") (v "cStride")
      (ctxZX_var F c v z x "cBase" (by simp))
      (valN_add _ _ _ _ _ _ _ (ctxZX_var F c v z x "cBase" (by simp))
        (valN_mul _ _ _ _ _ _ _ (ctxZX_var F c v z x "cStride" (by simp))
          (ctxZX_var F c v z x "n" (by simp))))
      (ctxZX_var F c v z x "cStride" (by simp)) h.control_stride,
      Nat.add_sub_cancel_left, stride_cells _ _ h.control_stride]
  · rw [ccTBand, wires_strided_q _ _ _ _ _ _ (v "tBase")
      (v "tBase" + v "tStride" * v "n") (v "tStride")
      (ctxZX_var F c v z x "tBase" (by simp))
      (valN_add _ _ _ _ _ _ _ (ctxZX_var F c v z x "tBase" (by simp))
        (valN_mul _ _ _ _ _ _ _ (ctxZX_var F c v z x "tStride" (by simp))
          (ctxZX_var F c v z x "n" (by simp))))
      (ctxZX_var F c v z x "tStride" (by simp)) h.target_stride,
      Nat.add_sub_cancel_left, stride_cells _ _ h.target_stride]
  · rw [wires_range_q _ _ _ _ _ 0 (v "dim") (valN_lit _ _ _ _)
      (ctxZX_var F c v z x "dim" (by simp)), Nat.sub_zero, strideWires_zero_one]

theorem dim_bound (F : Nat) (c : Ctx) (v : String → Nat) :
    SExpr.evalF gDefs F (context c v) ccDimBound = ((2 ^ v "dim" : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 (v "dim") (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ (by simp [context, Ctx.lookupVar]))

theorem bound_value (F : Nat) (c : Ctx) (v : String → Nat) (z : ℂ) :
    SExpr.evalF gDefs F ((context c v).withVar "z" z) ccBound =
      ((2 ^ (2 * v "n") : Nat) : ℂ) :=
  valN_pow _ _ _ _ _ 2 (2 * v "n") (valN_lit _ _ _ _)
    (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by simp [context, Ctx.withVar, Ctx.lookupVar])))

/-- Resolve the source's recursive XOR, both packed operand values and the amplitude index. -/
theorem operand_values (F : Nat) (c : Ctx) (v : String → Nat) (z x : Nat) :
    SExpr.evalF gDefs (F + (v "n" + 1)) (ctxZX c v z x) ccCVal =
        ((x % 2 ^ v "n" : Nat) : ℂ) ∧
    SExpr.evalF gDefs (F + (v "n" + 1)) (ctxZX c v z x) ccPreT =
        ((x >>> v "n" : Nat) : ℂ) ∧
    SExpr.evalF gDefs (F + (v "n" + 1)) (ctxZX c v z x) ccPostT =
        (xorNN (v "n") (x >>> v "n") (x % 2 ^ v "n") : ℂ) ∧
    SExpr.evalF gDefs (F + (v "n" + 1)) (ctxZX c v z x) ccAmpIdx =
        ((z + 2 ^ v "dim" * x : Nat) : ℂ) := by
  have vx (f : Nat) : SExpr.evalF gDefs f (ctxZX c v z x) (.var "x") = (x : ℂ) :=
    ctxZX_x f c v z x
  have vz (f : Nat) : SExpr.evalF gDefs f (ctxZX c v z x) (.var "z") = (z : ℂ) :=
    ctxZX_z f c v z x
  have vn (f : Nat) : SExpr.evalF gDefs f (ctxZX c v z x) (.var "n") = (v "n" : ℂ) :=
    ctxZX_var f c v z x "n" (by simp)
  have vd (f : Nat) : SExpr.evalF gDefs f (ctxZX c v z x) (.var "dim") = (v "dim" : ℂ) :=
    ctxZX_var f c v z x "dim" (by simp)
  have hc (f : Nat) : SExpr.evalF gDefs f (ctxZX c v z x) ccCVal = ((x % 2 ^ v "n" : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ _ _ (vx f)
      (valN_pow _ _ _ _ _ 2 (v "n") (valN_lit _ _ _ _) (vn f)) (Nat.two_pow_pos _)
  have ht (f : Nat) : SExpr.evalF gDefs f (ctxZX c v z x) ccPreT = ((x >>> v "n" : Nat) : ℂ) := by
    simpa only [Nat.shiftRight_eq_div_pow] using valN_shr _ _ _ _ _ _ _ (vx f) (vn f)
  refine ⟨hc _, ht _, AnfFold.bitXor_value_at _ _ (v "n") F _ _ _ _ (vn _) (ht _) (hc _), ?_⟩
  exact valN_add _ _ _ _ _ _ _ (vz _)
    (valN_mul _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 (v "dim") (valN_lit _ _ _ _) (vd _)) (vx _))

/-! ### the family as a finite superposition -/

abbrev Index := Nat × Nat

def indices (v : String → Nat) : Finset Index :=
  Finset.range (2 ^ v "dim") ×ˢ Finset.range (2 ^ (2 * v "n"))

def encode (v : String → Nat) (p : Index) : Nat := p.1 + 2 ^ v "dim" * p.2

/-- the member `(z, x)` of the family at target value `t x`: the spectator word `z` on every
wire, the packed operand's low half on the control band, `t x` on the target band. -/
noncomputable def label (v : String → Nat) (t : Nat → Nat) (p : Index) : Nat → Bool :=
  writeBits (strideWires (v "tBase") (v "tStride") (v "n")) (t p.2)
    (writeBits (strideWires (v "cBase") (v "cStride") (v "n")) (p.2 % 2 ^ v "n")
      (writeBits (List.range (v "dim")) p.1 (fun _ ↦ false)))

theorem mem_indices (v : String → Nat) (p : Index) :
    p ∈ indices v ↔ p.1 < 2 ^ v "dim" ∧ p.2 < 2 ^ (2 * v "n") := by
  simp [indices, Finset.mem_product]

theorem encode_injective (v : String → Nat) (p q : Index) (hp : p ∈ indices v)
    (hq : q ∈ indices v) (h : encode v p = encode v q) : p = q := by
  rw [mem_indices] at hp hq
  have h1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ v "dim") h
    simpa [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1]
      using this
  have h2 : p.2 = q.2 := by
    have := congrArg (· / 2 ^ v "dim") h
    simpa [encode, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hp.1,
      Nat.div_eq_of_lt hq.1] using this
  exact Prod.ext h1 h2

theorem family_vector (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    (target : SExpr) (t : Nat → Nat)
    (ht : ∀ z x : Nat, SExpr.evalF gDefs (F + (v "n" + 1)) (ctxZX c v z x) target = (t x : ℂ)) :
    Ket.toVec gDefs (F + (v "n" + 1)) (context c v) (v "dim") (family target) =
      ∑ p ∈ indices v, c.lookupAmp "α" (encode v p) • f_to_vec (v "dim") (label v t p) := by
  rw [family, ccFamily, sum_toVec _ _ _ _ _ _ _ _ (dim_bound _ c v)]
  simp only [indices, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  rw [sum_toVec _ _ _ _ _ _ _ _ (bound_value _ c v z)]
  apply Finset.sum_congr rfl
  intro x _
  change Ket.toVec gDefs _ (ctxZX c v z x) _ (.smul _ _) = _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl]
  have ha : SExpr.evalF gDefs (F + (v "n" + 1)) (ctxZX c v z x) (.amp "α" ccAmpIdx) =
      c.lookupAmp "α" (encode v (z, x)) := by
    rw [SExpr.evalF, (operand_values F c v z x).2.2.2, toN_natCast]
    rfl
  rw [ha]
  congr 2
  simp only [basisOf, ccSpect, (band_values _ c v h z x).1, (band_values _ c v h z x).2.1,
    (band_values _ c v h z x).2.2, (operand_values F c v z x).1, ht z x, ctxZX_z,
    toN_natCast, label]

theorem family_density (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    (target : SExpr) (t : Nat → Nat)
    (ht : ∀ z x : Nat, SExpr.evalF gDefs (F + (v "n" + 1)) (ctxZX c v z x) target = (t x : ℂ)) :
    PreparedState gDefs (F + (v "n" + 1)) (context c v) (v "dim") { ket := family target } =
      superOf (v "dim") (indices v) (fun p ↦ c.lookupAmp "α" (encode v p)) (label v t) := by
  change Ket.toVec _ _ _ _ _ * (Ket.toVec _ _ _ _ _)ᴴ = _
  rw [family_vector F c v h target t ht]
  exact (superOf_eq_ket _ _ _ _).symm

/-! ### every wire is named -/

theorem family_mem (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v)
    (target : SExpr) (q : Nat) :
    q ∈ Ket.wires gDefs F (context c v) (family target) ↔ q < v "dim" := by
  simp only [family, ccFamily, Ket.wires, List.mem_flatMap, Writer.wires, List.mem_append]
  constructor
  · rintro ⟨z, _, x, _, hq⟩
    simp only [Writer.wires, ccSpect, (band_values _ c v h z x).1,
      (band_values _ c v h z x).2.1, (band_values _ c v h z x).2.2, List.mem_range,
      strideWires, List.mem_map] at hq
    rcases hq with (hq | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact hq
    · exact h.control_fit i hi
    · exact h.target_fit i hi
  · intro hq
    refine ⟨0, ?_, 0, ?_, ?_⟩
    · simp only [dim_bound, toN_natCast, List.bind_eq_flatMap, List.pure_def,
        List.mem_flatMap, List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · simp only [bound_value, toN_natCast, List.bind_eq_flatMap, List.pure_def,
        List.mem_flatMap, List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · simp only [Writer.wires, ccSpect, (band_values _ c v h 0 0).2.2]
      exact Or.inl (Or.inl (List.mem_range.mpr hq))

theorem names_all (F : Nat) (c : Ctx) (v : String → Nat) (h : Geometry v) (target : SExpr) :
    restWires (v "dim") (Ket.wires gDefs F (context c v) (family target)) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  rw [List.mem_range] at hq
  simp only [decide_eq_true_eq, not_not]
  exact (family_mem F c v h target q).mpr hq

theorem command_avoids (v : String → Nat) (q : Nat)
    (hc : ∀ i < v "n", q ≠ v "cBase" + v "cStride" * i)
    (ht : ∀ i < v "n", q ≠ v "tBase" + v "tStride" * i) :
    ComAvoids q (command v) := by
  suffices ∀ n ≤ v "n", ComAvoids q (gateCom (v "dim") (ascGate
      (cascGateS (v "cBase") (v "cStride") (v "tBase") (v "tStride")) n)) from
    this _ le_rfl
  intro n
  induction n with
  | zero => intro _; exact .cskip
  | succ n ih =>
    intro hn
    exact .useq (ih (by omega)) (.embedU _ ⟨hc n (by omega), ht n (by omega)⟩)

/-! ### the row -/

theorem superOf_congr {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ)
    (F G : ι → Nat → Bool) (h : ∀ i ∈ S, F i = G i) : superOf dim S α F = superOf dim S α G := by
  unfold superOf
  refine Finset.sum_congr rfl (fun x hx ↦ Finset.sum_congr rfl (fun y hy ↦ ?_))
  rw [h x hx, h y hy]

theorem superOf_map {ι : Type} (dim : Nat) (S : Finset ι) (α : ι → ℂ) (F : ι → Nat → Bool)
    (C : BaseCom dim) (π : (Nat → Bool) → Nat → Bool)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      c_eval C (outerOf dim (F x) (F y)) = outerOf dim (π (F x)) (π (F y))) :
    c_eval C (superOf dim S α F) = superOf dim S α (fun x ↦ π (F x)) := by
  unfold superOf
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [c_eval_finset_sum]
  refine Finset.sum_congr rfl (fun y hy ↦ ?_)
  rw [c_eval_smul, h x hx y hy]

theorem command_zero (v : String → Nat) (hn : v "n" = 0) : command v = .cskip := by
  simp [command, hn, ascGate, gateCom]

theorem writeBits_nil (x : Nat) (f : Nat → Bool) : writeBits [] x f = f := rfl

/-- the cascade takes the family's member at `x >> n` to the member at
`bitXor(n, x >> n, x % 2^n)`, whatever the spectator word. -/
theorem action (v : String → Nat) (h : Geometry v) (p : Index) :
    FormalRV.Arithmetic.Gate.applyNat
      (ascGate (cascGateS (v "cBase") (v "cStride") (v "tBase") (v "tStride")) (v "n"))
      (label v (fun x ↦ x >>> v "n") p) =
    label v (fun x ↦ xorNN (v "n") (x >>> v "n") (x % 2 ^ v "n")) p :=
  ccEnc_step_on _ _ _ _ _ _ _ _ h.control_stride h.target_stride h.separated

/-- The parsed coherent source row on every admitted superposition, spectators included. -/
theorem block (F : Nat) (c : Ctx) (v : String → Nat) :
    Block gCxCascReq gDefs (F + (v "n" + 1)) (context c v) (v "dim") (command v) := by
  unfold Block
  rw [cc_binders]
  intro α hr
  let ca : Ctx := { c with amps := ("α", α) :: c.amps }
  change SProp'.holds gDefs _ (context ca v) _ at hr
  have h := (geometry_iff _ ca v).mp hr
  intro ρ hρ
  change satisfiesKetStab gDefs _ (context ca v) _ (family ccPreT) ρ at hρ
  change satisfiesKetStab gDefs _ (context ca v) _ (family ccPostT) (c_eval (command v) ρ)
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (names_all _ ca v h ccPreT)] at hρ
  apply satisfiesKetStab_of_eq
  have hin := family_density F ca v h ccPreT (fun x ↦ x >>> v "n")
    (fun z x ↦ (operand_values F ca v z x).2.1)
  have hout := family_density F ca v h ccPostT
    (fun x ↦ xorNN (v "n") (x >>> v "n") (x % 2 ^ v "n"))
    (fun z x ↦ (operand_values F ca v z x).2.2.1)
  change ρ = PreparedState gDefs _ (context ca v) _ { ket := family ccPreT } at hρ
  change c_eval (command v) ρ = PreparedState gDefs _ (context ca v) _ { ket := family ccPostT }
  rw [hρ, hin, hout]
  by_cases hn : v "n" = 0
  · rw [command_zero v hn]
    change superOf _ _ _ _ = _
    apply superOf_congr
    intro p _
    simp [label, hn, strideWires, writeBits_nil]
  · have h0 : 0 < v "dim" := by have := h.control_fit 0 (by omega); omega
    have hwt := cascGateS_ascGate_wellTyped (v "dim") (v "cBase") (v "cStride") (v "tBase")
      (v "tStride") (v "n") h0 h.control_fit h.target_fit (fun i hi ↦ h.separated i i hi hi)
    unfold command
    rw [superOf_map _ _ _ _ _ _ (fun x _ y _ ↦ IsPairChannel.gateCom _ _ hwt _ _)]
    apply superOf_congr
    intro p _
    exact action v h p

/-- Evaluate the real caller arguments before reusing the maintained cascade lowering. -/
theorem call_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (args : List GExpr) (he : args.map (fun e ↦ e.eval env aenv) =
      [v "n", v "cStride", v "cBase", v "tStride", v "tBase"]) :
    (elabAt gGadgets aenv (G + 3) env (.call "cxCascade" args .idM)).toBaseCom
      aenv (v "dim") env 0 = some (command v) := by
  have hlit : args.map (fun e ↦ GExpr.lit (e.eval env aenv)) =
      [.lit (v "n"), .lit (v "cStride"), .lit (v "cBase"), .lit (v "tStride"),
        .lit (v "tBase")] := by
    simpa only [List.map_map, List.map_cons, List.map_nil] using congrArg (List.map GExpr.lit) he
  obtain ⟨d, hd⟩ : ∃ d, GadgetEnv.find gGadgets "cxCascade" = some d := ⟨_, rfl⟩
  have h := cxCascade_lower (v "dim") (v "n") (v "cStride") (v "cBase")
    (v "tStride") (v "tBase") G env env aenv
  rw [elab_call_idM gGadgets aenv (G + 2) env hd args rfl, hlit]
  rw [elab_call_idM gGadgets aenv (G + 2) env hd _ rfl] at h
  exact h

/-- The universal source contract is bound to the parsed gadget and actual evaluated call. -/
theorem parsed_call_contract (F G : Nat) (c : Ctx) (v : String → Nat)
    (aenv : ArrEnv) (env : VarEnv) (args : List GExpr)
    (he : args.map (fun e ↦ e.eval env aenv) =
      [v "n", v "cStride", v "cBase", v "tStride", v "tBase"]) :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "cxCascade" = some d ∧
      gCxCascReq.unit = d.name ∧ ∃ C : BaseCom (v "dim"),
        (elabAt gGadgets aenv (G + 3) env (.call d.name args .idM)).toBaseCom
          aenv (v "dim") env 0 = some C ∧
        Block gCxCascReq gDefs (F + (v "n" + 1)) (context c v) (v "dim") C :=
  ⟨_, rfl, rfl, command v, call_lower G v aenv env args he, block F c v⟩

#verify_clean geometry_iff
#verify_clean band_values
#verify_clean family_density
#verify_clean names_all
#verify_clean command_avoids
#verify_clean block
#verify_clean parsed_call_contract

end FormalRV.Audit.Gidney2025.HoareCascadeContract
