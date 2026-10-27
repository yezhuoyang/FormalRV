import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxBasis2
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRowBlock

/-!
# Approximate modexp family columns and the wires they name

This module evaluates the approximate modexp row's family columns member by member, and the wires they
name. It defines the input members `A0` and the amplitudes `ainAmp` and `aoutAmp` (the input amplitude
over the mask's norm), computes the family vectors (`famIn_vector`, `famOut_vector`), and relates the
wires each family names to its writer's (`famIn_wires_sub`, `famOut_wires_sub`). The `assumes` names
every wire (`ain_covers`) and the `ensures` every wire but the records (`aout_mem`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.ApproxFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open ResourceProof (gDefs)
open HoareLoop1Contract (mem_stride1 mem_stride3)
open OnePrimeFramed (e3D e3f2 e3f1 eM zs clr clr3 core cwE pW)
open PrimesFramed (e3mb pctx pctx_values pval pval_ne PT mem_PT)
open HoareTailRow (tailWidth)
open HoareReadoutContracts (evalF_div_any)
open HoareQftMeasureValues (evalF_sqrt)

/-- the input family's members -/
def A0 (u : String → Nat) : Finset (Nat × Nat) :=
  Finset.range (2 ^ u "dim") ×ˢ Finset.range (2 ^ u "m")

theorem mem_A0 (u : String → Nat) (x : Nat × Nat) :
    x ∈ A0 u ↔ x.1 < 2 ^ u "dim" ∧ x.2 < 2 ^ u "m" := by
  simp [A0]

/-- an input member's amplitude -/
noncomputable def ainAmp (c : Ctx) (u : String → Nat) (x : Nat × Nat) : ℂ :=
  c.lookupAmp "α" (x.1 + 2 ^ u "dim" * x.2)

/-- an output member's amplitude: the input amplitude over the mask's norm -/
noncomputable def aoutAmp (c : Ctx) (u : String → Nat) (x : Nat × Nat × Nat) : ℂ :=
  c.lookupAmp "α" (x.1 + 2 ^ u "dim" * x.2.1) / (Real.sqrt ((2 : ℝ) ^ u "maskBits") : ℂ)

section fam
variable (FL : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
include hu

/-- the input family's vector -/
theorem famIn_vector :
    Ket.toVec gDefs FL c (u "dim") famIn =
      ∑ x ∈ A0 u, ainAmp c u x •
        f_to_vec (u "dim") (basisOf gDefs FL (actx c x) aIn (fun _ ↦ false)) := by
  rw [famIn, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "dim") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hu "dim")))]
  simp only [A0, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hm : (c.withVar "z" (z : ℂ)).lookupVar "m" = (u "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hu "m"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "m") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hm))]
  apply Finset.sum_congr rfl
  intro y _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ aIn_basis]
  congr 1
  have hw' := actx_values c u hu (z, y)
  have hvv : ∀ t, t ∉ ["z", "y"] → (actx c (z, y)).lookupVar t = (u t : ℂ) :=
    fun t ht => by rw [hw', aval_ne u _ t ht]
  have hidx : SExpr.evalF gDefs FL (actx c (z, y)) aIdx = ((z + 2 ^ u "dim" * y : Nat) : ℂ) := by
    unfold aIdx; valn hvv, hw'
  show SExpr.evalF gDefs FL (actx c (z, y)) (.amp "α" aIdx) = _
  rw [SExpr.evalF, hidx, toN_natCast]
  rfl

/-- the output family's vector -/
theorem famOut_vector :
    Ket.toVec gDefs FL c (u "dim") famOut =
      ∑ x ∈ PT u, aoutAmp c u x •
        f_to_vec (u "dim") (basisOf gDefs FL (pctx c x) aOut (fun _ ↦ false)) := by
  rw [famOut, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "dim") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hu "dim")))]
  simp only [PT, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hm : (c.withVar "z" (z : ℂ)).lookupVar "m" = (u "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hu "m"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "m") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hm))]
  apply Finset.sum_congr rfl
  intro y _
  have hmb : ((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)).lookupVar "maskBits" =
      (u "maskBits" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hu "maskBits"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "maskBits") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hmb))]
  apply Finset.sum_congr rfl
  intro s _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ aOut_basis]
  congr 1
  have hw' := pctx_values c u hu (z, y, s)
  have hvv : ∀ t, t ∉ ["z", "y", "s"] → (pctx c (z, y, s)).lookupVar t = (u t : ℂ) :=
    fun t ht => by rw [hw', pval_ne u _ t ht]
  have hidx : SExpr.evalF gDefs FL (pctx c (z, y, s)) aIdx =
      ((z + 2 ^ u "dim" * y : Nat) : ℂ) := by
    unfold aIdx; valn hvv, hw'
  have hp : SExpr.evalF gDefs FL (pctx c (z, y, s)) (.pow (.lit 2) (.var "maskBits")) =
      ((2 ^ u "maskBits" : Nat) : ℂ) := by valn hvv, hw'
  show SExpr.evalF gDefs FL (pctx c (z, y, s)) (.mul (.amp "α" aIdx) normE) = _
  rw [evalF_mul_any, SExpr.evalF, hidx, toN_natCast, normE, evalF_div_any, evalF_sqrt, hp,
    Complex.natCast_re, evalF_lit_any]
  simp only [aoutAmp, pctx, Ctx.withVar, Ctx.lookupAmp, Nat.cast_pow, Nat.cast_ofNat]
  ring

omit hu in
/-- a wire the input family names is its writer's at some member -/
theorem famIn_wires_sub (q : Nat) (hq : q ∈ Ket.wires gDefs FL c famIn) :
    ∃ x : Nat × Nat, q ∈ Writer.wires gDefs FL (actx c x) aIn := by
  simp only [famIn, Ket.wires, List.mem_flatMap] at hq
  obtain ⟨a1, ha1, a2, ha2, hq⟩ := hq
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at ha1 ha2
  obtain ⟨k1, -, rfl⟩ := ha1
  obtain ⟨k2, -, rfl⟩ := ha2
  exact ⟨(k1, k2), hq⟩

/-- a wire the input writer names at the zero member is named by the family -/
theorem famIn_wires_of (q : Nat) (hq : q ∈ Writer.wires gDefs FL (actx c (0, 0)) aIn) :
    q ∈ Ket.wires gDefs FL c famIn := by
  have hm : (c.withVar "z" ((0 : Nat) : ℂ)).lookupVar "m" = (u "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hu "m"
  have b1 := valN_pow gDefs FL c (.lit 2) (.var "dim") 2 (u "dim") (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ (hu "dim"))
  have b2 := valN_pow gDefs FL (c.withVar "z" ((0 : Nat) : ℂ)) (.lit 2) (.var "m") 2 (u "m")
    (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hm)
  simp only [famIn, Ket.wires, List.mem_flatMap]
  refine ⟨((0 : Nat) : ℂ), ?_, ((0 : Nat) : ℂ), ?_, hq⟩
  · simp only [valN_toN b1, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, rfl⟩
  · simp only [valN_toN b2, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, rfl⟩

omit hu in
/-- a wire the output family names is its writer's at some member -/
theorem famOut_wires_sub (q : Nat) (hq : q ∈ Ket.wires gDefs FL c famOut) :
    ∃ x : Nat × Nat × Nat, q ∈ Writer.wires gDefs FL (pctx c x) aOut := by
  simp only [famOut, Ket.wires, List.mem_flatMap] at hq
  obtain ⟨a1, ha1, a2, ha2, a3, ha3, hq⟩ := hq
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at ha1 ha2 ha3
  obtain ⟨k1, -, rfl⟩ := ha1
  obtain ⟨k2, -, rfl⟩ := ha2
  obtain ⟨k3, -, rfl⟩ := ha3
  exact ⟨(k1, k2, k3), hq⟩

/-- a wire the output writer names at the zero member is named by the family -/
theorem famOut_wires_of (q : Nat) (hq : q ∈ Writer.wires gDefs FL (pctx c (0, 0, 0)) aOut) :
    q ∈ Ket.wires gDefs FL c famOut := by
  have hm : (c.withVar "z" ((0 : Nat) : ℂ)).lookupVar "m" = (u "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hu "m"
  have hmb : ((c.withVar "z" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ)).lookupVar "maskBits" =
      (u "maskBits" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hu "maskBits"
  have b1 := valN_pow gDefs FL c (.lit 2) (.var "dim") 2 (u "dim") (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ (hu "dim"))
  have b2 := valN_pow gDefs FL (c.withVar "z" ((0 : Nat) : ℂ)) (.lit 2) (.var "m") 2 (u "m")
    (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hm)
  have b3 := valN_pow gDefs FL ((c.withVar "z" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ))
    (.lit 2) (.var "maskBits") 2 (u "maskBits") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hmb)
  simp only [famOut, Ket.wires, List.mem_flatMap]
  refine ⟨((0 : Nat) : ℂ), ?_, ((0 : Nat) : ℂ), ?_, ((0 : Nat) : ℂ), ?_, hq⟩
  · simp only [valN_toN b1, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, rfl⟩
  · simp only [valN_toN b2, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, rfl⟩
  · simp only [valN_toN b3, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, rfl⟩

end fam

section wires
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (L : ALay u) (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D")
  (ha : 2 ≤ u "W3a")
include hFL hu L hD hcl ha

/-- the `assumes` names every wire -/
theorem ain_covers (x : Nat × Nat) (q : Nat) (hq : q < u "dim") :
    q ∈ Writer.wires gDefs FL (actx c x) aIn := by
  have G := L.G
  set cx := actx c x with hcx
  have hw := actx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y"] → cx.lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, aval_ne u x s hs]
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_top; have := G.top_dim; have := G.top_cb; have := G.recs; have := G.rec_top
  have := G.recTop_dim; have := G.help_addr; have := G.addr_pp; have := G.pp_top
  have := L.crec
  have hmb := G.mb_f
  have eM' : SExpr.evalF gDefs FL cx eM = ((u "expBase" + u "m" : Nat) : ℂ) := by
    unfold eM; valn hvv, hw
  have e3D' : SExpr.evalF gDefs FL cx e3D = ((u "dlogBase" + 3 * (u "D" + 2) : Nat) : ℂ) := by
    unfold e3D; valn hvv, hw
  have e3f2' : SExpr.evalF gDefs FL cx e3f2 = ((u "accBase" + 3 * (u "f" + 2) : Nat) : ℂ) := by
    unfold e3f2; valn hvv, hw
  have e3mb' : SExpr.evalF gDefs FL cx e3mb = ((u "accBase" + 3 * u "maskBits" : Nat) : ℂ) := by
    unfold e3mb; valn hvv, hw
  have ecw := ecwa_in FL hFL c u hu hD hcl ha x
  have vr (s : String) (h : s ∉ ["z", "y"]) :
      SExpr.evalF gDefs FL cx (.var s) = (u s : ℂ) := valN_var _ _ _ _ _ (hvv s h)
  have lit (n : Nat) := valN_lit gDefs FL cx n
  have e1 (a : SExpr) (k n : Nat) (h : SExpr.evalF gDefs FL cx a = (n : ℂ)) :
      SExpr.evalF gDefs FL cx (.add a (.lit k)) = ((n + k : Nat) : ℂ) :=
    valN_add _ _ _ _ _ _ _ h (lit k)
  have w1 := wires_range_q gDefs FL cx _ _ _ _ (lit 0) (vr "expBase" (by decide))
  have w2 := wires_range_q gDefs FL cx _ _ _ _ (vr "expBase" (by decide)) eM'
  have w3 := wires_range_q gDefs FL cx _ _ _ _ eM' (vr "dlogBase" (by decide))
  have w4 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (vr "dlogBase" (by decide)) e3D' (lit 3)
    (by decide)
  have w5 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 1 _ (vr "dlogBase" (by decide)))
    (e1 _ 1 _ e3D') (lit 3) (by decide)
  have w6 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 2 _ (vr "dlogBase" (by decide)))
    (e1 _ 2 _ e3D') (lit 3) (by decide)
  have w7 := wires_range_q gDefs FL cx _ _ _ _ e3D' (vr "accBase" (by decide))
  have w8 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (vr "accBase" (by decide)) e3f2' (lit 3)
    (by decide)
  have w9 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 1 _ (vr "accBase" (by decide)))
    (e1 _ 1 _ e3mb') (lit 3) (by decide)
  have w10 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 1 _ e3mb') (e1 _ 1 _ e3f2') (lit 3)
    (by decide)
  have w11 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 2 _ (vr "accBase" (by decide)))
    (e1 _ 2 _ e3f2') (lit 3) (by decide)
  have w12 := wires_range_q gDefs FL cx _ _ _ _ e3f2' (vr "resBase" (by decide))
  have w13 := wires_range_q gDefs FL cx _ _ _ _ (vr "resBase" (by decide))
    (vr "helpBase" (by decide))
  have w14 := wires_range_q gDefs FL cx _ _ _ _ (vr "helpBase" (by decide))
    (vr "addrBase" (by decide))
  have w15 := wires_range_q gDefs FL cx _ _ _ _ (vr "addrBase" (by decide))
    (vr "ppBase" (by decide))
  have w16 := wires_range_q gDefs FL cx _ _ _ _ (vr "ppBase" (by decide)) (vr "top" (by decide))
  have w17 := wires_range_q gDefs FL cx _ _ _ _ (vr "top" (by decide)) (vr "cb" (by decide))
  have w18 := wires_range_q gDefs FL cx _ _ _ _ (vr "cb" (by decide)) ecw
  have w19 := wires_range_q gDefs FL cx _ _ _ _ ecw (vr "recBase" (by decide))
  have w20 := wires_range_q gDefs FL cx _ _ _ _ (vr "recBase" (by decide))
    (vr "recTop" (by decide))
  have w21 := wires_range_q gDefs FL cx _ _ _ _ (vr "recTop" (by decide)) (vr "dim" (by decide))
  have n3 : ∀ a k, (a + 3 * (k + 2) + 1 - (a + 1) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n3' : ∀ a k, (a + 3 * (k + 2) + 2 - (a + 2) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n30 : ∀ a k, (a + 3 * (k + 2) - a + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n9 : (u "accBase" + 3 * u "maskBits" + 1 - (u "accBase" + 1) + 3 - 1) / 3 =
      u "maskBits" := by omega
  have n10 : (u "accBase" + 3 * (u "f" + 2) + 1 - (u "accBase" + 3 * u "maskBits" + 1) + 3 - 1) /
      3 = u "f" + 2 - u "maskBits" := by omega
  rw [n30] at w4 w8; rw [n3] at w5; rw [n3'] at w6 w11; rw [n9] at w9; rw [n10] at w10
  simp only [aIn, zs, clr, clr3, Writer.wires, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
    w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, List.mem_append, mem_stride1, mem_stride3]
  omega

/-- the slices below the records name every wire below `cb` -/
theorem aout_mem (x : Nat × Nat × Nat) (q : Nat) :
    q ∈ Writer.wires gDefs FL (pctx c x) aOut ↔
      q < u "dim" ∧ ¬ (u "cb" ≤ q ∧ q < u "cb" + (u "P" * pW u + tailWidth u)) ∧
        ¬ (u "recBase" ≤ q ∧ q < u "recTop") := by
  have G := L.G
  set cx := pctx c x with hcx
  have hw := pctx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y", "s"] → cx.lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, pval_ne u x s hs]
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_top; have := G.top_cb; have := G.help_addr; have := G.addr_pp; have := G.pp_top
  have := G.recs; have := G.rec_top; have := G.recTop_dim; have := G.top_dim; have := L.crec
  have ecw := ecwa_out FL hFL c u hu hD hcl ha x
  have w19 := wires_range_q gDefs FL cx _ _ _ _ ecw (valN_var _ _ _ _ _ (hvv "recBase" (by decide)))
  have w21 := wires_range_q gDefs FL cx _ _ _ _ (valN_var _ _ _ _ _ (hvv "recTop" (by decide)))
    (valN_var _ _ _ _ _ (hvv "dim" (by decide)))
  have eM' : SExpr.evalF gDefs FL cx eM = ((u "expBase" + u "m" : Nat) : ℂ) := by
    unfold eM; valn hvv, hw
  have e3D' : SExpr.evalF gDefs FL cx e3D = ((u "dlogBase" + 3 * (u "D" + 2) : Nat) : ℂ) := by
    unfold e3D; valn hvv, hw
  have e3f2' : SExpr.evalF gDefs FL cx e3f2 = ((u "accBase" + 3 * (u "f" + 2) : Nat) : ℂ) := by
    unfold e3f2; valn hvv, hw
  have e3f1' : SExpr.evalF gDefs FL cx e3f1 = ((u "accBase" + 3 * (u "f" + 1) : Nat) : ℂ) := by
    unfold e3f1; valn hvv, hw
  have vr (s : String) (h : s ∉ ["z", "y", "s"]) :
      SExpr.evalF gDefs FL cx (.var s) = (u s : ℂ) := valN_var _ _ _ _ _ (hvv s h)
  have lit (n : Nat) := valN_lit gDefs FL cx n
  have e1 (a : SExpr) (k n : Nat) (h : SExpr.evalF gDefs FL cx a = (n : ℂ)) :
      SExpr.evalF gDefs FL cx (.add a (.lit k)) = ((n + k : Nat) : ℂ) :=
    valN_add _ _ _ _ _ _ _ h (lit k)
  have w1 := wires_range_q gDefs FL cx _ _ _ _ (lit 0) (vr "expBase" (by decide))
  have w2 := wires_range_q gDefs FL cx _ _ _ _ (vr "expBase" (by decide)) eM'
  have w3 := wires_range_q gDefs FL cx _ _ _ _ eM' (vr "dlogBase" (by decide))
  have w4 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (vr "dlogBase" (by decide)) e3D' (lit 3)
    (by decide)
  have w5 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 1 _ (vr "dlogBase" (by decide)))
    (e1 _ 1 _ e3D') (lit 3) (by decide)
  have w6 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 2 _ (vr "dlogBase" (by decide)))
    (e1 _ 2 _ e3D') (lit 3) (by decide)
  have w7 := wires_range_q gDefs FL cx _ _ _ _ e3D' (vr "accBase" (by decide))
  have w8 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (vr "accBase" (by decide)) e3f2' (lit 3)
    (by decide)
  have w9 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 1 _ (vr "accBase" (by decide)))
    (e1 _ 1 _ e3f1') (lit 3) (by decide)
  have w10 : Band.wires gDefs FL cx (.one .q (.add e3f1 (.lit 1))) =
      strideWires (u "accBase" + 3 * (u "f" + 1) + 1) 1 1 := by
    rw [wires_one_q gDefs FL cx _ _ (e1 _ 1 _ e3f1')]; simp [strideWires]
  have w11 := wires_strided_q gDefs FL cx _ _ _ _ _ _ (e1 _ 2 _ (vr "accBase" (by decide)))
    (e1 _ 2 _ e3f2') (lit 3) (by decide)
  have w12 := wires_range_q gDefs FL cx _ _ _ _ e3f2' (vr "resBase" (by decide))
  have w13 := wires_range_q gDefs FL cx _ _ _ _ (vr "resBase" (by decide))
    (vr "helpBase" (by decide))
  have w14 := wires_range_q gDefs FL cx _ _ _ _ (vr "helpBase" (by decide))
    (vr "addrBase" (by decide))
  have w15 := wires_range_q gDefs FL cx _ _ _ _ (vr "addrBase" (by decide))
    (vr "ppBase" (by decide))
  have w16 := wires_range_q gDefs FL cx _ _ _ _ (vr "ppBase" (by decide)) (vr "top" (by decide))
  have w17 := wires_range_q gDefs FL cx _ _ _ _ (vr "top" (by decide)) (vr "cb" (by decide))
  have n3 : ∀ a k, (a + 3 * (k + 2) + 1 - (a + 1) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n3' : ∀ a k, (a + 3 * (k + 2) + 2 - (a + 2) + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n30 : ∀ a k, (a + 3 * (k + 2) - a + 3 - 1) / 3 = k + 2 := fun a k => by omega
  have n31 : ∀ a k, (a + 3 * (k + 1) + 1 - (a + 1) + 3 - 1) / 3 = k + 1 := fun a k => by omega
  rw [n30] at w4 w8; rw [n3] at w5; rw [n3'] at w6 w11; rw [n31] at w9
  simp only [aOut, zs, clr, clr3, Writer.wires, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
    w12, w13, w14, w15, w16, w17, w19, w21, List.mem_append, mem_stride1, mem_stride3]
  omega

end wires

end FormalRV.Audit.Gidney2025.ApproxFramed
