import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRowBasis2

/-!
# The `gPrimes` row's family columns and the wires they name

This module reads the `gPrimes` row's family columns member by member (`pamp`, `pfam_vector`) and the wires
they name: the `assumes` names every wire (`pIn_covers`) and the `ensures` every wire but the records
(`pOut_mem`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open ResourceProof (gDefs)
open OnePrimeFramed (e3D e3f2 e3f1 eM zs clr clr3 core cwE pW)

/-- a member's amplitude -/
noncomputable def pamp (c : Ctx) (u : String → Nat) (x : Nat × Nat × Nat) : ℂ :=
  c.lookupAmp "α" (x.1 + 2 ^ u "dim" * (x.2.1 + 2 ^ u "m" * x.2.2))

section fam
variable (FL : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
include hu

/-- the family's vector, member by member -/
theorem pfam_vector (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs FL c (u "dim") (pfam w) =
      ∑ x ∈ PT u, pamp c u x •
        f_to_vec (u "dim") (basisOf gDefs FL (pctx c x) w (fun _ ↦ false)) := by
  rw [pfam, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hu "dim")))]
  simp only [PT, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hm : (c.withVar "z" (z : ℂ)).lookupVar "m" = (u "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hu "m"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "m") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm))]
  apply Finset.sum_congr rfl
  intro y _
  have hmb : ((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)).lookupVar "maskBits" =
      (u "maskBits" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hu "maskBits"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "maskBits") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hmb))]
  apply Finset.sum_congr rfl
  intro s _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  congr 1
  have hw' := pctx_values c u hu (z, y, s)
  have hvv : ∀ t, t ∉ ["z", "y", "s"] → (pctx c (z, y, s)).lookupVar t = (u t : ℂ) :=
    fun t ht => by rw [hw', pval_ne u _ t ht]
  have hidx : SExpr.evalF gDefs FL (pctx c (z, y, s)) pIdx =
      ((z + 2 ^ u "dim" * (y + 2 ^ u "m" * s) : Nat) : ℂ) := by
    unfold pIdx; valn hvv, hw'
  show SExpr.evalF gDefs FL (pctx c (z, y, s)) (.amp "α" pIdx) = _
  rw [SExpr.evalF, hidx, toN_natCast]
  rfl

omit hu in
/-- a wire the family names is its writer's at some member -/
theorem pfam_wires_sub (w : Writer) (q : Nat) (hq : q ∈ Ket.wires gDefs FL c (pfam w)) :
    ∃ x : Nat × Nat × Nat, q ∈ Writer.wires gDefs FL (pctx c x) w := by
  simp only [pfam, Ket.wires, List.mem_flatMap] at hq
  obtain ⟨a1, ha1, a2, ha2, a3, ha3, hq⟩ := hq
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at ha1 ha2 ha3
  obtain ⟨k1, -, rfl⟩ := ha1
  obtain ⟨k2, -, rfl⟩ := ha2
  obtain ⟨k3, -, rfl⟩ := ha3
  exact ⟨(k1, k2, k3), hq⟩

/-- a wire the writer names at the zero member is named by the family -/
theorem pfam_wires_of (w : Writer) (q : Nat)
    (hq : q ∈ Writer.wires gDefs FL (pctx c (0, 0, 0)) w) :
    q ∈ Ket.wires gDefs FL c (pfam w) := by
  have hm : (c.withVar "z" ((0 : Nat) : ℂ)).lookupVar "m" = (u "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hu "m"
  have hmb : ((c.withVar "z" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ)).lookupVar "maskBits" =
      (u "maskBits" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hu "maskBits"
  have b1 := valN_pow gDefs FL c (.lit 2) (.var "dim") 2 (u "dim") (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (hu "dim"))
  have b2 := valN_pow gDefs FL (c.withVar "z" ((0 : Nat) : ℂ)) (.lit 2) (.var "m") 2 (u "m")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm)
  have b3 := valN_pow gDefs FL ((c.withVar "z" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ))
    (.lit 2) (.var "maskBits") 2 (u "maskBits") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hmb)
  simp only [pfam, Ket.wires, List.mem_flatMap]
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
variable (FL : Nat) (hFL : 1 ≤ FL) (c : Ctx) (u : String → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (G : PGeo u) (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D")
  (ha : 2 ≤ u "W3a") (x : Nat × Nat × Nat)
include hFL hu G hD hcl ha

/-- the `assumes` names every wire -/
theorem pIn_covers (q : Nat) (hq : q < u "dim") :
    q ∈ Writer.wires gDefs FL (pctx c x) pIn := by
  set cx := pctx c x with hcx
  have hw := pctx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y", "s"] → cx.lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, pval_ne u x s hs]
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_top; have := G.top_dim; have := G.top_cb; have := G.recs; have := G.rec_top
  have := G.recTop_dim; have := G.help_addr; have := G.addr_pp; have := G.pp_top
  have hmb := G.mb_f
  have eM' : SExpr.evalF gDefs FL cx eM = ((u "expBase" + u "m" : Nat) : ℂ) := by
    unfold eM; valn hvv, hw
  have e3D' : SExpr.evalF gDefs FL cx e3D = ((u "dlogBase" + 3 * (u "D" + 2) : Nat) : ℂ) := by
    unfold e3D; valn hvv, hw
  have e3f2' : SExpr.evalF gDefs FL cx e3f2 = ((u "accBase" + 3 * (u "f" + 2) : Nat) : ℂ) := by
    unfold e3f2; valn hvv, hw
  have e3mb' : SExpr.evalF gDefs FL cx e3mb = ((u "accBase" + 3 * u "maskBits" : Nat) : ℂ) := by
    unfold e3mb; valn hvv, hw
  have ecw := ecw_at FL hFL c u hu hD hcl ha x
  have vr (s : String) (h : s ∉ ["z", "y", "s"]) :
      SExpr.evalF gDefs FL cx (.var s) = (u s : ℂ) := valN_var _ _ _ _ _ (hvv s h)
  have lit (n : Nat) := evalF_lit_any gDefs FL cx n
  have e1 (a : SExpr) (k n : Nat) (h : SExpr.evalF gDefs FL cx a = (n : ℂ)) :
      SExpr.evalF gDefs FL cx (.add a (.lit k)) = ((n + k : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ h (lit k)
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
  simp only [pIn, zs, clr, clr3, Writer.wires, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
    w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, List.mem_append, mem_stride1, mem_stride3]
  omega

omit hFL hcl ha in
/-- the slices below the records name every wire below `cb` -/
theorem core_mem_p (d e : SExpr) (q : Nat) :
    q ∈ Writer.wires gDefs FL (pctx c x) (core d e) ↔ q < u "cb" := by
  set cx := pctx c x with hcx
  have hw := pctx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y", "s"] → cx.lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, pval_ne u x s hs]
  have := G.exp_dlog; have := G.dlog_acc; have := G.acc_res; have := G.res_help
  have := G.help_top; have := G.top_cb; have := G.help_addr; have := G.addr_pp; have := G.pp_top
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
  have lit (n : Nat) := evalF_lit_any gDefs FL cx n
  have e1 (a : SExpr) (k n : Nat) (h : SExpr.evalF gDefs FL cx a = (n : ℂ)) :
      SExpr.evalF gDefs FL cx (.add a (.lit k)) = ((n + k : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ h (lit k)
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
  simp only [core, zs, clr, clr3, Writer.wires, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11,
    w12, w13, w14, w15, w16, w17, List.mem_append, mem_stride1, mem_stride3]
  omega

/-- the `ensures` names every wire but the records -/
theorem pOut_mem (q : Nat) :
    q ∈ Writer.wires gDefs FL (pctx c x) pOut ↔
      q < u "dim" ∧ ¬ (u "cb" ≤ q ∧ q < u "cb" + u "P" * pW u) ∧
        ¬ (u "recBase" ≤ q ∧ q < u "recTop") := by
  have hw := pctx_values c u hu x
  have hvv : ∀ s, s ∉ ["z", "y", "s"] → (pctx c x).lookupVar s = (u s : ℂ) := fun s hs => by
    rw [hw, pval_ne u x s hs]
  have := G.top_cb; have := G.recs; have := G.rec_top; have := G.recTop_dim; have := G.top_dim
  have ecw := ecw_at FL hFL c u hu hD hcl ha x
  have cm := core_mem_p FL c u hu G hD x (.app "dlogAfter" [.var "P", .var "y"])
    (.mod (.add (.var "s") (.app "approxResidue" [.var "P", .var "y"])) (.var "trunc")) q
  have w19 := wires_range_q gDefs FL (pctx c x) _ _ _ _ ecw
    (valN_var _ _ _ _ _ (hvv "recBase" (by decide)))
  have w21 := wires_range_q gDefs FL (pctx c x) _ _ _ _
    (valN_var _ _ _ _ _ (hvv "recTop" (by decide))) (valN_var _ _ _ _ _ (hvv "dim" (by decide)))
  simp only [pOut, zs, Writer.wires, w19, w21, List.mem_append, mem_stride1]
  rw [cm]
  omega

end wires

end FormalRV.Audit.Gidney2025.PrimesFramed
