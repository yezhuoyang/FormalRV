import FormalRV.Audit.AliceBob.Semantic.OnePrime.RowBasis2
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeRowBlock

/-!
# The wires of the `abOnePrime` row's writers

The `abOnePrime` row has the columns of Gidney2025's `gOnePrime` row: the family `ofam` on the writers
`oIn` and `oOut`. This module shows, from the scalar facts `ABNum` of the `abOnePrime` row's `requires`,
which wires the family and its writers name: a wire the family names is its writer's at some member
(`ofam_wires_sub`), a wire the writer names at the zero member is named by the family
(`ofam_wires_of`), the `assumes` writer names every wire (`oIn_covers`), and the `ensures` writer names
every wire but this prime's records (`oOut_mem`). It follows Gidney2025's `OnePrimeRowBlock`, whose
members `OS`, amplitudes `oamp`, output label `outLabel` and member-by-member vector `ofam_vector` are
used as they are: they take no fact of a `requires`.

`ofam_wires_sub` takes no hypothesis on the context, and `ofam_wires_of` takes only a positive `trunc`.
The writers' wires (`core_mem`, `rec_ends`, `oIn_covers`, `oOut_mem`) read the unit's layout `OPGeo` and
the bounds `2 ≤ D`, `2 ≤ W3a`, `1 ≤ f` and the first loop's workspace bounds. Neither of the two bounds
that `ABNum` weakens (`W3a*w3 ≤ cl + 1`, `ell ≤ W4*w4`) enters.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open ResourceProof (gDefs)

/-! ### The family's wires -/

/-- a wire the family names is its writer's at some member -/
theorem ofam_wires_sub (FL : Nat) (c : Ctx) (w : Writer) (q : Nat)
    (hq : q ∈ Ket.wires gDefs FL c (ofam w)) :
    ∃ x : Nat × Nat × Nat, q ∈ Writer.wires gDefs FL (mctx c x) w := by
  simp only [ofam, Ket.wires, List.mem_flatMap] at hq
  obtain ⟨a1, ha1, a2, ha2, a3, ha3, hq⟩ := hq
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at ha1 ha2 ha3
  obtain ⟨k1, -, rfl⟩ := ha1
  obtain ⟨k2, -, rfl⟩ := ha2
  obtain ⟨k3, -, rfl⟩ := ha3
  exact ⟨(k1, k2, k3), hq⟩

/-- a wire the writer names at the zero member is named by the family, when `trunc` is positive -/
theorem ofam_wires_of (FL : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (ht : 0 < v "trunc") (w : Writer) (q : Nat)
    (hq : q ∈ Writer.wires gDefs FL (mctx c (0, 0, 0)) w) :
    q ∈ Ket.wires gDefs FL c (ofam w) := by
  have hm : (c.withVar "z" ((0 : Nat) : ℂ)).lookupVar "m" = (v "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hv "m"
  have hvz (s : String) (h1 : s ≠ "z") (h2 : s ≠ "y") :
      ((c.withVar "z" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ)).lookupVar s = (v s : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar, Ne.symm h1, Ne.symm h2] using! hv s
  have b1 := valN_pow gDefs FL c (.lit 2) (.var "dim") 2 (v "dim") (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (hv "dim"))
  have b2 := valN_pow gDefs FL (c.withVar "z" ((0 : Nat) : ℂ)) (.lit 2) (.var "m") 2 (v "m")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm)
  have b3 : SExpr.evalF gDefs FL ((c.withVar "z" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ))
      aBnd = ((v "trunc" : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (hvz "trunc" (by decide) (by decide))
  simp only [ofam, Ket.wires, List.mem_flatMap]
  refine ⟨((0 : Nat) : ℂ), ?_, ((0 : Nat) : ℂ), ?_, ((0 : Nat) : ℂ), ?_, hq⟩
  · simp only [valN_toN b1, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, rfl⟩
  · simp only [valN_toN b2, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, rfl⟩
  · simp only [valN_toN b3, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, ht, rfl⟩

/-! ### The writers' wires -/

/-- the slices below the records name every wire below `cb` -/
theorem core_mem (FL : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (N : ABNum v) (x : Nat × Nat × Nat) (d e : SExpr) (q : Nat) :
    q ∈ Writer.wires gDefs FL (mctx c x) (core d e) ↔ q < v "cb" := by
  set cx := mctx c x with hcx
  have hw := mctx_values c v hv x
  have hvv : ∀ s, s ∉ ["z", "y", "a"] → cx.lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, mval_ne v x s hs]
  have g := N.geo
  have := N.D2; have := N.f1; have := N.addr_pp1; have := N.pp_top1
  have o1 : v "ppBase" ≤ v "top" := le_trans (Nat.le_add_right _ _) N.pp_top1
  have := g.exp_dlog; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.addr_top; have := g.top_cb
  have eM' : SExpr.evalF gDefs FL cx eM = ((v "expBase" + v "m" : Nat) : ℂ) := by
    unfold eM; valn hvv, hw
  have e3D' : SExpr.evalF gDefs FL cx e3D = ((v "dlogBase" + 3 * (v "D" + 2) : Nat) : ℂ) := by
    unfold e3D; valn hvv, hw
  have e3f2' : SExpr.evalF gDefs FL cx e3f2 = ((v "accBase" + 3 * (v "f" + 2) : Nat) : ℂ) := by
    unfold e3f2; valn hvv, hw
  have e3f1' : SExpr.evalF gDefs FL cx e3f1 = ((v "accBase" + 3 * (v "f" + 1) : Nat) : ℂ) := by
    unfold e3f1; valn hvv, hw
  have vr (s : String) (h : s ∉ ["z", "y", "a"]) :
      SExpr.evalF gDefs FL cx (.var s) = (v s : ℂ) := valN_var _ _ _ _ _ (hvv s h)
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
      strideWires (v "accBase" + 3 * (v "f" + 1) + 1) 1 1 := by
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

/-- the four record slices of either writer -/
theorem rec_ends (FL : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (N : ABNum v) (x : Nat × Nat × Nat) (hFL : 1 ≤ FL) :
    SExpr.evalF gDefs FL (mctx c x) (.add (.var "cb") cwPi) =
      ((v "cb" + (v "P" - v "i") * pW v : Nat) : ℂ) ∧
    SExpr.evalF gDefs FL (mctx c x) (.add (.var "cb") (cwE (.lit 1))) =
      ((v "cb" + pW v : Nat) : ℂ) ∧
    SExpr.evalF gDefs FL (mctx c x) (rbE (.var "i")) = ((rb v : Nat) : ℂ) ∧
    SExpr.evalF gDefs FL (mctx c x) (rbE (.add (.var "i") (.lit 1))) =
      ((rb v + rs v : Nat) : ℂ) := by
  have hw := mctx_values c v hv x
  have hvv : ∀ s, s ∉ ["z", "y", "a"] → (mctx c x).lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, mval_ne v x s hs]
  have g := N.geo
  have := N.W3a2
  have hrb1 : v "recBase" + (v "i" + 1) * ((v "W3a" - 2) * v "W3b" + 2) = rb v + rs v := by
    unfold rb rs; ring
  refine ⟨evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvv "cb" (by decide)))
      (cw_value FL c v hv N x _ _ (fun f ↦ valN_sub _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ (hvv "P" (by decide))) (valN_var _ _ _ _ _ (hvv "i" (by decide)))
        g.i_lt.le) hFL), ?_, ?_, ?_⟩
  · have := evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvv "cb" (by decide)))
      (cw_value FL c v hv N x 1 _ (fun f ↦ evalF_lit_any _ _ _ _) hFL)
    rwa [Nat.one_mul] at this
  · unfold rbE rsE; valn hvv, hw
    all_goals omega
  · rw [← hrb1]; unfold rbE rsE; valn hvv, hw
    all_goals omega

/-- the `assumes` writer names every wire -/
theorem oIn_covers (FL : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (N : ABNum v) (x : Nat × Nat × Nat) (hFL : 1 ≤ FL) (q : Nat) (hq : q < v "dim") :
    q ∈ Writer.wires gDefs FL (mctx c x) oIn := by
  have hw := mctx_values c v hv x
  have hvv : ∀ s, s ∉ ["z", "y", "a"] → (mctx c x).lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, mval_ne v x s hs]
  have g := N.geo
  have := g.top_cb; have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  obtain ⟨ecw, -, erb, -⟩ := rec_ends FL c v hv N x hFL
  have cm := core_mem FL c v hv N x (.app "dlogAfter" [.var "i", .var "y"]) (.var "a") q
  have w18 := wires_range_q gDefs FL (mctx c x) _ _ _ _
    (valN_var _ _ _ _ _ (hvv "cb" (by decide))) ecw
  have w19 := wires_range_q gDefs FL (mctx c x) _ _ _ _ ecw erb
  have w20 := wires_range_q gDefs FL (mctx c x) _ _ _ _ erb
    (valN_var _ _ _ _ _ (hvv "recTop" (by decide)))
  have w21 := wires_range_q gDefs FL (mctx c x) _ _ _ _
    (valN_var _ _ _ _ _ (hvv "recTop" (by decide))) (valN_var _ _ _ _ _ (hvv "dim" (by decide)))
  simp only [oIn, clr, zs, Writer.wires, w18, w19, w20, w21, List.mem_append, mem_stride1]
  rw [cm]
  omega

/-- the `ensures` writer names every wire but this prime's records -/
theorem oOut_mem (FL : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (N : ABNum v) (x : Nat × Nat × Nat) (hFL : 1 ≤ FL) (q : Nat) :
    q ∈ Writer.wires gDefs FL (mctx c x) oOut ↔
      q < v "dim" ∧ ¬ (v "cb" ≤ q ∧ q < v "cb" + pW v) ∧ ¬ (rb v ≤ q ∧ q < rb v + rs v) := by
  have hw := mctx_values c v hv x
  have hvv : ∀ s, s ∉ ["z", "y", "a"] → (mctx c x).lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, mval_ne v x s hs]
  have g := N.geo
  have := g.top_cb; have := g.rb_top; have := g.recTop_dim; have := g.top_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  obtain ⟨ecw, ecw1, erb, erb1⟩ := rec_ends FL c v hv N x hFL
  have cm := core_mem FL c v hv N x (.app "dlogAfter" [.add (.var "i") (.lit 1), .var "y"])
    (.mod (.add (.var "a") (.app "accContrib" [.var "i", .app "resAt" [.var "i", .var "y"]]))
      (.var "trunc")) q
  have w18 := wires_range_q gDefs FL (mctx c x) _ _ _ _ ecw1 ecw
  have w19 := wires_range_q gDefs FL (mctx c x) _ _ _ _ ecw erb
  have w20 := wires_range_q gDefs FL (mctx c x) _ _ _ _ erb1
    (valN_var _ _ _ _ _ (hvv "recTop" (by decide)))
  have w21 := wires_range_q gDefs FL (mctx c x) _ _ _ _
    (valN_var _ _ _ _ _ (hvv "recTop" (by decide))) (valN_var _ _ _ _ _ (hvv "dim" (by decide)))
  simp only [oOut, clr, zs, Writer.wires, w18, w19, w20, w21, List.mem_append, mem_stride1]
  rw [cm]
  omega

#verify_clean ofam_wires_sub
#verify_clean ofam_wires_of
#verify_clean core_mem
#verify_clean oIn_covers
#verify_clean oOut_mem

end FormalRV.Audit.AliceBob.Semantic.OnePrime
