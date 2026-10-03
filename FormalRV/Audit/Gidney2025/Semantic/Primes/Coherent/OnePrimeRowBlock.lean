import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRowBasis2

/-!
★★★ The framed `gOnePrime` row: its `assumes` is the master family on input, its body carries it
call by call, and its `ensures` is the master family on output once this prime's records are
forgotten.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (mem_restWires)
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open ResourceProof (gDefs)
open HoareLoop3Coherent (givenW)
open HoareLoop1Contract (mem_stride1 mem_stride3)

/-- the family's members and amplitudes -/
def OS (v : String → Nat) : Finset (Nat × Nat × Nat) :=
  Finset.range (2 ^ v "dim") ×ˢ
    (Finset.range (2 ^ v "m") ×ˢ Finset.range (v "trunc" - v "W4" * (v "modN" / 2 ^ v "shT" - 1)))

noncomputable def oamp (c : Ctx) (v : String → Nat) (x : Nat × Nat × Nat) : ℂ :=
  c.lookupAmp "α" (x.1 + 2 ^ v "dim" * (x.2.1 + 2 ^ v "m" * x.2.2))

theorem mem_OS (v : String → Nat) (x : Nat × Nat × Nat) :
    x ∈ OS v ↔ x.1 < 2 ^ v "dim" ∧ x.2.1 < 2 ^ v "m" ∧ x.2.2 < v "trunc" - v "W4" * (v "modN" / 2 ^ v "shT" - 1) := by
  simp [OS]

/-- the output label of a member -/
noncomputable def outLabel (TB : Tables) (v : String → Nat) (x : Nat × Nat × Nat) : Nat → Bool :=
  oneLab v [] x.1 x.2.1 (dAf1 TB v x.2.1)
    (x.2.2 + accSum TB v (TB.gr (v "i") ^ dAf1 TB v x.2.1 % TB.pr (v "i")) (v "W4")) 0 0

section unit
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (v : String → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hr : SProp'.holds gDefs FL c oprow.requires)
include hFL hv hr

/-- the family's vector, member by member -/
theorem ofam_vector (w : Writer) (hw : isBasisWriter w = true) :
    Ket.toVec gDefs FL c (v "dim") (ofam w) =
      ∑ x ∈ OS v, oamp c v x •
        f_to_vec (v "dim") (basisOf gDefs FL (mctx c x) w (fun _ ↦ false)) := by
  have ht := op_trunc FL hFL c v hv hr
  rw [ofam, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "dim") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hv "dim")))]
  simp only [OS, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hm : (c.withVar "z" (z : ℂ)).lookupVar "m" = (v "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "m"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (v "m") (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hm))]
  apply Finset.sum_congr rfl
  intro y _
  have hvz (s : String) (h1 : s ≠ "z") (h2 : s ≠ "y") :
      ((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)).lookupVar s = (v s : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar, Ne.symm h1, Ne.symm h2] using hv s
  have hbnd : SExpr.evalF gDefs FL ((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)) aBnd =
      ((v "trunc" - v "W4" * (v "modN" / 2 ^ v "shT" - 1) : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvz "trunc" (by decide) (by decide)))
      (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvz "W4" (by decide) (by decide)))
        (valN_sub _ _ _ _ _ _ _ (mtrunc_at FL hFL c v hv _ (hvz "modN" (by decide) (by decide))
          (hvz "shT" (by decide) (by decide))) (valN_lit _ _ _ 1)
          (op_mpos FL hFL c v hv hr))) (by omega)
  rw [sum_toVec _ _ _ _ _ _ _ _ hbnd]
  apply Finset.sum_congr rfl
  intro a _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ hw]
  congr 1
  have hw' := mctx_values c v hv (z, y, a)
  have hvv : ∀ s, s ∉ ["z", "y", "a"] → (mctx c (z, y, a)).lookupVar s = (v s : ℂ) :=
    fun s hs => by rw [hw', mval_ne v _ s hs]
  have hidx : SExpr.evalF gDefs FL (mctx c (z, y, a)) oIdx =
      ((z + 2 ^ v "dim" * (y + 2 ^ v "m" * a) : Nat) : ℂ) := by
    unfold oIdx; valn hvv, hw'
  show SExpr.evalF gDefs FL (mctx c (z, y, a)) (.amp "α" oIdx) = _
  rw [SExpr.evalF, hidx, toN_natCast]
  rfl

/-- a wire the family names is its writer's at some member -/
theorem ofam_wires_sub (w : Writer) (q : Nat) (hq : q ∈ Ket.wires gDefs FL c (ofam w)) :
    ∃ x : Nat × Nat × Nat, q ∈ Writer.wires gDefs FL (mctx c x) w := by
  simp only [ofam, Ket.wires, List.mem_flatMap] at hq
  obtain ⟨a1, ha1, a2, ha2, a3, ha3, hq⟩ := hq
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at ha1 ha2 ha3
  obtain ⟨k1, -, rfl⟩ := ha1
  obtain ⟨k2, -, rfl⟩ := ha2
  obtain ⟨k3, -, rfl⟩ := ha3
  exact ⟨(k1, k2, k3), hq⟩

/-- a wire the writer names at the zero member is named by the family -/
theorem ofam_wires_of (w : Writer) (q : Nat)
    (hq : q ∈ Writer.wires gDefs FL (mctx c (0, 0, 0)) w) :
    q ∈ Ket.wires gDefs FL c (ofam w) := by
  have ht := op_trunc FL hFL c v hv hr
  have hm : (c.withVar "z" ((0 : Nat) : ℂ)).lookupVar "m" = (v "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using hv "m"
  have hvz (s : String) (h1 : s ≠ "z") (h2 : s ≠ "y") :
      ((c.withVar "z" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ)).lookupVar s = (v s : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar, Ne.symm h1, Ne.symm h2] using hv s
  have b1 := valN_pow gDefs FL c (.lit 2) (.var "dim") 2 (v "dim") (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ (hv "dim"))
  have b2 := valN_pow gDefs FL (c.withVar "z" ((0 : Nat) : ℂ)) (.lit 2) (.var "m") 2 (v "m")
    (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hm)
  have b3 : SExpr.evalF gDefs FL ((c.withVar "z" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ))
      aBnd = ((v "trunc" - v "W4" * (v "modN" / 2 ^ v "shT" - 1) : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvz "trunc" (by decide) (by decide)))
      (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvz "W4" (by decide) (by decide)))
        (valN_sub _ _ _ _ _ _ _ (mtrunc_at FL hFL c v hv _ (hvz "modN" (by decide) (by decide))
          (hvz "shT" (by decide) (by decide))) (valN_lit _ _ _ 1)
          (op_mpos FL hFL c v hv hr))) (by omega)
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
    exact ⟨0, by omega, rfl⟩

end unit

/-! ### The writers' wires -/

section wires
variable (FL : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (N : OPNum v) (x : Nat × Nat × Nat) (hFL : 1 ≤ FL)
include hv N hFL

/-- the slices below the records name every wire below `cb` -/
theorem core_mem (d e : SExpr) (q : Nat) :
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
theorem rec_ends :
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
  refine ⟨valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvv "cb" (by decide)))
      (cw_value FL c v hv N x _ _ (fun f ↦ valN_sub _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ (hvv "P" (by decide))) (valN_var _ _ _ _ _ (hvv "i" (by decide)))
        g.i_lt.le) hFL), ?_, ?_, ?_⟩
  · have := valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hvv "cb" (by decide)))
      (cw_value FL c v hv N x 1 _ (fun f ↦ valN_lit _ _ _ _) hFL)
    rwa [Nat.one_mul] at this
  · unfold rbE rsE; valn hvv, hw
    all_goals omega
  · rw [← hrb1]; unfold rbE rsE; valn hvv, hw
    all_goals omega

/-- ★ the `assumes` names every wire -/
theorem oIn_covers (q : Nat) (hq : q < v "dim") :
    q ∈ Writer.wires gDefs FL (mctx c x) oIn := by
  have hw := mctx_values c v hv x
  have hvv : ∀ s, s ∉ ["z", "y", "a"] → (mctx c x).lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, mval_ne v x s hs]
  have g := N.geo
  have := g.top_cb; have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  obtain ⟨ecw, -, erb, -⟩ := rec_ends FL c v hv N x hFL
  have cm := core_mem FL c v hv N x hFL (.app "dlogAfter" [.var "i", .var "y"]) (.var "a") q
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

/-- ★ the `ensures` names every wire but this prime's records -/
theorem oOut_mem (q : Nat) :
    q ∈ Writer.wires gDefs FL (mctx c x) oOut ↔
      q < v "dim" ∧ ¬ (v "cb" ≤ q ∧ q < v "cb" + pW v) ∧ ¬ (rb v ≤ q ∧ q < rb v + rs v) := by
  have hw := mctx_values c v hv x
  have hvv : ∀ s, s ∉ ["z", "y", "a"] → (mctx c x).lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, mval_ne v x s hs]
  have g := N.geo
  have := g.top_cb; have := g.rb_top; have := g.recTop_dim; have := g.top_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  obtain ⟨ecw, ecw1, erb, erb1⟩ := rec_ends FL c v hv N x hFL
  have cm := core_mem FL c v hv N x hFL (.app "dlogAfter" [.add (.var "i") (.lit 1), .var "y"])
    (.add (.var "a") (.app "accContrib" [.var "i", .app "resAt" [.var "i", .var "y"]])) q
  have w18 := wires_range_q gDefs FL (mctx c x) _ _ _ _ ecw1 ecw
  have w19 := wires_range_q gDefs FL (mctx c x) _ _ _ _ ecw erb
  have w20 := wires_range_q gDefs FL (mctx c x) _ _ _ _ erb1
    (valN_var _ _ _ _ _ (hvv "recTop" (by decide)))
  have w21 := wires_range_q gDefs FL (mctx c x) _ _ _ _
    (valN_var _ _ _ _ _ (hvv "recTop" (by decide))) (valN_var _ _ _ _ _ (hvv "dim" (by decide)))
  simp only [oOut, clr, zs, Writer.wires, w18, w19, w20, w21, List.mem_append, mem_stride1]
  rw [cm]
  omega

end wires

end FormalRV.Audit.Gidney2025.OnePrimeFramed
