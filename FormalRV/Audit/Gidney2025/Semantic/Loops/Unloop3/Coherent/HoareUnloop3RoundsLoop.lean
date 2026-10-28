import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundsMeet

/-!
# Rounds loop as a chain over the round's parsed row

This module runs the rounds loop as `loop_chain` over the round's parsed row. Trip `u` admits the members of
trip `u`'s round (`rAdm`; any `z`, so the earlier trips' forgotten bands are free), acts on them by the round
row's pair action (`trip_rows`, through `rdR_members`, whose `requires` is rebuilt by `roundReq_of` from the
rounds' own `requires`), and moves the running label by writing the next residue (`rPi`). The loop's output,
with the rounds' region forgotten, is the rounds' `ensures` family times the trips' round phases
(`rounds_family`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3StepLowering (flag)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareUnloop3RoundsLowering (trip)
open HoareUnloop3RoundsCells (withU2)

/-! ### Labels as functions of their bits -/

theorem inLab_congr_z (T : Tables) (w : String → Nat) (g : RdGeo w) (z z' d q : Nat)
    (h : z.testBit q = z'.testBit q) : inLab T w z d q = inLab T w z' d q := by
  by_cases hrec : ∃ t, t < recNN w ∧ recPosW w t = q
  · obtain ⟨t, ht, rfl⟩ := hrec
    unfold inLab
    rw [lab_rec w g _ t ht, lab_rec w g _ t ht]
  push Not at hrec
  rw [inLab_off T w g z d q hrec, inLab_off T w g z' d q hrec, inIn_ite, inIn_ite, Nat.sub_zero, h]

/-- The exponent register of a round member. -/
theorem inLab_dlog (T : Tables) (w : String → Nat) (g : RdGeo w) (z d j : Nat) (hj : j < w "W3a" * w "w3") :
    inLab T w z d (w "dlogBase" + 1 + 3 * j) = d.testBit j := by
  have hh := g.hl.all
  have hdo := g.dlog_ok
  have hrh := g.res_help2
  rw [inLab_off T w g z d _ (off_rec w g _ (Or.inl (by omega))), inIn_ite]
  simp (disch := omega) only [if_pos, if_neg, if_true, if_false, ite_self]
  congr 1; omega

/-- The rounds' `assumes` label with any residue value keeps its exponent register. -/
theorem run_dlog (T : Tables) (v : String → Nat) (u : Nat) (g : RdGeo (trip v u)) (z d val j : Nat)
    (hj : j < v "W3a" * v "w3") :
    updRes v (rsIn T v z d) val (v "dlogBase" + 1 + 3 * j) = d.testBit j := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21⟩ := trip_all v u g
  have hRW := RWn_ge v
  have hrec : ∀ t, t < recNN v → recPosW (withU2 v 0) t ≠ v "dlogBase" + 1 + 3 * j := by
    intro t ht he
    have := rec_where v u g t ht
    rw [he] at this
    omega
  unfold updRes isRes
  rw [if_neg (by omega), rsIn, lab_off0 v u g _ _ hrec, rsInIn_ite]
  simp (disch := omega) only [if_pos, if_neg, if_true, if_false, ite_self]
  congr 1; omega

/-! ### Reading the exponent back -/

/-- The exponent a label carries on its exponent register. -/
def dOf (v : String → Nat) (f : Nat → Bool) : Nat :=
  natOf (v "W3a" * v "w3") (fun j ↦ f (v "dlogBase" + 1 + 3 * j))

theorem dOf_eq (v : String → Nat) (f : Nat → Bool) (d : Nat) (hd : d < 2 ^ (v "W3a" * v "w3"))
    (hf : ∀ j, j < v "W3a" * v "w3" → f (v "dlogBase" + 1 + 3 * j) = d.testBit j) :
    dOf v f = d := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < v "W3a" * v "w3"
  · rw [dOf, natOf_testBit _ _ _ hj, hf j hj]
  · have h1 : 2 ^ (v "W3a" * v "w3") ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [dOf, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (natOf_lt _ _) h1),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hd h1)]

theorem dOf_congr (v : String → Nat) (f f' : Nat → Bool)
    (h : ∀ j, j < v "W3a" * v "w3" → f (v "dlogBase" + 1 + 3 * j) = f' (v "dlogBase" + 1 + 3 * j)) :
    dOf v f = dOf v f' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < v "W3a" * v "w3"
  · rw [dOf, dOf, natOf_testBit _ _ _ hj, natOf_testBit _ _ _ hj, h j hj]
  · have h1 : 2 ^ (v "W3a" * v "w3") ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [dOf, dOf, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (natOf_lt _ _) h1),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (natOf_lt _ _) h1)]

#verify_clean inLab_congr_z
#verify_clean inLab_dlog
#verify_clean run_dlog
#verify_clean dOf_eq

/-! ### The loop's pieces -/

/-- Trip `u`'s record band. -/
def rB (v : String → Nat) (u : Nat) : List Nat :=
  recs (v "cb" + u * (2 * v "W3b" * bandWidth v)) (2 * v "W3b" * bandWidth v)

/-- Trip `u` admits the members of trip `u`'s round. -/
def rAdm (T : Tables) (v : String → Nat) (u : Nat) (f : Nat → Bool) : Prop :=
  ∃ z, z < 2 ^ v "dim" ∧ ∃ d, d < 2 ^ (v "W3a" * v "w3") ∧
    ∀ q, q < v "dim" → f q = inLab T (trip v u) z d q

/-- Trip `u`'s phase on a label. -/
noncomputable def rPhi (T : Tables) (v : String → Nat) (u : Nat) (f : Nat → Bool) : ℂ :=
  sgnR T (trip v u) (0, dOf v f)

/-- Trip `u`'s label map: the next residue. -/
def rPi (T : Tables) (v : String → Nat) (u : Nat) (f : Nat → Bool) : Nat → Bool :=
  updRes v f (oldN T (v "w3") (v "i") (dOf v f) (v "W3a" - 3 - u))

theorem mem_preB (v : String → Nat) (u w : Nat) :
    w ∈ preB (rB v) u ↔ v "cb" ≤ w ∧ w < v "cb" + u * (2 * v "W3b" * bandWidth v) := by
  induction u with
  | zero => simp [preB]
  | succ m ih =>
    simp only [preB, List.mem_append, ih, rB, mem_recs]
    constructor
    · rintro (⟨k, hk, rfl⟩ | h)
      · rw [Nat.add_mul, one_mul]; omega
      · rw [Nat.add_mul, one_mul]; omega
    · intro h
      rw [Nat.add_mul, one_mul] at h
      by_cases hlo : w < v "cb" + m * (2 * v "W3b" * bandWidth v)
      · right; omega
      · left; exact ⟨w - (v "cb" + m * (2 * v "W3b" * bandWidth v)), by omega, by omega⟩

theorem sgnR_snd (T : Tables) (w : String → Nat) (p : Nat × Nat) : sgnR T w p = sgnR T w (0, p.2) :=
  rfl

theorem ctxT_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (u : Nat) : ∀ s, (HoareUnloop3RoundsCells.tripCtx c v u).lookupVar s = (trip v u s : ℂ) := by
  intro s
  by_cases h1 : s = "cb"
  · subst s; simp [HoareUnloop3RoundsCells.tripCtx, Ctx.withVar, Ctx.lookupVar, HoareUnloop3RoundsLowering.trip_cb]
  by_cases h2 : s = "u2"
  · subst s; simp [HoareUnloop3RoundsCells.tripCtx, Ctx.withVar, Ctx.lookupVar, HoareUnloop3RoundsLowering.trip_u2]
  rw [HoareUnloop3RoundsLowering.trip_ne v u s h2 h1]
  simpa [HoareUnloop3RoundsCells.tripCtx, Ctx.withVar, Ctx.lookupVar, h1, h2, Ne.symm h1, Ne.symm h2] using hv s

theorem ctxT_arr (c : Ctx) (v : String → Nat) (u : Nat) (nm : String) (n : Nat) :
    (HoareUnloop3RoundsCells.tripCtx c v u).lookupArr nm n = c.lookupArr nm n := by
  simp [HoareUnloop3RoundsCells.tripCtx, Ctx.withVar, Ctx.lookupArr]

/-! ### The loop -/

section loop
variable (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At c)
  (hS : ∀ w, RdGeo w → SwapRow w)
  (hT : ∀ u, u < v "W3a" - 2 → RdsTrip T v (arrAt aenv "Tanf") tb u)
  (hreg : v "cb" + allW v ≤ v "recBase")
include F hv ht hb hTa hS hT hreg

/-- Trip `u` on two admitted labels: the round row's pair action. -/
theorem trip_rows (u : Nat) (hu : u < v "W3a" - 2) (f f₂ : Nat → Bool) (hf : rAdm T v u f)
    (hf₂ : rAdm T v u f₂) :
    forgetRest (v "dim") (rB v u ++ preB (rB v) u)
      (c_eval (HoareUnloop3RoundsLowering.roundCmd v aenv tb u) (outerOf (v "dim") f f₂)) =
    forgetRest (v "dim") (rB v u ++ preB (rB v) u)
      ((rPhi T v u f * star (rPhi T v u f₂)) • outerOf (v "dim") (rPi T v u f) (rPi T v u f₂)) := by
  obtain ⟨z, hz, d, hd, hfe⟩ := hf
  obtain ⟨z₂, hz₂, d₂, hd₂, hfe₂⟩ := hf₂
  have g := (hT u hu).geo
  have hN := (hT u hu).num
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21⟩ := trip_all v u g
  have hvT := ctxT_values c v hv u
  have htT : ∀ n, (HoareUnloop3RoundsCells.tripCtx c v u).lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ) := fun n ↦ by
    rw [ctxT_arr]; exact ht n
  have hbT : ∀ n, (HoareUnloop3RoundsCells.tripCtx c v u).lookupArr "Tbar" n = (tb n : ℂ) := fun n ↦ by
    rw [ctxT_arr]; exact hb n
  have hr : ∀ g₁, SProp'.holds l3Defs (rdFuel F (trip v u)) (ampCtxA (HoareUnloop3RoundsCells.tripCtx c v u) g₁)
      draftRound.requires := fun g₁ ↦
    roundReq_of (F + 2 * v "W3a" + 2 * v "W3b" + 31) (ampCtxA (HoareUnloop3RoundsCells.tripCtx c v u) g₁) (trip v u)
      (arrAt aenv "Tanf") tb (ampCtxA_values _ _ hvT g₁) (fun n ↦ by rw [ampCtxA_arr]; exact htT n)
      (fun n ↦ by rw [ampCtxA_arr]; exact hbT n) T hTa hN g
  have hm := rdR_members F (HoareUnloop3RoundsCells.tripCtx c v u) (trip v u) aenv tb hvT htT hbT T hTa (hS (trip v u)) hr
    (z, d)
    (z₂, d₂) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz, Finset.mem_range.mpr hd⟩)
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz₂, Finset.mem_range.mpr hd₂⟩)
  have hm₂ : forgetRest (v "dim") (rB v u) (c_eval (HoareUnloop3RoundsLowering.roundCmd v aenv tb u)
      (outerOf (v "dim") (inLab T (trip v u) z d) (inLab T (trip v u) z₂ d₂))) =
      forgetRest (v "dim") (rB v u) ((sgnR T (trip v u) (z, d) * star (sgnR T (trip v u) (z₂, d₂))) •
        outerOf (v "dim") (outLab T (trip v u) z d) (outLab T (trip v u) z₂ d₂)) := hm
  have hdlt : ∀ j, j < v "W3a" * v "w3" → v "dlogBase" + 1 + 3 * j < v "dim" := by
    intro j hj; omega
  have hd1 : dOf v f = d := dOf_eq v f d hd (fun j hj ↦ by
    rw [hfe _ (hdlt j hj)]; exact inLab_dlog T (trip v u) g z d j hj)
  have hd2 : dOf v f₂ = d₂ := dOf_eq v f₂ d₂ hd₂ (fun j hj ↦ by
    rw [hfe₂ _ (hdlt j hj)]; exact inLab_dlog T (trip v u) g z₂ d₂ j hj)
  rw [outerOf_congr _ _ _ _ hfe hfe₂, forgetRest_append, forgetRest_append, hm₂]
  congr 2
  have hout (y e : Nat) (fy : Nat → Bool) (hy : ∀ q, q < v "dim" → fy q = inLab T (trip v u) y e q)
      (he : dOf v fy = e) :
      ∀ q, q < v "dim" → outLab T (trip v u) y e q = rPi T v u fy q := by
    intro q hq
    rw [← updRes_eq T (trip v u) g y e q hq]
    unfold rPi
    rw [he]
    show updRes v (inLab T (trip v u) y e) (oldN T (v "w3") (v "i") e (v "W3a" - 3 - u)) q = _
    unfold updRes
    split_ifs
    · rfl
    · exact (hy q hq).symm
  rw [rPhi, rPhi, hd1, hd2, sgnR_snd T (trip v u) (z, d), sgnR_snd T (trip v u) (z₂, d₂),
    outerOf_congr _ _ _ _ (hout z d f hfe hd1) (hout z₂ d₂ f₂ hfe₂ hd2)]

#verify_clean trip_rows

/-- The rounds loop on the rounds' `assumes` family: with the rounds' region forgotten, the
`ensures` family times every trip's round phase. -/
theorem rounds_family (hn : 0 < v "W3a" - 2) (a : Nat × Nat → ℂ) :
    forgetRest (v "dim") (preB (rB v) (v "W3a" - 2))
      (c_eval (HoareUnloop3RoundsLowering.command v aenv tb)
        (superOf (v "dim") (S0R v) a (fun x ↦ rsIn T v x.1 x.2))) =
    forgetRest (v "dim") (preB (rB v) (v "W3a" - 2))
      (superOf (v "dim") (S0R v)
        (fun x ↦ a x * ∏ u ∈ Finset.range (v "W3a" - 2), sgnR T (trip v u) (0, x.2))
        (fun x ↦ rsOut T v x.1 x.2)) := by
  have g0 := (hT 0 hn).geo
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21⟩ := trip_all v 0 g0
  have hdlt : ∀ j, j < v "W3a" * v "w3" → v "dlogBase" + 1 + 3 * j < v "dim" := by
    intro j hj; omega
  set lab : Nat × Nat → Nat → Bool := fun x ↦ rsIn T v x.1 x.2 with hlab
  have hx2 : ∀ x ∈ S0R v, x.2 < 2 ^ (v "W3a" * v "w3") := fun x hx ↦
    Finset.mem_range.mp (Finset.mem_product.mp hx).2
  -- the running labels
  have hrun : ∀ u, u ≤ v "W3a" - 2 → ∀ x ∈ S0R v, ∀ q, q < v "dim" →
      labAt (rPi T v) lab u x q =
        updRes v (rsIn T v x.1 x.2) (oldN T (v "w3") (v "i") x.2 (v "W3a" - 2 - u)) q := by
    intro u
    induction u with
    | zero => intro _ x hx q hq; exact (meet_base T v 0 g0 hn hreg x.1 x.2 q hq).symm
    | succ m ih =>
      intro hm x hx q hq
      have hd : dOf v (labAt (rPi T v) lab m x) = x.2 := dOf_eq v _ x.2 (hx2 x hx) (fun j hj ↦ by
        rw [ih (by omega) x hx _ (hdlt j hj)]; exact run_dlog T v 0 g0 x.1 x.2 _ j hj)
      show rPi T v m (labAt (rPi T v) lab m x) q = _
      rw [show rPi T v m (labAt (rPi T v) lab m x) = updRes v (labAt (rPi T v) lab m x)
        (oldN T (v "w3") (v "i") (dOf v (labAt (rPi T v) lab m x)) (v "W3a" - 3 - m)) from rfl, hd]
      unfold updRes
      by_cases hr : isRes v q
      · rw [if_pos hr, if_pos hr, show v "W3a" - 3 - m = v "W3a" - 2 - (m + 1) by omega]
      · rw [if_neg hr, if_neg hr, ih (by omega) x hx q hq]
        unfold updRes
        rw [if_neg hr]
  have hdof : ∀ u, u ≤ v "W3a" - 2 → ∀ x ∈ S0R v, dOf v (labAt (rPi T v) lab u x) = x.2 :=
    fun u hu x hx ↦ dOf_eq v _ x.2 (hx2 x hx) (fun j hj ↦ by
      rw [hrun u hu x hx _ (hdlt j hj)]; exact run_dlog T v 0 g0 x.1 x.2 _ j hj)
  -- the loop's hypotheses
  have hB : ∀ u, u < v "W3a" - 2 → ∀ w ∈ rB v u, w < v "dim" := by
    intro u hu w hw
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
      b20, b21⟩ := trip_all v u (hT u hu).geo
    obtain ⟨k, hk, rfl⟩ := (mem_recs _ _ _).mp hw
    omega
  have hAdm : ∀ u, u < v "W3a" - 2 → ∀ f f₂, (∀ w, w < v "dim" → w ∉ preB (rB v) u →
      f w = f₂ w) → rAdm T v u f → rAdm T v u f₂ := by
    intro u hu f f₂ hag hf
    obtain ⟨z, hz, d, hd, hfe⟩ := hf
    have g := (hT u hu).geo
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
      b20, b21⟩ := trip_all v u g
    let fz : Nat → Bool := fun q ↦
      if v "cb" ≤ q ∧ q < v "cb" + u * (2 * v "W3b" * bandWidth v) then f₂ q else z.testBit q
    refine ⟨natOf (v "dim") fz, natOf_lt _ _, d, hd, fun q hq ↦ ?_⟩
    have hzq := natOf_testBit (v "dim") fz q hq
    by_cases hpre : v "cb" ≤ q ∧ q < v "cb" + u * (2 * v "W3b" * bandWidth v)
    · have hrec : ∀ t, t < recNN v → recPosW (withU2 v 0) t ≠ q := by
        intro t ht he
        have := rec_where v u g t ht
        rw [he] at this
        omega
      show _ = writeBits (recWires (trip v u)) (v "rec") (inIn T (trip v u) _ d) q
      rw [rt_recWires, lab_off0 v u g _ q hrec, inIn_ite]
      simp only [HoareUnloop3RoundsLowering.trip_cb, HoareUnloop3RoundsLowering.trip_u2, rt_w3, rt_W3a, rt_W3b, rt_ell, rt_dlogBase, rt_resBase,
        rt_addrBase, rt_ppBase, rt_helpBase, rt_dim, rt_i, HoareUnloop3RoundsCells.bandWidth_trip, rt_slotA, rt_flag, rt_RWn]
      have hRW := RWn_ge v
      simp (disch := omega) only [if_pos, if_neg, if_true, if_false, ite_self, Nat.sub_zero]
      rw [hzq]
      simp only [fz, if_pos hpre]
    · rw [← hag q hq (fun hm ↦ hpre ((mem_preB v u q).mp hm)), hfe q hq]
      apply inLab_congr_z T (trip v u) g
      rw [hzq]
      simp only [fz, if_neg hpre]
  have hkeep : ∀ u, u < v "W3a" - 2 → ∀ f, rAdm T v u f → ∀ w ∈ preB (rB v) u,
      rPi T v u f w = f w := by
    intro u hu f _ w hw
    have := (mem_preB v u w).mp hw
    unfold rPi updRes isRes
    rw [if_neg (by omega)]
  have hdoff : ∀ u f f₂, (∀ w, w < v "dim" → w ∉ preB (rB v) u → f w = f₂ w) →
      dOf v f = dOf v f₂ := by
    intro u f f₂ hag
    apply dOf_congr
    intro j hj
    exact hag _ (hdlt j hj) (fun hm ↦ by have := (mem_preB v u _).mp hm; omega)
  have hpi : ∀ u, u < v "W3a" - 2 → ∀ f f₂, rAdm T v u f → rAdm T v u f₂ →
      (∀ w, w < v "dim" → w ∉ preB (rB v) u → f w = f₂ w) →
      ∀ w, w < v "dim" → w ∉ preB (rB v) u → rPi T v u f w = rPi T v u f₂ w := by
    intro u _ f f₂ _ _ hag w hw hwn
    unfold rPi
    rw [hdoff u f f₂ hag]
    unfold updRes
    split_ifs
    · rfl
    · exact hag w hw hwn
  have hphi : ∀ u, u < v "W3a" - 2 → ∀ f f₂, rAdm T v u f → rAdm T v u f₂ →
      (∀ w, w < v "dim" → w ∉ preB (rB v) u → f w = f₂ w) → rPhi T v u f = rPhi T v u f₂ := by
    intro u _ f f₂ _ _ hag
    unfold rPhi
    rw [hdoff u f f₂ hag]
  have hadm : ∀ u, u < v "W3a" - 2 → ∀ x ∈ S0R v, rAdm T v u (labAt (rPi T v) lab u x) :=
    fun u hu x hx ↦ ⟨zClr v x.1, zClr_lt v x.1, x.2, hx2 x hx, fun q hq ↦
      (hrun u hu.le x hx q hq).trans (meet_in T v u (hT u hu).geo hu hreg x.1 x.2 q hq)⟩
  have hch := loop_chain (v "W3a" - 2) (fun u ↦ HoareUnloop3RoundsLowering.roundCmd v aenv tb u)
    (rB v) hB (rAdm T v) (rPhi T v) (rPi T v) hAdm hkeep hpi hphi
    (fun u hu f f₂ hf hf₂ ↦ trip_rows F c v aenv tb hv ht hb T hTa hS hT hreg u hu f f₂ hf hf₂)
    (S0R v) a lab hadm (v "W3a" - 2) le_rfl
  have hamp : ∀ u, u ≤ v "W3a" - 2 → ∀ x ∈ S0R v, ampAt (rPhi T v) (rPi T v) a lab u x =
      a x * ∏ j ∈ Finset.range u, sgnR T (trip v j) (0, x.2) := by
    intro u
    induction u with
    | zero => intro _ x _; simp [ampAt]
    | succ m ih =>
      intro hm x hx
      show ampAt (rPhi T v) (rPi T v) a lab m x * rPhi T v m (labAt (rPi T v) lab m x) = _
      rw [ih (by omega) x hx, Finset.prod_range_succ, rPhi, hdof m (by omega) x hx, mul_assoc]
  have hcmd : FormalRV.QParamSpec.CorpusShor.QftInv.ascCom (fun u ↦ HoareUnloop3RoundsLowering.roundCmd v aenv tb u) (v "W3a" - 2) =
      HoareUnloop3RoundsLowering.command v aenv tb := rfl
  rw [← hcmd, hch]
  congr 1
  apply superOf_congr2
  · intro x hx; exact hamp _ le_rfl x hx
  · intro x hx q hq
    rw [hrun _ le_rfl x hx q hq, Nat.sub_self]
    exact meet_out T v 0 g0 hn hreg x.1 x.2 q hq

end loop

#verify_clean rounds_family

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
