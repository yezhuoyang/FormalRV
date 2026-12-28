import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneApproxRun
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LanePrimesLower

/-!
# The lane approximate modular exponentiation's row

`gApproxModexpL`'s parsed row holds at its body's lowering, the mask, the lane prime loop and the
tail (`a_blockAtL`, `a_rowL`): the `assumes` family is the lane input family, the run carries it
(`approx_runL`), and once every record is forgotten the state is the `ensures` family.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.ApproxFramed
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.Hoare.FiniteFamilyWriter (sum_toVec)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.BasisForget (mem_restWires)
open ResourceProof (gDefs)
open OnePrimeFramed (e3D e3f2 e3f1 eM zs clr clr3 core cwE pW)
open PrimesFramed (e3mb pctx pctx_values pval pval_ne PT mem_PT pre pFuel pFuel_pos)
open HoareTailRow (tailWidth)
open TailFramed (tR tamp)
open ScatterBandFramed (wire)
open FormalRV.QParam.Ex1W (hBandComW)
open HoareDlogTables (Tables)

section famL
variable (FL : Nat) (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
include hu

/-- the input family's vector -/
theorem famInL_vector :
    Ket.toVec gDefs FL c (u "dim") famInL =
      ∑ x ∈ A0 u, tamp c u x •
        f_to_vec (u "dim") (basisOf gDefs FL (actx c x) aInL (fun _ ↦ false)) := by
  rw [famInL, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hu "dim")))]
  simp only [A0, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hm : (c.withVar "z" (z : ℂ)).lookupVar "m" = (u "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hu "m"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "m") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm))]
  apply Finset.sum_congr rfl
  intro y _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ aInL_basis]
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
theorem famOutL_vector :
    Ket.toVec gDefs FL c (u "dim") famOutL =
      ∑ x ∈ PT u, aoutAmp c u x •
        f_to_vec (u "dim") (basisOf gDefs FL (pctx c x) aOutL (fun _ ↦ false)) := by
  rw [famOutL, sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hu "dim")))]
  simp only [PT, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro z _
  have hm : (c.withVar "z" (z : ℂ)).lookupVar "m" = (u "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hu "m"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "m") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm))]
  apply Finset.sum_congr rfl
  intro y _
  have hmb : ((c.withVar "z" (z : ℂ)).withVar "y" (y : ℂ)).lookupVar "maskBits" =
      (u "maskBits" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hu "maskBits"
  rw [sum_toVec _ _ _ _ _ _ _ _
    (valN_pow _ _ _ _ _ 2 (u "maskBits") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hmb))]
  apply Finset.sum_congr rfl
  intro s _
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ aOutL_basis]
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
  rw [evalF_mul_any, SExpr.evalF, hidx, toN_natCast, normE, evalF_div_any, evalF_sqrt_any, hp,
    Complex.natCast_re, evalF_lit_any]
  simp only [aoutAmp, pctx, Ctx.withVar, Ctx.lookupAmp, Nat.cast_pow, Nat.cast_ofNat]
  ring

omit hu in
/-- a wire the input family names is its writer's at some member -/
theorem famInL_wires_sub (q : Nat) (hq : q ∈ Ket.wires gDefs FL c famInL) :
    ∃ x : Nat × Nat, q ∈ Writer.wires gDefs FL (actx c x) aInL := by
  simp only [famInL, Ket.wires, List.mem_flatMap] at hq
  obtain ⟨a1, ha1, a2, ha2, hq⟩ := hq
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at ha1 ha2
  obtain ⟨k1, -, rfl⟩ := ha1
  obtain ⟨k2, -, rfl⟩ := ha2
  exact ⟨(k1, k2), hq⟩

/-- a wire the input writer names at the zero member is named by the family -/
theorem famInL_wires_of (q : Nat) (hq : q ∈ Writer.wires gDefs FL (actx c (0, 0)) aInL) :
    q ∈ Ket.wires gDefs FL c famInL := by
  have hm : (c.withVar "z" ((0 : Nat) : ℂ)).lookupVar "m" = (u "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hu "m"
  have b1 := valN_pow gDefs FL c (.lit 2) (.var "dim") 2 (u "dim") (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (hu "dim"))
  have b2 := valN_pow gDefs FL (c.withVar "z" ((0 : Nat) : ℂ)) (.lit 2) (.var "m") 2 (u "m")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm)
  simp only [famInL, Ket.wires, List.mem_flatMap]
  refine ⟨((0 : Nat) : ℂ), ?_, ((0 : Nat) : ℂ), ?_, hq⟩
  · simp only [valN_toN b1, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, rfl⟩
  · simp only [valN_toN b2, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, rfl⟩

omit hu in
/-- a wire the output family names is its writer's at some member -/
theorem famOutL_wires_sub (q : Nat) (hq : q ∈ Ket.wires gDefs FL c famOutL) :
    ∃ x : Nat × Nat × Nat, q ∈ Writer.wires gDefs FL (pctx c x) aOutL := by
  simp only [famOutL, Ket.wires, List.mem_flatMap] at hq
  obtain ⟨a1, ha1, a2, ha2, a3, ha3, hq⟩ := hq
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton] at ha1 ha2 ha3
  obtain ⟨k1, -, rfl⟩ := ha1
  obtain ⟨k2, -, rfl⟩ := ha2
  obtain ⟨k3, -, rfl⟩ := ha3
  exact ⟨(k1, k2, k3), hq⟩

/-- a wire the output writer names at the zero member is named by the family -/
theorem famOutL_wires_of (q : Nat) (hq : q ∈ Writer.wires gDefs FL (pctx c (0, 0, 0)) aOutL) :
    q ∈ Ket.wires gDefs FL c famOutL := by
  have hm : (c.withVar "z" ((0 : Nat) : ℂ)).lookupVar "m" = (u "m" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hu "m"
  have hmb : ((c.withVar "z" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ)).lookupVar "maskBits" =
      (u "maskBits" : ℂ) := by
    simpa [Ctx.withVar, Ctx.lookupVar] using! hu "maskBits"
  have b1 := valN_pow gDefs FL c (.lit 2) (.var "dim") 2 (u "dim") (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ (hu "dim"))
  have b2 := valN_pow gDefs FL (c.withVar "z" ((0 : Nat) : ℂ)) (.lit 2) (.var "m") 2 (u "m")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hm)
  have b3 := valN_pow gDefs FL ((c.withVar "z" ((0 : Nat) : ℂ)).withVar "y" ((0 : Nat) : ℂ))
    (.lit 2) (.var "maskBits") 2 (u "maskBits") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hmb)
  simp only [famOutL, Ket.wires, List.mem_flatMap]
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

end famL

/-- the lane body's lowering, in the parsed order: the mask, the lane prime loop, the tail -/
noncomputable def aCmdL (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (u "dim") :=
  .useq (hBandComW (u "dim") (wire (u "accBase")) (u "maskBits"))
    (.useq (primesCmdR u TB aenv tb)
      (HoareTailRow.command (tv u) aenv tb : BaseCom (u "dim")))

section row
variable (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hu : ∀ s, c.lookupVar s = (u s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (aFuel F u) c arowL.requires)
include hu hr

/-- the `assumes` names every wire -/
theorem a_in_namesL :
    restWires (u "dim") (Ket.wires gDefs (aFuel F u) c famInL) = [] := by
  have L := a_layL F c u hu hr
  obtain ⟨p4, p10, p13, -⟩ := a_factsL _ (aFuel_two F u) c u hu hr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hlt, hno⟩ := mem_restWires _ _ q hq
  exact hno (famInL_wires_of _ c u hu q
    (ain_covers _ (aFuel_two F u) c u hu L p4 p10 p13 (0, 0) q hlt))

/-- the `assumes` column is the lane input family -/
theorem a_in_densityL :
    Ket.toVec gDefs (aFuel F u) c (u "dim") famInL *
        (Ket.toVec gDefs (aFuel F u) c (u "dim") famInL)ᴴ =
      superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labAL u x.1 x.2 0 0) := by
  have L := a_layL F c u hu hr
  obtain ⟨p4, p10, p13, -⟩ := a_factsL _ (aFuel_two F u) c u hu hr
  rw [famInL_vector _ c u hu, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  exact ain_basisL _ (aFuel_two F u) c u hu L p4 p10 p13 x ((mem_A0 u x).mp hx).1

include hT in
/-- the `ensures` column is the lane output family -/
theorem a_out_densityL :
    Ket.toVec gDefs (aFuel F u) c (u "dim") famOutL *
        (Ket.toVec gDefs (aFuel F u) c (u "dim") famOutL)ᴴ =
      superOf (u "dim") (PT u) (aoutAmp c u)
        (fun t ↦ labAL u t.1 t.2.1 0 ((t.2.2 + pre TB u (u "P") t.2.1) % u "trunc")) := by
  have L := a_layL F c u hu hr
  obtain ⟨p4, p10, p13, -⟩ := a_factsL _ (aFuel_two F u) c u hu hr
  rw [famOutL_vector _ c u hu, ← superOf_eq_ket]
  refine FormalRV.Shor.ProgramAdapters.CircPairRail.superOf_congr _ _ _ _ _ (fun x hx ↦ ?_)
  exact aout_basisL _ (aFuel_two F u) c TB u hu hT L p4 p10 p13 x
    (by unfold aFuel pFuel OnePrimeFramed.ovh; omega) ((mem_PT u x).mp hx).1

/-- every record the callees forget is unnamed by the `ensures` -/
theorem a_restL (q : Nat) (hq : q ∈ tR (tv u) ++ ((Concrete.trips u).Bin (Concrete.rest u)
    (u "P" / u "K") ++ (Concrete.trips u).tail.lrecs (u "W1") 0)) :
    q < u "dim" ∧ q ∈ restWires (u "dim") (Ket.wires gDefs (aFuel F u) c famOutL) := by
  have L := a_layL F c u hu hr
  have LF := a_lfL F c u hu hr
  obtain ⟨p4, p10, p13, -⟩ := a_factsL _ (aFuel_two F u) c u hu hr
  have := L.crec; have := L.G.rec_top; have := L.G.recTop_dim
  have hmem : q < u "dim" ∧ ((u "cb" ≤ q ∧ q < u "cb" + (u "P" * pW u + tailWidth u)) ∨
      (u "recBase" ≤ q ∧ q < u "recTop")) := by
    rcases List.mem_append.mp hq with h | h
    · unfold tR at h
      obtain ⟨h1, h2⟩ := List.mem_filter.mp h
      have h2 := of_decide_eq_true h2
      simp only [tv_cb, tw_tv] at h2
      exact ⟨List.mem_range.mp h1, Or.inl ⟨by omega, by omega⟩⟩
    · obtain ⟨hlt, hb'⟩ := Concrete.B_band u LF q h
      refine ⟨hlt, ?_⟩
      rcases hb' with h' | h'
      · exact Or.inl ⟨h'.1, by omega⟩
      · exact Or.inr h'
  refine ⟨hmem.1, ?_⟩
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨hmem.1, fun hn ↦ ?_⟩
  obtain ⟨x, hx⟩ := famOutL_wires_sub _ c q hn
  have := ((aout_mem _ (aFuel_two F u) c u hu L p4 p10 p13 x q).mp hx).2
  rcases hmem.2 with h | h
  · exact this.1 h
  · exact this.2 h

include ht hb hT in
/-- the lane approximate row at one context, from its callees -/
theorem a_blockAtL : BlockAt arowL gDefs (aFuel F u) c (u "dim") (aCmdL TB u aenv tb) := by
  intro ρ hρ
  have hin : ρ = superOf (u "dim") (A0 u) (tamp c u) (fun x ↦ labAL u x.1 x.2 0 0) := by
    have h' := hρ
    unfold AssertionHolds at h'
    rw [arowL_assumes] at h'
    have e := (satisfiesKetStab_eq_full _ _ _ _ _ ρ (a_in_namesL F c u hu hr)).mp h'
    rw [e]
    exact a_in_densityL F c u hu hr
  show postHolds gDefs (aFuel F u) c (u "dim") arowL.ensures arowL.ensures
    (c_eval (aCmdL TB u aenv tb) ρ)
  rw [arowL_ensures]
  change satisfiesKetStab gDefs (aFuel F u) c (u "dim") famOutL (c_eval (aCmdL TB u aenv tb) ρ)
  unfold satisfiesKetStab
  dsimp only
  have hfit : ∀ w ∈ tR (tv u) ++ ((Concrete.trips u).Bin (Concrete.rest u) (u "P" / u "K") ++
      (Concrete.trips u).tail.lrecs (u "W1") 0), w < u "dim" := fun w hw ↦
    (a_restL F c u hu hr w hw).1
  have hsub : ∀ w ∈ tR (tv u) ++ ((Concrete.trips u).Bin (Concrete.rest u) (u "P" / u "K") ++
      (Concrete.trips u).tail.lrecs (u "W1") 0),
      w ∈ restWires (u "dim") (Ket.wires gDefs (aFuel F u) c famOutL) := fun w hw ↦
    (a_restL F c u hu hr w hw).2
  rw [a_out_densityL F c TB u hu hT hr, ← forgetRest_absorb_subset _ _ _ hsub hfit,
    ← forgetRest_absorb_subset _ _ _ hsub hfit (superOf _ _ _ _), hin]
  have hprimes (σ : DensityMat (u "dim")) : c_eval (aCmdL TB u aenv tb) σ =
      c_eval (HoareTailRow.command (tv u) aenv tb : BaseCom (u "dim"))
        (c_eval ((Concrete.trips u).primesCmd (Concrete.rest u) TB (u "bufBase") aenv tb)
          (c_eval (hBandComW (u "dim") (wire (u "accBase")) (u "maskBits")) σ)) :=
    congrArg (fun τ ↦ c_eval (HoareTailRow.command (tv u) aenv tb : BaseCom (u "dim")) τ)
      (primesCmdR_eval u (a_lfL F c u hu hr) TB aenv tb _)
  exact congrArg _ ((congrArg _ (hprimes _)).trans (approx_runL F c TB u aenv tb hu ht hb hT hr))

end row

/-- the lane approximate row at its body's lowering -/
theorem a_rowL (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    SourceRow arowL gDefs (aFuel F u) c (u "dim") (aCmdL TB u aenv tb) := by
  refine (sourceRow_none _ _ _ _ _ _ arowL_given).mpr ?_
  unfold Block
  rw [arowL_binders]
  intro α hr
  let cc : Ctx := { c with amps := ("α", α) :: c.amps }
  exact a_blockAtL F cc TB u aenv tb (fun s ↦ by simpa [cc, Ctx.lookupVar] using! hu s)
    (fun n ↦ by simpa [cc, Ctx.lookupArr] using! ht n) (fun n ↦ by simpa [cc, Ctx.lookupArr] using! hb n)
    hT hr

#verify_clean a_rowL

end FormalRV.Audit.Gidney2025Fixed.Lanes
