import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRestLab

/-!
# One lane's rest of a prime, on the master label

Lane `k`'s five later calls at trip `t` are Gidney2025's (`restBody`) at the lane rest valuation
`vr k t`. On the lanes' master family, with lane `k` holding the next prime's dlog word, they
move the accumulator word by the prime's contributions and leave everything else
(`lane_rest`). The calls' records are forgotten as the prime's whole band `oR (vr k t)`, as in
Gidney2025's prime loop, so the forgotten list does not depend on the calls' contexts
(`brInv_widen`).

`RestCtx` gathers what Gidney2025's one-prime proof reads of the five calls: the source's value
facts at the prime, and each call's context, valuation and `requires`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareLoop1Coherent
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open FormalRV.QParamSpec.BasisRail
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (forgetRest_append forgetRest_absorb_subset)
open HoareDlogTables (Tables)
open HoareLoop4LawNumeric (bindValues)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs gL1Req gL4Req)
open HoareLoop3Coherent (BrInv givenW draft l3Defs rowFuel)
open HoareUnloop3Coherent (draftTop tpFuel)
open HoareLoop3Coherent (BrInv)

/-- forgetting a superset of a stage's records keeps the branch invariant -/
theorem brInv_widen {dim : Nat} {ι : Type} {W R X B : List Nat} {S : Finset ι}
    {amp : Nat → ι → ℂ} {lab : Nat → ι → Nat → Bool} {rho : DensityMat dim}
    (I : BrInv W (R ++ B) S amp lab rho) (hRX : ∀ w ∈ R, w ∈ X) (hR : ∀ w ∈ R, w < dim) :
    BrInv W (X ++ B) S amp lab rho := by
  have e (σ : DensityMat dim) :
      forgetRest dim (X ++ B) σ = forgetRest dim X (forgetRest dim (R ++ B) σ) := by
    rw [forgetRest_append dim X B, forgetRest_append dim R B, FormalRV.QParamSpec.Hoare.forget_comm dim X B,
      forgetRest_absorb_subset dim R X hRX hR]
  exact ⟨I.pos, I.cl, fun m hm ↦ by rw [e, e, I.br m hm], I.key⟩

/-- the five later calls' value facts, contexts, valuations and `requires`, at a one-prime
valuation `v` -/
structure RestCtx (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat) where
  Vv : OPVal TB v
  hp : 2 ≤ TB.pr (v "i")
  hpl : TB.pr (v "i") ≤ 2 ^ v "ell"
  hpc : TB.pr (v "i") - 1 < 2 ^ v "cl"
  F1 : Nat
  F2 : Nat
  F3 : Nat
  F4 : Nat
  F5 : Nat
  F6 : Nat
  cc1 : Ctx
  hv1 : ∀ s, cc1.lookupVar s = (w1v v s : ℂ)
  ht1 : ∀ n, cc1.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)
  hT1 : TB.At cc1
  hr1 : ∀ α, SProp'.holds gDefs (HoareLoop1Contract.fuel F1 (w1v v))
    (HoareLoop1Contract.ampCtx cc1 (w1v v) α) gL1Req.requires
  c2 : Ctx
  hv2 : HoareLoop2Coherent.Values c2 (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1)
    (v "dlogBase") (cb2 v)
  hr2 : ∀ α, SProp'.holds gDefs (HoareLoop2Coherent.fuel F2 (v "D") (v "cl")) (ampC c2 α)
    HoareLoop2Coherent.loopRow.requires
  cc3 : Ctx
  hv3 : ∀ s, cc3.lookupVar s = (w3v TB v s : ℂ)
  ht3 : ∀ n, cc3.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)
  hT3 : TB.At cc3
  hr3 : ∀ (k : Nat) α, SProp'.holds l3Defs (rowFuel F3 (bindValues (w3v TB v) "rec" k))
    (ampC (cc3.withVar "rec" (k : ℂ)) α) draft.requires
  hrb3 : cc3.recBase = w3v TB v "top"
  cc4 : Ctx
  hv4 : ∀ s, cc4.lookupVar s = (w4v v s : ℂ)
  ht4 : ∀ n, cc4.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)
  hb4 : ∀ n, cc4.lookupArr "Tbar" n = (tb n : ℂ)
  hT4 : TB.At cc4
  hr4 : ∀ α, SProp'.holds gDefs (HoareLoop4StepCells.fuel F4 (w4v v)) (ampC cc4 α)
    gL4Req.requires
  cc5 : Ctx
  hv5 : ∀ s, cc5.lookupVar s = (w5v TB v s : ℂ)
  ht5 : ∀ n, cc5.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ)
  hb5 : ∀ n, cc5.lookupArr "Tbar" n = (tb n : ℂ)
  hT5 : TB.At cc5
  hr5 : ∀ (m : Nat) α, SProp'.holds HoareUnloop3Coherent.l3Defs
    (tpFuel F5 (bindValues (w5v TB v) "rec" m))
    (ampC (cc5.withVar "rec" (m : ℂ)) α) draftTop.requires
  c6 : Ctx
  hv6 : HoareUnloop2Coherent.Values c6 (v "dim") (v "D") (v "cl") (TB.pr (v "i") - 1)
    (v "dlogBase") (cb6 v)
  hr6 : ∀ α, SProp'.holds gDefs (HoareUnloop2Coherent.fuel F6 (v "D") (v "cl")) (ampC c6 α)
    HoareUnloop2Coherent.loopRow.requires

/-- the five later calls' bundle at a one-prime context whose `requires` hold, as Gidney2025's
unit builds its calls' contexts (`one_prime_run`) -/
noncomputable def restCtxOf (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
    (hr : SProp'.holds gDefs (unitFuel F v) c oprow.requires) : RestCtx TB v aenv tb :=
  have h2 : 2 ≤ unitFuel F v := unitFuel_two F v
  have N : OPNum v :=
    op_num (unitFuel F v - 1) c v hv (by rw [Nat.sub_add_cancel (by omega)]; exact hr)
  have hA (c' x : Ctx) (hx : x.arrs = c'.arrs) (s : String) (n : Nat) :
      x.lookupArr s n = c'.lookupArr s n := by simp only [Ctx.lookupArr, hx]
  { Vv := op_val (F + ovh v) c TB v hv hT hr
    hp := (op_p (unitFuel F v) h2 c TB v hv hT hr).1
    hpl := (op_p (unitFuel F v) h2 c TB v hv hT hr).2.2
    hpc := (op_p (unitFuel F v) h2 c TB v hv hT hr).2.1
    F1 := unitFuel F v - o1 v
    F2 := unitFuel F v - o2 v
    F3 := unitFuel F v - o3 v
    F4 := unitFuel F v - o4 v
    F5 := unitFuel F v - o5 v
    F6 := unitFuel F v - o2 v
    cc1 := ctx1 c v
    hv1 := ctx1_values c v hv
    ht1 := fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n)
    hT1 := hT
    hr1 := fun α ↦ by rw [fuel1 F v]; exact req1 _ c v hv N hr α
    c2 := ctx2 TB c v (cb2 v)
    hv2 := ctx2_Values TB c v hv _
    hr2 := fun α ↦ by rw [fuel2 F v]; exact req2 _ h2 c TB v hv hT N hr α
    cc3 := ctx3 TB c v
    hv3 := ctx3_values TB c v hv
    ht3 := fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n)
    hT3 := hT
    hr3 := fun k α ↦ by rw [fuel3 F TB v k]; exact req3 _ h2 c TB v hv hT N hr k α
    hrb3 := ctx3_recBase TB c v
    cc4 := ctx4 c v
    hv4 := ctx4_values c v hv
    ht4 := fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n)
    hb4 := fun n ↦ (hA c _ rfl "Tbar" n).trans (hb n)
    hT4 := hT
    hr4 := fun α ↦ by rw [fuel4 F v]; exact req4 _ h2 c v hv N hr α
    cc5 := ctx5 TB c v
    hv5 := ctx5_values TB c v hv
    ht5 := fun n ↦ (hA c _ rfl "Tanf" n).trans (ht n)
    hb5 := fun n ↦ (hA c _ rfl "Tbar" n).trans (hb n)
    hT5 := hT
    hr5 := fun m α ↦ by rw [fuel5 F TB v m]; exact req5 _ h2 c TB v hv hT N hr m α
    c6 := ctx2 TB c v (cb6 v)
    hv6 := ctx6_Values TB c v hv _
    hr6 := fun α ↦ by rw [fuel6 F v]; exact req6 _ h2 c TB v hv hT N hr α }

section LaneRest

variable (L : LaneSys) (LG : LaneGeo L) (R : RestLay) (t : Nat) (RG : RestGeo L R t)

/-- the accumulator word after prime `k*Lp + t` -/
noncomputable def LaneSys.accAfter (TB : Tables) (k y e : Nat) : Nat :=
  (e + accSum TB (L.vr R k t) (TB.gr (k * R.Lp + t) ^ dAf1 TB (L.vr R k t) y %
    TB.pr (k * R.Lp + t)) (L.v "W4")) % L.v "trunc"

include LG RG in
/-- lane `k`'s rest of prime `k*Lp + t` on the lanes' master family: with lane `k` holding the
next prime's dlog word, the five calls move every member's accumulator word by the prime's
contributions, and the prime's band is forgotten -/
theorem lane_rest (TB : Tables) (aenv : ArrEnv) (tb : Nat → Nat) (k : Nat) (hk : k < L.K)
    (C : RestCtx TB (L.vr R k t) aenv tb)
    (W B : List Nat) (hW : ∀ x ∈ W, x < L.v "dim") (hB : ∀ x ∈ B, x < L.v "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hBreg : ∀ x ∈ B, ¬ RegP (L.vr R k t) x)
    (hWreg : ∀ x ∈ W, ¬ RegP (L.vr R k t) x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (zf ef yf : κ → Nat) (x0f : κ → Nat → Nat)
    (jv : Nat → Nat) (rho : DensityMat (L.v "dim"))
    (I : BrInv W B T amp
      (fun _ x ↦ L.mlab (arrAt aenv "Tanf") (L.spE (zf x) (ef x)) (x0f x) (yf x) jv none) rho)
    (hT : ∀ x ∈ T, yf x < 2 ^ L.v "m" ∧ ef x < L.v "trunc" ∧
      dl (L.vk k) (arrAt aenv "Tanf") (jv k) (x0f x k) (yf x) = dAf1 TB (L.vr R k t) (yf x)) :
    BrInv W (oR (L.vr R k t) ++ B) T amp
      (fun _ x ↦ L.mlab (arrAt aenv "Tanf") (L.spE (zf x) (L.accAfter R t TB k (yf x) (ef x)))
        (x0f x) (yf x) jv none)
      (c_eval (restBody TB (L.vr R k t) aenv tb) rho) := by
  have N := RG.num k hk
  have htr := N.trunc_f
  simp (disch := decide) only [L.vr_ne] at htr
  -- the first loop's output word is the next prime's
  have hD1 (y : Nat) (hy : y < 2 ^ L.v "m") :
      D1 (L.vr R k t) aenv (dAf TB (L.vr R k t)) y = dAf1 TB (L.vr R k t) y :=
    D1_value C.F1 TB (L.vr R k t) aenv C.cc1 C.hv1 C.ht1 C.hT1 C.hr1 y
      (by simp (disch := decide) only [L.vr_ne]; exact hy)
  have he1 (e : Nat) (he : e < L.v "trunc") : e < 2 ^ (L.v "f" + 1) :=
    lt_of_lt_of_le he (htr.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))
  have I1 := rest_stage TB (L.vr R k t) N C.Vv C.hp C.hpl C.hpc C.F1 C.F2 C.F3 C.F4 C.F5 C.F6
    aenv tb C.cc1 C.hv1 C.ht1 C.hT1 C.hr1 C.c2 C.hv2 C.hr2 C.cc3 C.hv3 C.ht3 C.hT3 C.hr3 C.hrb3
    C.cc4 C.hv4 C.ht4 C.hb4 C.hT4 C.hr4 C.cc5 C.hv5 C.ht5 C.hb5 C.hT5 C.hr5 C.c6 C.hv6 C.hr6
    W B hW hB hWB hBreg hWreg T amp _ rho I (fun m _ x hx ↦ by
      obtain ⟨hy, he, hd⟩ := hT x hx
      have hp' : 2 ≤ TB.pr (k * R.Lp + t) := by rw [← L.vr_i R k t]; exact C.hp
      have hdD : D1 (L.vr R k t) aenv (dAf TB (L.vr R k t)) (yf x) < 2 ^ L.v "D" := by
        rw [hD1 _ hy]; unfold dAf1
        simp (disch := decide) only [L.vr_ne]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hd' : dl (L.vk k) (arrAt aenv "Tanf") (jv k) (x0f x k) (yf x) =
          D1 (L.vr R k t) aenv (dAf TB (L.vr R k t)) (yf x) := by rw [hd, hD1 _ hy]
      refine ⟨?_, fun q hq ↦ ?_⟩
      · rw [words_mlab L LG R t RG _ k hk _ _ _ _ jv hy (he1 _ he)]
        unfold SxP
        simp (disch := decide) only [L.vr_ne]
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hy, Finset.mem_range.mpr he⟩
      · exact rIn_mlab L LG R t RG _ TB aenv k hk hp' _ _ _ _ jv hy (he1 _ he) hd' hdD q hq)
  have I2 := brInv_widen I1
    (restRecs_oR TB (L.vr R k t) N C.hp C.F2 C.F5 C.F6 aenv tb C.c2 C.hv2 C.hr2 C.cc5 C.hv5 C.ht5
      C.hb5 C.hT5 C.hr5 C.c6 C.hv6 C.hr6)
    (fun x hx ↦ (restRecs_reg TB (L.vr R k t) N C.hp C.F2 C.F5 C.F6 aenv tb C.c2 C.hv2 C.hr2 C.cc5
        C.hv5 C.ht5 C.hb5 C.hT5 C.hr5 C.c6 C.hv6 C.hr6 x hx).2)
  refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I2 hW (fun _ _ _ _ ↦ rfl) (fun m _ x hx q hq ↦ ?_)
  obtain ⟨hy, he, hd⟩ := hT x hx
  rw [words_mlab L LG R t RG _ k hk _ _ _ _ jv hy (he1 _ he)]
  exact rOut_mlab L LG R t RG _ TB k hk _ _ _ _ jv hd q hq

/-- the rests of the first `n` lanes at trip `t` -/
noncomputable def LaneSys.restCmds (TB : Tables) (aenv : ArrEnv) (tb : Nat → Nat) (n : Nat) :
    BaseCom (L.v "dim") :=
  (List.range n).foldl
    (fun C k ↦ .useq C (restBody TB (L.vr R k t) aenv tb : BaseCom (L.v "dim"))) .cskip

theorem LaneSys.restCmds_succ (TB : Tables) (aenv : ArrEnv) (tb : Nat → Nat) (n : Nat)
    (ρ : DensityMat (L.v "dim")) :
    c_eval (L.restCmds R t TB aenv tb (n + 1)) ρ =
      c_eval (restBody TB (L.vr R n t) aenv tb : BaseCom (L.v "dim"))
        (c_eval (L.restCmds R t TB aenv tb n) ρ) := by
  simp only [LaneSys.restCmds, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil, c_eval_useq]
  rfl

/-- the accumulator word after the first `n` lanes' primes at trip `t` -/
noncomputable def LaneSys.accN (TB : Tables) (y : Nat) : Nat → Nat → Nat
  | 0, e => e
  | n + 1, e => L.accAfter R t TB n y (LaneSys.accN TB y n e)

theorem LaneSys.accN_lt (TB : Tables) (y e : Nat) (he : e < L.v "trunc") :
    ∀ n, L.accN R t TB y n e < L.v "trunc"
  | 0 => he
  | n + 1 => Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) he)

/-- the records forgotten after the first `n` lanes' rests -/
def LaneSys.restB (B : List Nat) : Nat → List Nat
  | 0 => B
  | n + 1 => oR (L.vr R n t) ++ LaneSys.restB B n

theorem LaneSys.mem_restB (B : List Nat) (x : Nat) :
    ∀ n, x ∈ L.restB R t B n ↔ x ∈ B ∨ ∃ k < n, x ∈ oR (L.vr R k t)
  | 0 => by simp [LaneSys.restB]
  | n + 1 => by
    rw [LaneSys.restB, List.mem_append, LaneSys.mem_restB B x n]
    constructor
    · rintro (h | h | ⟨k, hk, h⟩)
      · exact Or.inr ⟨n, by omega, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, by omega, h⟩
    · rintro (h | ⟨k, hk, h⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_or_ge k n with h' | h'
        · exact Or.inr (Or.inr ⟨k, h', h⟩)
        · have : k = n := by omega
          subst this; exact Or.inl h

include RG in
/-- an earlier lane's prime band is off a later lane's one-prime region -/
theorem oR_off (k' k : Nat) (hkk : k' < k) (hk : k < L.K) (x : Nat) (hx : x ∈ oR (L.vr R k' t)) :
    ¬ RegP (L.vr R k t) x := by
  have hk' : k' < L.K := by omega
  have g := (RG.num k hk).geo
  have g' := (RG.num k' hk').geo
  have b' := one_prime_band _ g'
  have a1 := g.exp_dlog; have a2 := g.dlog_acc; have a3 := g.acc_res; have a4 := g.res_help
  have a5 := g.help_addr; have a6 := g.addr_top; have a7 := g.top_cb; have a8 := g.recs_fit
  have a9 := g'.recs_fit
  simp only [L.vr_dlog, L.vr_res, L.vr_help, L.vr_addr, L.vr_i, L.vr_cb, L.vr_recBase,
    L.pW_vr] at a1 a2 a3 a4 a5 a6 a7 a8 a9 b'
  simp (disch := decide) only [L.vr_ne] at a1 a2 a3 a4 a5 a6 a7 a8 a9 b'
  have hsl := RG.sl_lt k' k hkk hk
  have := RG.sl_in k' hk'; have := RG.top_cb; have := RG.cb_rec; have := RG.rb3_in
  have := RG.exp_acc; have := RG.acc_top
  have hii : k' * R.Lp + t + 1 ≤ k * R.Lp + t := by
    have := Nat.mul_lt_mul_of_pos_right hkk RG.Lp_pos; omega
  have hrs : (k' * R.Lp + t + 1) * rs L.v ≤ (k * R.Lp + t) * rs L.v := Nat.mul_le_mul_right _ hii
  have hrs' : (k' * R.Lp + t + 1) * rs L.v = (k' * R.Lp + t) * rs L.v + rs L.v := Nat.succ_mul _ _
  unfold oR at hx
  have hb := of_decide_eq_true (List.mem_filter.mp hx).2
  simp only [L.vr_cb, L.pW_vr, L.rb_vr, L.rs_vr] at hb
  unfold RegP
  simp only [L.vr_dlog, L.vr_res, L.vr_help, L.vr_i, L.vr_cb, L.vr_recTop, L.pW_vr, L.rb_vr]
  simp (disch := decide) only [L.vr_ne]
  rcases hb with h | h <;> omega

include LG RG in
/-- the rests of a trip's `K` lanes, `gRestL`, on the lanes' master family: with every lane
holding its next prime's dlog word, each lane's rest moves every member's accumulator word by its
prime's contributions, and each prime's band is forgotten -/
theorem lane_rests (TB : Tables) (aenv : ArrEnv) (tb : Nat → Nat)
    (Cs : ∀ k, k < L.K → RestCtx TB (L.vr R k t) aenv tb)
    (W B : List Nat) (hW : ∀ x ∈ W, x < L.v "dim") (hB : ∀ x ∈ B, x < L.v "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ W, q ≠ x) (hWoR : ∀ k < L.K, ∀ x ∈ oR (L.vr R k t), ∀ q ∈ W, q ≠ x)
    (hBreg : ∀ k < L.K, ∀ x ∈ B, ¬ RegP (L.vr R k t) x)
    (hWreg : ∀ k < L.K, ∀ x ∈ W, ¬ RegP (L.vr R k t) x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (zf ef yf : κ → Nat) (x0f : κ → Nat → Nat)
    (jv : Nat → Nat) (rho : DensityMat (L.v "dim"))
    (I : BrInv W B T amp
      (fun _ x ↦ L.mlab (arrAt aenv "Tanf") (L.spE (zf x) (ef x)) (x0f x) (yf x) jv none) rho)
    (hT : ∀ x ∈ T, yf x < 2 ^ L.v "m" ∧ ef x < L.v "trunc" ∧ ∀ k < L.K,
      dl (L.vk k) (arrAt aenv "Tanf") (jv k) (x0f x k) (yf x) = dAf1 TB (L.vr R k t) (yf x)) :
    ∀ n ≤ L.K, BrInv W (L.restB R t B n) T amp
      (fun _ x ↦ L.mlab (arrAt aenv "Tanf") (L.spE (zf x) (L.accN R t TB (yf x) n (ef x)))
        (x0f x) (yf x) jv none)
      (c_eval (L.restCmds R t TB aenv tb n) rho)
  | 0, _ => by simpa [LaneSys.restB, LaneSys.accN, LaneSys.restCmds, c_eval] using I
  | n + 1, hn => by
    have IH := lane_rests TB aenv tb Cs W B hW hB hWB hWoR hBreg hWreg T amp zf ef yf x0f jv rho
      I hT n (by omega)
    have I1 := lane_rest L LG R t RG TB aenv tb n (by omega) (Cs n (by omega)) W
      (L.restB R t B n) hW
      (fun x hx ↦ by
        rcases (L.mem_restB R t B x n).mp hx with h | ⟨k, hk, h⟩
        · exact hB x h
        · unfold oR at h; exact List.mem_range.mp (List.mem_filter.mp h).1)
      (fun x hx ↦ by
        rcases (L.mem_restB R t B x n).mp hx with h | ⟨k, hk, h⟩
        · exact hWB x h
        · exact hWoR k (by omega) x h)
      (fun x hx ↦ by
        rcases (L.mem_restB R t B x n).mp hx with h | ⟨k, hk, h⟩
        · exact hBreg n (by omega) x h
        · exact oR_off L R t RG k n hk (by omega) x h)
      (hWreg n (by omega)) T amp zf (fun x ↦ L.accN R t TB (yf x) n (ef x)) yf x0f jv _ IH
      (fun x hx ↦ by
        obtain ⟨hy, he, hd⟩ := hT x hx
        exact ⟨hy, L.accN_lt R t TB _ _ he n, hd n (by omega)⟩)
    rw [L.restCmds_succ]
    exact I1

end LaneRest

#verify_clean brInv_widen
#verify_clean lane_rest
#verify_clean lane_rests

end FormalRV.Audit.Gidney2025Fixed.Lanes
