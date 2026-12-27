import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Rounds.HoareUnloop3RoundsReqOf

/-!
# Rounds row on pairs of its members

This module reads the rounds row from a caller. Its `ensures` leaves exactly the rounds' record region unnamed
(`rs_out_rest`); on the pair of any two of its members the lowered loop acts, with that region forgotten, as
the pair of their `ensures` labels times their phases (`rsR_members`), read from the rounds' parsed row alone
by polarization, its `requires` rebuilt by `roundsReq_of` at every amplitude table.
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
open FormalRV.QParamSpec.QParamSpec.DefCongr
open HoareLoop4LawNumeric (bind_values)
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open HoareDlogTables (Tables)
open HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open HoareUnloop3StepCells (bandWidth)
open HoareAddNoCarryCoherent (recs mem_recs)
open HoareUnloop3RoundsLowering (trip)

/-! ### The rest wires of the rounds' `ensures` -/

theorem rs_out_rest (F : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ha : 2 ≤ v "W3a") (htop0 : CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb")
    (T : Tables) (hTa : T.At c) (hp1 : 1 < T.pr (v "i"))
    (hcap : T.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3"))
    (hF : 2 * v "W3a" + 2 * v "W3b" + 30 ≤ F)
    (hg : 0 < v "W3a" - 2 → RdGeo (trip v 0) ∧ v "cb" + allW v ≤ v "recBase") :
    restWires (v "dim") (Ket.wires l3Defs (F + 1) c rsOutKet) = recs (v "cb") (allW v) := by
  have named : ∀ q, q < v "dim" → ¬ (v "cb" ≤ q ∧ q < v "cb" + allW v) →
      q ∈ Ket.wires l3Defs (F + 1) c rsOutKet := by
    intro q hq hn
    rw [rsOutKet, rd_fam_mem (F + 1) c v hv _ rsOutW q True (fun p _ ↦ ?_)]
    · trivial
    obtain ⟨hw, ha', ht'⟩ := rs_vals_facts F c v hv ha htop0 T hTa hp1 hcap hF p
    obtain ⟨-, bl, bhi, -⟩ := rs_bands F (ctxR c p) (valsR v p) hw ha' ht'
    have eAW : allW (valsR v p) = allW v := by simp [allW, bandWidth, valsR, Symbolic.Env.update]
    simp only [rsOutW, Writer.wires, List.mem_append, iff_true]
    by_cases hlo : q < v "cb"
    · iterate 11 left
      rw [bl, mem_stride1, valsR_ne v p "cb" (by decide) (by decide)]
      omega
    · iterate 10 left
      right
      rw [bhi, mem_stride1, eAW, valsR_ne v p "cb" (by decide) (by decide),
        valsR_ne v p "dim" (by decide) (by decide)]
      omega
  by_cases hn : v "W3a" - 2 = 0
  · have h0 : allW v = 0 := by unfold allW; rw [hn, Nat.zero_mul]
    rw [h0, show recs (v "cb") 0 = [] from rfl]
    unfold restWires
    rw [List.filter_eq_nil_iff]
    intro q hq
    simp only [decide_eq_true_eq, not_not, List.mem_range] at hq ⊢
    exact named q hq (by omega)
  · obtain ⟨g0, hreg⟩ := hg (by omega)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21⟩ := trip_all v 0 g0
    apply HoareUnloop3StepCells.restWires_eq_recs _ _ _ _ (by omega)
    intro q hq
    constructor
    · intro hnot
      by_contra hr
      exact hnot (named q hq hr)
    · intro hr hmem
      have := rs_out_region F c v hv ha htop0 T hTa hp1 hcap hF g0 hreg q hr.1 hr.2
      unfold restWires at this
      exact (of_decide_eq_true (List.mem_filter.mp this).2) hmem

#verify_clean rs_out_rest

/-! ### The rounds' family vectors -/

noncomputable def vInS (T : Tables) (w : String → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ w "dim")) (Fin 1) ℂ :=
  ∑ p ∈ S0R w, (LinearMap.proj (encR w p)).smulRight (f_to_vec (w "dim") (rsIn T w p.1 p.2))

noncomputable def vOutS (T : Tables) (w : String → Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ w "dim")) (Fin 1) ℂ :=
  ∑ p ∈ S0R w, (LinearMap.proj (encR w p)).smulRight
    (sgnS T w p.2 • f_to_vec (w "dim") (rsOut T w p.1 p.2))

theorem vInS_apply (T : Tables) (w : String → Nat) (g : Nat → ℂ) :
    vInS T w g = ∑ p ∈ S0R w, g (encR w p) • f_to_vec (w "dim") (rsIn T w p.1 p.2) := by
  simp [vInS, LinearMap.sum_apply]

theorem vOutS_apply (T : Tables) (w : String → Nat) (g : Nat → ℂ) :
    vOutS T w g = ∑ p ∈ S0R w, (g (encR w p) * sgnS T w p.2) •
      f_to_vec (w "dim") (rsOut T w p.1 p.2) := by
  simp [vOutS, LinearMap.sum_apply, smul_smul]

theorem encS_injective (w : String → Nat) (p q : Nat × Nat) (hp : p ∈ S0R w) (hq : q ∈ S0R w)
    (he : encR w p = encR w q) : p = q := by
  simp only [S0R, Finset.mem_product, Finset.mem_range] at hp hq
  unfold encR at he
  have e1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ w "dim") he
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] using! this
  rw [e1] at he
  have e2 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he)
  exact Prod.ext e1 e2

/-- The rounds' numeric reading from their parsed `requires`. -/
theorem rs_num (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At c)
    (hr : SProp'.holds l3Defs (roundFuel F v) c draftRounds.requires) : RsNum T v tanf tb := by
  obtain ⟨hW2, hT⟩ := rounds_trips F c v tanf tb hv ht hb T hTa hr
  obtain ⟨_, -, e1, e2, e3, e4, e5, -, htop⟩ := hr
  set fl := roundFuel F v with hfl
  have vv (s : String) := valN_var l3Defs fl c s (v s) (hv s)
  have hfl2 : fl = (fl - 2) + 2 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hfl3 : fl = (fl - 3) + 3 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hpv : SExpr.evalF l3Defs fl c (.app "pAt" [.var "i"]) = ((T.pr (v "i") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), hfl2]
    exact ResourceProof.pAt_app_value _ c (.var "i") (v "i") (valN_var _ _ _ _ _ (hv "i")) T.pr
      hTa.1
  have hp2 : 2 ≤ T.pr (v "i") := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) hpv e4
  have hferm : T.gr (v "i") ^ (T.pr (v "i") - 1) % T.pr (v "i") = 1 := by
    have hpw : SExpr.evalF l3Defs fl c (.app "powMod" [.app "gpAt" [.var "i"],
        .sub (.app "pAt" [.var "i"]) (.lit 1), .app "pAt" [.var "i"]]) =
        ((T.gr (v "i") ^ (T.pr (v "i") - 1) % T.pr (v "i") : Nat) : ℂ) := by
      rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), hfl3]
      have vi : SExpr.evalF ResourceProof.gDefs (fl - 3 + 1) c (.var "i") = (v "i" : ℂ) :=
        valN_var _ _ _ _ _ (hv "i")
      have vp := ResourceProof.pAt_app_value (fl - 3) c (.var "i") (v "i") vi T.pr hTa.1
      exact powMod_app_value (fl - 3 + 2) c _ _ _ (T.gr (v "i")) (T.pr (v "i") - 1)
        (T.pr (v "i")) (gpAt_app_value (fl - 3) c (.var "i") (v "i") vi T.gr hTa.2.1)
        (valN_sub _ _ _ _ _ _ 1 vp (evalF_lit_any _ _ _ _) (by omega)) vp (by omega)
    exact eq_of_holds _ _ _ _ _ _ _ hpw (evalF_lit_any _ _ _ 1) e5
  change SProp'.holds l3Defs fl c (.cmp .le (((SExpr.var "top").add cwfE).add l4wE) (.var "cb"))
    at htop
  exact ⟨hW2, eq_of_holds _ _ _ _ _ _ _ (vv "modulus") hpv e1,
    le_of_holds _ _ _ _ _ _ _ hpv (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv "ell")) e2,
    hp2, hferm,
    le_of_holds _ _ _ _ _ _ _ (vv "ell") (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (vv "w3")) e3,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "top")
      (cwfE_value fl c v hv hW2)) (l4wE_value fl c v hv)) (vv "cb") htop, hT⟩

section fam
variable (F : Nat) (c : Ctx) (w : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hv : ∀ s, c.lookupVar s = (w s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At c)
  (hS : ∀ w', RdGeo w' → SwapRow w')
  (N : RsNum T w (arrAt aenv "Tanf") tb)
include F hv ht hb hTa hS N

/-- The rounds row on its whole family at one amplitude table. -/
theorem rsR_family (g : Nat → ℂ) :
    forgetRest (w "dim") (recs (w "cb") (allW w))
      (c_eval (HoareUnloop3RoundsLowering.command w aenv tb) (vInS T w g * (vInS T w g)ᴴ)) =
    forgetRest (w "dim") (recs (w "cb") (allW w)) (vOutS T w g * (vOutS T w g)ᴴ) := by
  set cc := ampCtxA c g
  have hvc := ampCtxA_values c w hv g
  have hr := roundsReq_of (F + 2 * w "W3a" + 2 * w "W3b" + 31) cc w (arrAt aenv "Tanf") tb hvc
    (fun n ↦ by rw [ampCtxA_arr]; exact ht n) (fun n ↦ by rw [ampCtxA_arr]; exact hb n) T hTa N
  have hBA := rs_blockAt F cc w aenv tb hvc (fun n ↦ by rw [ampCtxA_arr]; exact ht n)
    (fun n ↦ by rw [ampCtxA_arr]; exact hb n) T hTa hS hr
  have hW2 := N.W3a2
  have htop0 : CWFN w + HoareUnloop3RecordSource.fourthWidth w ≤ w "cb" := by have := N.top; omega
  have hcap : T.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3") :=
    le_trans N.p_le (Nat.pow_le_pow_right (by norm_num) N.ell_le)
  have hp1 : 1 < T.pr (w "i") := by have := N.p_two; omega
  have hg : 0 < w "W3a" - 2 → RdGeo (trip w 0) ∧ w "cb" + allW w ≤ w "recBase" := by
    intro hpos
    refine ⟨(N.trips 0 hpos).geo, ?_⟩
    have gl := (N.trips (w "W3a" - 3) (by omega)).geo
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21⟩ := trip_all w (w "W3a" - 3) gl
    unfold allW
    have e : (w "W3a" - 2) * (2 * w "W3b" * bandWidth w) =
        (w "W3a" - 3) * (2 * w "W3b" * bandWidth w) + 2 * w "W3b" * bandWidth w := by
      rw [show w "W3a" - 2 = (w "W3a" - 3) + 1 by omega, Nat.add_mul, one_mul]
    omega
  set G := rsFuel F w - 1 with hGdef
  have hG : rsFuel F w = G + 1 := by rw [hGdef]; unfold rsFuel roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
  have hGF : 2 * w "W3a" + 2 * w "W3b" + 30 ≤ G := by
    rw [hGdef]; unfold rsFuel roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
  have hin : Ket.toVec l3Defs (G + 1) cc (w "dim") rsInKet = vInS T w g := by
    rw [rs_in_vector G cc w hvc hW2 htop0 T hTa hp1 hcap hGF, vInS_apply]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampCtxA_amp]; rfl
  have hout : Ket.toVec l3Defs (G + 1) cc (w "dim") rsOutKet = vOutS T w g := by
    rw [rs_out_vector G cc w hvc hW2 htop0 T hTa hp1 hcap hGF, vOutS_apply]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [ampCtxA_amp]; rfl
  rw [hG] at hBA
  have hA : AssertionHolds l3Defs (G + 1) cc (w "dim") draftRounds.assumes
      (vInS T w g * (vInS T w g)ᴴ) := by
    rw [rs_assumes]
    apply satisfiesKetStab_of_eq
    rw [hin]
  have hE := hBA _ hA
  rw [rs_ensures] at hE
  change forgetRest (w "dim") (restWires (w "dim") (Ket.wires l3Defs (G + 1) cc rsOutKet))
      _ = forgetRest (w "dim") (restWires (w "dim") (Ket.wires l3Defs (G + 1) cc rsOutKet))
        (Ket.toVec l3Defs (G + 1) cc (w "dim") rsOutKet *
          (Ket.toVec l3Defs (G + 1) cc (w "dim") rsOutKet)ᴴ) at hE
  rw [rs_out_rest G cc w hvc hW2 htop0 T hTa hp1 hcap hGF hg, hout] at hE
  exact hE

/-- The rounds row on the pair of any two of its members, with their phase products. -/
theorem rsR_members (p q : Nat × Nat) (hp : p ∈ S0R w) (hq : q ∈ S0R w) :
    forgetRest (w "dim") (recs (w "cb") (allW w))
      (c_eval (HoareUnloop3RoundsLowering.command w aenv tb)
        (outerOf (w "dim") (rsIn T w p.1 p.2) (rsIn T w q.1 q.2))) =
    forgetRest (w "dim") (recs (w "cb") (allW w))
      ((sgnS T w p.2 * star (sgnS T w q.2)) •
        outerOf (w "dim") (rsOut T w p.1 p.2) (rsOut T w q.1 q.2)) := by
  have hc := marginal_pair_of_pure_family (HoareUnloop3RoundsLowering.command w aenv tb)
    (recs (w "cb") (allW w)) (vInS T w) (vOutS T w)
    (fun g ↦ rsR_family F c w aenv tb hv ht hb T hTa hS N g)
    (Pi.single (encR w p) 1) (Pi.single (encR w q) 1)
  have single (x : Nat × Nat) (hx : x ∈ S0R w)
      (Gf : Nat × Nat → Matrix (Fin (2 ^ w "dim")) (Fin 1) ℂ) :
      (∑ p' ∈ S0R w, (Pi.single (encR w x) (1 : ℂ) : Nat → ℂ) (encR w p') • Gf p') = Gf x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro q' hq' hne
      rw [Pi.single_apply, ite_eq_right (fun he ↦ hne (encS_injective w q' x hq' hx he)), zero_smul]
    · intro hn; exact absurd hx hn
  simp only [vInS, vOutS, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply] at hc
  rw [single p hp, single q hq, single p hp, single q hq] at hc
  unfold outerOf
  rw [hc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

end fam

#verify_clean rs_num
#verify_clean rsR_family
#verify_clean rsR_members

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
