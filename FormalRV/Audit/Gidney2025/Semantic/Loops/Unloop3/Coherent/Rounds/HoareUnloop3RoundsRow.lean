import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Rounds.HoareUnloop3RoundsParse

/-!
# Coherent gUnloop3Rounds row from the round's parsed row

This module proves the coherent `gUnloop3Rounds` row at the lowered loop, from the round's parsed row alone:
each trip's `requires` is rebuilt by `roundReq_of` from the rounds' own `requires`, and the swap's row enters
through the round's `hS`. `rs_blockAt`, `rs_block` and `rs_source_row` are the row at one binder context, over
its parsed binders `∀ i ∀ rec ∀α`, and at the lowered loop.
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
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open ResourceProof (pAt_app_value)
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareLoop4LawNumeric (bind_values)

/-- The rounds row's evaluation fuel. -/
def rsFuel (F : Nat) (v : String → Nat) : Nat :=
  roundFuel (F + 2 * v "W3a" + 2 * v "W3b" + 31) v

/-- The rounds' two remaining numeric facts: the forward records fit below `cb`, and the prime
fits the residue width. -/
theorem rounds_extra (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hTa : T.At c)
    (hr : SProp'.holds l3Defs (roundFuel F v) c draftRounds.requires) :
    CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb" ∧ T.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3") := by
  obtain ⟨hW, -, -, e2, e3, -, -, -, htop⟩ := hr
  set fl := roundFuel F v with hfl
  have vv (s : String) := valN_var l3Defs fl c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any l3Defs fl c n
  have hW2 : 2 ≤ v "W3a" := le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "W3a") hW
  have hfl2 : fl = (fl - 2) + 2 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hpv : SExpr.evalF l3Defs fl c (.app "pAt" [.var "i"]) = ((T.pr (v "i") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), hfl2]
    exact pAt_app_value _ c (.var "i") (v "i") (valN_var _ _ _ _ _ (hv "i")) T.pr hTa.1
  have hple := le_of_holds _ _ _ _ _ _ _ hpv
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv "ell")) e2
  have hell := le_of_holds _ _ _ _ _ _ _ (vv "ell")
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (vv "w3")) e3
  change SProp'.holds l3Defs fl c (.cmp .le (((SExpr.var "top").add cwfE).add l4wE) (.var "cb"))
    at htop
  have htopN : v "top" + CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb" :=
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "top")
      (cwfE_value fl c v hv hW2)) (l4wE_value fl c v hv)) (vv "cb") htop
  exact ⟨by omega, le_trans hple (Nat.pow_le_pow_right (by norm_num) hell)⟩

/-- The rounds' prime is at least `2`: the row's own `2 ≤ pAt(i)`. -/
theorem rounds_p_two (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (T : Tables) (hTa : T.At c)
    (hr : SProp'.holds l3Defs (roundFuel F v) c draftRounds.requires) :
    2 ≤ T.pr (v "i") := by
  obtain ⟨-, -, -, -, -, e4, -, -, -⟩ := hr
  set fl := roundFuel F v with hfl
  have hfl2 : fl = (fl - 2) + 2 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hpv : SExpr.evalF l3Defs fl c (.app "pAt" [.var "i"]) = ((T.pr (v "i") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), hfl2]
    exact pAt_app_value _ c (.var "i") (v "i") (valN_var _ _ _ _ _ (hv "i")) T.pr hTa.1
  exact le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) hpv e4

/-- The coherent `gUnloop3Rounds` row at one binder context. -/
theorem rs_blockAt (F : Nat) (cc : Ctx) (w : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cc.lookupVar s = (w s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At cc)
    (hS : ∀ w', RdGeo w' → SwapRow w')
    (hr : SProp'.holds l3Defs (rsFuel F w) cc draftRounds.requires) :
    BlockAt draftRounds l3Defs (rsFuel F w) cc (w "dim")
      (HoareUnloop3RoundsLowering.command w aenv tb) := by
  obtain ⟨hW2, hT⟩ := rounds_trips (F + 2 * w "W3a" + 2 * w "W3b" + 31) cc w (arrAt aenv "Tanf")
    tb hv ht hb T hTa hr
  obtain ⟨htop0, hcap⟩ := rounds_extra _ cc w hv T hTa hr
  have hp1 : 1 < T.pr (w "i") := by have := rounds_p_two _ cc w hv T hTa hr; omega
  set G := rsFuel F w - 1 with hGdef
  have hG : rsFuel F w = G + 1 := by
    rw [hGdef]; unfold rsFuel roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
  have hGF : 2 * w "W3a" + 2 * w "W3b" + 30 ≤ G := by
    rw [hGdef]; unfold rsFuel roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
  intro ρ hρ
  rw [rs_assumes] at hρ
  rw [rs_ensures]
  change satisfiesKetStab l3Defs _ cc _ rsInKet ρ at hρ
  change satisfiesKetStab l3Defs _ cc _ rsOutKet
    (c_eval (HoareUnloop3RoundsLowering.command w aenv tb) ρ)
  rw [hG] at hρ ⊢
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (rs_in_rest G cc w hv hW2 htop0 T hTa hp1 hcap hGF),
    rs_in_vector G cc w hv hW2 htop0 T hTa hp1 hcap hGF, ← superOf_eq_ket] at hρ
  unfold satisfiesKetStab
  rw [rs_out_vector G cc w hv hW2 htop0 T hTa hp1 hcap hGF, ← superOf_eq_ket, hρ]
  dsimp only
  by_cases hn : w "W3a" - 2 = 0
  · have hsk : ∀ X : DensityMat (w "dim"),
        c_eval (HoareUnloop3RoundsLowering.command w aenv tb) X = X := by
      intro X
      unfold HoareUnloop3RoundsLowering.command
      rw [hn, List.range_zero]
      rfl
    rw [hsk]
    congr 1
    apply superOf_congr2
    · intro p _
      unfold sgnS
      rw [hn]
      simp
    · intro p _ q hq
      exact rsIn_eq_rsOut T w hn p.1 p.2 q hq
  · have hpos : 0 < w "W3a" - 2 := by omega
    have g0 := (hT 0 hpos).geo
    have hreg : w "cb" + allW w ≤ w "recBase" := by
      have gl := (hT (w "W3a" - 3) (by omega)).geo
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
        a19, a20, a21⟩ := trip_all w (w "W3a" - 3) gl
      unfold allW
      have e : (w "W3a" - 2) * (2 * w "W3b" * bandWidth w) =
          (w "W3a" - 3) * (2 * w "W3b" * bandWidth w) + 2 * w "W3b" * bandWidth w := by
        rw [show w "W3a" - 2 = (w "W3a" - 3) + 1 by omega, Nat.add_mul, one_mul]
      omega
    have hfam := rounds_family F cc w aenv tb hv ht hb T hTa hS hT hreg hpos
      (fun p ↦ cc.lookupAmp "α" (p.1 + 2 ^ w "dim" * p.2))
    simp only [sign_prod] at hfam
    have hsub : ∀ q ∈ preB (rB w) (w "W3a" - 2),
        q ∈ restWires (w "dim") (Ket.wires l3Defs (G + 1) cc rsOutKet) := by
      intro q hq
      have := (mem_preB w _ q).mp hq
      exact rs_out_region G cc w hv hW2 htop0 T hTa hp1 hcap hGF g0 hreg q this.1 this.2
    have hfit : ∀ q ∈ preB (rB w) (w "W3a" - 2), q < w "dim" := by
      intro q hq
      have := hsub q hq
      unfold restWires at this
      exact List.mem_range.mp (List.mem_filter.mp this).1
    rw [← forgetRest_absorb_subset _ _ _ hsub hfit, hfam, forgetRest_absorb_subset _ _ _ hsub hfit]

/-- The coherent `gUnloop3Rounds` row over its parsed binders `∀ i ∀ rec ∀α`. -/
theorem rs_block (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At c)
    (hS : ∀ w : String → Nat, RdGeo w → SwapRow w) :
    Block draftRounds l3Defs (rsFuel F v) c (v "dim")
      (HoareUnloop3RoundsLowering.command v aenv tb) := by
  unfold Block
  rw [rs_binders]
  intro i _ rec _ g hr
  exact rs_blockAt F _ (Symbolic.Env.update (Symbolic.Env.update v "i" i) "rec" rec) aenv tb
    (fun s ↦ bind_values _ _ (bind_values c v hv "i" i) "rec" rec s) ht hb T (by exact hTa) hS hr

/-- The coherent `gUnloop3Rounds` source row at the lowered loop, from the round's
parsed row (the swap's through `hS`). -/
theorem rs_source_row (F : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At c)
    (hS : ∀ w : String → Nat, RdGeo w → SwapRow w) :
    SourceRow draftRounds l3Defs (rsFuel F v) c (v "dim")
      (HoareUnloop3RoundsLowering.command v aenv tb) :=
  (sourceRow_none _ _ _ _ _ _ rs_given).mpr (rs_block F c v aenv tb hv ht hb T hTa hS)

#verify_clean rounds_extra
#verify_clean rounds_p_two
#verify_clean rs_blockAt
#verify_clean rs_block
#verify_clean rs_source_row

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
