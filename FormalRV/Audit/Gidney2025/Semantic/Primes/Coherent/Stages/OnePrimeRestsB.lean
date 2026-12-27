import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeRests
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRel2
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStage1

/-!
# Every unit call forgets only its own record band

This module shows that every call of the unit forgets wires of its own record band only: `rest1`, `rest2`,
`rest3`, `rest5` and `rest6` state it for the first loop, the second loop, the third loop (its record span),
the reverse third loop and the reverse second loop, and `rest3_given` shows that the third loop's given
records are never among its forgotten wires.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gL1Req)
open HoareLoop3Coherent (givenW outWires endN spanN)
open HoareUnloop3Coherent (draftTop tpOutKet tpFuel CWFN l3Defs)
open HoareLoop4LawNumeric (bind_values)
open FormalRV.QParamSpec.BasisForget (mem_restWires)

/-- the first loop forgets wires of its record band only -/
theorem rest1 (F : Nat) (cc1 : Ctx) (v : String → Nat)
    (hv1 : ∀ s, cc1.lookupVar s = (w1v v s : ℂ))
    (hr1 : ∀ α, SProp'.holds gDefs (HoareLoop1Contract.fuel F (w1v v))
      (HoareLoop1Contract.ampCtx cc1 (w1v v) α) gL1Req.requires) (x : Nat)
    (hx : x ∈ restWires (v "dim") (Ket.wires gDefs (HoareLoop1Contract.fuel F (w1v v)) cc1
      (HoareLoop1Contract.family HoareLoop1Contract.output))) :
    v "cb" ≤ x ∧ x < cb2 v := by
  have hva := HoareLoop1Contract.ampCtx_values cc1 (w1v v) hv1 0
  have G := HoareLoop1Coherent.geo_of (w1v v)
    (HoareLoop1LookupContract.loop_layout_of_requires _ _ (w1v v) hva (hr1 0))
  exact HoareLoop1Contract.rest_is_record _ cc1 (w1v v) hv1 G x hx

/-- the second loop forgets wires of its record band only -/
theorem rest2 (F : Nat) (c2 : Ctx) (v : String → Nat) (md : Nat)
    (hv2 : HoareLoop2Coherent.Values c2 (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb2 v))
    (hr2 : ∀ α, SProp'.holds gDefs (HoareLoop2Coherent.fuel F (v "D") (v "cl")) (ampC c2 α)
      HoareLoop2Coherent.loopRow.requires) (x : Nat)
    (hx : x ∈ restWires (v "dim") (Ket.wires gDefs (HoareLoop2Coherent.fuel F (v "D") (v "cl"))
      c2 (HoareLoop2Coherent.family HoareLoop2Coherent.output))) :
    cb2 v ≤ x ∧ x < cb3 v := by
  have h := HoareLoop2Coherent.layout_of_requires _ (ampC c2 0) _ _ _ _ _ _
    (HoareLoop2Coherent.values_amps c2 _ _ _ _ _ _ hv2 0) (hr2 0)
  have e := HoareLoop2Coherent.rest_is_record _ c2 _ _ _ _ _ _ hv2 h x hx
  unfold cb3 l2W; exact e

/-- the reverse second loop forgets wires of its record band only -/
theorem rest6 (F : Nat) (c6 : Ctx) (v : String → Nat) (md : Nat)
    (hv6 : HoareUnloop2Coherent.Values c6 (v "dim") (v "D") (v "cl") md (v "dlogBase") (cb6 v))
    (hr6 : ∀ α, SProp'.holds gDefs (HoareUnloop2Coherent.fuel F (v "D") (v "cl")) (ampC c6 α)
      HoareUnloop2Coherent.loopRow.requires) (x : Nat)
    (hx : x ∈ restWires (v "dim") (Ket.wires gDefs (HoareUnloop2Coherent.fuel F (v "D")
      (v "cl")) c6 (HoareUnloop2Coherent.family HoareUnloop2Coherent.output))) :
    cb6 v ≤ x ∧ x < v "cb" + pW v := by
  have h := HoareUnloop2Coherent.layout_of_requires _ (ampC c6 0) _ _ _ _ _ _
    (HoareUnloop2Coherent.values_amps c6 _ _ _ _ _ _ hv6 0) (hr6 0)
  have e := HoareUnloop2Coherent.rest_is_record _ c6 _ _ _ _ _ _ hv6 h x hx
  rw [← cb6_end v]; unfold l2W; exact e

/-- the third loop forgets wires of its record span only -/
theorem rest3 (TB : Tables) (v : String → Nat) (N : OPNum v) (hp : 2 ≤ TB.pr (v "i")) (x : Nat)
    (hx : x ∈ restWires (v "dim") (outWires (w3v TB v))) : cb3 v ≤ x ∧ x < cb4 v := by
  have R := w3_rel TB v N hp
  have e := l3_rest_span (w3v TB v) x hx
  have hs := R.span
  unfold endN at e
  rw [show w3v TB v "cb" = cb3 v from rfl, hs] at e
  exact e

/-- the third loop's given records are never among its forgotten wires -/
theorem rest3_given (TB : Tables) (v : String → Nat) (N : OPNum v) (hp : 2 ≤ TB.pr (v "i")) (x : Nat)
    (hx : x ∈ restWires (v "dim") (outWires (w3v TB v))) : x ∉ givenW (w3v TB v) :=
  fun hg ↦ (mem_restWires _ _ x hx).2 (given_outWires (w3_geo TB v N hp) x hg)

/-- the reverse third loop forgets wires of its record band only, never a forward record -/
theorem rest5 (F : Nat) (cc5 : Ctx) (TB : Tables) (v : String → Nat) (N : OPNum v) (hp : 2 ≤ TB.pr (v "i"))
    (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (tb : Nat → Nat)
    (hv5 : ∀ s, cc5.lookupVar s = (w5v TB v s : ℂ))
    (ht5 : ∀ n, cc5.lookupArr "Tanf" n =
      (FormalRV.Examples.Lookup.SegCohLowering.arrAt aenv "Tanf" n : ℂ))
    (hb5 : ∀ n, cc5.lookupArr "Tbar" n = (tb n : ℂ)) (hT5 : TB.At cc5)
    (hr5 : ∀ (m : Nat) α, SProp'.holds l3Defs (tpFuel F (Symbolic.Env.update (w5v TB v) "rec" m))
      (ampC (cc5.withVar "rec" (m : ℂ)) α) draftTop.requires) (x : Nat)
    (hx : x ∈ restWires (w5v TB v "dim") (Ket.wires l3Defs (tpFuel F (w5v TB v)) cc5 tpOutKet)) :
    (cb5 v ≤ x ∧ x < cb6 v) ∧ x ∉ givenW (w3v TB v) := by
  have hv0 := bind_values cc5 (w5v TB v) hv5 "rec" 0
  have hva (α : ℕ → ℂ) : ∀ s, (ampC (cc5.withVar "rec" ((0 : Nat) : ℂ)) α).lookupVar s =
      (Symbolic.Env.update (w5v TB v) "rec" 0 s : ℂ) := fun s ↦ hv0 s
  have ht0 : ∀ n, (cc5.withVar "rec" ((0 : Nat) : ℂ)).lookupArr "Tanf" n =
      (FormalRV.Examples.Lookup.SegCohLowering.arrAt aenv "Tanf" n : ℂ) := fun n ↦ by
    simpa [Ctx.withVar, Ctx.lookupArr] using! ht5 n
  have hb0 : ∀ n, (cc5.withVar "rec" ((0 : Nat) : ℂ)).lookupArr "Tbar" n = (tb n : ℂ) :=
    fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! hb5 n
  have NT := HoareUnloop3Coherent.top_num (F + 2 * w5v TB v "W3a" + 2 * w5v TB v "W3b" + 31) _
    (Symbolic.Env.update (w5v TB v) "rec" 0) _ tb (hva 0) (fun n ↦ ht0 n) (fun n ↦ hb0 n) TB hT5 (hr5 0 0)
  obtain ⟨a1, a2, a3, -⟩ := HoareUnloop3Coherent.top_all _ _ tb NT
  have ha : 2 ≤ w5v TB v "W3a" := a3
  have htop0' : CWFN (Symbolic.Env.update (w5v TB v) "rec" 0) + HoareUnloop3RecordSource.fourthWidth (Symbolic.Env.update (w5v TB v) "rec" 0) ≤
      Symbolic.Env.update (w5v TB v) "rec" 0 "cb" := by have := NT.rs.top; omega
  have htop0 : CWFN (w5v TB v) + HoareUnloop3RecordSource.fourthWidth (w5v TB v) ≤ w5v TB v "cb" := htop0'
  have hcap' : TB.pr (Symbolic.Env.update (w5v TB v) "rec" 0 "i") ≤
      2 ^ (Symbolic.Env.update (w5v TB v) "rec" 0 "W3b" * Symbolic.Env.update (w5v TB v) "rec" 0 "w3") :=
    le_trans NT.rs.p_le (Nat.pow_le_pow_right (by norm_num) NT.rs.ell_le)
  have hcap : TB.pr (w5v TB v "i") ≤ 2 ^ (w5v TB v "W3b" * w5v TB v "w3") := hcap'
  have hp1 : 1 < TB.pr (w5v TB v "i") := by show 1 < TB.pr (v "i"); omega
  set G := tpFuel F (w5v TB v) - 1 with hGdef
  have hG : tpFuel F (w5v TB v) = G + 1 := by
    rw [hGdef]
    unfold tpFuel HoareUnloop3Coherent.rsFuel HoareUnloop3Coherent.roundFuel
      FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel
    omega
  have hGF : 2 * w5v TB v "W3a" + 2 * w5v TB v "W3b" + 30 ≤ G := by
    rw [hGdef]
    unfold tpFuel HoareUnloop3Coherent.rsFuel HoareUnloop3Coherent.roundFuel
      FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel
    omega
  obtain ⟨h1, h2⟩ := u3_rest F (w5v TB v) ha htop0 TB hp1 hcap cc5 hv5 hT5 G hG hGF x hx
  have U := w5_rel TB v N hp
  have htop : HoareUnloop3Coherent.topW (w5v TB v) = u3W v := by
    show (v "W3a" - 2) * (2 * v "W3b" * (2 * (2 ^ (2 * v "w3") - 2 * v "w3" - 1) + 5 * v "ell" +
      5 + 2 * (2 ^ v "w3" - v "w3" - 1))) + (2 * v "ell" + 2 + 2 * (2 ^ v "w3" - v "w3" - 1)) =
      u3W v
    unfold u3W; omega
  refine ⟨?_, fun hg ↦ h2 (U.recw ▸ hg)⟩
  have e1 : w5v TB v "cb" = cb5 v := rfl
  rw [e1, htop] at h1
  unfold cb6; omega

end FormalRV.Audit.Gidney2025.OnePrimeFramed
