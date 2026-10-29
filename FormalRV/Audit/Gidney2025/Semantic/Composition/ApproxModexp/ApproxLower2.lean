import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxLower

/-!
# Approximate modexp call lowered to the framed row

This module shows that the parsed call `gApproxModexp(cb)` lowers to its body's lowering
(`approx_call_lower`), at which the framed `gApproxModexp` row holds (`approx_call_row`). `tail_arg`
evaluates the tail's record base to the base after the primes.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.ApproxFramed

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM elab_seq)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (SourceRow)
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some)
open ResourceProof (gGadgets gDefs)
open HoareDlogTables (Tables)
open OnePrimeFramed (pW oprow)
open PrimesFramed (vk loopC pFuel prow)
open HoarePrimeRecordWidth (widthInt)

/-- the tail's record base evaluates to the base after the primes -/
theorem tail_arg (env : VarEnv) (aenv : ArrEnv) (u : String → Nat)
    (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s) (hD : 2 ≤ u "D")
    (hcl : u "cl" ≤ u "D") (ha : 2 ≤ u "W3a") (x : Nat) :
    (GExpr.add (.lit x) (.mul (.var "P") HoarePrimeLoopLowering.recordWidthExpr)).eval env aenv =
      x + u "P" * pW u := by
  let v' : String → Nat := fun s ↦ (GExpr.var s).eval env aenv
  have hv' (s : String) (h : s ≠ "cb") : v' s = u s := hv s h
  have hw := HoarePrimeLoopLowering.record_width_eval env aenv v' (fun _ ↦ rfl)
    (by rw [hv' "D" (by decide)]; exact hD)
    (by rw [hv' "D" (by decide), hv' "cl" (by decide)]; exact hcl)
    (by rw [hv' "W3a" (by decide)]; exact ha)
  have hwu : HoarePrimeStepAdmission.recordWidth v' = pW u := by
    rw [← PrimesFramed.recordWidth_eq u hD hcl ha]
    unfold HoarePrimeStepAdmission.recordWidth widthInt
    simp (disch := decide) only [hv']
  change x + (GExpr.var "P").eval env aenv *
      HoarePrimeLoopLowering.recordWidthExpr.eval env aenv = _
  rw [hw, hwu, hv "P" (by decide)]

section lower
variable (G : Nat) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s)
  (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D") (ha : 2 ≤ u "W3a")
include hT hv hD hcl ha

/-- the parsed call `gApproxModexp(cb)` lowers to its body's lowering -/
theorem approx_call_lower (N : ∀ k < u "P", OnePrimeFramed.OPNum (vk u k))
    (hPmod : ∀ k < u "P", arrAt aenv "Pmod" k = TB.pr k)
    (hPm1 : ∀ k < u "P", arrAt aenv "Pm1" k = TB.pr k - 1)
    (cbE : GExpr) (hcb : cbE.eval env aenv = u "cb") :
    (elabAt gGadgets aenv (G + 67) env (.call "gApproxModexp" [cbE] .idM)).toBaseCom aenv
      (u "dim") env 0 = some (aCmd TB u aenv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ResourceProof.gApproxModexp_defines
  rw [elab_call_idM gGadgets aenv (G + 66) env hfind [cbE] rfl]
  simp only [hparams, hbody, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    ResourceProof.approxBody_substE, hcb]
  unfold ResourceProof.approxBody
  rw [show G + 66 = (G + 65) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ ?_ ?_
  · rw [show G + 65 = (G + 62) + 3 from rfl]
    exact scatter_lower (G + 62) aenv env (u "dim") (u "accBase") (u "maskBits")
      (hv _ (by decide)) (hv _ (by decide))
  rw [show G + 65 = (G + 64) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ ?_ ?_
  · exact PrimesFramed.primes_call_lower' G TB u aenv env tb hT hv hD hcl ha N hPmod hPm1
      (.lit (u "cb")) rfl
  · rw [show G + 64 = (G + 34) + 30 from rfl]
    exact tail_lower' (G + 34) (tv u) aenv env tb hT
      (fun s h ↦ by rw [tv_ne u s h]; exact hv s h) (by rw [tv_ne u "D" (by decide)]; exact hD) _
      (by rw [tv_cb]; exact tail_arg env aenv u hv hD hcl ha (u "cb"))

end lower

/-- the parsed call `gApproxModexp(cb)` lowers to a command at which the framed
`gApproxModexp` row holds -/
theorem approx_call_row (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTT : TB.At c)
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hr : SProp'.holds gDefs (aFuel F u) c arow.requires)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s) (G : Nat) (cbE : GExpr)
    (hcb : cbE.eval env aenv = u "cb") :
    (elabAt gGadgets aenv (G + 67) env (.call "gApproxModexp" [cbE] .idM)).toBaseCom aenv
      (u "dim") env 0 = some (aCmd TB u aenv tb) ∧
    SourceRow arow gDefs (aFuel F u) c (u "dim") (aCmd TB u aenv tb) := by
  have hp := hrp F c u hu hr
  have h1 := PrimesFramed.pFuel_pos (F + TailFramed.rowFuel 0 u) u
  have h2 : 2 ≤ pFuel (F + TailFramed.rowFuel 0 u) u := by unfold pFuel; omega
  obtain ⟨p4, p10, p13, -⟩ := a_facts _ (aFuel_two F u) c u hu hr
  refine ⟨approx_call_lower G TB u aenv env tb hT hv p4 p10 p13 (fun k hk ↦ ?_)
    (fun k hk ↦ (PrimesFramed.tables_at _ h2 c TB u hu hTT hp aenv hPmA hPm1A k hk).1)
    (fun k hk ↦ (PrimesFramed.tables_at _ h2 c TB u hu hTT hp aenv hPmA hPm1A k hk).2) cbE hcb,
    a_row F c TB u aenv tb hu ht hb hTT⟩
  have hrk : SProp'.holds gDefs
      (OnePrimeFramed.unitFuel (F + TailFramed.rowFuel 0 u + 2 * (u "P" - k)) (vk u k))
      (PrimesFramed.ck c u k) oprow.requires := by
    rw [PrimesFramed.unit_fuel_k _ u k hk.le]
    exact PrimesFramed.prime_req _ h1 c u hu hp k hk
  exact OnePrimeFramed.unit_num _ _ (vk u k) (PrimesFramed.ck_values c u hu k) hrk

end FormalRV.Audit.Gidney2025.ApproxFramed
