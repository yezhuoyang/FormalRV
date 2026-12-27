import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesRowFinal
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeLoopLowering

/-!
# The parsed `gPrimes` call lowers to the prime loop

This module shows that the parsed call `gPrimes(cb)` lowers to the prime loop (`primes_call_lower`): each
loop cell is the parsed call `gOnePrime(i, cb + i·width)`, which elaborates to a ground circuit
(`gOnePrime_ground`) and so lowers alike under the loop index's binding, to that prime's body
(`cell_lower`). `primes_call_row` states that the call lowers to a command at which the framed `gPrimes` row
holds.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt groundAfter isGround_of_groundAfter elab_ge_of_groundAfter)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gGadgets gDefs)
open HoareDlogTables (Tables)
open OnePrimeFramed (oprow bodyR pW holds_conj)
open FormalRV.QParamSpec.Hoare (SourceRow)

/-- a call's groundness does not read its arguments -/
theorem groundAfter_call (genv : GadgetEnv) (f : Nat) (n : String) (args : List GExpr)
    (m : MapExpr) : groundAfter genv (f + 1) (.call n args m) =
      groundAfter genv (f + 1) (.call n [] m) := rfl

theorem gOnePrime_ground : groundAfter gGadgets 51 (.call "gOnePrime" [] .idM) = true := by
  decide

/-- the record width the parsed loop reads is the unit's -/
theorem recordWidth_eq (u : String → Nat) (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D")
    (ha : 2 ≤ u "W3a") : HoarePrimeStepAdmission.recordWidth u = pW u := by
  unfold HoarePrimeStepAdmission.recordWidth
  rw [← OnePrimeFramed.pW_int u hD hcl ha, Int.toNat_natCast]

/-- the program's modulus tables at each prime, from the row's requirement -/
theorem tables_at (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTT : TB.At c) (hr : SProp'.holds gDefs FL c prow.requires)
    (aenv : ArrEnv) (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ)) (k : Nat) (hk : k < u "P") :
    arrAt aenv "Pmod" k = TB.pr k ∧ arrAt aenv "Pm1" k = TB.pr k - 1 := by
  have hrk := prime_req FL (by omega) c u hu hr k hk
  have hw := ck_values c u hu k
  have hi : (ck c u k).lookupVar "i" = (k : ℂ) := by rw [hw, vk_i]
  have hpa := OnePrimeFramed.pAt_at (ck c u k) TB (vk u k) hw FL hFL (ck c u k) (hw "i") hTT
  rw [vk_i] at hpa
  have hidx (nm : String) (h : ∀ n, c.lookupArr nm n = (arrAt aenv nm n : ℂ)) :
      SExpr.evalF gDefs FL (ck c u k) (.idx nm (.var "i")) = (arrAt aenv nm k : ℂ) := by
    rw [evalF_idx_any, valN_toN (valN_var _ _ _ _ _ hi)]
    exact h k
  have h2 : 2 ≤ TB.pr k :=
    le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) hpa (holds_conj _ _ _ 0 _ hrk)
  exact ⟨eq_of_holds _ _ _ _ _ _ _ (hidx "Pmod" hPmA) hpa (holds_conj _ _ _ 3 _ hrk),
    eq_of_holds _ _ _ _ _ _ _ (hidx "Pm1" hPm1A)
      (valN_sub _ _ _ _ _ _ _ hpa (evalF_lit_any _ _ _ 1) (by omega)) (holds_conj _ _ _ 4 _ hrk)⟩

section lower
variable (G : Nat) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
  (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D") (ha : 2 ≤ u "W3a")
include hT hv hD hcl ha

/-- the `k`-th loop cell lowers to the `k`-th prime's body -/
theorem cell_lower (k : Nat) (N : OnePrimeFramed.OPNum (vk u k))
    (hPmod : arrAt aenv "Pmod" k = TB.pr k) (hPm1 : arrAt aenv "Pm1" k = TB.pr k - 1) :
    (elabAt gGadgets aenv (G + 62) (("i", k) :: env)
        (HoarePrimeLoopLowering.stepCall (.lit (u "cb")))).toBaseCom aenv (u "dim") env 0 =
      some (bodyR TB (vk u k) aenv tb : BaseCom (u "dim")) := by
  have hg : groundAfter gGadgets 51 (HoarePrimeLoopLowering.stepCall (.lit (u "cb"))) = true := by
    rw [HoarePrimeLoopLowering.step_shape, groundAfter_call]
    exact gOnePrime_ground
  have hground : FormalRV.QParam.isGround (elabAt gGadgets aenv (G + 62) (("i", k) :: env)
      (HoarePrimeLoopLowering.stepCall (.lit (u "cb")))) = true := by
    rw [elab_ge_of_groundAfter gGadgets aenv 51 _ _ hg (by omega)]
    exact isGround_of_groundAfter gGadgets aenv 51 _ hg _
  rw [FormalRV.QParamSpec.Hoare.toBaseCom_env_congr _ hground _ aenv env (("i", k) :: env) 0,
    HoarePrimeLoopLowering.step_lowering_eq (G + 61) env aenv u hv hD hcl ha k,
    recordWidth_eq u hD hcl ha]
  have hv' (s : String) (h1 : s ≠ "i") (h2 : s ≠ "cb") :
      (GExpr.var s).eval (("i", k) :: env) aenv = vk u k s := by
    rw [vk_ne u k s (by simp [h1, h2])]
    have hb : ("i" == s) = false := by simpa using! Ne.symm h1
    have := hv s
    simp only [Symbolic.NExpr.eval, Symbolic.ScalarEnv.get_varEnv] at this ⊢
    simpa [List.find?, hb] using! this
  exact OnePrimeFramed.op_call_lower G TB (vk u k) aenv (("i", k) :: env) tb hT hv'
    (by rw [vk_i]; exact hPm1) (by rw [vk_i]; exact hPmod) N (.lit k)
    (.lit (u "cb" + k * pW u)) (by rw [vk_i]; rfl) (by rw [vk_cb]; rfl)

/-- the parsed call `gPrimes(cb)` lowers to the prime loop -/
theorem primes_call_lower (N : ∀ k < u "P", OnePrimeFramed.OPNum (vk u k))
    (hPmod : ∀ k < u "P", arrAt aenv "Pmod" k = TB.pr k)
    (hPm1 : ∀ k < u "P", arrAt aenv "Pm1" k = TB.pr k - 1)
    (cbE : GExpr) (hcb : cbE.eval env aenv = u "cb") :
    (elabAt gGadgets aenv (G + 64) env (.call "gPrimes" [cbE] .idM)).toBaseCom aenv (u "dim")
      env 0 = some (loopC TB u aenv tb (u "P")) :=
  HoarePrimeLoopLowering.parsed_call_lower (G + 62) (u "dim") (u "P") env aenv cbE (hv "P")
    (fun k ↦ (bodyR TB (vk u k) aenv tb : BaseCom (u "dim"))) (fun k hk ↦ by
      rw [hcb]
      exact cell_lower G TB u aenv env tb hT hv hD hcl ha k (N k hk) (hPmod k hk) (hPm1 k hk))

end lower

/-- the parsed call `gPrimes(cb)` lowers to a command at which the framed `gPrimes` row
holds -/
theorem primes_call_row (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTT : TB.At c)
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hr : SProp'.holds gDefs (pFuel F u) c prow.requires)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s) (G : Nat) (cbE : GExpr)
    (hcb : cbE.eval env aenv = u "cb") :
    (elabAt gGadgets aenv (G + 64) env (.call "gPrimes" [cbE] .idM)).toBaseCom aenv (u "dim")
      env 0 = some (loopC TB u aenv tb (u "P")) ∧
    SourceRow prow gDefs (pFuel F u) c (u "dim") (loopC TB u aenv tb (u "P")) := by
  have h1 := pFuel_pos F u
  obtain ⟨p2, p8, p11, -⟩ := p_layout (pFuel F u) h1 c u hu hr
  have h2 : 2 ≤ pFuel F u := by unfold pFuel; omega
  refine ⟨primes_call_lower G TB u aenv env tb hT hv p2 p8 p11 (fun k hk ↦ ?_)
    (fun k hk ↦ (tables_at _ h2 c TB u hu hTT hr aenv hPmA hPm1A k hk).1)
    (fun k hk ↦ (tables_at _ h2 c TB u hu hTT hr aenv hPmA hPm1A k hk).2) cbE hcb,
    p_row F c TB u aenv tb hu ht hb hTT⟩
  have hrk : SProp'.holds gDefs (OnePrimeFramed.unitFuel (F + 2 * (u "P" - k)) (vk u k))
      (ck c u k) oprow.requires := by
    rw [unit_fuel_k F u k hk.le]
    exact prime_req (pFuel F u) h1 c u hu hr k hk
  exact OnePrimeFramed.unit_num _ (ck c u k) (vk u k) (ck_values c u hu k) hrk

end FormalRV.Audit.Gidney2025.PrimesFramed
