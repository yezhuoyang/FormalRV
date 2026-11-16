import FormalRV.Audit.AliceBob.Semantic.Primes.Lower
import FormalRV.Audit.AliceBob.Semantic.Primes.RowFinal

/-!
# The parsed `abPrimes` call and its row

This module joins the lowering of the call `abPrimes(cb)` with the row of the loop it lowers to
(`ab_primes_call_row`): under the `abPrimes` row's `requires`, the call lowers in the program's gadget
table to the prime loop `abLoopC`, and the `abPrimes` row holds at that command. It follows the last part
of Gidney2025's `PrimesRow/PrimesLower` (`tables_at`, `primes_call_row`).

`ab_tables_at` reads the program's modulus tables `Pmod` and `Pm1` at each prime from the row's
`requires`; the lowering takes them, with each prime's scalar facts `ab_prime_num`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Primes

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PrimesFramed
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open OnePrimeFramed (holds_conj)
open FormalRV.QParamSpec.Hoare (SourceRow)

/-- the program's modulus tables at each prime, from the row's requirement -/
theorem ab_tables_at (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTT : TB.At c)
    (hr : SProp'.holds gDefs FL c abprow.requires)
    (aenv : ArrEnv) (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ)) (k : Nat) (hk : k < u "P") :
    arrAt aenv "Pmod" k = TB.pr k ∧ arrAt aenv "Pm1" k = TB.pr k - 1 := by
  have hrk := ab_prime_req FL (by omega) c u hu hr k hk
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

/-- the parsed call `abPrimes(cb)` lowers to a command at which the `abPrimes` row holds -/
theorem ab_primes_call_row (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (env : VarEnv) (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTT : TB.At c)
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hr : SProp'.holds gDefs (pFuel F u) c abprow.requires)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s) (G : Nat) (cbE : GExpr)
    (hcb : cbE.eval env aenv = u "cb") :
    (elabAt abGadgets aenv (G + 60) env (.call "abPrimes" [cbE] .idM)).toBaseCom aenv (u "dim")
      env 0 = some (abLoopC TB u aenv tb (u "P")) ∧
    SourceRow abprow gDefs (pFuel F u) c (u "dim") (abLoopC TB u aenv tb (u "P")) := by
  have h1 := pFuel_pos F u
  obtain ⟨p2, p8, p11, -⟩ := ab_p_layout (pFuel F u) h1 c u hu hr
  have h2 : 2 ≤ pFuel F u := by unfold pFuel; omega
  exact ⟨ab_primes_call_lower G TB u aenv env tb hT hv p2 p8 p11
    (fun k hk ↦ ab_prime_num (pFuel F u) h1 c u hu hr k hk)
    (fun k hk ↦ (ab_tables_at _ h2 c TB u hu hTT hr aenv hPmA hPm1A k hk).1)
    (fun k hk ↦ (ab_tables_at _ h2 c TB u hu hTT hr aenv hPmA hPm1A k hk).2) cbE hcb,
    ab_p_row F c TB u aenv tb hu ht hb hTT⟩

#verify_clean ab_tables_at
#verify_clean ab_primes_call_row

end FormalRV.Audit.AliceBob.Semantic.Primes
