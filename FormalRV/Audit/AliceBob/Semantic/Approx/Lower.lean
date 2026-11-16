import FormalRV.Audit.AliceBob.Semantic.Approx.Row
import FormalRV.Audit.AliceBob.Semantic.Primes.CallRow
import FormalRV.Audit.AliceBob.Semantic.OnePrime.LowerCalls
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxLower2

/-!
# The `abApproxModexp` call lowered to its row

This module shows that the parsed call `abApproxModexp(cb)`, elaborated in the program's gadget table
`abGadgets`, lowers to its body's lowering `abACmd` (`ab_approx_call_lower`), at which the row of
`abApproxModexp` holds (`ab_approx_call_row`).

`abApproxBody cb` is the gadget's body with its parameter abstracted: the mask `scatterBand()`, the prime
loop `abPrimes(cb)` and the tail `tailAfterPrimes(cb + P·width)`; `abApproxModexp_defines` checks it
against the gadget table. The mask and the tail are gadgets of `Gidney2025.prog`, so their calls
elaborate as in Gidney2025's table (`OnePrime.g25_call_elab`) and lower as that audit proves
(`scatter_lower`, `tail_lower'`, `tail_arg`). The prime loop's call `abPrimes(cb)` lowers in `abGadgets`
to the loop `abLoopC` (`Primes.ab_primes_call_lower`), given each prime's scalar facts `ABNum (vk u k)`
and the program's modulus tables. `ab_approx_call_row` supplies those facts and the tables from the prime
loop's `requires` (`Primes.ab_prime_num`, `Primes.ab_tables_at`), which the row's `requires` gives
(`ab_a_prow`).

It follows Gidney2025's `Composition/ApproxModexp/ApproxLower2` (`approx_call_lower`,
`approx_call_row`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Approx

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM elab_seq)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare (SourceRow)
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some)
open FormalRV.Audit.Gidney2025
open ApproxFramed (aFuel aFuel_two tv tv_ne tv_cb scatter_lower tail_lower' tail_arg)
open ResourceProof (gDefs)
open HoareDlogTables (Tables)
open PrimesFramed (vk)
open FormalRV.Audit.AliceBob.Semantic.OnePrime (ABNum g25_call_elab)
open FormalRV.Audit.AliceBob.Semantic.Primes (abLoopC ab_primes_call_lower ab_prime_num ab_tables_at)

/-! ### The parsed body -/

/-- the body of `abApproxModexp` with its parameter `cb` abstracted: the mask, the prime loop at
the record base, the tail at the record base after the primes -/
def abApproxBody (cb : GExpr) : Circ :=
  .seq (.call "scatterBand" [] .idM)
    (.seq (.call "abPrimes" [cb] .idM)
      (.call "tailAfterPrimes" [.add cb (.mul (.var "P") HoarePrimeLoopLowering.recordWidthExpr)]
        .idM))

/-- The program's gadget table defines `abApproxModexp` with the parameter `cb` and the body
`abApproxBody`. -/
theorem abApproxModexp_defines :
    ∃ d : GadgetDef, GadgetEnv.find abGadgets "abApproxModexp" = some d
      ∧ d.params = ["cb"] ∧ d.body = abApproxBody (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- substituting the parameter of the body instantiates it -/
theorem abApproxBody_substE (x : GExpr) :
    (abApproxBody (.var "cb")).substE [("cb", x)] = abApproxBody x := rfl

/-! ### The call -/

section lower
variable (G : Nat) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
  (env : VarEnv) (tb : Nat → Nat)
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s)
  (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D") (ha : 2 ≤ u "W3a")
include hT hv hD hcl ha

/-- The parsed call `abApproxModexp(cb)` lowers, in the program's gadget table, to its body's
lowering, given each prime's scalar facts and the program's modulus tables. -/
theorem ab_approx_call_lower (N : ∀ k < u "P", ABNum (vk u k))
    (hPmod : ∀ k < u "P", arrAt aenv "Pmod" k = TB.pr k)
    (hPm1 : ∀ k < u "P", arrAt aenv "Pm1" k = TB.pr k - 1)
    (cbE : GExpr) (hcb : cbE.eval env aenv = u "cb") :
    (elabAt abGadgets aenv (G + 67) env (.call "abApproxModexp" [cbE] .idM)).toBaseCom aenv
      (u "dim") env 0 = some (abACmd TB u aenv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := abApproxModexp_defines
  rw [elab_call_idM abGadgets aenv (G + 66) env hfind [cbE] rfl]
  simp only [hparams, hbody, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
    abApproxBody_substE, hcb]
  unfold abApproxBody
  rw [show G + 66 = (G + 65) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ ?_ ?_
  · rw [g25_call_elab aenv _ env "scatterBand" (by decide) (by rfl),
      show G + 65 = (G + 62) + 3 from rfl]
    exact scatter_lower (G + 62) aenv env (u "dim") (u "accBase") (u "maskBits")
      (hv _ (by decide)) (hv _ (by decide))
  rw [show G + 65 = (G + 64) + 1 from rfl, elab_seq]
  refine toBaseCom_seq_some aenv (u "dim") env 0 _ _ _ _ ?_ ?_
  · exact ab_primes_call_lower (G + 4) TB u aenv env tb hT hv hD hcl ha N hPmod hPm1
      (.lit (u "cb")) rfl
  · rw [g25_call_elab aenv _ env "tailAfterPrimes" (by decide) (by rfl),
      show G + 64 = (G + 34) + 30 from rfl]
    exact tail_lower' (G + 34) (tv u) aenv env tb hT
      (fun s h ↦ by rw [tv_ne u s h]; exact hv s h) (by rw [tv_ne u "D" (by decide)]; exact hD) _
      (by rw [tv_cb]; exact tail_arg env aenv u hv hD hcl ha (u "cb"))

end lower

/-- The parsed call `abApproxModexp(cb)` lowers, in the program's gadget table, to a command at
which the row of `abApproxModexp` holds. -/
theorem ab_approx_call_row (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (env : VarEnv) (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTT : TB.At c)
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hr : SProp'.holds gDefs (aFuel F u) c abarow.requires)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s) (G : Nat) (cbE : GExpr)
    (hcb : cbE.eval env aenv = u "cb") :
    (elabAt abGadgets aenv (G + 67) env (.call "abApproxModexp" [cbE] .idM)).toBaseCom aenv
      (u "dim") env 0 = some (abACmd TB u aenv tb) ∧
    SourceRow abarow gDefs (aFuel F u) c (u "dim") (abACmd TB u aenv tb) := by
  have h2 := aFuel_two F u
  have N := ab_approx_num _ h2 c u hu hr
  have hp := ab_a_prow _ h2 c u hu hr
  exact ⟨ab_approx_call_lower G TB u aenv env tb hT hv N.D2 N.clD N.W3a2
    (fun k hk ↦ ab_prime_num _ (by omega) c u hu hp k hk)
    (fun k hk ↦ (ab_tables_at _ h2 c TB u hu hTT hp aenv hPmA hPm1A k hk).1)
    (fun k hk ↦ (ab_tables_at _ h2 c TB u hu hTT hp aenv hPmA hPm1A k hk).2) cbE hcb,
    ab_a_row F c TB u aenv tb hu ht hb hTT⟩

#verify_clean abApproxModexp_defines
#verify_clean abApproxBody_substE
#verify_clean ab_approx_call_lower
#verify_clean ab_approx_call_row

end FormalRV.Audit.AliceBob.Semantic.Approx
