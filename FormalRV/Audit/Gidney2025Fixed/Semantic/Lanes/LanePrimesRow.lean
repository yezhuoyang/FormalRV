import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LanePrimesLower
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneRowBlock

/-!
# The parsed `gPrimesL` call and its row

The parsed call `gPrimesL(cb)` lowers to a command at which `gPrimesL`'s parsed spec row holds
(`primes_call_rowL`): the lowering is the lane prime loop in the parsed order (`primes_call_lower`),
which evaluates as the lane prime loop (`primesCmdR_eval`), at which the row holds (`p_blockAtL`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Audit.Gidney2025
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open OnePrimeFramed (conj holds_conj oprow)
open PrimesFramed (pFuel pFuel_pos)
open HoareDlogTables (Tables)

namespace Concrete

/-- the program's modulus tables at each prime, from the row's requirement -/
theorem tables_atL (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTT : TB.At c)
    (hr : SProp'.holds gDefs (pFuel F u) c prowL.requires) (aenv : ArrEnv)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ)) (i : Nat) (hi : i < u "P") :
    arrAt aenv "Pmod" i = TB.pr i ∧ arrAt aenv "Pm1" i = TB.pr i - 1 := by
  have h1 := pFuel_pos F u
  have LF := lane_facts (pFuel F u) h1 c u hu hr
  have hLp := Lp_pos LF
  have hKP := LF.KP
  have hk : i / (u "P" / u "K") < u "K" := by rw [Nat.div_lt_iff_lt_mul hLp]; omega
  have ht : i % (u "P" / u "K") < u "P" / u "K" := Nat.mod_lt _ hLp
  have hdm : i / (u "P" / u "K") * (u "P" / u "K") + i % (u "P" / u "K") = i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i _
  have h2 : 2 ≤ pFuel F u := by unfold pFuel; omega
  have hrk := lane_req (pFuel F u) h1 c u hu hr _ _ hk ht
  have hw := cL_values c u hu (i / (u "P" / u "K")) (i % (u "P" / u "K"))
  have hci : (cL c u (i / (u "P" / u "K")) (i % (u "P" / u "K"))).lookupVar "i" = (i : ℂ) := by
    rw [hw, LaneSys.vr_i]; show ((_ * (u "P" / u "K") + _ : Nat) : ℂ) = _; rw [hdm]
  have hvi : (lanes u).vr (rest u) (i / (u "P" / u "K")) (i % (u "P" / u "K")) "i" = i := by
    rw [LaneSys.vr_i]; exact hdm
  have hpa := OnePrimeFramed.pAt_at (cL c u _ _) TB _ hw (pFuel F u) h2 (cL c u _ _) (hw "i") hTT
  rw [hvi] at hpa
  have hidx (nm : String) (h : ∀ n, c.lookupArr nm n = (arrAt aenv nm n : ℂ)) :
      SExpr.evalF gDefs (pFuel F u) (cL c u (i / (u "P" / u "K")) (i % (u "P" / u "K")))
        (.idx nm (.var "i")) = (arrAt aenv nm i : ℂ) := by
    rw [evalF_idx_any, valN_toN (valN_var _ _ _ _ _ hci)]
    exact h i
  have h2p : 2 ≤ TB.pr i :=
    le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) hpa (holds_conj _ _ _ 0 _ hrk)
  exact ⟨eq_of_holds _ _ _ _ _ _ _ (hidx "Pmod" hPmA) hpa (holds_conj _ _ _ 3 _ hrk),
    eq_of_holds _ _ _ _ _ _ _ (hidx "Pm1" hPm1A)
      (valN_sub _ _ _ _ _ _ _ hpa (evalF_lit_any _ _ _ 1) (by omega)) (holds_conj _ _ _ 4 _ hrk)⟩

/-- the lane prime loop's spec block, at the parsed order of its command -/
theorem p_blockLR (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c) :
    Block prowL gDefs (pFuel F u) c (u "dim") (primesCmdR u TB aenv tb) := by
  unfold Block
  rw [prowL_binders]
  intro α hr
  let cc : Ctx := { c with amps := ("α", α) :: c.amps }
  have hcu : ∀ s, cc.lookupVar s = (u s : ℂ) := fun s ↦ by simpa [cc, Ctx.lookupVar] using! hu s
  have LF := lane_facts (pFuel F u) (pFuel_pos F u) cc u hcu hr
  have h := p_blockAtL F cc TB u aenv tb hcu
    (fun n ↦ by simpa [cc, Ctx.lookupArr] using! ht n) (fun n ↦ by simpa [cc, Ctx.lookupArr] using! hb n)
    hT hr
  intro ρ hρ
  rw [primesCmdR_eval u LF TB aenv tb ρ]
  exact h ρ hρ

/-- the parsed call `gPrimesL(cb)` lowers to a command at which `gPrimesL`'s parsed row
holds -/
theorem primes_call_rowL (F : Nat) (c : Ctx) (TB : Tables) (u : String → Nat) (aenv : ArrEnv)
    (env : VarEnv) (tb : Nat → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hTT : TB.At c)
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hr : SProp'.holds gDefs (pFuel F u) c prowL.requires)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s) (G : Nat) (cbE : GExpr)
    (hcb : cbE.eval env aenv = u "cb") :
    (elabAt lGadgets aenv (G + 68) env (.call "gPrimesL" [cbE] .idM)).toBaseCom aenv (u "dim")
      env 0 = some (primesCmdR u TB aenv tb) ∧
    SourceRow prowL gDefs (pFuel F u) c (u "dim") (primesCmdR u TB aenv tb) := by
  have LF := lane_facts (pFuel F u) (pFuel_pos F u) c u hu hr
  refine ⟨primes_call_lower u LF TB aenv env tb hT hv
    (fun i hi ↦ (tables_atL F c TB u hu hTT hr aenv hPmA hPm1A i hi).2)
    (fun i hi ↦ (tables_atL F c TB u hu hTT hr aenv hPmA hPm1A i hi).1) G cbE hcb, ?_⟩
  exact (sourceRow_none _ _ _ _ _ _ prowL_given).mpr (p_blockLR F c TB u aenv tb hu ht hb hTT)

end Concrete

#verify_clean Concrete.primes_call_rowL

end FormalRV.Audit.Gidney2025Fixed.Lanes
