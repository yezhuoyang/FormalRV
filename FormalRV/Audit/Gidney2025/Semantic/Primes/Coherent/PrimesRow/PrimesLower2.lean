import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesLower

/-!
# The `gPrimes` call lowers at any agreeing environment

This module shows that the parsed call `gPrimes(cb)` lowers to the prime loop at any environment that agrees
with the caller's values off the record base `cb` (`primes_call_lower'`), the call's own parameter, which
the program may also bind globally to another value. `step_eq` evaluates the loop cell's arguments to the
prime index and its record base, and `cell_lower'` lowers each cell.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM groundAfter isGround_of_groundAfter
  elab_ge_of_groundAfter)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gGadgets)
open HoareDlogTables (Tables)
open OnePrimeFramed (bodyR pW)
open HoarePrimeRecordWidth (widthInt)

/-- the loop cell's arguments evaluate to the prime index and its record base -/
theorem step_eq (fuel : Nat) (env : VarEnv) (aenv : ArrEnv) (u : String → Nat)
    (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s) (hD : 2 ≤ u "D")
    (hcl : u "cl" ≤ u "D") (ha : 2 ≤ u "W3a") (cbv i : Nat) :
    elabAt gGadgets aenv (fuel + 1) (("i", i) :: env)
        (HoarePrimeLoopLowering.stepCall (.lit cbv)) =
      elabAt gGadgets aenv (fuel + 1) (("i", i) :: env)
        (.call "gOnePrime" [.lit i, .lit (cbv + i * pW u)] .idM) := by
  obtain ⟨d, hfind, _, _⟩ := ResourceProof.gOnePrime_defines
  let v' : String → Nat := fun s ↦ (GExpr.var s).eval (("i", i) :: env) aenv
  have hv' (s : String) (h1 : s ≠ "i") (h2 : s ≠ "cb") : v' s = u s := by
    have hb : ("i" == s) = false := by simpa using! Ne.symm h1
    have := hv s h2
    simp only [v', Symbolic.NExpr.eval, Symbolic.ScalarEnv.get_varEnv] at this ⊢
    simpa [List.find?, hb] using! this
  have hw := HoarePrimeLoopLowering.record_width_eval (("i", i) :: env) aenv v' (fun _ ↦ rfl)
    (by rw [hv' "D" (by decide) (by decide)]; exact hD)
    (by rw [hv' "D" (by decide) (by decide), hv' "cl" (by decide) (by decide)]; exact hcl)
    (by rw [hv' "W3a" (by decide) (by decide)]; exact ha)
  have hwu : HoarePrimeStepAdmission.recordWidth v' = pW u := by
    rw [← recordWidth_eq u hD hcl ha]
    unfold HoarePrimeStepAdmission.recordWidth widthInt
    simp (disch := decide) only [hv']
  have hi : (GExpr.var "i").eval (("i", i) :: env) aenv = i := by
    simp [Symbolic.NExpr.eval, List.find?]
  rw [HoarePrimeLoopLowering.step_shape,
    elab_call_idM gGadgets aenv fuel (("i", i) :: env) hfind _ rfl,
    elab_call_idM gGadgets aenv fuel (("i", i) :: env) hfind _ rfl]
  simp only [List.map_cons, List.map_nil]
  have harg : (GExpr.add (.lit cbv) (.mul (.var "i") HoarePrimeLoopLowering.recordWidthExpr)).eval
      (("i", i) :: env) aenv = cbv + i * pW u := by
    change cbv + (GExpr.var "i").eval (("i", i) :: env) aenv *
      HoarePrimeLoopLowering.recordWidthExpr.eval (("i", i) :: env) aenv = _
    rw [hi, hw, hwu]
  rw [hi, harg]
  rfl

section lower
variable (G : Nat) (TB : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
  (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
  (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s)
  (hD : 2 ≤ u "D") (hcl : u "cl" ≤ u "D") (ha : 2 ≤ u "W3a")
include hT hv hD hcl ha

/-- the `k`-th loop cell lowers to the `k`-th prime's body -/
theorem cell_lower' (k : Nat) (N : OnePrimeFramed.OPNum (vk u k))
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
    step_eq (G + 61) env aenv u hv hD hcl ha (u "cb") k]
  have hv' (s : String) (h1 : s ≠ "i") (h2 : s ≠ "cb") :
      (GExpr.var s).eval (("i", k) :: env) aenv = vk u k s := by
    rw [vk_ne u k s (by simp [h1, h2])]
    have hb : ("i" == s) = false := by simpa using! Ne.symm h1
    have := hv s h2
    simp only [Symbolic.NExpr.eval, Symbolic.ScalarEnv.get_varEnv] at this ⊢
    simpa [List.find?, hb] using! this
  exact OnePrimeFramed.op_call_lower G TB (vk u k) aenv (("i", k) :: env) tb hT hv'
    (by rw [vk_i]; exact hPm1) (by rw [vk_i]; exact hPmod) N (.lit k)
    (.lit (u "cb" + k * pW u)) (by rw [vk_i]; rfl) (by rw [vk_cb]; rfl)

/-- the parsed call `gPrimes(cb)` lowers to the prime loop -/
theorem primes_call_lower' (N : ∀ k < u "P", OnePrimeFramed.OPNum (vk u k))
    (hPmod : ∀ k < u "P", arrAt aenv "Pmod" k = TB.pr k)
    (hPm1 : ∀ k < u "P", arrAt aenv "Pm1" k = TB.pr k - 1)
    (cbE : GExpr) (hcb : cbE.eval env aenv = u "cb") :
    (elabAt gGadgets aenv (G + 64) env (.call "gPrimes" [cbE] .idM)).toBaseCom aenv (u "dim")
      env 0 = some (loopC TB u aenv tb (u "P")) :=
  HoarePrimeLoopLowering.parsed_call_lower (G + 62) (u "dim") (u "P") env aenv cbE
    (hv "P" (by decide))
    (fun k ↦ (bodyR TB (vk u k) aenv tb : BaseCom (u "dim"))) (fun k hk ↦ by
      rw [hcb]
      exact cell_lower' G TB u aenv env tb hT hv hD hcl ha k (N k hk) (hPmod k hk) (hPm1 k hk))

end lower

end FormalRV.Audit.Gidney2025.PrimesFramed
