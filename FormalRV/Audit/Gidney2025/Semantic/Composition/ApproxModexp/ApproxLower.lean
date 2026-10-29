import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ApproxRow
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesLower2
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ScatterBand

/-!
# Lowering the mask and the tail of the approximate modexp

This module lowers the pieces of the parsed call `gApproxModexp(cb)`, whose body is the mask, the prime
loop and the tail, at any environment agreeing with the caller's values off the record base.
`scatter_lower` lowers the parsed call `scatterBand()` to its band of Hadamards at any environment. The
tail's own lowering (`tail_lower'`) is read at the environment binding its record base; its callee
closure `RT` reads only its parameters (`RT_closed`), so the environments elaborate it alike, and its
elaboration is ground (`tail_ground`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.ApproxFramed

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt elab_call_idM elab_seq groundAfter isGround_of_groundAfter
  elab_ge_of_groundAfter)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt toBaseCom_seq_some)
open ResourceProof (gGadgets)
open OnePrimeFramed (pW)
open PrimesFramed (vk loopC)
open FormalRV.QParam.Ex1W (hBandComW)
open HoareLoop4LawNumeric (bindValues)

/-! ### The mask -/

/-- the parsed call `scatterBand()` lowers to its band of Hadamards at any environment -/
theorem scatter_lower (F : Nat) (aenv : ArrEnv) (env : VarEnv) (dim A M : Nat)
    (hA : (GExpr.var "accBase").eval env aenv = A) (hM : (GExpr.var "maskBits").eval env aenv = M) :
    (elabAt gGadgets aenv (F + 3) env (.call "scatterBand" [] .idM)).toBaseCom aenv dim env 0 =
      some (hBandComW dim (fun i ↦ A + 1 + 3 * i) M) := by
  have h : elabAt gGadgets aenv (F + 3) env (Circ.call "scatterBand" [] MapExpr.idM) =
      FormalRV.QParam.unrollAsc (fun k => elabAt gGadgets aenv (F + 1) (("b", 0 + k) :: env)
        (Circ.H (GExpr.add (GExpr.add (GExpr.var "accBase") (GExpr.mul (GExpr.lit 3)
          (GExpr.var "b"))) (GExpr.lit 1))))
        ((GExpr.var "maskBits").eval env aenv - (GExpr.lit 0).eval env aenv) := rfl
  rw [h, hM, show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.sub_zero,
    FormalRV.QParamSpec.BasisRail.hBandComW_eq_foldl]
  refine FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc aenv dim env 0 _ _ (fun k ↦ ?_) M
  have hAk : (GExpr.var "accBase").eval (("b", 0 + k) :: env) aenv = A := by
    have := hA
    simp only [Symbolic.NExpr.eval, Symbolic.ScalarEnv.get_varEnv] at this ⊢
    simpa [List.find?] using this
  have hbk : (GExpr.var "b").eval (("b", 0 + k) :: env) aenv = k := by
    simp [Symbolic.NExpr.eval, List.find?]
  show some (Com.embedU (BaseUCom.H (0 + ((GExpr.var "accBase").eval (("b", 0 + k) :: env) aenv +
    3 * (GExpr.var "b").eval (("b", 0 + k) :: env) aenv + 1)))) = _
  rw [hAk, hbk, show 0 + (A + 3 * k + 1) = A + 1 + 3 * k by omega]

/-! ### The tail -/

/-- the tail's callee closure: every gadget reads only its parameters -/
def RT : List String := ["gidneyFirst", "gidneyInterior", "gidneyMeasFirstRev",
  "gidneyMeasInteriorRev", "finalCxCascade", "gidneyForwardProp", "mxDescending",
  "gidneyAddNoCarry", "powerProductRelease", "powerProduct", "cxCascade",
  "gLoop1"]

theorem RT_closed : EnvLower.Closed gGadgets RT := by decide

/-- the names the tail's body reads besides its record base -/
def WT : List String := ["W1", "w1", "m", "D", "expBase", "dlogBase", "addrBase", "ppBase",
  "primeStride", "P"]

theorem tail_ground : groundAfter gGadgets 25 (.call "tailAfterPrimes" [] .idM) = true := by
  decide

/-- the parsed call `tailAfterPrimes(cb)` lowers to the tail's command at any environment
agreeing with the tail's values off the record base -/
theorem tail_lower' (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = v s) (hD : 2 ≤ v "D")
    (cbE : GExpr) (hcb : cbE.eval env aenv = v "cb") :
    (elabAt gGadgets aenv (G + 30) env (.call "tailAfterPrimes" [cbE] .idM)).toBaseCom
      aenv (v "dim") env 0 = some (HoareTailRow.command v aenv tb) := by
  obtain ⟨d, hd, hp, hb⟩ := HoareTailRow.tail_defines
  let env2 : VarEnv := ("cb", v "cb") :: env
  have hv2 : ∀ s, (GExpr.var s).eval env2 aenv = v s := by
    intro s
    by_cases hs : s = "cb"
    · subst hs; simp [env2, Symbolic.NExpr.eval, List.find?]
    · have hb' : ("cb" == s) = false := by simpa using Ne.symm hs
      have := hv s hs
      simp only [Symbolic.NExpr.eval, Symbolic.ScalarEnv.get_varEnv] at this ⊢
      simpa [env2, List.find?, hb'] using this
  have key : elabAt gGadgets aenv (G + 30) env (.call "tailAfterPrimes" [cbE] .idM) =
      elabAt gGadgets aenv (G + 30) env2 (.call "tailAfterPrimes" [.lit (v "cb")] .idM) := by
    rw [elab_call_idM gGadgets aenv (G + 29) env hd _ rfl,
      elab_call_idM gGadgets aenv (G + 29) env2 hd _ rfl]
    simp only [hp, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, hcb]
    rw [show (GExpr.lit (v "cb")).eval env2 aenv = v "cb" from rfl,
      FormalRV.QParam.elabAt_eq_instantiate, FormalRV.QParam.elabAt_eq_instantiate]
    have hc0 : EnvLower.cOnly ("cb" :: WT) d.body = true := by rw [hb]; decide
    have hcall0 : EnvLower.CallsIn gGadgets RT d.body := by rw [hb]; decide
    obtain ⟨hcW, hcA⟩ := EnvLower.cOnly_substE d.body ("cb" :: WT) WT
      [("cb", GExpr.lit (v "cb"))] (fun p hp ↦ by simp at hp; subst hp; rfl)
      (fun s hs ↦ by
        simp only [List.mem_cons] at hs
        rcases hs with h | h
        · exact Or.inr (by simp [h])
        · exact Or.inl h) hc0
    refine EnvLower.inst_env_congr gGadgets RT RT_closed aenv (G + 29) env env2 _ WT hcW
      (EnvLower.callsIn_sub hcall0 (fun p hp ↦ by rw [hcA] at hp; exact hp)) (fun s hs ↦ ?_)
    have hne : s ≠ "cb" := fun h ↦ by subst h; revert hs; decide
    simp only [env2, EnvLower.get_cons, if_neg (Ne.symm hne)]
  have hg : groundAfter gGadgets 25 (.call "tailAfterPrimes" [.lit (v "cb")] .idM) = true :=
    tail_ground
  have hground : FormalRV.QParam.isGround (elabAt gGadgets aenv (G + 30) env2
      (.call "tailAfterPrimes" [.lit (v "cb")] .idM)) = true := by
    rw [elab_ge_of_groundAfter gGadgets aenv 25 _ _ hg (by omega)]
    exact isGround_of_groundAfter gGadgets aenv 25 _ hg _
  rw [key, FormalRV.QParamSpec.Hoare.toBaseCom_env_congr _ hground _ aenv env env2 0]
  exact HoareTailRow.call_lower G v aenv env2 tb hT hv2 hD (.lit (v "cb")) rfl

end FormalRV.Audit.Gidney2025.ApproxFramed
