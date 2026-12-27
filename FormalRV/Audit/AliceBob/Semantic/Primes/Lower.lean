import FormalRV.Audit.AliceBob.Semantic.OnePrime.LowerUnit
import FormalRV.Audit.AliceBob.Semantic.Primes.LoopCom
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.PrimesRow.PrimesLower2

/-!
# The parsed `abPrimes` call lowers to the prime loop

This module shows that the parsed call `abPrimes(cb)`, elaborated in the program's gadget table
`abGadgets`, lowers to the prime loop `abLoopC` (`ab_primes_call_lower`), at any environment that agrees
with the caller's values off the record base `cb`. It follows Gidney2025's `HoarePrimeLoopLowering`
(`body_lower`, `parsed_call_lower`) and `PrimesRow/PrimesLower2` (`step_eq`, `cell_lower'`,
`primes_call_lower'`).

- `abPrimesBody cb` is the body of `abPrimes` with its parameter abstracted: the loop over `i < P` of the
  cell `abStepCall cb`, the call `abOnePrime(i, cb + i·width)`. The width is the expression Gidney2025's
  `gPrimes` reads (`HoarePrimeLoopLowering.recordWidthExpr`). `abPrimes_defines` checks the body and the
  parameter against the gadget table.
- `ab_step_eq` evaluates the cell's arguments to the prime index and its record base, and
  `ab_cell_lower` lowers each cell to that prime's body `abBodyR` by the unit's lowering
  `ab_op_call_lower`, under the unit's scalar facts `ABNum (vk u k)`.
- `ab_primes_call_lower` lowers the call. It is elaborated at fuel `G + 60`: the body at `G + 59` and each
  cell at `G + 58`, the fuel of the unit's lowering.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.Primes

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.PrimesFramed
open HoareDlogTables (Tables)
open OnePrimeFramed (pW)
open HoarePrimeRecordWidth (widthInt)
open HoarePrimeLoopLowering (recordWidthExpr)
open FormalRV.Audit.AliceBob.Semantic.OnePrime (abBodyR ABNum)

/-! ### The parsed body -/

/-- the loop cell of `abPrimes`: the call `abOnePrime(i, cb + i·width)` -/
def abStepCall (cb : GExpr) : Circ :=
  .call "abOnePrime" [.var "i", .add cb (.mul (.var "i") recordWidthExpr)] .idM

/-- the body of `abPrimes` with its parameter `cb` abstracted -/
def abPrimesBody (cb : GExpr) : Circ :=
  .forRange "i" (.lit 0) (.var "P") (abStepCall cb)

/-- The program's gadget table defines `abPrimes` with the parameter `cb` and the body
`abPrimesBody`. -/
theorem abPrimes_defines :
    ∃ d : GadgetDef, GadgetEnv.find abGadgets "abPrimes" = some d
      ∧ d.params = ["cb"] ∧ d.body = abPrimesBody (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- substituting the parameter of the body instantiates it -/
theorem abPrimesBody_substE (x : GExpr) :
    (abPrimesBody (.var "cb")).substE [("cb", x)] = abPrimesBody x := rfl

/-- the call of `abOnePrime` elaborates to a ground circuit -/
theorem abOnePrime_ground : groundAfter abGadgets 52 (.call "abOnePrime" [] .idM) = true := by
  decide

/-! ### The loop as the fold of its cells -/

/-- The body of `abPrimes` lowers to the fold of its cells, each the cell elaborated at its loop
index. -/
theorem ab_body_lower (fuel dim n : Nat) (env : VarEnv) (aenv : ArrEnv) (cb : GExpr)
    (hn : (GExpr.var "P").eval env aenv = n) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, k < n →
      (elabAt abGadgets aenv fuel (("i", k) :: env) (abStepCall cb)).toBaseCom
        aenv dim env 0 = some (cell k)) :
    (elabAt abGadgets aenv (fuel + 1) env (abPrimesBody cb)).toBaseCom aenv dim env 0 =
      some ((List.range n).foldl (fun C k ↦ Com.useq C (cell k)) Com.cskip) := by
  unfold abPrimesBody
  rw [elab_forRange, hn]
  simp only [show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.sub_zero, Nat.zero_add]
  rw [← FormalRV.QParamSpec.BasisMxLCFold.comAsc_eq_foldl]
  exact ExE.toBaseCom_unrollAsc_lt aenv env 0 _ cell n hcell

/-- The call `abPrimes(cb)` resolves to that fold. Its record-base expression is evaluated before
substitution. -/
theorem ab_parsed_call_lower (fuel dim n : Nat) (env : VarEnv) (aenv : ArrEnv) (cb : GExpr)
    (hn : (GExpr.var "P").eval env aenv = n) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, k < n →
      (elabAt abGadgets aenv fuel (("i", k) :: env)
        (abStepCall (.lit (cb.eval env aenv)))).toBaseCom aenv dim env 0 = some (cell k)) :
    (elabAt abGadgets aenv (fuel + 2) env (.call "abPrimes" [cb] .idM)).toBaseCom
      aenv dim env 0 =
        some ((List.range n).foldl (fun C k ↦ Com.useq C (cell k)) Com.cskip) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := abPrimes_defines
  rw [elab_call_idM abGadgets aenv (fuel + 1) env hfind [cb] rfl]
  simp only [hbody, hparams, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right, abPrimesBody_substE]
  exact ab_body_lower fuel dim n env aenv (.lit (cb.eval env aenv)) hn cell hcell

/-! ### One cell -/

/-- the loop cell's arguments evaluate to the prime index and its record base -/
theorem ab_step_eq (fuel : Nat) (env : VarEnv) (aenv : ArrEnv) (u : String → Nat)
    (hv : ∀ s, s ≠ "cb" → (GExpr.var s).eval env aenv = u s) (hD : 2 ≤ u "D")
    (hcl : u "cl" ≤ u "D") (ha : 2 ≤ u "W3a") (cbv i : Nat) :
    elabAt abGadgets aenv (fuel + 1) (("i", i) :: env) (abStepCall (.lit cbv)) =
      elabAt abGadgets aenv (fuel + 1) (("i", i) :: env)
        (.call "abOnePrime" [.lit i, .lit (cbv + i * pW u)] .idM) := by
  obtain ⟨d, hfind, _, _⟩ := OnePrime.abOnePrime_defines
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
  unfold abStepCall
  rw [elab_call_idM abGadgets aenv fuel (("i", i) :: env) hfind _ rfl,
    elab_call_idM abGadgets aenv fuel (("i", i) :: env) hfind _ rfl]
  simp only [List.map_cons, List.map_nil]
  have harg : (GExpr.add (.lit cbv) (.mul (.var "i") recordWidthExpr)).eval
      (("i", i) :: env) aenv = cbv + i * pW u := by
    change cbv + (GExpr.var "i").eval (("i", i) :: env) aenv *
      recordWidthExpr.eval (("i", i) :: env) aenv = _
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
theorem ab_cell_lower (k : Nat) (N : ABNum (vk u k))
    (hPmod : arrAt aenv "Pmod" k = TB.pr k) (hPm1 : arrAt aenv "Pm1" k = TB.pr k - 1) :
    (elabAt abGadgets aenv (G + 58) (("i", k) :: env)
        (abStepCall (.lit (u "cb")))).toBaseCom aenv (u "dim") env 0 =
      some (abBodyR TB (vk u k) aenv tb : BaseCom (u "dim")) := by
  have hg : groundAfter abGadgets 52 (abStepCall (.lit (u "cb"))) = true := by
    unfold abStepCall
    rw [groundAfter_call]
    exact abOnePrime_ground
  have hground : isGround (elabAt abGadgets aenv (G + 58) (("i", k) :: env)
      (abStepCall (.lit (u "cb")))) = true := by
    rw [elab_ge_of_groundAfter abGadgets aenv 52 _ _ hg (by omega)]
    exact isGround_of_groundAfter abGadgets aenv 52 _ hg _
  rw [FormalRV.QParamSpec.Hoare.toBaseCom_env_congr _ hground _ aenv env (("i", k) :: env) 0,
    ab_step_eq (G + 57) env aenv u hv hD hcl ha (u "cb") k]
  have hv' (s : String) (h1 : s ≠ "i") (h2 : s ≠ "cb") :
      (GExpr.var s).eval (("i", k) :: env) aenv = vk u k s := by
    rw [vk_ne u k s (by simp [h1, h2])]
    have hb : ("i" == s) = false := by simpa using! Ne.symm h1
    have := hv s h2
    simp only [Symbolic.NExpr.eval, Symbolic.ScalarEnv.get_varEnv] at this ⊢
    simpa [List.find?, hb] using! this
  exact OnePrime.ab_op_call_lower G TB (vk u k) aenv (("i", k) :: env) tb hT hv'
    (by rw [vk_i]; exact hPm1) (by rw [vk_i]; exact hPmod) N (.lit k)
    (.lit (u "cb" + k * pW u)) (by rw [vk_i]; rfl) (by rw [vk_cb]; rfl)

/-- the parsed call `abPrimes(cb)` lowers to the prime loop -/
theorem ab_primes_call_lower (N : ∀ k < u "P", ABNum (vk u k))
    (hPmod : ∀ k < u "P", arrAt aenv "Pmod" k = TB.pr k)
    (hPm1 : ∀ k < u "P", arrAt aenv "Pm1" k = TB.pr k - 1)
    (cbE : GExpr) (hcb : cbE.eval env aenv = u "cb") :
    (elabAt abGadgets aenv (G + 60) env (.call "abPrimes" [cbE] .idM)).toBaseCom aenv (u "dim")
      env 0 = some (abLoopC TB u aenv tb (u "P")) :=
  ab_parsed_call_lower (G + 58) (u "dim") (u "P") env aenv cbE (hv "P" (by decide))
    (fun k ↦ (abBodyR TB (vk u k) aenv tb : BaseCom (u "dim"))) (fun k hk ↦ by
      rw [hcb]
      exact ab_cell_lower G TB u aenv env tb hT hv hD hcl ha k (N k hk) (hPmod k hk) (hPm1 k hk))

end lower

#verify_clean abPrimes_defines
#verify_clean ab_parsed_call_lower
#verify_clean ab_step_eq
#verify_clean ab_cell_lower
#verify_clean ab_primes_call_lower

end FormalRV.Audit.AliceBob.Semantic.Primes
