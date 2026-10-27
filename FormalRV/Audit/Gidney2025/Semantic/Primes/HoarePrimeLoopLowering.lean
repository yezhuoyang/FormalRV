import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Approx
import FormalRV.QParam.ExE_Loops
import FormalRV.QParamSpec.Hoare.MarginalComposition
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeStepAdmission

/-!
# Lowering of the canonical prime-loop body

This module shows that the canonical prime-loop body lowers to the same ascending fold used by
`Hoare.Triple.range` and `Hoare.Triple.marginal_range`; no second loop is introduced. `comAsc_eq_fold`
identifies the ascending command representation with the Hoare loop fold, `body_lower` elaborates each
required cell as the source call at its loop index, and `parsed_call_lower` resolves the source-named
`gPrimes` call to that fold through the checked gadget binding.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 400000

namespace FormalRV.Audit.Gidney2025.HoarePrimeLoopLowering
open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParam
open ResourceProof (gGadgets primesBody)

def stepCall (cb : GExpr) : Circ := match primesBody cb with
  | .forRange _ _ _ body => body
  | _ => .skip

theorem body_shape (cb : GExpr) :
    primesBody cb = .forRange "i" (.lit 0) (.var "P") (stepCall cb) := rfl

def recordWidthExpr : GExpr := match stepCall (.lit 0) with
  | .call _ [_, .add _ (.mul _ w)] _ => w
  | _ => .lit 0

/-- Pin the two arguments of the actual parsed loop cell. -/
theorem step_shape (cb : GExpr) : stepCall cb =
    .call "gOnePrime" [.var "i", .add cb (.mul (.var "i") recordWidthExpr)] .idM := rfl

/-- Natural index evaluation agrees with the specification's integer width.
Each potentially truncating subtraction is justified by the caller's scalar guard. -/
theorem record_width_eval (env : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (hv : ∀ name, (GExpr.var name).eval env aenv = v name)
    (hD : 2 ≤ v "D") (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") :
    recordWidthExpr.eval env aenv = HoarePrimeStepAdmission.recordWidth v := by
  have hpow (n : Nat) : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt n.lt_two_pow_self
  have h1 : v "w1" ≤ 2 ^ v "w1" := by have := hpow (v "w1"); omega
  have h3 : 2 * v "w3" ≤ 2 ^ (2 * v "w3") := by have := hpow (2 * v "w3"); omega
  have h3s : v "w3" ≤ 2 ^ v "w3" := by have := hpow (v "w3"); omega
  have h4 : v "w4" ≤ 2 ^ v "w4" := by have := hpow (v "w4"); omega
  have h1tail : 2 ≤ 2 ^ v "w1" - v "w1" + 2 * v "D" := by omega
  have h2tail : 2 ≤ v "D" + v "cl" := by omega
  have h3tail : 1 ≤ 2 ^ (2 * v "w3") - 2 * v "w3" := by
    have := hpow (2 * v "w3"); omega
  have h3stail : 1 ≤ 2 ^ v "w3" - v "w3" := by have := hpow (v "w3"); omega
  have hsplit : v "w4" / 2 ≤ v "w4" := Nat.div_le_self _ _
  have h4tail : v "w4" ≤ 2 * (2 ^ v "w4" - v "w4") + 5 * v "f" +
      2 ^ (v "w4" / 2) + 2 ^ (v "w4" - v "w4" / 2) := by
    have := hpow (v "w4" / 2)
    have := hpow (v "w4" - v "w4" / 2)
    omega
  have he : (recordWidthExpr.eval env aenv : Int) = HoarePrimeRecordWidth.widthInt v := by
    simp only [recordWidthExpr, stepCall, primesBody, nexpr_eval] at hv ⊢
    simp only [hv, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1,
      Nat.cast_sub h3, Nat.cast_sub h3s, Nat.cast_sub h4, Nat.cast_sub h1tail,
      Nat.cast_sub h2tail, Nat.cast_sub h3tail, Nat.cast_sub h3stail,
      Nat.cast_sub h4tail, Nat.cast_sub hcl, Nat.cast_sub ha,
      Nat.cast_ofNat, Nat.cast_one, HoarePrimeRecordWidth.widthInt]
  exact congrArg Int.toNat he

/-- The index and physical record base in the parsed call equal those in stepCtx. -/
theorem step_arguments_eval (env : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (hv : ∀ name, (GExpr.var name).eval env aenv = v name)
    (hD : 2 ≤ v "D") (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") (i : Nat) :
    (GExpr.add (.lit (v "cb")) (.mul (.var "i") recordWidthExpr)).eval
      (("i", i) :: env) aenv = v "cb" + i * HoarePrimeStepAdmission.recordWidth v := by
  let vi : String → Nat := fun name ↦ if name = "i" then i else v name
  have hv' (name : String) : (GExpr.var name).eval (("i", i) :: env) aenv = vi name := by
    by_cases hi : name = "i"
    · subst name; simp [nexpr_eval, vi]
    · simpa [nexpr_eval, vi, hi, Ne.symm hi] using hv name
  have hw := record_width_eval (("i", i) :: env) aenv vi hv'
    (by simpa [vi] using hD) (by simpa [vi] using hcl) (by simpa [vi] using ha)
  have hwv : HoarePrimeStepAdmission.recordWidth vi = HoarePrimeStepAdmission.recordWidth v := by
    simp [HoarePrimeStepAdmission.recordWidth, HoarePrimeRecordWidth.widthInt, vi]
  change v "cb" + i * recordWidthExpr.eval (("i", i) :: env) aenv = _
  rw [hw, hwv]

/-- The actual loop cell lowers identically to the call with the contract's evaluated arguments. -/
theorem step_lowering_eq (fuel : Nat) (env : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (hv : ∀ name, (GExpr.var name).eval env aenv = v name)
    (hD : 2 ≤ v "D") (hcl : v "cl" ≤ v "D") (ha : 2 ≤ v "W3a") (i : Nat) :
    elabAt gGadgets aenv (fuel + 1) (("i", i) :: env) (stepCall (.lit (v "cb"))) =
      elabAt gGadgets aenv (fuel + 1) (("i", i) :: env)
        (.call "gOnePrime" [.lit i, .lit (v "cb" + i * HoarePrimeStepAdmission.recordWidth v)]
          .idM) := by
  obtain ⟨d, hfind, _, _⟩ := ResourceProof.gOnePrime_defines
  rw [step_shape, elab_call_idM gGadgets aenv fuel (("i", i) :: env) hfind _ rfl,
    elab_call_idM gGadgets aenv fuel (("i", i) :: env) hfind _ rfl]
  simp only [List.map_cons, List.map_nil, step_arguments_eval env aenv v hv hD hcl ha i]
  rfl

/-- The existing ascending command representation is the canonical Hoare loop fold. -/
theorem comAsc_eq_fold {dim : Nat} (cell : Nat → BaseCom dim) (n : Nat) :
    ExE.comAsc cell n =
      (List.range n).foldl (fun C k ↦ Com.useq C (cell k)) Com.cskip := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ExE.comAsc, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih]

/-- Each required cell is the actual source call elaborated at its loop index.
Only executed indices require a successful lowering; empty loops are included. -/
theorem body_lower (fuel dim n : Nat) (env : VarEnv) (aenv : ArrEnv) (cb : GExpr)
    (hn : (GExpr.var "P").eval env aenv = n) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, k < n →
      (elabAt gGadgets aenv fuel (("i", k) :: env) (stepCall cb)).toBaseCom
        aenv dim env 0 = some (cell k)) :
    (elabAt gGadgets aenv (fuel + 1) env (primesBody cb)).toBaseCom aenv dim env 0 =
      some ((List.range n).foldl (fun C k ↦ Com.useq C (cell k)) Com.cskip) := by
  rw [body_shape, elab_forRange, hn]
  simp only [show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.sub_zero, Nat.zero_add]
  rw [← comAsc_eq_fold]
  exact ExE.toBaseCom_unrollAsc_lt aenv env 0 _ cell n hcell

/-- The source-named gPrimes call resolves to that fold, using the checked gadget binding.
Its record-base expression is evaluated before substitution, as in the shipped elaborator. -/
theorem parsed_call_lower (fuel dim n : Nat) (env : VarEnv) (aenv : ArrEnv) (cb : GExpr)
    (hn : (GExpr.var "P").eval env aenv = n) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, k < n →
      (elabAt gGadgets aenv fuel (("i", k) :: env)
        (stepCall (.lit (cb.eval env aenv)))).toBaseCom aenv dim env 0 = some (cell k)) :
    (elabAt gGadgets aenv (fuel + 2) env (.call "gPrimes" [cb] .idM)).toBaseCom
      aenv dim env 0 =
        some ((List.range n).foldl (fun C k ↦ Com.useq C (cell k)) Com.cskip) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ResourceProof.gPrimes_defines
  rw [elab_call_idM gGadgets aenv (fuel + 1) env hfind [cb] rfl]
  simp only [hbody, hparams, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_right, ResourceProof.primesBody_substE]
  exact body_lower fuel dim n env aenv (.lit (cb.eval env aenv)) hn cell hcell

#verify_clean body_shape
#verify_clean step_shape
#verify_clean record_width_eval
#verify_clean step_arguments_eval
#verify_clean step_lowering_eq
#verify_clean comAsc_eq_fold
#verify_clean body_lower
#verify_clean parsed_call_lower
end FormalRV.Audit.Gidney2025.HoarePrimeLoopLowering
