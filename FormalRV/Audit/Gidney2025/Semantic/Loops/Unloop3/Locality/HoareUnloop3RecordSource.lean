import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareVentCancellation
import FormalRV.Contract.Instances.CircSyntax

/-!
# Record provenance of the reverse outer-loop vent

The reverse outer-loop vent must read the matching forward helper measurement. This module evaluates the
record addresses from the parsed calls through their actual parameter lists and proves that the consumed
band is the forward band with the same bit order and target (`same_record_band`), that the
comparison-release address lies after the intended helper band on every reverse trip
(`comparison_record_is_wrong`), and that the reverse-loop statement consumes the coherent source contract
(`actual_vent_cancels`). It proves record provenance only: establishing the correlated phase-bearing
precondition and discharging admission remain separate goals for the caller.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3RecordSource

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open SemanticProof (gGadgets gDefs gVentReq)

private def body (name : String) : Circ :=
  match GadgetEnv.find gGadgets name with
  | some d => d.body
  | none => .skip

private def statement : Nat → Circ → Circ
  | 0, .seq a _ => a
  | 0, c => c
  | n + 1, .seq _ b => statement n b
  | _, _ => .skip

private def loopBody : Circ → Circ
  | .forRange _ _ _ b => b
  | _ => .skip

private def arguments : Circ → List GExpr
  | .call _ args _ => args
  | _ => []

/-- Parameter binding is the same argument evaluation and substitution used by `elabAt`. -/
private def enter (call : Circ) (env : VarEnv) (aenv : ArrEnv) : VarEnv :=
  match call with
  | .call name args _ => match GadgetEnv.find gGadgets name with
    | some d => d.params.zip (args.map (fun e ↦ e.eval env aenv)) ++ env
    | none => env
  | _ => env

/-- The address environment agrees with the shipped literal-substitution rule. -/
theorem enter_eval (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : GadgetEnv.find gGadgets name = some d) (env : VarEnv) (aenv : ArrEnv) (e : GExpr) :
    (e.subst (d.params.zip (args.map (fun a ↦ GExpr.lit (a.eval env aenv))))).eval env aenv =
      e.eval (enter (.call name args .idM) env aenv) aenv := by
  rw [FormalRV.Contract.CircIR.eval_subst]
  simp only [enter, hd, List.zip_map_right, List.map_map]
  rfl

private def names : List String :=
  ["i", "cb", "W1", "w1", "m", "D", "cl", "expBase", "dlogBase", "addrBase",
    "ppBase", "primeStride", "offL1", "w3", "W3a", "W3b", "ell", "resBase", "helpBase",
    "offL3a", "offL3b", "offL3c", "recBase", "w4", "W4", "f", "trunc", "accBase", "offL4"]

def parentEnv (v : String → Nat) : VarEnv := names.map (fun s ↦ (s, v s))

def forwardCall : Circ := statement 2 (body "gOnePrime")
def reverseCall : Circ := statement 4 (body "gOnePrime")
def roundsCall : Circ := statement 0 (body "gUnloop3")
def roundCall : Circ := loopBody (body "gUnloop3Rounds")
def readoutCall : Circ := statement 2 (loopBody (statement 3 (body "gLoop3")))
def ventCall : Circ := statement 1 (body "gUnloop3Round")

def forwardEnv (v : String → Nat) (aenv : ArrEnv) (j : Nat) : VarEnv :=
  ("j", j) :: enter forwardCall (parentEnv v) aenv

def roundEnv (v : String → Nat) (aenv : ArrEnv) (u : Nat) : VarEnv :=
  enter roundCall (("u2", u) :: enter roundsCall
    (enter reverseCall (parentEnv v) aenv) aenv) aenv

def stepWidth (v : String → Nat) : Nat := 2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell"
def outerWidth (v : String → Nat) : Nat := v "W3b" * stepWidth v + v "ell" + 1
def initialWidth (v : String → Nat) : Nat := 2 ^ (2 * v "w3") - 2 * v "w3" - 1
def loopWidth (v : String → Nat) : Nat :=
  initialWidth v + (v "W3a" - 2) * outerWidth v + v "ell" + 1
def fourthWidth (v : String → Nat) : Nat :=
  v "W4" * (2 * (2 ^ v "w4" - v "w4") + 5 * v "f" +
    2 ^ (v "w4" / 2) + 2 ^ (v "w4" - v "w4" / 2) - v "w4")
def reverseWidth (v : String → Nat) : Nat :=
  2 * v "W3b" * (2 * initialWidth v + 5 * v "ell" + 5 +
    2 * (2 ^ v "w3" - v "w3" - 1))
def forwardBase (v : String → Nat) : Nat :=
  v "cb" + v "W1" * (2 ^ v "w1" - v "w1" + 2 * v "D" - 2) +
    (v "D" - v "cl") * (v "D" + v "cl" - 2)
def helperBase (v : String → Nat) (u : Nat) : Nat :=
  forwardBase v + initialWidth v + (v "W3a" - 3 - u) * outerWidth v +
    v "W3b" * stepWidth v

theorem parsed_readout : readoutCall = .call "mxDescending" (arguments readoutCall) .idM := rfl
theorem parsed_vent : ventCall = .call "ventCorrectAt" (arguments ventCall) .idM := rfl

/-- Evaluation follows the actual `gOnePrime → gLoop3 → mxDescending` path. -/
theorem readout_arguments (v : String → Nat) (aenv : ArrEnv) (u : Nat) :
    (arguments readoutCall).map (fun e ↦ e.eval (forwardEnv v aenv (v "W3a" - 1 - u)) aenv) =
      [v "ell" + 1, v "helpBase" + 1, 3, helperBase v u] := by
  have hp := (2 * v "w3").lt_two_pow_self
  have hj : v "W3a" - 1 - u - 2 = v "W3a" - 3 - u := by omega
  change [v "ell" + 1, v "helpBase" + 1, 3,
    forwardBase v + 2 ^ (2 * v "w3") - 2 * v "w3" - 1 +
      (v "W3a" - 1 - u - 2) * outerWidth v + v "W3b" * stepWidth v] = _
  apply congrArg (fun n ↦ [v "ell" + 1, v "helpBase" + 1, 3, n])
  unfold helperBase initialWidth
  rw [hj]
  omega

/-- Evaluation follows all three reverse callers. No externally supplied record base is assumed. -/
theorem vent_arguments (v : String → Nat) (aenv : ArrEnv) (u : Nat) :
    (arguments ventCall).map (fun e ↦ e.eval (roundEnv v aenv u) aenv) =
      [helperBase v u, 1, v "ell" + 1, v "helpBase" + 1, 3] := by
  change [(forwardBase v + loopWidth v + fourthWidth v + u * reverseWidth v +
    (initialWidth v + (v "W3a" - 3 - u) * outerWidth v + v "W3b" * stepWidth v)) -
    u * reverseWidth v - loopWidth v - fourthWidth v, 1, v "ell" + 1,
    v "helpBase" + 1, 3] = _
  apply congrArg (fun n ↦ [n, 1, v "ell" + 1, v "helpBase" + 1, 3])
  unfold helperBase
  omega

/-- The complete consumed band is the forward band, with the same bit order and target. -/
theorem same_record_band (v : String → Nat) (aenv : ArrEnv) (u k : Nat) :
    ((arguments ventCall)[0]?.getD (GExpr.lit 0)).eval (roundEnv v aenv u) aenv + k =
      ((arguments readoutCall)[3]?.getD (GExpr.lit 0)).eval
        (forwardEnv v aenv (v "W3a" - 1 - u)) aenv + k := by
  have hv := congrArg (fun xs : List Nat ↦ xs[0]!) (vent_arguments v aenv u)
  have hm := congrArg (fun xs : List Nat ↦ xs[3]!) (readout_arguments v aenv u)
  change ((arguments ventCall)[0]?.getD (GExpr.lit 0)).eval
    (roundEnv v aenv u) aenv = helperBase v u at hv
  change ((arguments readoutCall)[3]?.getD (GExpr.lit 0)).eval
    (forwardEnv v aenv (v "W3a" - 1 - u)) aenv = helperBase v u at hm
  exact congrArg (fun n ↦ n + k) (hv.trans hm.symm)

theorem forward_iteration (v : String → Nat) (u : Nat) (hu : u < v "W3a" - 2) :
    2 ≤ v "W3a" - 1 - u ∧ v "W3a" - 1 - u < v "W3a" := by omega

/-- Every read lies in the forward loop's ordinary record allocation. -/
theorem record_band_bounds (v : String → Nat) (u : Nat) (hu : u < v "W3a" - 2) :
    forwardBase v ≤ helperBase v u ∧
      helperBase v u + v "ell" + 1 ≤ forwardBase v + loopWidth v := by
  have hi : v "W3a" - 3 - u + 1 ≤ v "W3a" - 2 := by omega
  have hm := Nat.mul_le_mul_right (outerWidth v) hi
  constructor
  · unfold helperBase; omega
  · have he : helperBase v u + v "ell" + 1 =
        forwardBase v + initialWidth v + (v "W3a" - 3 - u + 1) * outerWidth v := by
      unfold helperBase outerWidth
      ring
    rw [he]
    unfold loopWidth
    omega

def ventValues (v : String → Nat) (u : Nat) : String → Nat
  | "mBase" => helperBase v u
  | "stride" => 1
  | "width" => v "ell" + 1
  | "tgtBase" => v "helpBase" + 1
  | "tgtStride" => 3
  | s => v s

/-- The former comparison-release address is strictly after the intended helper band.
This refutes that caller address for every executed reverse trip, not just one instance. -/
theorem comparison_record_is_wrong (v : String → Nat) (u : Nat)
    (hu : u < v "W3a" - 2) :
    helperBase v u <
      forwardBase v + loopWidth v + fourthWidth v + u * reverseWidth v +
        (v "W3b" - 1) * (2 * initialWidth v + 5 * v "ell" + 5 +
          2 * (2 ^ v "w3" - v "w3" - 1)) + 2 * initialWidth v + 4 * v "ell" + 4 := by
  have h := (record_band_bounds v u hu).2
  omega

/-- The real reverse-loop statement consumes the coherent source contract.
The caller must still establish its phase-bearing precondition and discharge admission. -/
theorem actual_vent_cancels (F G : Nat) (v : String → Nat) (aenv : ArrEnv) (u : Nat)
    (c : Ctx) (hv : HoareVent.Values c (ventValues v u))
    (hr : SProp'.holds gDefs (F + (v "ell" + 1) + 2) c gVentReq.requires) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 5) (roundEnv v aenv u) ventCall).toBaseCom
        aenv (v "dim") (roundEnv v aenv u) 0 = some C ∧
      gVentReq.unit = "ventCorrectAt" ∧
      (∀ k < v "ell" + 1,
        ((arguments ventCall)[0]?.getD (GExpr.lit 0)).eval (roundEnv v aenv u) aenv + k =
          ((arguments readoutCall)[3]?.getD (GExpr.lit 0)).eval
            (forwardEnv v aenv (v "W3a" - 1 - u)) aenv + k) ∧
      Triple (AssertionHolds gDefs (F + (v "ell" + 1) + 2) c (v "dim") gVentReq.ensures) C
        (AssertionHolds gDefs (F + (v "ell" + 1) + 2) c (v "dim") gVentReq.assumes) := by
  refine ⟨HoareVent.command (ventValues v u), ?_, rfl, fun k _ ↦ same_record_band v aenv u k, ?_⟩
  · rw [parsed_vent]
    exact HoareVent.call_lower G (ventValues v u) aenv (roundEnv v aenv u) _
      (vent_arguments v aenv u)
  · exact HoareVentCancellation.cancel (F + (v "ell" + 1)) c (ventValues v u) hv hr

#verify_clean readout_arguments
#verify_clean enter_eval
#verify_clean vent_arguments
#verify_clean same_record_band
#verify_clean record_band_bounds
#verify_clean actual_vent_cancels
#verify_clean comparison_record_is_wrong

end FormalRV.Audit.Gidney2025.HoareUnloop3RecordSource
