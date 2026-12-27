import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Locality.HoareLoop3Layout
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3StepParams

/-!
# Third-loop call syntax and evaluated arguments

This module gives the actual third-loop call syntax and evaluated arguments, independent of which semantic row
its caller consumes. `statement` and `args` are the parsed call and its arguments (`source_shape`),
`parentEnv` and `callEnv` the environments, and `argument_values` and `context_values` evaluate the arguments
and the call context. `copyArgs` and `copyValues` are the arguments of the copy of the dlog word into the
address, which `gLoop3` and `gUnloop3` both call, and the cascade's values at them.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3StepUse

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gGadgets)
open HoareLoop3RecordGuard (loopRow stepRow)
open HoareLoop3Layout (values stepBase slot tableOffset)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

def statement : Circ := match GadgetEnv.find gGadgets "gLoop3" with
  | some d => match d.body with
    | .seq _ (.seq _ (.seq _ (.seq (.forRange _ _ _
        (.seq (.forRange _ _ _ s) _)) _))) => s
    | _ => .skip
  | none => .skip

def stepSizeExpr : GExpr := .add
  (.sub (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))) (.mul (.lit 2) (.var "w3")))
  (.mul (.lit 3) (.var "ell"))
def firstEndExpr : GExpr := .sub (.sub
  (.add (.var "cb") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))
  (.mul (.lit 2) (.var "w3"))) (.lit 1)
def roundSizeExpr : GExpr := .add (.add (.mul (.var "W3b") stepSizeExpr) (.var "ell")) (.lit 1)
def args : List GExpr := [.var "w3", .var "ell", .var "modulus", .var "dlogBase",
  .var "resBase", .var "addrBase", .var "ppBase", .var "helpBase", .var "j", .var "k",
  .add (.add (.var "tOff") (.pow (.lit 2) (.mul (.lit 2) (.var "w3"))))
    (.mul (.add (.mul (.var "j") (.var "W3b")) (.var "k"))
      (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))),
  .add (.add (.var "recBase") (.mul (.sub (.var "j") (.lit 2)) (.var "W3b"))) (.var "k"),
  .add (.add firstEndExpr (.mul (.sub (.var "j") (.lit 2)) roundSizeExpr))
    (.mul (.var "k") stepSizeExpr)]

theorem source_shape : statement = .call "gLoop3Step" args .idM := rfl

/-- The `cxCascade` arguments of the copy of the dlog word into the address, which `gLoop3`'s first
and third statements and `gUnloop3`'s tail both call. -/
def copyArgs : List GExpr := [.mul (.lit 2) (.var "w3"), .lit 3,
  .add (.var "dlogBase") (.lit 1), .lit 1, .var "addrBase"]

/-- The `cxCascade` values of that copy: `copyArgs` evaluated at the caller's values `v`. -/
def copyValues (v : String → Nat) : String → Nat
  | "n" => 2 * v "w3"
  | "cBase" => v "dlogBase" + 1
  | "cStride" => 3
  | "tBase" => v "addrBase"
  | "tStride" => 1
  | s => v s

def parentEnv (v : String → Nat) : VarEnv :=
  ["w3", "W3a", "W3b", "ell", "modulus", "dlogBase", "resBase", "addrBase",
    "ppBase", "helpBase", "tOff", "recBase", "cb"].map (fun s ↦ (s, v s))
def callEnv (v : String → Nat) (j k : Nat) : VarEnv := ("k", k) :: ("j", j) :: parentEnv v

theorem argument_values (v : String → Nat) (j k : Nat) (aenv : ArrEnv) :
    args.map (fun e ↦ e.eval (callEnv v j k) aenv) =
      HoareLoop3StepCall.params.map (values v j k) := by
  have he : v "cb" + 2 ^ (2 * v "w3") - 2 * v "w3" - 1 =
      v "cb" + HoareLoop3Layout.firstSize v := by
    have := Nat.lt_two_pow_self (n := 2 * v "w3")
    unfold HoareLoop3Layout.firstSize; omega
  simp [args, stepSizeExpr, firstEndExpr, roundSizeExpr, callEnv, parentEnv, nexpr_eval,
    HoareLoop3StepCall.params, values, stepBase, slot, tableOffset,
    HoareLoop3Layout.roundSize, HoareLoop3Layout.stepSize, HoareLoop3State.recordCount, he]

def context (c : Ctx) (v : String → Nat) (j k : Nat) : Ctx :=
  (((((c.withVar "j" (j : ℂ)).withVar "k" (k : ℂ)).withVar "cb" (stepBase v j k : ℂ)).withVar
    "rslot" (slot v j k : ℂ)).withVar "tOff" (tableOffset v j k : ℂ)).withVar
      "top" (v "recBase" : ℂ)

theorem context_values (c : Ctx) (v : String → Nat) (j k : Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (context c v j k).lookupVar s = (values v j k s : ℂ) := by
  intro s
  by_cases htop : s = "top"
  · subst s; simp [context, Ctx.withVar, Ctx.lookupVar, values]
  by_cases hj : s = "j"
  · subst s; simp [context, Ctx.withVar, Ctx.lookupVar, values]
  by_cases hk : s = "k"
  · subst s; simp [context, Ctx.withVar, Ctx.lookupVar, values]
  by_cases hb : s = "cb"
  · subst s; simp [context, Ctx.withVar, Ctx.lookupVar, values]
  by_cases hr : s = "rslot"
  · subst s; simp [context, Ctx.withVar, Ctx.lookupVar, values]
  by_cases ht : s = "tOff"
  · subst s; simp [context, Ctx.withVar, Ctx.lookupVar, values]
  simpa [context, Ctx.withVar, Ctx.lookupVar, values, hj, hk, hb, hr, ht, htop,
    Ne.symm htop,
    Ne.symm hj, Ne.symm hk, Ne.symm hb, Ne.symm hr, Ne.symm ht] using! hv s

#verify_clean source_shape
#verify_clean argument_values
#verify_clean context_values

end FormalRV.Audit.Gidney2025.HoareLoop3StepUse
