import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareCascadeContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Composition.HoareLoop1LookupContract
import FormalRV.Audit.Gidney2025.Semantic.Composition.Tail.HoareTailWindow

/-!
# Copy calls of the first loop and the cascade contract

This module shows that both actual copy calls in the first loop (`parsed_copy`, `parsed_uncopy`: calls of
`cxCascade` at the clipped `width`) consume the original coherent cascade row. All admission facts,
including the clipped final window, follow from the parent source guard: `geometry_at_iteration` shows
that the last clipped copy never reads padding past the exponent register, and
`copy_contract_at_iteration` applies the universal source row with its guard discharged. This is call
admission and contract use; the surrounding state handoffs remain explicit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.Gidney2025.HoareLoop1CopyContract

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open ResourceProof (gDefs gGadgets gL1Req)
open HoareLoop1LookupContract (callEnv parentEnv LoopLayout loop_layout_of_requires)
open HoareCascadeContract (Geometry context command)

def iteration : Circ :=
  match GadgetEnv.find gGadgets "gLoop1" with
  | some d => match d.body with
    | .forRange _ _ _ b => b
    | _ => .skip
  | none => .skip

def copyStatement : Circ := match iteration with
  | .seq copy _ => copy
  | _ => .skip

def uncopyStatement : Circ := match iteration with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ uncopy)))))) => uncopy
  | _ => .skip

def args : List GExpr :=
  [ResourceProof.tailCopyWidth, .lit 1,
    .add (.var "expBase") (.mul (.var "j") (.var "w1")), .lit 1, .var "addrBase"]

theorem parsed_copy : copyStatement = .call "cxCascade" args .idM := rfl

theorem parsed_uncopy : uncopyStatement = copyStatement := rfl

def width (v : String → Nat) (j : Nat) := min (v "w1") (v "m" - j * v "w1")

def values (v : String → Nat) (j : Nat) : String → Nat
  | "n" => width v j
  | "cBase" => v "expBase" + j * v "w1"
  | "tBase" => v "addrBase"
  | "cStride" | "tStride" => 1
  | s => v s

theorem argument_values (v : String → Nat) (j : Nat) (aenv : ArrEnv) :
    args.map (fun e ↦ e.eval (callEnv v j) aenv) =
      [values v j "n", values v j "cStride", values v j "cBase",
        values v j "tStride", values v j "tBase"] := by
  simp [args, ResourceProof.tailCopyWidth, nexpr_eval, callEnv, parentEnv, values, width]
  split <;> omega

/-- The last clipped copy never reads padding past the exponent register. -/
theorem geometry_at_iteration (v : String → Nat) (h : LoopLayout v)
    (j : Nat) (hj : j < v "W1") : Geometry (values v j) := by
  have hsep : v "expBase" + v "m" ≤ v "addrBase" := by
    have := h.exponent_before_data
    have := h.data_before_address
    omega
  have hfit : v "addrBase" + v "w1" < v "dim" := by
    have := h.address_before_product
    have := h.product_before_records
    have := h.records_fit
    have := Nat.two_pow_pos (v "w1")
    omega
  obtain ⟨_, hc, ht, hd⟩ := HoareTailWindow.copied_control_bounds _ _ _ _ _ _ j
    h.last_window hj hsep hfit
  refine ⟨by change 0 < 1; decide, by change 0 < 1; decide, ?_, ?_, ?_⟩
  · intro k hk
    have := hc k hk
    change v "expBase" + j * v "w1" + 1 * k < v "dim"
    omega
  · simpa only [values, width, Nat.one_mul] using! ht
  · simpa only [values, width, Nat.one_mul] using! hd

/-- Both real caller statements use the universal source row, with its guard discharged.
This is call admission and contract use; surrounding state handoffs remain explicit. -/
theorem copy_contract_at_iteration (F G : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs F c gL1Req.requires) (j : Nat) (hj : j < v "W1")
    (aenv : ArrEnv) :
    SemanticProof.gCxCascReq.unit = "cxCascade" ∧ ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 3) (callEnv v j) copyStatement).toBaseCom
        aenv (v "dim") (callEnv v j) 0 = some C ∧
      (elabAt gGadgets aenv (G + 3) (callEnv v j) uncopyStatement).toBaseCom
        aenv (v "dim") (callEnv v j) 0 = some C ∧
      ∀ α : Nat → ℂ, BlockAt SemanticProof.gCxCascReq gDefs (F + (width v j + 1))
        { context c (values v j) with amps := ("α", α) :: c.amps } (v "dim") C := by
  have h := geometry_at_iteration v (loop_layout_of_requires F c v hv hr) j hj
  have hl : (elabAt gGadgets aenv (G + 3) (callEnv v j) copyStatement).toBaseCom
      aenv (v "dim") (callEnv v j) 0 = some (command (values v j)) := by
    rw [parsed_copy]
    exact HoareCascadeContract.call_lower G (values v j) aenv (callEnv v j) args
      (argument_values v j aenv)
  refine ⟨rfl, command (values v j), hl, by rw [parsed_uncopy]; exact hl, ?_⟩
  have hb := HoareCascadeContract.block F c (values v j)
  unfold Block at hb
  rw [SemanticProof.cc_binders] at hb
  intro α
  exact hb α ((HoareCascadeContract.geometry_iff _
    { c with amps := ("α", α) :: c.amps } (values v j)).mpr h)

#verify_clean parsed_copy
#verify_clean parsed_uncopy
#verify_clean geometry_at_iteration
#verify_clean copy_contract_at_iteration

end FormalRV.Audit.Gidney2025.HoareLoop1CopyContract
