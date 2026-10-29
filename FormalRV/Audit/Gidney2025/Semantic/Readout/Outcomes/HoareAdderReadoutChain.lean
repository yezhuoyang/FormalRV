import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutFrame
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.ModAddSub.HoareModAddSubPlacement

/-!
# Readout cell layout and parsed source row for the adder readout

This module fixes the readout cell layout (`readCells`), the argument values and context of the readout call
(`readoutValues`, `readoutContext`), and discharges the measured operand through the actual parsed X-readout
pre/post row (`readout_source`). It does not prove the whole-parent composition; that work is to be done
through the parsed assertions, not through callee-body locality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareAdderReadoutChain

open FormalRV.Framework FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open HoareAddNoCarry HoareReadoutFrame HoareReadoutContracts
open ResourceProof (gDefs)

def readCells (off n a : Nat) : List (Nat × Bool) :=
  (List.range n).map (fun k ↦ (off+3*k, a.testBit k))

def readoutValues (dim off n cb : Nat) : String → Nat
  | "dim" => dim
  | "base" => off
  | "W" => n
  | "cb" => cb
  | "stride" => 3
  | _ => 0

def readoutContext (c : Ctx) (dim off n cb a : Nat) : Ctx :=
  { c with rbase := 0, vars :=
    [("x", (a : ℂ)), ("dim", (dim : ℂ)), ("base", (off : ℂ)),
     ("W", (n : ℂ)), ("cb", (cb : ℂ)), ("stride", 3),
     ("top", 0), ("mr", 0)] ++ c.vars }

/-- The measured operand is discharged using the actual parsed X-readout pre/post row. -/
theorem readout_source (F dim off n cb a : Nat) (c : Ctx)
    (hsep : off+3*n ≤ cb) (hfit : cb+n ≤ dim) :
    SProp'.holds gDefs F (readoutContext c dim off n cb a)
      SemanticProof.gMxDescendingReq.requires ∧
    CellStep dim (mxChain dim off 3 cb n)
      (zeroBandCells cb n ++ readCells off n a) (readCells off n 0) := by
  let v := readoutValues dim off n cb
  let cc := readoutContext c dim off n cb a
  have hc : ReadoutGraphAssertions.Values cc v := by
    intro s hs
    simp only [ReadoutGraphAssertions.names, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cc, v, readoutContext, readoutValues, Ctx.lookupVar]
  have hg : Geometry v := by
    refine ⟨by change 0 < 3; decide, ?_, hfit, ?_⟩
    · intro k hk
      change k < n at hk
      change off+3*k < dim
      omega
    · intro i j hi hj
      change i < n at hi
      change off+3*i ≠ cb+j
      omega
  refine ⟨ReadoutGraphChannel.requires_of_geometry F cc v hc hg (Nat.zero_le _), ?_⟩
  exact mx_reset_cells F v cc hc rfl hg (Nat.zero_le _) a


#verify_clean readout_source

end FormalRV.Audit.Gidney2025.HoareAdderReadoutChain
