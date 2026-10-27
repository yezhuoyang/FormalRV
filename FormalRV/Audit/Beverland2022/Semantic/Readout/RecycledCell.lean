import FormalRV.Audit.Beverland2022.Semantic.Bindings.Source
import FormalRV.QParamSpec.Hoare.Measure.ExpMeasure

/-!
# The actual Beverland readout suffix

This projection selects the Hadamard, record write, and conditional reset inside the
parsed `bvRecycled` loop. Its shape and lowering are checked against that source, and
its channel is proved for arbitrary coherent spectators and a fresh output record.
The earlier phase-feedback loop and the surrounding multiplication loop are separate
composition obligations.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge
open FormalRV.QParamSpec.Hoare

/-- A structural projection of the parsed source, not an independently authored circuit. -/
def bvReadoutTail : Option Circ := do
  let d ← bvGadgets.find? (fun d => d.name == "bvRecycled")
  match d.body with
  | .seq _ (.seq _ (.seq _ (.forRange _ _ _
      (.seq _ (.seq _ (.forRange _ _ _ (.seq _ tail))))))) => some tail
  | _ => none

/-- Source presence also rules out a vacuous comparison between failed projections. -/
theorem beverland_readout_tail_present :
    bvReadoutTail = some (Circ.seq
      (Circ.H (.add (.var "expWire") (.var "i")))
      (Circ.mzInto (.add (.var "expWire") (.var "i"))
        (.add (.add (.add (.var "cb") (.var "readBase"))
          (.mul (.var "m") (.lit 5))) (.var "i")))) := rfl

/-- The source's classical record is absolute; only its quantum wire receives `off`. -/
theorem beverland_readout_tail_lower (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) :
    let q := off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv
    let r := (GExpr.add (.add (.add (.var "cb") (.var "readBase"))
      (.mul (.var "m") (.lit 5))) (.var "i")).eval env aenv
    bvReadoutTail.bind (fun body => body.toBaseCom aenv dim env off) =
      some (Com.useq (Com.embedU (BaseUCom.H q))
        (Com.useq (writeCell dim q r) (writeCell dim r q))) := by
  rw [beverland_readout_tail_present]
  rfl

/-- The source suffix's exact channel includes the recorded outcome and the reset qubit. -/
theorem beverland_readout_tail_channel (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off q r : Nat)
    (hqv : q = off + (GExpr.add (.var "expWire") (.var "i")).eval env aenv)
    (hrv : r = (GExpr.add (.add (.add (.var "cb") (.var "readBase"))
      (.mul (.var "m") (.lit 5))) (.var "i")).eval env aenv)
    (hq : q < dim) (hr : r < dim) (hqr : q ≠ r)
    (f g : Nat → Bool) (hf : f r = false) (hg : g r = false) :
    ∃ C : BaseCom dim,
      bvReadoutTail.bind (fun body => body.toBaseCom aenv dim env off) = some C ∧
      c_eval C (outerOf dim f g) =
        ((1 : ℂ) / 2) • outerOf dim (update (update f r false) q false)
          (update (update g r false) q false) +
        ((if f q then (-1 : ℂ) else 1) * (if g q then (-1 : ℂ) else 1) * (1 / 2)) •
          outerOf dim (update (update f r true) q false)
            (update (update g r true) q false) := by
  refine ⟨_, ?_, hadamard_mzInto_pair_channel dim q r hq hr hqr f g hf hg⟩
  simpa only [hqv, hrv] using beverland_readout_tail_lower dim aenv env off

#verify_clean beverland_readout_tail_present
#verify_clean beverland_readout_tail_lower
#verify_clean beverland_readout_tail_channel

end FormalRV.Audit.Beverland2022.Semantic
