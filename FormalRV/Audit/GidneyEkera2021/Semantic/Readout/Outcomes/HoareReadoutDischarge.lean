import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadoutOutcomes
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain
import FormalRV.QParamSpec.Hoare.Readout.ReadoutContract

/-! The parsed residue readout contract, including its classical equation and Born outcome.
The source guard supplies all geometry; the existing loop theorem handles arbitrary spectators. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.GidneyEkera2021.HoareReadoutDischarge
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisReadout
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)

open ResourceProof (geDefs regWidthN)

def names : List String := ["bits", "gSep", "pieceLen", "pBase", "wBase", "numMults", "cb", "dim"]

/-- Scalar bindings are the actual gadget arguments; classical bands use physical addresses. -/
structure RowCtx (v : String → Nat) (c : Ctx) : Prop where
  values : ∀ name ∈ names, c.lookupVar name = (v name : ℂ)
  record_base : c.recBase = 0

theorem RowCtx.bind {v : String → Nat} {c : Ctx} (h : RowCtx v c)
    (name : String) (hn : name ∉ names) (z : ℂ) : RowCtx v (c.withVar name z) := by
  refine ⟨?_, h.record_base⟩
  intro x hx
  rw [lookupVar_withVar_ne' _ _ _ _ (by intro he; subst x; exact hn hx)]
  exact h.values x hx

end FormalRV.Audit.GidneyEkera2021.HoareReadoutDischarge
