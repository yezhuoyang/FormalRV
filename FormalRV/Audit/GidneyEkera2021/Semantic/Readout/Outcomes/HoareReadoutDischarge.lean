import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.ReadoutOutcomes
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain
import FormalRV.QParamSpec.Hoare.Readout.ReadoutContract

/-!
# GE2021 parsed residue readout row: binding context

This module sets up the parsed residue readout contract of GE2021, with its classical equation and
Born outcome. It defines the scalar parameter list `names` and the context predicate `RowCtx`, which
says that the scalar bindings are the actual gadget arguments and that classical bands use physical
addresses (`recBase = 0`), and proves `RowCtx.bind`: binding a name outside `names` preserves the
predicate. The source guard supplies all geometry; the existing loop theorem handles arbitrary
spectators.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareReadoutDischarge
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame FormalRV.QParamSpec.BasisReadout
open FormalRV.Shor.ProgramAdapters.BaseComCPTP
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)

open FormalRV.Audit.GidneyEkera2021.ResourceProof (geDefs)
open FormalRV.Audit.SharedGadgets.ResourceProof (regWidthN)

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
