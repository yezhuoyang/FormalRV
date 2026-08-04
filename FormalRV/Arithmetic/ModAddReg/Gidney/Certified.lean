/-
  FormalRV.Arithmetic.ModAddReg.Gidney.Certified
  ───────────────────────────────────────────────
  THE INTEGRATION FILE.  It *collects* certificates proved independently in three sibling modules
  and proves no new circuit fact.

    Layout.lean      ⟶ `gidney_layoutSafe`        (static / typing)
    Functional.lean  ⟶ `gidney_functionalCorrect` (semantics)
    Ancilla.lean     ⟶ `gidney_returnsZero` / `_restoresBorrowed` / `_resetSafe`   (workspace, ×3)
    Cost.lean        ⟶ `gidney_exactCost_toffoli` (resource)

  Dependency shape — the design claim under test:

        Contract/Obligation ── Contract/Instances/EGateIR ──┐
                                                            │
        ModAddReg/Spec ── ModAddReg/Contracts ──────────────┤
                                    │                       │
                            Gidney/Def ──┬──────┬──────┬──┘
                                         │      │      │
                       Functional  Ancilla  Layout  Cost
                              └────────┴──────┴──────┴── Certified

  **No certificate module imports another certificate module.**  `Functional.lean` and `Layout.lean`
  share only `Gidney/Def.lean`, and neither imports a resource module.

  ## All four families are now proved — and the ORDER they landed in is the evidence

  This file was first written with the cost column as a HYPOTHESIS (`gidney_certified_of_cost`),
  because no `EGate` cost theorem for this gadget existed.  `Cost.lean` landed afterwards and
  `gidney_certified` below is a one-line application of it — **no proof in `Functional.lean`,
  `Ancilla.lean` or `Layout.lean` was touched, and none was recompiled for semantic reasons.**

  That is the separation of proof obligation demonstrated rather than asserted: under a bundled
  `CertifiedGadget` the missing cost field would have blocked the aggregate, and landing it would
  have forced the whole bundle to be re-elaborated.  Both forms are kept — the hypothesis form for
  a consumer with a different cost model, the applied form as the headline.
-/
import FormalRV.Arithmetic.ModAddReg.Gidney.Functional
import FormalRV.Arithmetic.ModAddReg.Gidney.Ancilla
import FormalRV.Arithmetic.ModAddReg.Gidney.Layout
import FormalRV.Arithmetic.ModAddReg.Gidney.Cost

namespace FormalRV.Arithmetic.ModAddReg.Gidney

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)

/-! ## §1. The aggregate

`Certified` merely collects.  The assembly is three `exact`s and a hypothesis. -/

/-- **THE AGGREGATE**, modulo the cost column: given ANY cost certificate for this gadget, the
Gidney measured modular adder is `Certified` at every call site.

Stated with cost as a hypothesis rather than omitted, so that (a) the assembly is machine-checked
now, and (b) landing a cost theorem later is a one-line application and touches no proof here. -/
theorem gidney_certified_of_cost (s : Spec) (model : CostModel EGate Nat) (budget : Nat)
    (hcost : CostBound gidneyImpl s model budget) :
    Certified gidneyImpl s gidneyRoles model budget where
  functional := gidney_functionalCorrect
  clean := gidney_ancillaRestored
  layout := gidney_layoutSafe
  cost := hcost

/-! ## §2. Consumer demonstrations

The point of the split is that a consumer requests the MINIMUM it needs.  Each theorem below is
stated over an ABSTRACT `Impl` with a SINGLE certificate as hypothesis — they compile without ever
mentioning Gidney — and are then instantiated. -/

/-- A correctness consumer needs `FunctionalCorrect` and nothing else: no cost, no layout, no
workspace certificate appears in the hypotheses. -/
theorem consumer_correctness_only {I : Impl} (hf : FunctionalCorrect I)
    (c : Config) (hc : c.Pre) :
    I.layout.targetDecode c (I.interp.out I.gate c) = c.eval := hf c hc

/-- A COMPOSITION consumer needs functional + clean workspace, and still no cost and no layout.
This is the combination a chain of modular adds actually requires: the value is right AND the
scratch is reusable by the next call. -/
theorem consumer_composition {I : Impl} {roles : WorkspaceRoles Config (Nat → Bool)}
    (hf : FunctionalCorrect I) (hz : ReturnsZero I roles) (c : Config) (hc : c.Pre) :
    I.layout.targetDecode c (I.interp.out I.gate c) = c.eval
      ∧ ∀ o, roles.clean c o → o (I.interp.out I.gate c) = 0 :=
  ⟨hf c hc, fun o ho => hz c hc o ho⟩

/-- A DISPOSAL consumer needs only `ResetSafe` — the measured wire ends where declared.  Note it
does NOT get `ReturnsZero` for that wire, and could not: see `Ancilla.lean`. -/
theorem consumer_disposal {I : Impl} {roles : WorkspaceRoles Config (Nat → Bool)}
    (hr : ResetSafe I roles) (c : Config) (hc : c.Pre)
    (o : (Nat → Bool) → Nat) (v : Nat) (hov : roles.reset c o v) :
    o (I.interp.out I.gate c) = v := hr c hc o v hov

/-- A LOWERING consumer needs only `LayoutSafe`, at the WEAKER precondition — no semantics in the
hypotheses AND no domain obligation to discharge.  It cannot even mention `Spec.eval`. -/
theorem consumer_lowering {I : Impl} (hl : LayoutSafe I) (c : Config) (hc : c.LayoutPre) :
    EGateIR.boundedBy I.layout.width c (I.gate c) := hl c hc

/-! ### Instantiations at the Gidney certificates -/

theorem gidney_consumer_correctness (c : Config) (hc : c.Pre) :
    gidneyImpl.layout.targetDecode c (gidneyImpl.interp.out gidneyImpl.gate c) = c.eval :=
  consumer_correctness_only gidney_functionalCorrect c hc

theorem gidney_consumer_composition (c : Config) (hc : c.Pre) :
    gidneyImpl.layout.targetDecode c (gidneyImpl.interp.out gidneyImpl.gate c) = c.eval
      ∧ ∀ o, gidneyRoles.clean c o → o (gidneyImpl.interp.out gidneyImpl.gate c) = 0 :=
  consumer_composition gidney_functionalCorrect gidney_returnsZero c hc

theorem gidney_consumer_lowering (c : Config) (hc : c.LayoutPre) :
    EGateIR.boundedBy gidneyImpl.layout.width c (gidneyImpl.gate c) :=
  consumer_lowering gidney_layoutSafe c hc

/-- ...and a consumer that happens to hold the FULL precondition still gets it, via
`LayoutPre.of_pre`.  Recorded so the weakening costs no downstream call site. -/
theorem gidney_consumer_lowering_of_pre (c : Config) (hc : c.Pre) :
    EGateIR.boundedBy gidneyImpl.layout.width c (gidneyImpl.gate c) :=
  consumer_lowering gidney_layoutSafe c (Config.LayoutPre.of_pre hc)

/-! ## §3. Composition — the payoff

`Spec.eval_mem_domain` (pure, `Spec.lean`) says the output of one modular add is a legal input to
the next.  Combined with `FunctionalCorrect` that is the whole chaining argument, and it needs NO
workspace, layout or cost certificate — which is exactly what a separated obligation buys. -/

/-- Two modular adds compose: the first's output is in the second's domain.  Pure spec fact, so it
is available to a consumer that has no implementation at all. -/
theorem chain_domain (c : Config) (hc : c.Pre) :
    c.spec.Domain c.eval :=
  c.spec.eval_mem_domain_of_valid c.acc c.addend hc.1

/-! ## §4. THE AGGREGATE, complete

All four certificate families, assembled.  The assembly is four `exact`s. -/

/-- **THE CERTIFIED GADGET** — functional, workspace (×3), layout and resource, at every valid
spec.  `2·(bits+1)` Toffoli: two measured adds. -/
theorem gidney_certified (s : Spec) (hv : s.Valid) :
    Certified gidneyImpl s gidneyRoles EGateIR.toffoliModel (2 * (s.bits + 1)) :=
  gidney_certified_of_cost s EGateIR.toffoliModel (2 * (s.bits + 1))
    (gidney_costBound_toffoli s hv)

/-- A RESOURCE consumer needs cost and nothing else — no semantic hypothesis appears. -/
theorem consumer_resource_only {I : Impl} {s : Spec} {model : CostModel EGate Nat} {t : Nat}
    (hcost : CostBound I s model t) (c : Config) (hc : Config.PreAt s c) :
    model.eval (I.gate c) ≤ t := hcost c hc

#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_functionalCorrect
#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_returnsZero
#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_resetSafe
#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_restoresBorrowed
#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_ancillaRestored
#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_layoutSafe
#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_certified_of_cost
#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_certified

end FormalRV.Arithmetic.ModAddReg.Gidney
