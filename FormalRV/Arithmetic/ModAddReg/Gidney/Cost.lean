/-
  FormalRV.Arithmetic.ModAddReg.Gidney.Cost
  ──────────────────────────────────────────
  ONE certificate: the resource profile.  The FOURTH and last certificate family (B2.2).

  ## Why this module can exist at all

  `Certified.lean` was written with the cost column as a HYPOTHESIS
  (`gidney_certified_of_cost`), because no `EGate` cost theorem for this gadget existed.  Landing
  one is therefore a one-line application and touches no proof in the semantic or workspace
  modules — which is the separation of proof obligation paying off, and is exactly what a bundled
  `CertifiedGadget` would have prevented.

  ## What it imports, and what it must not

  Resource modules only, plus `Def` for the implementation data.  It imports NO functional or
  workspace certificate — §B2's acceptance criterion "`Cost.lean` imports no semantic-correctness
  module".  ⚠ REFACTOR_PLAN_SPEC_DRIVEN records that the Cuccaro pilot VIOLATED this, because its
  cost path reached well-typedness by projecting it out of the correctness bundle.  Here the
  criterion holds by construction: `EGate.tcount` is structural and needs no semantics at all.

  ## The number, and where it comes from

  `gidneyModAddRegMeasured` is TWO measured adds — that is its whole design claim, and the reason
  it matches Gidney 2025's `2.5n` register modular-add `addCost`.  Each measured add is `7·W` T
  (`toffoli_gidneyAdderMeasured`'s inner computation) at `W = bits+1`; the `mzList`, the flag `CX`
  and the closing `mz` are all free.  So `tcount = 14·(bits+1)` and `toffoli = 2·(bits+1)`.
-/
import FormalRV.Arithmetic.ModAddReg.Gidney.Def
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderResource
import FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup.Resource

namespace FormalRV.Arithmetic.ModAddReg.Gidney

open FormalRV.Contract
open FormalRV.Framework (Gate)
open FormalRV.Shor.MeasUncompute (EGate mzList tcount_mzList)
open FormalRV.Arithmetic.MeasuredAdder
-- ★ `gidney_adder_forward_faithful_full` / `gidney_final_cx_cascade` are the RippleCarryAdder's,
-- in `FormalRV.BQAlgo`; only `gidneyMeasFullReverse` belongs to `MeasuredAdder`.
open FormalRV.BQAlgo (gidney_adder_forward_faithful_full gidney_final_cx_cascade
  tcount_gidney_adder_forward_faithful_full tcount_gidney_final_cx_cascade)
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup (conditionalAddP tcount_conditionalAddP)
open FormalRV.Arithmetic.ModularAdder.GidneyModAddReg (gidneyModAddRegMeasured)

/-- The measured adder's T-count, at the width the keystone uses.  Re-derived here rather than
imported because `MeasuredAdderResource` keeps it as a `have` inside
`toffoli_gidneyAdderMeasuredControlled` rather than exporting it. -/
theorem tcount_gidneyAdderMeasured' (W q_start : Nat) :
    EGate.tcount (gidneyAdderMeasured (W + 2) q_start) = 7 * (W + 2) := by
  show EGate.tcount
    (EGate.seq
      (EGate.base (Gate.seq (gidney_adder_forward_faithful_full (W + 2))
                            (gidney_final_cx_cascade (W + 2))))
      (gidneyMeasFullReverse (W + 2))) = 7 * (W + 2)
  simp only [EGate.tcount, Gate.tcount, tcount_gidneyMeasFullReverse, Nat.add_zero,
             tcount_gidney_adder_forward_faithful_full, tcount_gidney_final_cx_cascade]

/-- **THE T-COUNT** — two measured adds, `14·(bits+1)` T at `bits = n+1`.

Everything else in the gadget is free: the read register's release is `mzList` (measurement, no T),
the wrap-bit copy is a `CX`, and the flag's release is an `mz`. -/
theorem gidney_tcount (n p : Nat) :
    EGate.tcount (gidneyModAddRegMeasured (n + 1) p) = 14 * (n + 2) := by
  show EGate.tcount
    (EGate.seq
      (EGate.seq
        (EGate.seq
          (gidneyAdderMeasured (n + 2) 0)
          (mzList ((List.range (n + 2)).map FormalRV.BQAlgo.read_idx)))
        (EGate.base (Gate.CX (FormalRV.BQAlgo.target_idx (n + 1))
          (FormalRV.BQAlgo.adder_n_qubits (n + 2)))))
      (EGate.seq
        (conditionalAddP (n + 2) (FormalRV.BQAlgo.adder_n_qubits (n + 2)) p)
        (EGate.mz (FormalRV.BQAlgo.adder_n_qubits (n + 2))))) = 14 * (n + 2)
  simp only [EGate.tcount, tcount_gidneyAdderMeasured', tcount_mzList,
             tcount_conditionalAddP, Gate.tcount]
  omega

/-- **THE TOFFOLI COUNT** — `2·(bits+1)`.  The headline number: TWO measured adds, which is what
makes this gadget match Gidney 2025's register modular-add `addCost`. -/
theorem gidney_toffoli (n p : Nat) :
    EGate.toffoli (gidneyModAddRegMeasured (n + 1) p) = 2 * (n + 2) := by
  unfold EGate.toffoli
  rw [gidney_tcount]
  omega

/-! ## The certificates, in contract form

Stated at `Config`, so they are `Contract.ExactCost` / `Contract.CostBound` applied — hence
composable by `EGateIR.costBound_seq` and `exactCost_seq` with no bridging lemma. -/

/-- **EXACT COST** under the Toffoli model: `2·(bits+1)` at every admissible call site.

`Config.Pre`'s `1 ≤ bits` is the only component used — cost must not depend on the modulus or the
operands, and this records that it does not. -/
theorem gidney_exactCost_toffoli (s : Spec) (hv : s.Valid) :
    ExactCost gidneyImpl s EGateIR.toffoliModel (2 * (s.bits + 1)) := by
  intro c hc
  obtain ⟨hpre, rfl⟩ := hc
  obtain ⟨n, hn⟩ : ∃ n, c.spec.bits = n + 1 := ⟨c.spec.bits - 1, by have := hv.1; omega⟩
  show EGate.toffoli (gidneyModAddRegMeasured c.spec.bits c.spec.modulus) = 2 * (c.spec.bits + 1)
  rw [hn, gidney_toffoli]

/-- **COST BOUND** — the `≤` companion, which is what a resource CONSUMER needs. -/
theorem gidney_costBound_toffoli (s : Spec) (hv : s.Valid) :
    CostBound gidneyImpl s EGateIR.toffoliModel (2 * (s.bits + 1)) :=
  CostBound.of_exact (gidney_exactCost_toffoli s hv)

#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_tcount
#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_toffoli
#verify_clean FormalRV.Arithmetic.ModAddReg.Gidney.gidney_exactCost_toffoli

end FormalRV.Arithmetic.ModAddReg.Gidney
