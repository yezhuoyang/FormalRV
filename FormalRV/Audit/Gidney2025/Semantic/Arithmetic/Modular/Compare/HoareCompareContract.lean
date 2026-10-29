import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareSource
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.Compare.HoareCompareWriters
import FormalRV.QParamSpec.Hoare.GateAvoids
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.HoarePowerProductSupport
import FormalRV.QParamSpec.Hoare.Frame.PreparedFrame
import FormalRV.QParamSpec.Basis.Probability.MixedEventDistance

/-!
# Comparator body avoids the wires it does not own

This module proves `command_avoids`: the comparator's lowered body avoids every wire it does not own
(`HoareCompareWriters.owned`). The comparator's row, `spec gidneyCompare` as `∀ base < dim . ∀α .` at
spectator scope, is proved in `HoareCompareCoherent`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

namespace FormalRV.Audit.Gidney2025.HoareCompareContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
open FormalRV.Examples.Lookup.SegCohGeneric
open HoareCompareSweep HoareCompareSource HoareCompareWriters
open ResourceProof (gDefs gGadgets gCmpReq)

theorem command_avoids (dim off n cb q : Nat) (hn : 2 ≤ n)
    (hq : q ∉ owned off n cb false) : ComAvoids q (sourceCommand dim off n cb) := by
  have sep : (∀ i < n, q ≠ off + 3 * i) ∧ (∀ i < n, q ≠ off + (3 * i + 1)) ∧
      (∀ i < n, q ≠ off + (3 * i + 2)) ∧ q ≠ off + (3 * n + 2) ∧
        (∀ k < n, q ≠ cb + k) := by
    simpa only [owned, Bool.false_eq_true, if_false, List.mem_append, strideWires,
      List.mem_map, List.mem_range, List.mem_singleton, Nat.zero_add, Nat.one_mul,
      not_or, not_exists, not_and, ne_eq, eq_comm, Nat.add_comm 1, Nat.add_comm 2,
      Nat.add_assoc, and_assoc] using hq
  have hdata : q < off ∨ off + 3 * n ≤ q := by
    by_cases hlo : q < off
    · exact Or.inl hlo
    right
    by_contra h
    have hi : (q - off) / 3 < n := by omega
    have h0 := sep.1 ((q - off) / 3) hi
    have h1 := sep.2.1 ((q - off) / 3) hi
    have h2 := sep.2.2.1 ((q - off) / 3) hi
    omega
  have hg : gIn (fun p ↦ q ≠ p) (forwardAt off (n - 2)) := by
    constructor
    · apply gIn_ascGate
      intro k hk
      cases k <;>
        simp [HoareForwardSource.propCellGate, HoareForwardSource.firstGate,
          HoareForwardSource.interiorGate, gateShift, gIn] <;>
        rcases hdata with hlo | hhi <;> omega
    · simp [HoareForwardSource.lastGate, gateShift, gIn]
      rcases hdata with hlo | hhi <;> omega
  refine .useq (ComAvoids.gateCom dim q _ hg)
    (.useq (.embedU _ ⟨by omega, sep.2.2.2.1⟩)
      (.useq (.embedU _ sep.2.2.2.1)
        (.useq (.embedU _ ⟨by omega, sep.2.2.2.1⟩) ?_)))
  apply ComAvoids.foldl_range
  intro k hk
  have hi : n - 1 - k < n := by omega
  have hc := sep.2.2.1 (n - 1 - k) hi
  have hr := sep.2.2.2.2 k hk
  unfold compareCell
  refine .useq ?_ (.useq ?_ ?_)
  · split
    · exact .cskip
    · exact .useq (.embedU _ ⟨hc, by omega⟩) (.embedU _ ⟨hc, by omega⟩)
  · split
    · exact .cskip
    · exact .embedU _ ⟨by omega, hc⟩
  · exact FormalRV.Audit.GidneyEkera2021.HoarePowerProductSupport.release_cell_avoids
      dim q _ _ _ _ _ (sep.1 _ hi) (sep.2.1 _ hi) hc hr

#verify_clean command_avoids

end FormalRV.Audit.Gidney2025.HoareCompareContract
