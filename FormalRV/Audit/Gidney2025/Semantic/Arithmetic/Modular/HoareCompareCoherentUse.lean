import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareCompareContract
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.QParamSpec.Hoare.Coherent.CoherentFrame

/-! The wires the comparator's marginal discards: the fresh record band, and nothing else.

RETIRED 2026-09-16: the polarization route (`amplitudeVec`, `pair_of_source_rows`,
`source_pair`, `retained_pair`, `framed_pair`, `framed_sum`) that recovered the operand channel
from the relative-coordinate row.  The row is at spectator scope now (`HoareCompareCoherent`)
and `HoareCompareInput.source_family` applies it at the collected amplitude directly. -/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareCompareCoherentUse

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open HoareCompareWriters

/-- Only wires present in assumes and omitted from ensures are discarded. -/
noncomputable def released (off n cb dim : Nat) : List Nat :=
  (restWires dim (owned off n cb true)).filter (fun q ↦ decide (q ∈ owned off n cb false))

/-- The retained equation discards precisely the fresh comparator record interval. -/
theorem released_mem (off n cb dim q : Nat) (hcb : off + (3 * n + 3) ≤ cb)
    (hd : cb + n ≤ dim) : q ∈ released off n cb dim ↔ cb ≤ q ∧ q < cb + n := by
  have hsplit : owned off n cb false = owned off n cb true ++ strideWires cb 1 n := by
    simp only [owned, Bool.false_eq_true, if_false, if_true, List.append_nil]
  have hbefore : ∀ w ∈ owned off n cb true, w < cb := by
    intro w hw
    simp only [owned, if_true, List.append_nil, List.mem_append, strideWires,
      List.mem_map, List.mem_range, List.mem_singleton] at hw
    rcases hw with ((⟨i, hi, he⟩ | ⟨i, hi, he⟩) | ⟨i, hi, he⟩) | he <;> omega
  simp only [released, restWires, List.mem_filter, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨⟨_, hpost⟩, hpre⟩
    rw [hsplit, List.mem_append] at hpre
    have hm := hpre.resolve_left hpost
    simp only [strideWires, List.mem_map, List.mem_range, one_mul] at hm
    obtain ⟨i, hi, he⟩ := hm
    omega
  · intro hq
    refine ⟨⟨by omega, fun hm ↦ by have := hbefore q hm; omega⟩, ?_⟩
    rw [hsplit]
    apply List.mem_append_right
    simp only [strideWires, List.mem_map, List.mem_range, one_mul]
    exact ⟨q - cb, by omega, by omega⟩

#verify_clean released_mem

end FormalRV.Audit.Gidney2025.HoareCompareCoherentUse
