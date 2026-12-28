import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.HoareIQFTRead
import FormalRV.Shor.Program.WiresFootprint

/-!
# Resource checks for the exact GE2021 IQFT-read draft

The five gate-count fields use the existing resource backbone. The draft's additional
`qubits` field is checked against the number of distinct wires in its resolved, call-free
body. This is the grammar's touched-wire metric, including control wires. It is not the
declared wire extent. The global `resourceIsFullyMeant` gate still has no `qubits` adapter;
these explicit footprint facts do not claim that the global `specSat` judgment accepts it.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTReadResources

open FormalRV.QParam.GateLang
open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.Audit.GidneyEkera2021.SemanticProof FormalRV.Audit.SharedGadgets.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoareIQFTRead
open FormalRV.Audit.GidneyEkera2021.ResourceProof
  (idealReadCost tIdealRead_value cliffIdealRead_value rotIdealRead_value
    gIdealIQFTRead_elab_cost)
open FormalRV.QParam (elabAt)

/-- One stage touches its target and every preceding ladder control. -/
theorem cell_wires_iff (wExp expWire mv nA j q : Nat) :
    q ∈ (iqrCell wExp expWire mv nA).wires [("i", j)] [] ↔
      expWire + iqrFloor wExp mv nA ≤ q ∧ q ≤ expWire + mv * wExp + j := by
  unfold iqrCell
  rw [Circ.wires_seq, List.mem_append, Circ.mem_wires_forRange_iff]
  simp only [nexpr_eval, List.find?_cons, BEq.rfl, Option.map_some,
    Option.getD_some, Circ.wires, List.mem_cons, List.not_mem_nil, or_false,
    show ("u" == "i") = false from rfl]
  have hfloor := iqrFloor_le wExp mv nA
  change (∃ k < mv * wExp + j - iqrFloor wExp mv nA,
      q = expWire + (iqrFloor wExp mv nA + k) ∨ q = expWire + mv * wExp + j) ∨
      q = expWire + mv * wExp + j ↔ _
  constructor
  · rintro (⟨k, hk, hq | hq⟩ | hq) <;> omega
  · intro hq
    by_cases heq : q = expWire + mv * wExp + j
    · exact Or.inr heq
    · exact Or.inl ⟨q - (expWire + iqrFloor wExp mv nA), by omega, Or.inl (by omega)⟩

/-- The increasing ladder stages cover one interval whenever the draft requires `wExp > 0`. -/
theorem loop_wires_iff (wExp expWire mv nA q : Nat) (hw : 0 < wExp) :
    q ∈ (Circ.forRange "i" (.lit 0) (.lit wExp) (iqrCell wExp expWire mv nA)).wires [] [] ↔
      expWire + iqrFloor wExp mv nA ≤ q ∧ q < expWire + (mv + 1) * wExp := by
  rw [Circ.mem_wires_forRange_iff]
  simp only [nexpr_eval, Nat.sub_zero, Nat.zero_add, cell_wires_iff]
  rw [Nat.add_mul, Nat.one_mul]
  constructor
  · rintro ⟨j, hj, hq⟩
    omega
  · intro hq
    exact ⟨wExp - 1, by omega, by omega⟩

theorem loop_wire_count (wExp expWire mv nA : Nat) (hw : 0 < wExp) :
    ((Circ.forRange "i" (.lit 0) (.lit wExp) (iqrCell wExp expWire mv nA)).wires
      [] []).toFinset.card =
      iqrDepth wExp mv nA + wExp := by
  have hset :
      ((Circ.forRange "i" (.lit 0) (.lit wExp) (iqrCell wExp expWire mv nA)).wires [] []).toFinset =
        Finset.Ico (expWire + iqrFloor wExp mv nA) (expWire + (mv + 1) * wExp) := by
    ext q
    simp only [List.mem_toFinset, Finset.mem_Ico, loop_wires_iff wExp expWire mv nA q hw]
  rw [hset, Nat.card_Ico]
  have hfloor := iqrFloor_le wExp mv nA
  simp only [iqrDepth, Nat.add_mul, Nat.one_mul]
  omega

/-- A source lookup and exact substitution connect the footprint to the checked draft body. -/
theorem draft_body_wire_count (wExp expWire mv nA : Nat) (hw : 0 < wExp) :
    ∃ d : GadgetDef, GadgetEnv.find draftGadgets "gIdealIQFTRead" = some d ∧
      ((d.body.substE (d.params.zip [.lit wExp, .lit expWire, .lit mv, .lit nA])).wires
        [] []).toFinset.card =
        iqrDepth wExp mv nA + wExp := by
  obtain ⟨d, hd, hbody⟩ := iqr_body_subst (aenv := []) wExp expWire mv nA []
    (.lit wExp) (.lit expWire) (.lit mv) (.lit nA) rfl rfl rfl rfl
  refine ⟨d, ?_, ?_⟩
  · simpa only [draft_gadgets] using! hd
  · simp only [nexpr_eval, List.map_cons, List.map_nil] at hbody
    rw [hbody]
    exact loop_wire_count wExp expWire mv nA hw

theorem draft_resource_shape : draftRead.resource =
    [(ResKey.toffoli, .lit 0),
     (.t, .app "tIdealRead" [.var "wExp", .var "nA", .var "m"]),
     (.clifford, .app "cliffIdealRead" [.var "wExp", .var "nA", .var "m"]),
     (.rot, .app "rotIdealRead" [.var "wExp", .var "nA", .var "m"]),
     (.meas, .lit 0), (.qubits, iqrLAD.add (.var "wExp"))] := rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.HoareIQFTReadResources.loop_wire_count

end FormalRV.Audit.GidneyEkera2021.HoareIQFTReadResources
