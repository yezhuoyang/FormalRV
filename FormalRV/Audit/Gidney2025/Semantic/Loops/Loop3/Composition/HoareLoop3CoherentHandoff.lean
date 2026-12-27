import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Composition.HoareLoop3A2InnerHandoff
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.State.HoareLoop3A2WriterAction
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Locality.HoareLoop3A2BasisLabels
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.A2.Lowering.HoareLoop3A2Channel

/-!
# Next coherent caller's cell facts from the conditional output writer

The actual conditional output writer supplies the next coherent caller's cell facts. The argument reads the
source writer and retains its spectator bits; it uses no channel row. The main theorem `next_inner` shows that
every basis label of the selected source output admits the next iteration's input; `writer_outside` and
`source_outside` are the spectator facts it uses.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3CoherentHandoff

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.SeqBasisWriter
open HoareLoop3State
open HoareLoop3A2Frame (Outside)
open HoareLoop3StepWriters (common common_mem)
open HoareLoop3StepValue (resultExpr)
open HoareLoop3A2PostFamily (output)
open HoareLoop3Layout (Layout values)
open HoareLoop3InnerState (inner window stable future)
open HoareLoop3A2InnerHandoff
open ResourceProof (gDefs)

theorem outside_cells (v : String → Nat) (q : Nat) (ho : Outside v q)
    (x y ad b : Nat) (p : Nat × Bool) (hp : p ∈ state v false x y ad b) :
    q ≠ p.1 := by
  simp only [state, data, HoareModAddBackPlacement.output, HoareModAddBackPlacement.data,
    HoareAddNoCarry.dataCellsAt, HoareAddNoCarry.dataCells, HoareAddNoCarry.rail,
    rider, registers, controls, address, products, HoareLoop1CopyCells.wordCells,
    zeroBandCells, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.map_append, List.map_map, Function.comp_def, List.not_mem_nil, or_false,
    Bool.false_eq_true, ite_false, Nat.one_mul] at hp
  rcases hp with (rfl | ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)) |
    (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
  · have hh := ho.helper; dsimp; unfold ModAddBackRow.flagW; omega
  · have hh := ho.helper; dsimp; omega
  · have hh := ho.helper; dsimp; omega
  · have hh := ho.helper; dsimp; omega
  · exact ho.high i hi
  · exact ho.low i hi
  · exact ho.address i hi
  · exact ho.product i hi

theorem common_not_mem (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (e : SExpr) (q : Nat) (ho : Outside v q) :
    q ∉ Writer.wires gDefs F c (common e) := by
  change q ∉ Writer.wires gDefs F c (common (.var "b"))
  rw [← writerCells_map_fst gDefs F c (common (.var "b")) rfl]
  intro hq
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hq
  exact outside_cells v q ho _ _ _ _ p
    ((common_mem F c v hv (.var "b") (v "b")
      (valN_var _ _ _ _ _ (hv "b")) p).mp hp) he.symm

theorem writer_outside (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (f : Nat → Bool)
    (hz : v "z" = bitWord f (v "dim")) (q : Nat) (hq : q < v "dim")
    (ho : Outside v q) :
    basisOf gDefs F c output (fun _ ↦ false) q = f q := by
  rw [HoareLoop3A2PostWriter.source_shape]
  change writeBits (Band.wires gDefs F c (.one .q (.var "rslot")))
    (toN (SExpr.evalF gDefs F c (.var "m"))) _ q = f q
  rw [wires_one_q _ _ _ _ _ (valN_var _ _ _ _ _ (hv "rslot")),
    HoareConstAddCoherent.writeBits_one_ite, ite_eq_right ho.slot,
    HoareLoop3A2PostWriter.prepend_basis,
    HoareLoop3A2WriterAction.basis_off F c (common resultExpr) rfl _ q
      (common_not_mem F c v hv resultExpr q ho),
    HoareLoop3A2WriterAction.spectator_value F c v hv q hq (by
      have hh := ho.records; omega), hz, testBit_bitWord f (v "dim") q hq]

def sourceValues (v : String → Nat) (j k : Nat) (f : Nat → Bool) (x r b m : Nat) :=
  HoareLoop3A2Contexts.values (HoareModAddBackDelta.values (values v j k) m)
    (bitWord f (v "dim"), 0, window (v "w3") j x, window (v "w3") k r, b)

theorem source_layout (v : String → Nat) (j k : Nat) (f : Nat → Bool) (x r b m : Nat)
    (h : HoareLoop3LookupContract.StepLayout (values v j k)) :
    HoareLoop3LookupContract.StepLayout (sourceValues v j k f x r b m) := by
  rcases h with ⟨⟨⟨hw, hsep, hfit⟩, hwork, hrec, hslot⟩, hk, hd, ha, hp, hx, hy⟩
  exact ⟨⟨⟨hw, hsep, hfit⟩, hwork, hrec, hslot⟩, hk, hd, ha, hp, hx, hy⟩

theorem source_outside (v : String → Nat) (j k : Nat) (f : Nat → Bool) (x r b m q : Nat)
    (h : Outside (values v j k) q) : Outside (sourceValues v j k f x r b m) q := by
  rcases h with ⟨hh, hx, hy, ha, hp, hr, hs⟩
  exact ⟨hh, hx, hy, ha, hp, hr, hs⟩

/-- Every basis label of the selected source output admits the next iteration's input. -/
theorem next_inner (F : Nat) (c : Ctx) (v : String → Nat) (h : Layout v)
    (j k x r b z m : Nat) (f : Nat → Bool)
    (hj0 : 2 ≤ j) (hj : j < v "W3a") (hk : k < v "W3b")
    (hr : r < 2 ^ (v "ell" + 1)) (hs : HoareLoop3LookupContract.StepLayout (values v j k))
    (hv : ∀ s, c.lookupVar s = (sourceValues v j k f x r b m s : ℂ))
    (hz : SExpr.evalF gDefs F c resultExpr = (z : ℂ))
    (hf : ∀ p ∈ inner v j k x r b, f p.1 = p.2) :
    ∀ p ∈ inner v j (k + 1) x r z,
      basisOf gDefs F c output (fun _ ↦ false) p.1 = p.2 := by
  have hdata := HoareLoop3A2BasisLabels.output_meets F c
    (sourceValues v j k f x r b m) hv (source_layout v j k f x r b m hs) z hz
  have hkeep (p : Nat × Bool) (hp : p ∈ kept v j k x r) :
      basisOf gDefs F c output (fun _ ↦ false) p.1 = p.2 := by
    rw [writer_outside F c (sourceValues v j k f x r b m) hv f rfl p.1
      (HoareLoop3InnerState.stable_fit v h x r p (List.mem_filter.mp hp).1)
      (source_outside v j k f x r b m p.1 (kept_outside v h j k x r hj0 hj hk p hp))]
    exact hf p (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mp hp).1))
  have hfuture (p : Nat × Bool) (hp : p ∈ future v j (k + 1)) :
      basisOf gDefs F c output (fun _ ↦ false) p.1 = p.2 := by
    rw [writer_outside F c (sourceValues v j k f x r b m) hv f rfl p.1
      (HoareLoop3InnerHandoff.future_fit v h j (k + 1) p hp)
      (source_outside v j k f x r b m p.1 (future_outside v h j k hj0 hj hk hs p hp))]
    exact hf p (List.mem_append_right _ (future_next v j k p hp))
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases stable_partition v h j k x r hj hk hr p hp with hp | hp
      · exact hdata p (List.mem_append_right _ (List.mem_append_left _ hp))
      · exact hkeep p hp
    · exact hdata p (List.mem_append_left _ hp)
  · exact hfuture p hp

#verify_clean outside_cells
#verify_clean common_not_mem
#verify_clean writer_outside
#verify_clean source_layout
#verify_clean source_outside
#verify_clean next_inner

end FormalRV.Audit.Gidney2025.HoareLoop3CoherentHandoff
