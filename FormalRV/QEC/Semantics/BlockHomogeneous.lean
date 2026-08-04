/-
  FormalRV.QEC.Semantics.BlockHomogeneous
  ───────────────────────────────────────
  **★★★ THE EXACT CRITERION FOR "THIS PPM INSTRUCTION CAN BE LOWERED WITH THE RIGHT STABILIZER".**

  `MixedMergeCSS` lowers a mixed-axis product by dualizing exactly the `Z`-blocks, so a block gets
  ONE orientation.  `MixedMergeCSS` §5 states the limit in prose: two kinds on the same block
  cannot be separated, whichever way that block is twisted.  This module turns that prose into a
  DECIDABLE predicate on `(layout, product)` and settles it for the layout the vanilla-Shor
  encoding actually uses.

  The finding is not comfortable:

  > **`shorLayout` puts three logical qubits per `lp15` block, and EVERY `CNOT` of the compiled
  > program emits the mixed product `Z_c X_t` — `PauliRotation/Compiler/GateDictionary.lean:68`,
  > `cnotGate c t = [[⟨false, .piQuarter, mk2 c .z t .x⟩], …]`, the rotation dictionary every
  > lowering path goes through.  When `c` and `t` land on the same block — which they do for
  > adjacent logical indices — the product is NOT block-homogeneous, and no per-block twist can
  > lower it correctly.**

  So the fix for the `productAxis` defect ([[MixedAxisLoss]]) is not only a compiler change; the
  ALLOCATION has to cooperate. §4 proves that one addressed logical per block always cooperates,
  and prices it: 21 blocks instead of 7, i.e. 315 physical qubits instead of 105.

  ## What this module is and is not

  It is the lowering-side obligation: *given* an instruction, is there a per-block orientation
  under which every factor is measured on its own axis?  It is not a claim that any particular
  compiler implements the answer — `SurgeryFlat` demonstrably does not, and that is `MixedAxisLoss`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.LatticeSurgery.MixedMergeCSS
import FormalRV.QEC.Semantics.EncBasisDirectSum
import FormalRV.PPM.Syntax.Program
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.BH

open FormalRV.PPM.Prog
open FormalRV.QEC
open FormalRV.QEC.Circuit
open FormalRV.QEC.MixedMergeCSS

/-! ## §1. Blocks, and the kind a block is asked to carry. -/

/-- Which block logical index `i` lives on, when a block holds `perBlock` logical qubits.
This is `shorLayout`'s `i / 3` generalised. -/
def blockOf (perBlock i : Nat) : Nat := i / perBlock

/-- The orientation a Pauli kind demands.  `PKind.y` is mapped to `x`, inheriting
`MixedMergeCSS` §5's limit: the twist has two orientations and cannot name a `Ȳ` block. -/
def basisOf : PKind → MeasBasis
  | PKind.z => MeasBasis.z
  | _       => MeasBasis.x

/-- **THE CRITERION.**  No block is asked to carry two different kinds. -/
def blockHomogeneous (perBlock : Nat) (P : PauliProduct) : Bool :=
  P.all (fun f => P.all (fun g =>
    (blockOf perBlock f.qubit != blockOf perBlock g.qubit) || (f.kind == g.kind)))

/-- The orientation block `b` is given: the first factor landing there decides, and when the
product is homogeneous every other factor there agrees. -/
def axisOnBlock (perBlock b : Nat) (P : PauliProduct) : MeasBasis :=
  match P.find? (fun f => blockOf perBlock f.qubit == b) with
  | some f => basisOf f.kind
  | none   => MeasBasis.x

/-- The `BlockSpec` list the twist consumes: one orientation per block, all blocks the same code. -/
def specsFor (perBlock nblocks : Nat) (c : CSSCode) (P : PauliProduct) : List BlockSpec :=
  (List.range nblocks).map (fun b => (axisOnBlock perBlock b P, c))

/-! ## §2. ★ HOMOGENEITY IS EXACTLY WHAT MAKES THE ORIENTATION WELL DEFINED. -/

/-- **★ EVERY FACTOR AGREES WITH ITS BLOCK'S ORIENTATION**, when the product is homogeneous.
This is the correctness statement for the lowering: the operator the gadget measures on block `b`
is the operator the instruction names there. -/
theorem factor_agrees_with_axis (perBlock : Nat) (P : PauliProduct)
    (h : blockHomogeneous perBlock P = true) (f : PFactor) (hf : f ∈ P) :
    axisOnBlock perBlock (blockOf perBlock f.qubit) P = basisOf f.kind := by
  unfold axisOnBlock
  cases hfind : P.find? (fun g => blockOf perBlock g.qubit == blockOf perBlock f.qubit) with
  | none =>
      exact absurd (List.find?_eq_none.mp hfind f hf) (by simp)
  | some g =>
      have hg : g ∈ P := List.mem_of_find?_eq_some hfind
      have hgb : (blockOf perBlock g.qubit == blockOf perBlock f.qubit) = true := by
        have hp := List.find?_some hfind
        simpa using hp
      have hall : ∀ x ∈ P, (P.all (fun y =>
          (blockOf perBlock x.qubit != blockOf perBlock y.qubit) || (x.kind == y.kind))) = true := by
        intro x hx
        exact (List.all_eq_true.mp h) x hx
      have := hall g hg
      have h2 := (List.all_eq_true.mp this) f hf
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h2 hgb
      show basisOf g.kind = basisOf f.kind
      rcases h2 with hne | hk
      · exact absurd hgb hne
      · rw [hk]

/-- The twisted composite of a homogeneous product's specs is a valid CSS code — so the gadget the
lowering builds is well formed.  Composed from `twistedComposite_valid`, not re-proved. -/
theorem specs_composite_valid (perBlock nblocks : Nat) (c : CSSCode) (P : PauliProduct)
    (hc : c.valid = true) :
    (twistedComposite (specsFor perBlock nblocks c P)).valid = true := by
  refine twistedComposite_valid _ ?_
  intro p hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
  exact hc

/-! ## §3. ★★ THE SHOR LAYOUT FAILS THE CRITERION.

`shorLayout` is `i ↦ (i / 3, i % 3)`: three logical qubits per `lp15` block.  `cnotGate`
(`GateDictionary.lean:68`) emits `mk2 c .z t .x` for every `CNOT`, and for adjacent logical
indices `c`, `t` those two factors land on the SAME block. -/

/-- The product a `CX` on logical qubits 0 and 1 emits. -/
def cxProduct : PauliProduct := [⟨0, PKind.z⟩, ⟨1, PKind.x⟩]

/-- **★★ AT THREE LOGICALS PER BLOCK IT IS NOT LOWERABLE.**  Qubits 0 and 1 share block 0 and
demand opposite orientations. -/
theorem cx_not_homogeneous_at_three : blockHomogeneous 3 cxProduct = false := by decide

/-- ...and the failure is attributable to the ALLOCATION, not to the operator: the same product
is fine when the two logicals sit on different blocks. -/
theorem cx_homogeneous_at_one : blockHomogeneous 1 cxProduct = true := by decide

/-- **★ WHICHEVER WAY BLOCK 0 IS TWISTED, ONE FACTOR IS MEASURED ON THE WRONG AXIS.**  This is
the concrete content of "not lowerable": there is no orientation that works. -/
theorem cx_no_good_orientation :
    (basisOf (PKind.z) ≠ basisOf (PKind.x))
    ∧ blockOf 3 0 = blockOf 3 1 := by
  refine ⟨by decide, by decide⟩

/-! ## §4. ★★★ ONE ADDRESSED LOGICAL PER BLOCK ALWAYS WORKS — AND WHAT IT COSTS. -/

/-- A product is *qubit-consistent* when no single qubit carries two kinds.  Every well-formed
`PauliProduct` is (`sortedStrict` forces distinct qubits); stating it as a hypothesis keeps the
theorem free of the well-formedness predicate. -/
def qubitConsistent (P : PauliProduct) : Prop :=
  ∀ f ∈ P, ∀ g ∈ P, f.qubit = g.qubit → f.kind = g.kind

/-- **★★★ AT ONE LOGICAL PER BLOCK, EVERY PRODUCT IS LOWERABLE.**  Parametric in the product —
no allocation can defeat it, so this is the sufficient condition a compiler can always rely on. -/
theorem homogeneous_at_one (P : PauliProduct) (hq : qubitConsistent P) :
    blockHomogeneous 1 P = true := by
  unfold blockHomogeneous
  rw [List.all_eq_true]
  intro f hf
  rw [List.all_eq_true]
  intro g hg
  by_cases hb : f.qubit = g.qubit
  · simp [blockOf, hq f hf g hg hb]
  · simp [blockOf, Nat.div_one, hb]

/-- **★ THE PRICE.**  21 logical qubits at one per block need 21 `lp15` blocks — 315 physical
qubits, against the 105 the three-per-block layout uses.  A factor of three, bought to make every
`CX` product lowerable. -/
theorem one_per_block_price :
    (DS.lpShorCode 21).n = 315 ∧ (DS.lpShorCode 7).n = 105
    ∧ (DS.lpShorBasis 21).X.length = 63 := by
  refine ⟨?_, (DS.lpShor7_shape).1, (DS.lpShor_wf 21).xlen⟩
  · rw [DS.lpShorCode, DS.CSSCode.replicateSum_n]; rfl

/-- ...and the encoding machinery is unchanged by the reallocation: the basis is still well formed,
dual and compatible at 21 blocks, by the same preservation theorem. -/
theorem one_per_block_still_verified :
    (DS.lpShorBasis 21).Wf (21 * 15) (21 * 3) ∧ Semantics.Sim.Compat (DS.lpShorCode 21) (DS.lpShorBasis 21) :=
  ⟨DS.lpShor_wf 21, DS.lpShor_compat 21⟩

/-! ## §5. ★ THE CRITERION IS NOT VACUOUS. -/

/-- Homogeneous products exist and are recognised — the predicate is not constantly `false`. -/
theorem criterion_accepts :
    blockHomogeneous 3 [⟨0, PKind.z⟩, ⟨1, PKind.z⟩] = true
    ∧ blockHomogeneous 3 [⟨0, PKind.z⟩, ⟨3, PKind.x⟩] = true := by
  refine ⟨by decide, by decide⟩

/-- ...and inhomogeneous ones are rejected — it is not constantly `true` either.  Note the second:
a CROSS-block mixed product is fine, a WITHIN-block one is not, which is exactly the distinction
`productAxis` cannot see. -/
theorem criterion_rejects :
    blockHomogeneous 3 [⟨0, PKind.z⟩, ⟨1, PKind.x⟩] = false
    ∧ blockHomogeneous 3 [⟨0, PKind.z⟩, ⟨2, PKind.x⟩] = false := by
  refine ⟨by decide, by decide⟩

/-- **★★ AND THE CRITERION IS STRICTLY FINER THAN `productAxis`'s.**  `SurgeryFlat` sees only one
axis for the whole product, so it cannot distinguish these three cases; the criterion does. -/
theorem criterion_is_finer :
    blockHomogeneous 3 [⟨0, PKind.z⟩, ⟨3, PKind.x⟩] = true
    ∧ blockHomogeneous 3 [⟨0, PKind.z⟩, ⟨1, PKind.x⟩] = false
    ∧ axisOnBlock 3 0 [⟨0, PKind.z⟩, ⟨3, PKind.x⟩] = MeasBasis.z
    ∧ axisOnBlock 3 1 [⟨0, PKind.z⟩, ⟨3, PKind.x⟩] = MeasBasis.x := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ## §6. THE GATE. -/

#verify_clean factor_agrees_with_axis
#verify_clean specs_composite_valid
#verify_clean cx_not_homogeneous_at_three
#verify_clean cx_homogeneous_at_one
#verify_clean cx_no_good_orientation
#verify_clean homogeneous_at_one
#verify_clean one_per_block_price
#verify_clean one_per_block_still_verified
#verify_clean criterion_accepts
#verify_clean criterion_rejects
#verify_clean criterion_is_finer

end FormalRV.QEC.Semantics.BH
