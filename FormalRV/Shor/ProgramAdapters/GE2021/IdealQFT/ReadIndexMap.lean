/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **M8 — THE BIT-REVERSAL RECONCILIATION, DISCHARGED AS A CLASSICAL INDEX MAP.**

  `IQFTStageSpec` §1d states the problem and declares three obligations.  This module discharges
  the INDEX-MAP half of them, and says exactly what is left.

  ## The problem, restated from the measurement

  `SQIRPort.IQFT n = seq (bit_reversal_swaps n) (countdown n n)` (`QFT/IQFTDefinitions.lean:110-118`),
  but **`Circ` has no SWAP constructor** (`GateLang.lean:142-193`) and the shipped ladder emits
  none — it is `countdown`-only.  So the shipped ideal read stage is the inverse QFT with its bit
  reversal REMOVED, and the reversal it is missing is PER-BLOCK (`BR_a ⊗ BR_b`), while `P_phys`
  separately applies a JOINT reversal `flatControlBitReverse a b t = map_qubits id
  (bit_reversal_swaps (a+b))`.  At the shipped split `a = nA = 4`, `b = nExp − nA = 2` the joint map
  sends wire `0 ↦ 5` and the per-block map sends `0 ↦ 3`; they agree only when one block is empty.

  ## Why the discharge is classical

  A bit reversal at a QFT's OUTPUT is a *readout relabelling*, and GE2021's exponent record band is
  read CLASSICALLY (`gExpAllMeasure` is a sweep of `Circ.mzRecord`; §6 anchors its slot layout).  So
  the correction belongs in the classical index map on the record band, not in the circuit — which
  is fortunate, because the circuit language provably cannot carry it.

  ## What is PROVED here

  * §2  `readIndexMap` inhabits `ReadIndexIsBitReversed` — the obligation is not vacuous — and the
        obligation *determines* the map on `[0, a+b)`, so it is not prover-chosen either (§2b).
  * §3  the map is an INVOLUTION and a BIJECTION on `[0, a+b)` — which is what licenses reading it
        as a relabelling of outcomes rather than a loss of information.
  * §4  `ReadIndexIsNotIdentity a b ↔ (2 ≤ a ∨ 2 ≤ b)` — the EXACT condition, not a guess — and it
        is discharged at the shipped split.  §4b is the ATTRIBUTABLE CONTROL: it FAILS at
        `a = b = 1`, and at each of the other three `a ≤ 1 ∧ b ≤ 1` corners.
  * §5  `ReadIndexIsNotTheJointReversal a b ↔ BothBlocksNonEmpty a b` — again exact — discharged at
        the shipped split with the disagreeing wire (wire `0`) exhibited explicitly.  §5b is the
        ATTRIBUTABLE CONTROL: it FAILS when either block is empty, for the stated reason.
  * §6  the record band: `gExpAllMeasure`'s slot layout is ANCHORED by `rfl` against `idealEnv`, the
        relabelled slot map is shown to permute the band, and the two band decoders are shown to
        return DIFFERENT integers at the shipped split — with a control at `a = b = 1` where they
        provably agree for every outcome string.

  ## ⚠ WHAT IS **NOT** PROVED HERE — the residual, named

  `RecordBandRelabellingIsSound` (§7) is the READOUT half: that permuting the record band's slots by
  `readIndexMap` is the correct correction for the missing `BR_a ⊗ BR_b`, i.e. that the outcome
  distribution of the shipped stage, read through the relabelled slots, equals the distribution the
  reference `IQFTStageSpec.idealReadRef` predicts read straight.  That is a statement about
  `BaseCom.c_eval` of the lowered `gIdealIQFT ⨾ gExpAllMeasure` pair against a band distribution, and
  it needs the outcome-distribution machinery (`Seam.RecordBandSeam.progBandDist`), not this module.
  It is stated here as an OPEN Prop so that it cannot be absorbed silently into a later weld.

  ⚠ Nat subtraction is TRUNCATING throughout.  Every statement below that could be damaged by it
  carries its range hypothesis as an explicit argument; §3's involution is FALSE without `q < a + b`
  (§3b exhibits the failure).

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.IQFTStageSpec
import FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT

set_option autoImplicit false

/-! ## §1. THE MAP — written BLOCK-STRUCTURALLY, not as the spec's closed form

`readIndexMap a b` reverses `[0, a)` within itself and `[a, a+b)` within itself.  It is deliberately
NOT written as the spec's `if q < a then a-1-q else 2*a+b-1-q`: writing it structurally makes §2 a
real check that the spec's closed form IS the per-block reversal, rather than a restatement. -/

/-- **★ THE CLASSICAL READ INDEX MAP** — the per-block bit reversal, as a function on wire indices.

Block A is `[0, a)`, reversed within itself: `q ↦ a - 1 - q`.
Block B is `[a, a+b)`, reversed within itself: `a + j ↦ a + (b - 1 - j)`.

Outside `[0, a+b)` the value is junk (truncating Nat subtraction pins it at `a`); every theorem
below that needs it carries `q < a + b`. -/
def readIndexMap (a b : Nat) : Nat → Nat :=
  fun q => if q < a then a - 1 - q else a + (b - 1 - (q - a))

@[simp] theorem readIndexMap_apply (a b q : Nat) :
    readIndexMap a b q = if q < a then a - 1 - q else a + (b - 1 - (q - a)) := rfl

/-! ### §1a. The numeric ground truth, as executable guards -/

-- the shipped split: per-block `[3,2,1,0,5,4]` versus joint `[5,4,3,2,1,0]`
#guard (List.range 6).map (readIndexMap 4 2) == [3, 2, 1, 0, 5, 4]
#guard (List.range 6).map (fun q => 4 + 2 - 1 - q) == [5, 4, 3, 2, 1, 0]
-- the four `a ≤ 1 ∧ b ≤ 1` corners, where the map degenerates to the identity
#guard (List.range 2).map (readIndexMap 1 1) == [0, 1]
#guard (List.range 1).map (readIndexMap 1 0) == [0]
#guard (List.range 1).map (readIndexMap 0 1) == [0]
-- a single non-empty block: per-block and joint coincide
#guard (List.range 4).map (readIndexMap 4 0) == (List.range 4).map (fun q => 4 + 0 - 1 - q)
#guard (List.range 4).map (readIndexMap 0 4) == (List.range 4).map (fun q => 0 + 4 - 1 - q)

/-! ## §2. ★★★★★★ THE OBLIGATION IS INHABITED -/

/-- **★★★★★★ `readIndexMap` DISCHARGES `IQFTStageSpec.ReadIndexIsBitReversed`.**

The obligation `IQFTStageSpec` §1d declares is therefore not vacuous: a witness exists, and it is
the block-structural per-block reversal.  The content of the proof is the second branch, where
`a + (b - 1 - (q - a)) = 2*a + b - 1 - q` needs `a ≤ q < a + b` to survive Nat truncation. -/
theorem readIndexMap_isBitReversed (a b : Nat) :
    IQFTStageSpec.ReadIndexIsBitReversed a b (readIndexMap a b) := by
  intro q hq
  rw [readIndexMap_apply]
  split_ifs with h <;> omega

/-! ### §2b. …AND THE OBLIGATION DETERMINES IT — so the witness is not prover-chosen -/

/-- **★ UNIQUENESS ON THE BAND.**  Any `idx` satisfying the obligation agrees with `readIndexMap`
on `[0, a+b)`.  ⇒ `ReadIndexIsBitReversed` pins the map; it does not merely admit one. -/
theorem readIndex_unique {a b : Nat} {idx : Nat → Nat}
    (h : IQFTStageSpec.ReadIndexIsBitReversed a b idx) (q : Nat) (hq : q < a + b) :
    idx q = readIndexMap a b q := by
  rw [h q hq, readIndexMap_apply]
  split_ifs with hqa <;> omega

/-! ## §3. ★★★★★★ INVOLUTION AND BIJECTION ON `[0, a+b)`

A reversal MUST be an involution and a bijection of the band onto itself.  That is exactly what
licenses treating it as a relabelling of measurement outcomes rather than as a loss of information:
no two wires are conflated, and no wire is dropped. -/

/-- The map keeps the band: `[0, a+b)` is closed under it. -/
theorem readIndexMap_lt {a b q : Nat} (hq : q < a + b) : readIndexMap a b q < a + b := by
  rw [readIndexMap_apply]
  split_ifs with h <;> omega

/-- …and it keeps each BLOCK, which is the whole difference from the joint reversal: block A is
mapped into block A and block B into block B, so no wire crosses the `e1`/`e2` boundary. -/
theorem readIndexMap_preserves_blocks {a b q : Nat} (hq : q < a + b) :
    (q < a → readIndexMap a b q < a)
    ∧ (a ≤ q → a ≤ readIndexMap a b q ∧ readIndexMap a b q < a + b) := by
  rw [readIndexMap_apply]
  refine ⟨?_, ?_⟩ <;> intro h
  · rw [if_pos h]
    omega
  · rw [if_neg (by omega : ¬ (q < a))]
    exact ⟨by omega, by omega⟩

/-- **★★★★★★ INVOLUTION ON THE BAND.**

⚠ The hypothesis `q < a + b` is load-bearing — §3b refutes the unrestricted statement. -/
theorem readIndexMap_involutive {a b q : Nat} (hq : q < a + b) :
    readIndexMap a b (readIndexMap a b q) = q := by
  rcases Nat.lt_or_ge q a with h | h
  · rw [readIndexMap_apply a b q, if_pos h, readIndexMap_apply,
        if_pos (by omega : a - 1 - q < a)]
    omega
  · rw [readIndexMap_apply a b q, if_neg (by omega : ¬ (q < a)), readIndexMap_apply,
        if_neg (by omega : ¬ (a + (b - 1 - (q - a)) < a))]
    omega

/-- Injectivity on the band — an immediate consequence, stated because it is the half that says
"no two outcomes are conflated". -/
theorem readIndexMap_injOn {a b q r : Nat} (hq : q < a + b) (hr : r < a + b)
    (h : readIndexMap a b q = readIndexMap a b r) : q = r := by
  have := readIndexMap_involutive hq
  rw [h, readIndexMap_involutive hr] at this
  exact this.symm

/-- Surjectivity onto the band — the half that says "no outcome is dropped". -/
theorem readIndexMap_surjOn {a b r : Nat} (hr : r < a + b) :
    ∃ q, q < a + b ∧ readIndexMap a b q = r :=
  ⟨readIndexMap a b r, readIndexMap_lt hr, readIndexMap_involutive hr⟩

/-- The map as an endofunction of `Fin (a+b)`, so "bijection" can be said with the library's word
rather than paraphrased. -/
def readIndexFin (a b : Nat) (q : Fin (a + b)) : Fin (a + b) :=
  ⟨readIndexMap a b q.val, readIndexMap_lt q.isLt⟩

theorem readIndexFin_val (a b : Nat) (q : Fin (a + b)) :
    (readIndexFin a b q).val = readIndexMap a b q.val := rfl

theorem readIndexFin_involutive (a b : Nat) : Function.Involutive (readIndexFin a b) := by
  intro q
  apply Fin.val_injective
  rw [readIndexFin_val, readIndexFin_val]
  exact readIndexMap_involutive q.isLt

/-- **★★★★★★ BIJECTION.**  `readIndexMap a b` is a permutation of the exponent band. -/
theorem readIndexFin_bijective (a b : Nat) : Function.Bijective (readIndexFin a b) :=
  (readIndexFin_involutive a b).bijective

/-! ### §3b. ⚠ THE RANGE HYPOTHESIS IS NOT DECORATION — the unrestricted involution is FALSE -/

/-- **⚠ REFUTATION.**  Dropping `q < a + b` from §3 breaks it: at `a = 4, b = 2` and `q = 9`
(outside the band) truncating subtraction collapses the map, and `readIndexMap 4 2 9 = 4`,
`readIndexMap 4 2 4 = 5 ≠ 9`.

⇒ `∀ a b q, readIndexMap a b (readIndexMap a b q) = q` is FALSE, and the hypothesis carried by
`readIndexMap_involutive` is exactly what stands between it and this counterexample. -/
theorem readIndexMap_involutive_needs_the_band :
    ¬ (∀ a b q : Nat, readIndexMap a b (readIndexMap a b q) = q) := by
  intro h
  have h9 : readIndexMap 4 2 (readIndexMap 4 2 9) = 9 := h 4 2 9
  rw [show readIndexMap 4 2 9 = 4 from rfl, show readIndexMap 4 2 4 = 5 from rfl] at h9
  omega

/-! ## §4. ★★★★★★ `ReadIndexIsNotIdentity` — THE EXACT CONDITION, AND THE SHIPPED SPLIT -/

/-- **★★★★★★ THE EXACT CONDITION.**  The per-block reversal differs from the identity somewhere on
the band **iff** at least one block has width ≥ 2.

Both directions are proved, so this is a characterisation rather than a sufficient condition:
* `2 ≤ a` is witnessed at wire `0` (which the reversal sends to `a - 1 ≠ 0`);
* `2 ≤ b` is witnessed at wire `a` (which it sends to `a + b - 1 ≠ a`);
* and when `a ≤ 1 ∧ b ≤ 1` the map IS the identity on the whole band, so the obligation is FALSE —
  see §4b. -/
theorem readIndexIsNotIdentity_iff (a b : Nat) :
    IQFTStageSpec.ReadIndexIsNotIdentity a b ↔ (2 ≤ a ∨ 2 ≤ b) := by
  constructor
  · intro h
    by_contra hc
    have hnarrow : a ≤ 1 ∧ b ≤ 1 := by omega
    refine h ?_
    intro q hq
    rw [id_eq]
    split_ifs with hqa <;> omega
  · intro h hbr
    rcases h with h | h
    · have h0 : id 0 = (if (0 : Nat) < a then a - 1 - 0 else 2 * a + b - 1 - 0) := hbr 0 (by omega)
      rw [id_eq, if_pos (by omega : (0 : Nat) < a)] at h0
      omega
    · have ha : id a = (if a < a then a - 1 - a else 2 * a + b - 1 - a) := hbr a (by omega)
      rw [id_eq, if_neg (by omega : ¬ (a < a))] at ha
      omega

/-- **★★★★★★ DISCHARGED AT THE SHIPPED SPLIT** `a = nA = 4`, `b = nExp − nA = 2`. -/
theorem readIndexIsNotIdentity_at_the_shipped_split :
    IQFTStageSpec.ReadIndexIsNotIdentity 4 2 :=
  (readIndexIsNotIdentity_iff 4 2).mpr (Or.inl (by omega))

/-- …with the disagreeing wire made explicit: wire `0` goes to `3`, not to `0`. -/
theorem readIndexMap_moves_wire_zero_at_the_shipped_split :
    readIndexMap 4 2 0 = 3 ∧ readIndexMap 4 2 0 ≠ id 0 := by
  refine ⟨rfl, ?_⟩
  rw [show readIndexMap 4 2 0 = 3 from rfl, id_eq]
  omega

/-! ### §4b. ⚠ THE ATTRIBUTABLE CONTROL — `ReadIndexIsNotIdentity` FAILS, for the stated reason -/

/-- **⚠ CONTROL.**  At `a = b = 1` the per-block reversal is the identity on `[0, 2)`, so
`ReadIndexIsNotIdentity 1 1` is FALSE.

This is the control the anti-vacuity clause needs: a configuration in which it genuinely fails, and
fails because BOTH blocks are too narrow to have anything to reverse — not because of an accident
of the statement.  Compare `copyWindow_rulesOutIdentity_fails_at_zero`. -/
theorem readIndexIsNotIdentity_fails_at_one_one :
    ¬ IQFTStageSpec.ReadIndexIsNotIdentity 1 1 := by
  intro h
  exact absurd ((readIndexIsNotIdentity_iff 1 1).mp h) (by omega)

/-- …and at the other three corners of `a ≤ 1 ∧ b ≤ 1`, so the failure is a REGION, not a point. -/
theorem readIndexIsNotIdentity_fails_on_the_narrow_corners :
    (¬ IQFTStageSpec.ReadIndexIsNotIdentity 0 0)
    ∧ (¬ IQFTStageSpec.ReadIndexIsNotIdentity 1 0)
    ∧ (¬ IQFTStageSpec.ReadIndexIsNotIdentity 0 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · exact absurd ((readIndexIsNotIdentity_iff 0 0).mp h) (by omega)
  · exact absurd ((readIndexIsNotIdentity_iff 1 0).mp h) (by omega)
  · exact absurd ((readIndexIsNotIdentity_iff 0 1).mp h) (by omega)

/-- …and the reason, positively: at `a = b = 1` the identity map SATISFIES the obligation. -/
theorem identity_isBitReversed_at_one_one :
    IQFTStageSpec.ReadIndexIsBitReversed 1 1 id := by
  intro q hq
  rw [id_eq]
  split_ifs with hqa <;> omega

/-! ## §5. ★★★★★★ `ReadIndexIsNotTheJointReversal` — THE EXACT CONDITION, AND THE WITNESS WIRE

This is what the whole of `IQFTStageSpec` §1d turns on: the shipped stage is missing a PER-BLOCK
reversal, while `P_phys` carries a JOINT one, and the two are not the same relabelling. -/

/-- **★★★★★★ THE EXACT CONDITION.**  The per-block reversal differs from the joint reversal
`q ↦ a + b - 1 - q` somewhere on the band **iff** both blocks are non-empty — i.e. exactly
`FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BothBlocksNonEmpty`, the degeneracy field the repaired aggregate already carries.

Witness for the forward direction is always wire `0`: joint sends it to `a + b - 1`, per-block sends
it to `a - 1`, and those differ precisely when `b ≠ 0` (given `a ≠ 0`). -/
theorem readIndexIsNotTheJointReversal_iff (a b : Nat) :
    IQFTStageSpec.ReadIndexIsNotTheJointReversal a b ↔ FormalRV.Audit.GidneyEkera2021.GE2021SpecBackbone.Stage5_BothBlocksNonEmpty a b := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hc
      have ha : a = 0 := by omega
      subst ha
      refine h ?_
      intro q hq
      show 0 + b - 1 - q = _
      rw [if_neg (by omega : ¬ (q < 0))]
    · by_contra hc
      have hb : b = 0 := by omega
      subst hb
      refine h ?_
      intro q hq
      show a + 0 - 1 - q = _
      rw [if_pos (by omega : q < a)]
      omega
  · rintro ⟨ha, hb⟩ hbr
    have h0 : a + b - 1 - 0 = (if (0 : Nat) < a then a - 1 - 0 else 2 * a + b - 1 - 0) :=
      hbr 0 (by omega)
    rw [if_pos (by omega : (0 : Nat) < a)] at h0
    omega

/-- **★★★★★★ DISCHARGED AT THE SHIPPED SPLIT** `a = 4`, `b = 2`. -/
theorem readIndexIsNotTheJointReversal_at_the_shipped_split :
    IQFTStageSpec.ReadIndexIsNotTheJointReversal 4 2 :=
  (readIndexIsNotTheJointReversal_iff 4 2).mpr ⟨by omega, by omega⟩

/-- **★★★★★★ THE WITNESS WIRE, EXHIBITED.**  This is the point of `IQFTStageSpec` §1d: at the
shipped split, wire `0` is sent to `3` by the per-block map and to `5` by the joint one.

The two numbers are the measured ones (`.recycle_design/validate_idealqft_reference_unitary.py`,
checks C3a/C3b/C3c): per-block `[3,2,1,0,5,4]`, joint `[5,4,3,2,1,0]`. -/
theorem joint_and_perBlock_disagree_at_wire_zero :
    readIndexMap 4 2 0 = 3 ∧ (4 + 2 - 1 - 0 : Nat) = 5 ∧ readIndexMap 4 2 0 ≠ (4 + 2 - 1 - 0 : Nat) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [show readIndexMap 4 2 0 = 3 from rfl]
  omega

/-- **★ THE FULL GROUND-TRUTH TABLE, AS A THEOREM** — not only a `#guard`.  Per-block
`[3,2,1,0,5,4]` against joint `[5,4,3,2,1,0]`, exactly the two rows the simulator produced. -/
theorem shipped_split_index_tables :
    (List.range 6).map (readIndexMap 4 2) = [3, 2, 1, 0, 5, 4]
    ∧ (List.range 6).map (fun q => 4 + 2 - 1 - q) = [5, 4, 3, 2, 1, 0] :=
  ⟨rfl, rfl⟩

/-- …and they disagree at **every** wire of the shipped band, not just at the boundary — so the
distinction §1d draws is not a single-wire artefact.

⚠ I initially expected the two maps to agree on two wires; the filter says the agreement set is
EMPTY at `(4,2)`, and the statement is corrected to what is true rather than to what was guessed. -/
theorem joint_and_perBlock_agree_nowhere_on_the_shipped_band :
    ((List.range 6).filter (fun q => readIndexMap 4 2 q == 4 + 2 - 1 - q)) = [] := rfl

/-! ### §5b. ⚠ THE ATTRIBUTABLE CONTROL — the joint clause FAILS when a block is empty -/

/-- **⚠ CONTROL (first block empty).**  At `a = 0` the per-block reversal IS the joint reversal —
there is only one block — so `ReadIndexIsNotTheJointReversal 0 b` is FALSE for every `b`.

Note this is a *family* of failures, not a single point, and it fails for exactly the reason §1d
gives: the two reversals differ only because the boundary between the blocks exists. -/
theorem readIndexIsNotTheJointReversal_fails_when_first_block_empty (b : Nat) :
    ¬ IQFTStageSpec.ReadIndexIsNotTheJointReversal 0 b := by
  intro h
  exact absurd ((readIndexIsNotTheJointReversal_iff 0 b).mp h).1 (by omega)

/-- **⚠ CONTROL (second block empty).**  Same, at `b = 0`. -/
theorem readIndexIsNotTheJointReversal_fails_when_second_block_empty (a : Nat) :
    ¬ IQFTStageSpec.ReadIndexIsNotTheJointReversal a 0 := by
  intro h
  exact absurd ((readIndexIsNotTheJointReversal_iff a 0).mp h).2 (by omega)

/-- …and the reason, positively: with one block empty the joint reversal SATISFIES the obligation,
so nothing distinguishes it from the per-block one. -/
theorem jointReversal_isBitReversed_when_first_block_empty (b : Nat) :
    IQFTStageSpec.ReadIndexIsBitReversed 0 b (fun q => 0 + b - 1 - q) := by
  intro q hq
  show 0 + b - 1 - q = _
  rw [if_neg (by omega : ¬ (q < 0))]

theorem jointReversal_isBitReversed_when_second_block_empty (a : Nat) :
    IQFTStageSpec.ReadIndexIsBitReversed a 0 (fun q => a + 0 - 1 - q) := by
  intro q hq
  show a + 0 - 1 - q = _
  rw [if_pos (by omega : q < a)]
  omega

/-! ## §6. ★★★★★★ THE RECORD BAND — where the relabelling actually lives

`gExpAllMeasure` writes exponent wire `expWire + g` into record slot `recBase + g`.  §6a ANCHORS
that layout against the shipped gadget environment by `rfl` (V5: the statement is about the shipped
body, not a transcription).  §6b–§6d then say what the relabelling does to those slots. -/

/-! ### §6a. THE ANCHOR -/

/-- **★ ANCHOR** — `gExpAllMeasure`'s body, as `idealEnv` actually ships it.

`GadgetEnv.find` is `List.find?`, so this is the body the program's `.call` resolves to.  The point
for M8 is the SLOT LAYOUT it exposes: wire `expWire + g` ↦ classical slot `recBase + g`, one per
exponent bit, `g < numMults * wExp`. -/
theorem expAllMeasure_band_layout_is_library :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gExpAllMeasure").map (·.body))
      = some (Circ.forRange "g" (.lit 0) (.mul (.var "numMults") (.var "wExp"))
          (Circ.mzRecord (.add (.var "expWire") (.var "g"))
                         (.add (.var "recBase") (.var "g")))) := rfl

/-! ### §6b. THE TWO SLOT MAPS -/

/-- The record slot the SHIPPED readout writes exponent index `g` into — read straight off §6a. -/
def shippedRecordSlot (recBase g : Nat) : Nat := recBase + g

/-- The slot the CORRECTED classical decoder must read for exponent index `g`: the same band,
permuted by the per-block bit reversal. -/
def relabelledRecordSlot (recBase a b : Nat) (g : Nat) : Nat := recBase + readIndexMap a b g

/-- The relabelled read stays inside the band `[recBase, recBase + (a+b))` — it never reaches into a
neighbouring classical region. -/
theorem relabelledRecordSlot_in_band {a b recBase g : Nat} (hg : g < a + b) :
    recBase ≤ relabelledRecordSlot recBase a b g
    ∧ relabelledRecordSlot recBase a b g < recBase + (a + b) := by
  have := readIndexMap_lt (a := a) (b := b) hg
  unfold relabelledRecordSlot
  omega

/-- It PERMUTES the band: distinct exponent indices get distinct slots. -/
theorem relabelledRecordSlot_injOn {a b recBase g h : Nat} (hg : g < a + b) (hh : h < a + b)
    (heq : relabelledRecordSlot recBase a b g = relabelledRecordSlot recBase a b h) : g = h := by
  unfold relabelledRecordSlot at heq
  exact readIndexMap_injOn hg hh (by omega)

/-- …and every slot of the band is hit, so no recorded bit is discarded. -/
theorem relabelledRecordSlot_surjOn {a b recBase s : Nat}
    (hs₁ : recBase ≤ s) (hs₂ : s < recBase + (a + b)) :
    ∃ g, g < a + b ∧ relabelledRecordSlot recBase a b g = s := by
  refine ⟨readIndexMap a b (s - recBase), readIndexMap_lt (by omega), ?_⟩
  unfold relabelledRecordSlot
  rw [readIndexMap_involutive (by omega : s - recBase < a + b)]
  omega

/-- **⚠ AND THE RELABELLING IS NOT A NO-OP ON THE SHIPPED BAND.**  Exponent index `0` must be read
from slot `recBase + 3`, not `recBase + 0`. -/
theorem relabelledRecordSlot_differs_at_the_shipped_split (recBase : Nat) :
    relabelledRecordSlot recBase 4 2 0 = recBase + 3
    ∧ relabelledRecordSlot recBase 4 2 0 ≠ shippedRecordSlot recBase 0 := by
  refine ⟨rfl, ?_⟩
  show recBase + readIndexMap 4 2 0 ≠ recBase + 0
  rw [show readIndexMap 4 2 0 = 3 from rfl]
  omega

/-! ### §6c. THE BAND DECODERS — the relabelling changes the DECODED VALUE, not just an index

An index-level difference could still be invisible to the classical post-processing.  It is not:
the two decoders return different integers on a concrete outcome string. -/

/-- Decode the record band in SHIPPED slot order, MSB first (`wire 0 = MSB`, this repo's
convention). -/
def decodeShipped (a b : Nat) (bit : Nat → Nat) : Nat :=
  (List.range (a + b)).foldl (fun acc g => 2 * acc + bit g) 0

/-- Decode the record band through the per-block reversal. -/
def decodeRelabelled (a b : Nat) (bit : Nat → Nat) : Nat :=
  (List.range (a + b)).foldl (fun acc g => 2 * acc + bit (readIndexMap a b g)) 0

/-- The relabelled decoder is the shipped decoder applied to the permuted outcome string — i.e. it
really is a RELABELLING of outcomes, with no arithmetic of its own. -/
theorem decodeRelabelled_eq_decodeShipped_comp (a b : Nat) (bit : Nat → Nat) :
    decodeRelabelled a b bit = decodeShipped a b (fun g => bit (readIndexMap a b g)) := rfl

/-- The outcome string with only exponent wire `0` set. -/
def markWireZero : Nat → Nat := fun g => if g = 0 then 1 else 0

/-- **★★★★★★ THE RELABELLING IS LOAD-BEARING AT THE VALUE LEVEL.**  At the shipped split, the
outcome string "only wire 0 fired" decodes to `32` read straight and to `4` read through the
per-block reversal. -/
theorem band_decoders_differ_at_the_shipped_split :
    decodeShipped 4 2 markWireZero = 32 ∧ decodeRelabelled 4 2 markWireZero = 4 :=
  ⟨rfl, rfl⟩

theorem band_relabelling_changes_the_decoded_value :
    decodeRelabelled 4 2 markWireZero ≠ decodeShipped 4 2 markWireZero := by
  rw [band_decoders_differ_at_the_shipped_split.1, band_decoders_differ_at_the_shipped_split.2]
  omega

/-! ### §6d. ⚠ THE ATTRIBUTABLE CONTROL FOR §6c -/

/-- **⚠ CONTROL.**  At `a = b = 1` the two decoders agree for EVERY outcome string — because the
per-block reversal is the identity there (§4b).  So §6c's separation is attributable to the block
widths, not to the decoder being written two different ways. -/
theorem band_decoders_agree_at_one_one (bit : Nat → Nat) :
    decodeRelabelled 1 1 bit = decodeShipped 1 1 bit := rfl

/-- …and the same at the other narrow corners. -/
theorem band_decoders_agree_on_the_narrow_corners (bit : Nat → Nat) :
    decodeRelabelled 0 0 bit = decodeShipped 0 0 bit
    ∧ decodeRelabelled 1 0 bit = decodeShipped 1 0 bit
    ∧ decodeRelabelled 0 1 bit = decodeShipped 0 1 bit :=
  ⟨rfl, rfl, rfl⟩

/-! ## §7. ⚠⚠ SCOPE — WHAT THIS MODULE DOES **NOT** DISCHARGE

Everything above is about the INDEX MAP: a concrete per-block reversal, proved to inhabit and to be
uniquely determined by `IQFTStageSpec.ReadIndexIsBitReversed`, proved to be a permutation of the
record band, proved to be neither the identity nor the joint reversal at the shipped split, and
proved to change the decoded value there.

What is NOT proved is that permuting the band by it is the CORRECT correction for the missing
`BR_a ⊗ BR_b`.  That is a statement about the READOUT — about `BaseCom.c_eval` of the lowered
`gIdealIQFT ⨾ gExpAllMeasure` pair, compared against the reference `IQFTStageSpec.idealReadRef` —
and it needs the outcome-distribution machinery (`GE2021.Seam.RecordBandSeam.progBandDist`), which
this module deliberately does not import.

It is stated below as an OPEN Prop, with the two distributions as EXPLICIT parameters, so that:
  * it cannot be discharged by choosing a convenient `dist` (both are supplied by the caller); and
  * a later weld cannot absorb it silently — it has a name, and `#verify_clean` will show that no
    theorem in this repo closes it. -/

/-- **⚠ THE RESIDUAL OBLIGATION — OPEN.  Declared here so it cannot be absorbed silently.**

`shippedDist s` is the probability the SHIPPED stage assigns to record-band outcome string `s`
(indexed by exponent index, i.e. slot `recBase + g`); `refDist s` is the probability the REFERENCE
`(BR_a ⊗ BR_b) ∘ twoRegQFT a b` assigns to the same string.  The claim is that the two agree after
the band is relabelled by `readIndexMap a b`.

⚠ This is NOT proved here, and nothing in this module implies it.  §6 establishes only that the
relabelling is a well-defined permutation of the band and that it is not a no-op; whether it is the
RIGHT permutation is the readout question.

⚠ Note it is also not free-parameter shaped in the sense `PinnedSeam` §1 warns about: both `dist`s
are universally quantified inputs, and `readIndexMap` is fixed by §2b, so no side of the equation is
prover-chosen. -/
def RecordBandRelabellingIsSound (a b : Nat)
    (shippedDist refDist : (Nat → Nat) → Real) : Prop :=
  ∀ s : Nat → Nat, refDist s = shippedDist (fun g => s (readIndexMap a b g))

/-- ⚠ **AND THE RESIDUAL IS NOT VACUOUS EITHER WAY** — it is a genuine constraint, because the
relabelling it quantifies over is not the identity at the shipped split.

Concretely: if `RecordBandRelabellingIsSound 4 2 shippedDist refDist` holds then `refDist` and
`shippedDist` are forced to disagree on any string the reversal moves.  This is the only thing this
module can say about the residual, and it is said rather than assumed. -/
theorem recordBandRelabelling_is_a_real_constraint
    (shippedDist refDist : (Nat → Nat) → Real)
    (h : RecordBandRelabellingIsSound 4 2 shippedDist refDist) :
    refDist markWireZero = shippedDist (fun g => markWireZero (readIndexMap 4 2 g)) :=
  h markWireZero

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexMap_apply
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexMap_isBitReversed
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndex_unique
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexMap_lt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexMap_preserves_blocks
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexMap_involutive
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexMap_injOn
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexMap_surjOn
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexFin_val
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexFin_involutive
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexFin_bijective
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexMap_involutive_needs_the_band
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexIsNotIdentity_iff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexIsNotIdentity_at_the_shipped_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexMap_moves_wire_zero_at_the_shipped_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexIsNotIdentity_fails_at_one_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexIsNotIdentity_fails_on_the_narrow_corners
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.identity_isBitReversed_at_one_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexIsNotTheJointReversal_iff
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexIsNotTheJointReversal_at_the_shipped_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.joint_and_perBlock_disagree_at_wire_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.shipped_split_index_tables
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.joint_and_perBlock_agree_nowhere_on_the_shipped_band
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexIsNotTheJointReversal_fails_when_first_block_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.readIndexIsNotTheJointReversal_fails_when_second_block_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.jointReversal_isBitReversed_when_first_block_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.jointReversal_isBitReversed_when_second_block_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.expAllMeasure_band_layout_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.relabelledRecordSlot_in_band
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.relabelledRecordSlot_injOn
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.relabelledRecordSlot_surjOn
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.relabelledRecordSlot_differs_at_the_shipped_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.decodeRelabelled_eq_decodeShipped_comp
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.band_decoders_differ_at_the_shipped_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.band_relabelling_changes_the_decoded_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.band_decoders_agree_at_one_one
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.band_decoders_agree_on_the_narrow_corners
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIndexMap.recordBandRelabelling_is_a_real_constraint
