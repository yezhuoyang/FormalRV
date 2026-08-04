/-
  FormalRV.QEC.Parametric.Separation
  ──────────────────────────────────
  **THE ACCEPTANCE TEST FOR `Lower.lean`: the PPM→physical map DEPENDS ON THE PROGRAM.**

  Theorems only (house rule: spec ⟂ proof — the definitions are in `Lower.lean`).

  A resource theorem about a program-blind lowering is true and about nothing.  `#verify_clean`
  cannot detect that: an argument-ignoring proof passes the gate.  What detects it is a SEPARATING
  OBLIGATION — exhibit two programs whose circuits differ — paired with an ATTRIBUTABLE NEGATIVE
  CONTROL that says WHY they differ.  This file carries both.

  ## The board

  Every demo board in the repo declares NO logical operators: `surface27` (Board.lean:17),
  `demoPatch` (StimDriver.lean:117) and `ge2021Patch` (PhysicalCompile.lean:384) all carry
  `⟨fun _ => [], fun _ => []⟩`.  A separation proved on such a board would compare two all-zero
  supports and could pass while measuring nothing.  So this file uses `rotatedSurface 3` with its
  REAL logical operators `logicalX 3` / `logicalZ 3` (RotatedLogical.lean:39,42).

  ## Where the dependence physically lives

  The joint support `ℓ` reaches the emitted operations through
      `conn_x := [ℓ, zero_vec n]`      (XSurgeryBuilder.lean:46)
        → `merged_hx`'s seam row       (LDPCSurgery.lean:124)
          → `xBlocksFrom` → `CheckBlock.supp`
            → the `PhysOp.cx anc s` fan (PhysCircuit.lean:252-259)
  so two different addressed logical operators give two different CNOT fans.  That is a difference
  in emitted physical operations, not in a label.
-/
import FormalRV.QEC.Parametric.Lower
import FormalRV.QEC.Codes.Surface.RotatedLogical
import FormalRV.QEC.LogicalLayout.StimDriver
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric.Separation

open FormalRV.QEC
open FormalRV.QEC.Circuit
open FormalRV.QEC.LogicalLayout
open FormalRV.QEC.Parametric
open FormalRV.QEC.Codes.Surface
open FormalRV.PPM.Prog
open FormalRV.Framework.LDPC

/-! ## §1. A board with REAL logical operators.

Three distance-3 rotated-surface patches, each `k = 1`: wires `0` and `1` carry data, wire `2` is
the reserved magic patch (`magicBase = 2`).  Reserving the magic patch IN THE BOARD is what keeps
its data qubits off the merge's syndrome ancillas. -/

/-- One distance-3 rotated-surface patch carrying its genuine logical operators. -/
def sdPatch : CodeBlock :=
  { name := "sd3"
    code := rotatedSurface 3
    k := 1
    basis := ⟨fun _ => logicalX 3, fun _ => logicalZ 3⟩ }

/-- Two data patches plus one reserved magic patch. -/
def demoBoard : List CodeBlock := [sdPatch, sdPatch, sdPatch]

/-- The first magic wire. -/
def demoMagicBase : Nat := 2

/-- The patch really does declare a nonempty logical operator — the anti-degeneracy check the
repo's own demo boards would fail. -/
theorem sdPatch_basis_nonempty : (sdPatch.basis.lz ⟨0, by decide⟩) ≠ [] := by decide

/-- ...and the two logical operators of the patch are genuinely different vectors, so a support
built from `lz` is not accidentally the one built from `lx`. -/
theorem sdPatch_lx_ne_lz : (sdPatch.basis.lx ⟨0, by decide⟩) ≠ (sdPatch.basis.lz ⟨0, by decide⟩) := by
  decide

/-! ## §2. THE DEFECT, DOCUMENTED.

Before claiming a fix, exhibit the bug.  `compilePPM` (StimDriver.lean:60) reads a statement only
through `isPhysicalStmt` (:44), so a `measure` and a `useT` produce the SAME circuit.  This is
`rfl`: no evaluation of the board is needed, because the statement never reaches the output. -/

/-- **THE BUG.**  The existing driver maps a joint measurement and a T-injection to literally the
same physical circuit. -/
theorem compilePPM_is_blind (rounds : Nat) :
    compilePPM demoBoard rounds [PPMStmt.measure 0 [⟨0, PKind.z⟩]]
      = compilePPM demoBoard rounds [PPMStmt.useT 0] := rfl

/-- **THE BUG, SHARPER.**  It is blind to the Pauli support as well: two measurements of DIFFERENT
logical operators produce the same circuit. -/
theorem compilePPM_ignores_support (rounds : Nat) :
    compilePPM demoBoard rounds [PPMStmt.measure 0 [⟨0, PKind.z⟩]]
      = compilePPM demoBoard rounds [PPMStmt.measure 0 [⟨1, PKind.z⟩]] := rfl

/-! ## §3. THE FIX SEPARATES — at the lowered statement. -/

/-- Measuring `Z̄` on patch 0 versus patch 1 gives DIFFERENT lowered statements. -/
theorem lower_separates_support :
    (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 0 [⟨0, PKind.z⟩]) 0).1
      ≠ (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 0 [⟨1, PKind.z⟩]) 0).1 := by
  decide

/-- `useT` and `measure` give DIFFERENT lowered statements — the distinction the Bool destroyed. -/
theorem lower_separates_useT :
    (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 0 [⟨0, PKind.z⟩]) 0).1
      ≠ (lowerStmt demoBoard demoMagicBase (PPMStmt.useT 0) 0).1 := by
  decide

/-- A frame update is not a measurement. -/
theorem lower_separates_frame :
    (lowerStmt demoBoard demoMagicBase (PPMStmt.frame [⟨0, PKind.z⟩]) 0).1
      ≠ (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 0 [⟨0, PKind.z⟩]) 0).1 := by
  decide

/-! ## §4. THE FIX SEPARATES — in the emitted PHYSICAL CIRCUIT.

§3 could in principle separate on a label while the circuits coincided.  These separate on the
`PhysCircuit` itself, at `d = 1` so the comparison stays cheap and `decide`-free of
`native_decide`.  §6 states the `d`-round content parametrically, where it belongs. -/

/-- No outcomes are read by any of the statements compared below (`meas`, `magicT` and `frameUpd`
all ignore the oracle — see `QecStmt.selected`), so fixing one costs no generality. -/
def noOutcomes : CVar → Bool := fun _ => false

/-- Two different addressed logical operators emit DIFFERENT physical circuits. -/
theorem expand_separates_support :
    expandStmt demoBoard 1 70 noOutcomes
        (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 0 [⟨0, PKind.z⟩]) 0).1
      ≠ expandStmt demoBoard 1 70 noOutcomes
        (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 0 [⟨1, PKind.z⟩]) 0).1 := by
  decide

/-- `useT` emits a physical circuit that `measure` does not. -/
theorem expand_separates_useT :
    expandStmt demoBoard 1 70 noOutcomes
        (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 0 [⟨0, PKind.z⟩]) 0).1
      ≠ expandStmt demoBoard 1 70 noOutcomes
        (lowerStmt demoBoard demoMagicBase (PPMStmt.useT 0) 0).1 := by
  decide

/-! ## §5. ★ THE ATTRIBUTABLE NEGATIVE CONTROLS.

A separation alone is worthless: a lowering that emitted random noise per statement would also
"separate".  These controls say the difference is caused by the ADDRESSED LOGICAL OPERATOR and by
nothing else.  In this repo three guards have previously certified the very defect they were
written to catch, by asserting something true by construction of the guarded object. -/

/-- **CONTROL 1 — same operator, same circuit.**  The same product written on a different outcome
slot merges the same support, so the circuits COINCIDE.  Hence §4's difference is not an artefact
of the statement differing in some incidental field. -/
theorem expand_same_support_same_circuit :
    expandStmt demoBoard 1 70 noOutcomes
        (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 0 [⟨0, PKind.z⟩]) 0).1
      = expandStmt demoBoard 1 70 noOutcomes
        (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 5 [⟨0, PKind.z⟩]) 0).1 := rfl

/-- **CONTROL 2 — the difference is in the SUPPORT, and the supports really differ.**  Names the
cause §4 is attributed to, so the separation cannot be blamed on the constructor tag. -/
theorem boardSupp_separates :
    boardSupp demoBoard [⟨0, PKind.z⟩] ≠ boardSupp demoBoard [⟨1, PKind.z⟩] := by decide

/-- **CONTROL 3 — a frame update emits NOTHING physical.**  A Pauli-frame update is classical
bookkeeping; if it emitted syndrome extraction the lowering would be inventing operations.  This is
also the sharpest contrast with `compilePPM`, which emits a full board cycle for every statement it
calls physical and nothing for the others. -/
theorem frame_emits_no_physical_ops (d bound : Nat) (outs : CVar → Bool) :
    expandStmt demoBoard d bound outs
      (lowerStmt demoBoard demoMagicBase (PPMStmt.frame [⟨0, PKind.z⟩]) 0).1 = [] := rfl

/-- **CONTROL 4 — the lowering is not silently failing.**  A lowering that routed everything to
`.failed` would emit `[]` everywhere and satisfy every inequality above vacuously.  These identify
the lowered statements POSITIVELY as the merges they should be, which rules that out. -/
theorem demo_measure_is_a_merge :
    (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 0 [⟨0, PKind.z⟩]) 0).1
      = QecStmt.meas 0 (boardSupp demoBoard [⟨0, PKind.z⟩]) := rfl

/-- ...and the `useT` is a merge against the reserved magic patch (wire `2`), with the magic
counter advanced so the next `useT` gets its own patch. -/
theorem demo_useT_is_a_magic_merge :
    lowerStmt demoBoard demoMagicBase (PPMStmt.useT 0) 0
      = (QecStmt.magicT 0 2 (boardSupp demoBoard [⟨0, PKind.z⟩, ⟨2, PKind.z⟩]), 1) := rfl

/-- **CONTROL 5 — the emitted circuit is NONEMPTY.**  Every inequality above would also hold
between two empty circuits and one nonempty one; this pins that the measured branch really emits
physical operations. -/
theorem demo_measure_emits_ops :
    expandStmt demoBoard 1 70 noOutcomes
      (lowerStmt demoBoard demoMagicBase (PPMStmt.measure 0 [⟨0, PKind.z⟩]) 0).1 ≠ [] := by
  decide

/-! ## §6. ★ THE `d`-ROUND SYNDROME EXTRACTION — PARAMETRIC IN `d`.

The owner's hard requirement: the `d`-round syndrome extraction / logical measurement must exist
for fixed `d`.  Stated at ARBITRARY `d`, by `rfl` — not checked at one numeral. -/

/-- A measured statement expands to exactly the merge circuit of its support. -/
theorem expandStmt_meas (blocks : List CodeBlock) (d bound : Nat) (outs : CVar → Bool)
    (dst : CVar) (s : BoolVec) :
    expandStmt blocks d bound outs (QecStmt.meas dst s) = mergeCircuit blocks s d bound := by
  simp [expandStmt, QecStmt.selected]

/-- **THE `d` ROUNDS ARE REAL, AT EVERY `d`.**  The surgery a measured statement compiles to runs
exactly `d` rounds of merged-code syndrome extraction. -/
theorem merge_runs_d_rounds (blocks : List CodeBlock) (s : BoolVec) (d bound : Nat) :
    (mergeGadget blocks s d bound).tau_s = d :=
  mergeGadget_rounds blocks s d bound

/-- **AND THOSE ROUNDS ARE THE EMITTED CIRCUIT.**  `d` copies of the merged-code extraction round,
each a list of `prep`/`cx`/`meas` check blocks — not a token. -/
theorem merge_circuit_is_d_extraction_rounds (blocks : List CodeBlock) (s : BoolVec)
    (d bound : Nat) :
    mergeCircuit blocks s d bound
      = (List.replicate (mergeGadget blocks s d bound).tau_s
          ((mergeGadget blocks s d bound).extractionRound)).flatMap Round.ops := rfl

/-- The lowered `useT`, for rewriting. -/
theorem demo_useT_is_a_magic_merge_fst :
    (lowerStmt demoBoard demoMagicBase (PPMStmt.useT 0) 0).1
      = QecStmt.magicT 0 2 (boardSupp demoBoard [⟨0, PKind.z⟩, ⟨2, PKind.z⟩]) := rfl

/-- A `useT` also runs a genuine `d`-round surgery: gate teleportation IS a lattice-surgery merge
against the magic patch, so it is not a special-cased no-op. -/
theorem useT_expands_to_a_merge (d bound : Nat) (outs : CVar → Bool) :
    expandStmt demoBoard d bound outs
        (lowerStmt demoBoard demoMagicBase (PPMStmt.useT 0) 0).1
      = mergeCircuit demoBoard (boardSupp demoBoard [⟨0, PKind.z⟩, ⟨2, PKind.z⟩]) d bound := by
  rw [demo_useT_is_a_magic_merge_fst]
  simp [expandStmt, QecStmt.selected]

/-! ## §7. THE GATE.

Every theorem above is kernel-checked with axioms exactly `[propext, Quot.sound, Classical.choice]`
— no `sorry`, no `axiom`, no `native_decide`.

⚠ The gate is necessary and NOT sufficient: it cannot tell you a theorem is about its subject.
`scheduleFullyCorrect_of` (AlgorithmCorrectness.lean:51) is an argument-ignoring proof that passes
it.  What carries the weight here is §5's controls, not this list. -/

#verify_clean sdPatch_basis_nonempty
#verify_clean sdPatch_lx_ne_lz
#verify_clean compilePPM_is_blind
#verify_clean compilePPM_ignores_support
#verify_clean lower_separates_support
#verify_clean lower_separates_useT
#verify_clean lower_separates_frame
#verify_clean expand_separates_support
#verify_clean expand_separates_useT
#verify_clean expand_same_support_same_circuit
#verify_clean boardSupp_separates
#verify_clean frame_emits_no_physical_ops
#verify_clean demo_measure_is_a_merge
#verify_clean demo_useT_is_a_magic_merge
#verify_clean demo_measure_emits_ops
#verify_clean expandStmt_meas
#verify_clean merge_runs_d_rounds
#verify_clean merge_circuit_is_d_extraction_rounds
#verify_clean demo_useT_is_a_magic_merge_fst
#verify_clean useT_expands_to_a_merge

end FormalRV.QEC.Parametric.Separation
