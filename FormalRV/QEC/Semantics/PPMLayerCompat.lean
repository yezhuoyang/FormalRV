import FormalRV.QEC.Semantics.LayerSchedule
import FormalRV.PPM.Syntax.Program
import FormalRV.PauliRotation.Syntax
import FormalRV.Verifier.ProofGate

/-!
# Commutation compatibility for layering PPM statements

This module supplies the compatibility relation `ppmCompat` for the `LayerSchedule` checker: two PPM
statements may share a layer only if every Pauli product either might measure (`stmtAxes`) commutes
with every product the other might measure. The π/4 arm of `Descent/LowerRotN.lean` measures `Z` and
then `X` on the same fresh ancilla wire; these anticommute (`teleport_not_commuting`), so
`ppmCompat` rejects the pair (`tele_incompatible`) and `layeringOK` rejects every layering that
groups them (`tele_pair_not_layerable`), and the branches of the adaptive π/8 arm anticommute as
well (`adaptive_branches_also_anticommute`, `adaptive_pair_not_layerable`). Controls show that
disjoint pairs still layer (`disjoint_pair_layers`, `disjoint_pair_compatible`) and that `allCompat`
accepts what `ppmCompat` rejects (`allCompat_accepts_what_ppmCompat_rejects`). `ppmCompat` is a
necessary condition for co-measurement, not a sufficient one, and is used only to reject.

## Why the relation matters

Under the permissive `allCompat`, which accepts every pair, the merge-count results of
`LayerSchedule` (a uniform width-`w` layering costs `|p| / w` merges) are facts about list lengths
only. Run with `ppmCompat` against what `lowerRotN` actually emits, the answer is negative: the
π/4 arm is the textbook gate-teleportation block, `.measure c (r.axis ++ [⟨a, .z⟩])` followed by
`.measure (c + 1) [⟨a, .x⟩]`, which is inherently sequential. The π/8 arm,
`.measureSel [c] (c + 1) …`, selects its basis from outcome slot `c`: an adaptive data dependency
that no compatibility relation can schedule in parallel with the measurement binding `c` (§5).

## What is not claimed

Co-measured observables must commute, but `ppmCompat` ignores ancilla reuse, routing and
connectivity, so a pair it accepts is not thereby schedulable. Used in the rejecting direction, as
§3 and §5 use it, that asymmetry is sound.
-/

namespace FormalRV.QEC.Semantics.NoPair

open FormalRV.PPM.Prog
open FormalRV.PauliRotation
open FormalRV.QEC.Semantics.Sched

/-! ## §1. The compatibility relation the scheduler was missing. -/

/-- The Pauli products a statement actually measures.  `frame`/`correct` are Clifford frame updates,
not surgeries, so they measure nothing; `measureSel` names both branch axes because the branch is
chosen at run time and either may be the one performed. -/
def stmtAxes : PPMStmt → List PauliProduct
  | .measure _ P => [P]
  | .measureSel _ _ Pthen Pels => [Pthen, Pels]
  | .measureSel2 _ _ _ P00 P01 P10 P11 => [P00, P01, P10, P11]
  | _ => []

/-- **The relation.**  Two statements may share a surgery layer only if every axis one might measure
commutes with every axis the other might measure.  `commF` is the repo's own GF(2) commutation test
(`commF` in `FormalRV/PauliRotation/Syntax.lean`). -/
def ppmCompat (s t : PPMStmt) : Bool :=
  (stmtAxes s).all (fun P => (stmtAxes t).all (fun Q => commF P Q))

/-! ## §2. The teleport block's two measurements anticommute. -/

/-- **The count is exactly one.**  The rotation axis contributes nothing — it never touches the fresh
ancilla `a` — and the appended `Z_a` mismatches `X_a`.  One anticommuting site, hence odd, hence the
products anticommute.

`hax` is exactly the freshness discipline `lowerRotN` maintains: the ancilla wire is allocated above
the axis's support. -/
theorem acCount_teleport (a : Nat) (axis : PauliProduct)
    (hax : ∀ f ∈ axis, f.qubit ≠ a) :
    acCount (axis ++ [(⟨a, .z⟩ : PFactor)]) [(⟨a, .x⟩ : PFactor)] = 1 := by
  unfold acCount
  rw [List.countP_append]
  have h0 : axis.countP (overlapMismatch [(⟨a, .x⟩ : PFactor)]) = 0 := by
    rw [List.countP_eq_zero]
    intro f hf
    have hne : ¬ (a = f.qubit) := fun h => (hax f hf) h.symm
    have hb : (a == f.qubit) = false := by simpa using! hne
    simp [overlapMismatch, List.find?, hb]
  rw [h0]
  simp [overlapMismatch, List.find?]

/-- **So the pair does not commute.** -/
theorem teleport_not_commuting (a : Nat) (axis : PauliProduct)
    (hax : ∀ f ∈ axis, f.qubit ≠ a) :
    commF (axis ++ [(⟨a, .z⟩ : PFactor)]) [(⟨a, .x⟩ : PFactor)] = false := by
  unfold commF
  rw [acCount_teleport a axis hax]
  rfl

/-! ## §3. The scheduler rejects the pair. -/

/-- **The two statements the `π/4` arm emits**, as a function of the ancilla wire, the outcome slot
and the rotation axis. -/
def teleFst (c a : Nat) (axis : PauliProduct) : PPMStmt :=
  .measure c (axis ++ [(⟨a, .z⟩ : PFactor)])

def teleSnd (c a : Nat) : PPMStmt :=
  .measure (c + 1) [(⟨a, .x⟩ : PFactor)]

/-- **They are incompatible.** -/
theorem tele_incompatible (c a : Nat) (axis : PauliProduct)
    (hax : ∀ f ∈ axis, f.qubit ≠ a) :
    ppmCompat (teleFst c a axis) (teleSnd c a) = false := by
  simp [ppmCompat, stmtAxes, teleFst, teleSnd, teleport_not_commuting a axis hax]

/-- The two statements are distinct — they bind different outcome slots. -/
theorem tele_distinct (c a : Nat) (axis : PauliProduct) :
    teleFst c a axis ≠ teleSnd c a := by
  intro h
  simp only [teleFst, teleSnd, PPMStmt.measure.injEq] at h
  exact Nat.succ_ne_self c h.1.symm

/-- **The headline: no layering may group them.**  Put the teleport block's two measurements
in one layer and the checker returns `false`.  This is the first time in this repo that the
compatibility clause rejects anything, and it rejects the construction the compiled program emits
roughly ten thousand times. -/
theorem tele_pair_not_layerable (c a : Nat) (axis : PauliProduct)
    (hax : ∀ f ∈ axis, f.qubit ≠ a) :
    layeringOK ppmCompat 2
        [teleFst c a axis, teleSnd c a]
        [[teleFst c a axis, teleSnd c a]] = false := by
  have hd : decide (teleFst c a axis = teleSnd c a) = false :=
    decide_eq_false (tele_distinct c a axis)
  have hd' : decide (teleSnd c a = teleFst c a axis) = false :=
    decide_eq_false (fun h => (tele_distinct c a axis) h.symm)
  have hc := tele_incompatible c a axis hax
  unfold layeringOK admissible
  simp [hd, hd', hc]

/-- **And serialising them is accepted** — so §3 is a statement about parallelism, not a
degenerate checker that rejects everything.  Two singleton layers pass. -/
theorem tele_pair_serialises (c a : Nat) (axis : PauliProduct) :
    layeringOK ppmCompat 2
        [teleFst c a axis, teleSnd c a]
        [[teleFst c a axis], [teleSnd c a]] = true := by
  unfold layeringOK admissible
  simp [List.Nodup]

/-! ## §4. Non-vacuity and negative controls.

`acCount_teleport`'s hypothesis must be satisfiable, or §2 and §3 say nothing. -/

/-- A concrete axis on wires `0,1` with the ancilla at wire `2`: the freshness hypothesis holds. -/
def sampleAxis : PauliProduct := [⟨0, .z⟩, ⟨1, .z⟩]

theorem sampleAxis_fresh : ∀ f ∈ sampleAxis, f.qubit ≠ 2 := by decide

/-- **The instance.**  A real teleport block, and the checker rejects the parallel layering of
it.  So the obligation is inhabited and the rejection is not vacuous. -/
theorem sample_tele_rejected :
    layeringOK ppmCompat 2
        [teleFst 0 2 sampleAxis, teleSnd 0 2]
        [[teleFst 0 2 sampleAxis, teleSnd 0 2]] = false :=
  tele_pair_not_layerable 0 2 sampleAxis sampleAxis_fresh

/-- **The attributable negative control.**  Two measurements on disjoint wires are compatible
and do layer — same checker, same width, opposite verdict.  So the rejection above is attributable to
the shared ancilla, not to the checker being unsatisfiable at width 2. -/
theorem disjoint_pair_layers :
    layeringOK ppmCompat 2
        [PPMStmt.measure 0 [⟨0, .z⟩], PPMStmt.measure 1 [⟨1, .z⟩]]
        [[PPMStmt.measure 0 [⟨0, .z⟩], PPMStmt.measure 1 [⟨1, .z⟩]]] = true := by
  decide

/-- ...and the same two statements are compatible, which is why. -/
theorem disjoint_pair_compatible :
    ppmCompat (PPMStmt.measure 0 [⟨0, .z⟩]) (PPMStmt.measure 1 [⟨1, .z⟩]) = true := by
  decide

/-- **`allCompat` would have accepted the anticommuting pair.**  The discriminating pair: the
same layering, the same width, the same statements — accepted by the relation every previous instance
in this repo used, rejected by the real one.  This is the defect, exhibited. -/
theorem allCompat_accepts_what_ppmCompat_rejects :
    layeringOK (fun _ _ => true) 2
        [teleFst 0 2 sampleAxis, teleSnd 0 2]
        [[teleFst 0 2 sampleAxis, teleSnd 0 2]] = true
    ∧ layeringOK ppmCompat 2
        [teleFst 0 2 sampleAxis, teleSnd 0 2]
        [[teleFst 0 2 sampleAxis, teleSnd 0 2]] = false := by
  refine ⟨by decide, sample_tele_rejected⟩

/-! ## §5. The adaptive arm is worse than anticommuting.

The `π/8` arm emits `.measureSel [c] (c+1) [⟨a,.y⟩] [⟨a,.x⟩]` — the basis is selected from outcome
slot `c`, which the preceding `.measure c` binds.  No compatibility relation can repair that: it is a
data dependency, not an algebraic one.  What is expressible here is that both branch axes anticommute
with the first measurement, so even ignoring the dependency the pair is unschedulable. -/

/-- Both branches of the adaptive arm measure the ancilla in a basis anticommuting with `Z_a`. -/
theorem adaptive_branches_also_anticommute (a : Nat) (axis : PauliProduct)
    (hax : ∀ f ∈ axis, f.qubit ≠ a) :
    commF (axis ++ [(⟨a, .z⟩ : PFactor)]) [(⟨a, .x⟩ : PFactor)] = false
    ∧ commF (axis ++ [(⟨a, .z⟩ : PFactor)]) [(⟨a, .y⟩ : PFactor)] = false := by
  refine ⟨teleport_not_commuting a axis hax, ?_⟩
  unfold commF acCount
  rw [List.countP_append]
  have h0 : axis.countP (overlapMismatch [(⟨a, .y⟩ : PFactor)]) = 0 := by
    rw [List.countP_eq_zero]
    intro f hf
    have hne : ¬ (a = f.qubit) := fun h => (hax f hf) h.symm
    have hb : (a == f.qubit) = false := by simpa using! hne
    simp [overlapMismatch, List.find?, hb]
  rw [h0]
  simp [overlapMismatch, List.find?]

/-- **So the adaptive pair is rejected too**, on purely algebraic grounds, before the data
dependency is even considered. -/
theorem adaptive_pair_not_layerable (c a : Nat) (axis : PauliProduct)
    (hax : ∀ f ∈ axis, f.qubit ≠ a) :
    ppmCompat (teleFst c a axis)
      (.measureSel [c] (c + 1) [(⟨a, .y⟩ : PFactor)] [(⟨a, .x⟩ : PFactor)]) = false := by
  have h := adaptive_branches_also_anticommute a axis hax
  simp [ppmCompat, stmtAxes, teleFst, h.1, h.2]

/-! ## §6. The gate. -/

#verify_clean acCount_teleport
#verify_clean teleport_not_commuting
#verify_clean tele_incompatible
#verify_clean tele_distinct
#verify_clean tele_pair_not_layerable
#verify_clean tele_pair_serialises
#verify_clean sampleAxis_fresh
#verify_clean sample_tele_rejected
#verify_clean disjoint_pair_layers
#verify_clean disjoint_pair_compatible
#verify_clean allCompat_accepts_what_ppmCompat_rejects
#verify_clean adaptive_branches_also_anticommute
#verify_clean adaptive_pair_not_layerable

end FormalRV.QEC.Semantics.NoPair
