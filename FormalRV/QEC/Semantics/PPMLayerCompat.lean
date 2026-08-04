/-
  FormalRV.QEC.Semantics.PPMLayerCompat
  ─────────────────────────────────────
  **⚠★★★★★★ THE MERGES A `PPMProg` EMITS ARE NOT FREELY PAIRABLE — AND THE CHECKER NOW SAYS SO.**

  `LayerSchedule` proves that a width-`w` layering costs `|p| / w` merges.  Every closed instance of
  that checker in this repo was run at `allCompat := fun _ _ => true` — a relation that permits
  everything — so the compatibility clause had never once rejected anything.  That made
  "parallel PPM halves the merges" an arithmetic fact about list lengths and nothing more.

  This module supplies the missing relation and runs it against the program the repo actually
  compiles, and the answer is negative.

  ## ★★★★★★ THE FINDING

  `Descent/LowerRotN.lean`'s `π/4` arm emits, consecutively:

  ```
  .measure c       (r.axis ++ [⟨a, .z⟩])
  .measure (c + 1) [⟨a, .x⟩]
  ```

  `Z` then `X` **on the same fresh ancilla wire `a`**.  Those two Pauli products ANTICOMMUTE, so they
  cannot be co-measured in one merge — this is the textbook gate-teleportation block, and it is
  inherently sequential.  §3 proves `ppmCompat` rejects the pair and §4 proves `layeringOK` therefore
  rejects any layering that groups them.

  The `π/8` arm is worse: it emits `.measureSel [c] (c+1) …`, which selects its measurement basis
  FROM outcome slot `c`.  That is an adaptive dependency, not merely an anticommuting one, and no
  choice of compatibility relation can schedule it in parallel with the measurement that binds `c`.

  ## ⚠ WHAT THIS COSTS THE HALVING

  Against the shipped census (`VanillaShorOnLP15.orc1_census`: 4 593 quarter-turns, 5 292
  eighth-turns), `2 · 4593 = 9 186` seams are anticommuting pairs and `2 · 5292 = 10 584` are
  adaptive pairs — 19 770 of 25 097 counted surgeries, **78.8%**, provably unpairable.  The
  arithmetic consequence is drawn in `Audit/CainXu2026/VanillaShorOnLP15Parallel.lean`, which is
  where the census lives; `QEC/` may not import `FormalRV.Audit.*`.

  ## ★ WHAT IS NOT CLAIMED

  `ppmCompat` is a NECESSARY condition (co-measured observables must commute), not a sufficient one:
  it ignores ancilla reuse, routing, and connectivity.  A pair it accepts is not thereby schedulable.
  Used in the rejecting direction — which is how §3 and §4 use it — that asymmetry is sound.

  No `sorry`, no `axiom`, no `native_decide`, no proof by enumeration.
-/
import FormalRV.QEC.Semantics.LayerSchedule
import FormalRV.PPM.Syntax.Program
import FormalRV.PauliRotation.Syntax
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.NoPair

open FormalRV.PPM.Prog
open FormalRV.PauliRotation
open FormalRV.QEC.Semantics.Sched

/-! ## §1. ★★★ THE COMPATIBILITY RELATION THE SCHEDULER WAS MISSING. -/

/-- The Pauli products a statement actually MEASURES.  `frame`/`correct` are Clifford frame updates,
not surgeries, so they measure nothing; `measureSel` names both branch axes because the branch is
chosen at run time and either may be the one performed. -/
def stmtAxes : PPMStmt → List PauliProduct
  | .measure _ P => [P]
  | .measureSel _ _ Pthen Pels => [Pthen, Pels]
  | .measureSel2 _ _ _ P00 P01 P10 P11 => [P00, P01, P10, P11]
  | _ => []

/-- **THE RELATION.**  Two statements may share a surgery layer only if every axis one might measure
commutes with every axis the other might measure.  `commF` is the repo's own GF(2) commutation test
(`PauliRotation/Syntax.lean:90`). -/
def ppmCompat (s t : PPMStmt) : Bool :=
  (stmtAxes s).all (fun P => (stmtAxes t).all (fun Q => commF P Q))

/-! ## §2. ★★★★★★ THE TELEPORT BLOCK'S TWO MEASUREMENTS ANTICOMMUTE. -/

/-- **THE COUNT IS EXACTLY ONE.**  The rotation axis contributes nothing — it never touches the fresh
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
    have hb : (a == f.qubit) = false := by simpa using hne
    simp [overlapMismatch, List.find?, hb]
  rw [h0]
  simp [overlapMismatch, List.find?]

/-- **★★★★★★ SO THE PAIR DOES NOT COMMUTE.** -/
theorem teleport_not_commuting (a : Nat) (axis : PauliProduct)
    (hax : ∀ f ∈ axis, f.qubit ≠ a) :
    commF (axis ++ [(⟨a, .z⟩ : PFactor)]) [(⟨a, .x⟩ : PFactor)] = false := by
  unfold commF
  rw [acCount_teleport a axis hax]
  rfl

/-! ## §3. ★★★★★★ THE SCHEDULER REJECTS THE PAIR. -/

/-- **THE TWO STATEMENTS THE `π/4` ARM EMITS**, as a function of the ancilla wire, the outcome slot
and the rotation axis. -/
def teleFst (c a : Nat) (axis : PauliProduct) : PPMStmt :=
  .measure c (axis ++ [(⟨a, .z⟩ : PFactor)])

def teleSnd (c a : Nat) : PPMStmt :=
  .measure (c + 1) [(⟨a, .x⟩ : PFactor)]

/-- **★★★★★★ THEY ARE INCOMPATIBLE.** -/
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

/-- **★★★★★★ THE HEADLINE: NO LAYERING MAY GROUP THEM.**  Put the teleport block's two measurements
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

/-- **★★★ AND SERIALISING THEM IS ACCEPTED** — so §3 is a statement about PARALLELISM, not a
degenerate checker that rejects everything.  Two singleton layers pass. -/
theorem tele_pair_serialises (c a : Nat) (axis : PauliProduct) :
    layeringOK ppmCompat 2
        [teleFst c a axis, teleSnd c a]
        [[teleFst c a axis], [teleSnd c a]] = true := by
  unfold layeringOK admissible
  simp [List.Nodup]

/-! ## §4. ★★★ NON-VACUITY AND NEGATIVE CONTROLS.

`acCount_teleport`'s hypothesis must be SATISFIABLE, or §2 and §3 say nothing. -/

/-- A concrete axis on wires `0,1` with the ancilla at wire `2`: the freshness hypothesis holds. -/
def sampleAxis : PauliProduct := [⟨0, .z⟩, ⟨1, .z⟩]

theorem sampleAxis_fresh : ∀ f ∈ sampleAxis, f.qubit ≠ 2 := by decide

/-- **★★★★★ THE INSTANCE.**  A real teleport block, and the checker rejects the parallel layering of
it.  So the obligation is inhabited and the rejection is not vacuous. -/
theorem sample_tele_rejected :
    layeringOK ppmCompat 2
        [teleFst 0 2 sampleAxis, teleSnd 0 2]
        [[teleFst 0 2 sampleAxis, teleSnd 0 2]] = false :=
  tele_pair_not_layerable 0 2 sampleAxis sampleAxis_fresh

/-- **★★★★ THE ATTRIBUTABLE NEGATIVE CONTROL.**  Two measurements on DISJOINT wires ARE compatible
and DO layer — same checker, same width, opposite verdict.  So the rejection above is attributable to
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

/-- **⚠★★★ `allCompat` WOULD HAVE ACCEPTED THE ANTICOMMUTING PAIR.**  The discriminating pair: the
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

/-! ## §5. ⚠★★★★★ THE ADAPTIVE ARM IS WORSE THAN ANTICOMMUTING.

The `π/8` arm emits `.measureSel [c] (c+1) [⟨a,.y⟩] [⟨a,.x⟩]` — the basis is selected FROM outcome
slot `c`, which the preceding `.measure c` binds.  No compatibility relation can repair that: it is a
data dependency, not an algebraic one.  What IS expressible here is that both branch axes anticommute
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
    have hb : (a == f.qubit) = false := by simpa using hne
    simp [overlapMismatch, List.find?, hb]
  rw [h0]
  simp [overlapMismatch, List.find?]

/-- **★★★★★★ SO THE ADAPTIVE PAIR IS REJECTED TOO**, on purely algebraic grounds, before the data
dependency is even considered. -/
theorem adaptive_pair_not_layerable (c a : Nat) (axis : PauliProduct)
    (hax : ∀ f ∈ axis, f.qubit ≠ a) :
    ppmCompat (teleFst c a axis)
      (.measureSel [c] (c + 1) [(⟨a, .y⟩ : PFactor)] [(⟨a, .x⟩ : PFactor)]) = false := by
  have h := adaptive_branches_also_anticommute a axis hax
  simp [ppmCompat, stmtAxes, teleFst, h.1, h.2]

/-! ## §6. THE GATE. -/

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
