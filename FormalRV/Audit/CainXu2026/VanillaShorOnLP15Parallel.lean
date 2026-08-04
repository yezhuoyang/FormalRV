/-
  FormalRV.Audit.CainXu2026.VanillaShorOnLP15Parallel
  ───────────────────────────────────────────────────
  **⚠★★★★★★ RETRACTION: THE WIDTH-2 HALVING OF THE VANILLA-SHOR-ON-LP15 LEDGER.**

  An earlier version of this module computed `mergesFor 25097 2 = 12549` and presented it as "what a
  verified width-2 layer buys", with a factory-count consequence built on top.  **That figure is
  withdrawn.**  It assumed the program's 25 097 merges are freely pairable.  They are not.

  ## ★★★★★★ WHY

  `QEC/Semantics/PPMLayerCompat.lean` supplies the compatibility relation the scheduler never had —
  every closed `layeringOK` instance in this repo previously ran at `allCompat := fun _ _ => true`,
  which permits everything — and proves that `Descent/LowerRotN.lean`'s `π/4` arm emits two
  measurements that ANTICOMMUTE:

  ```
  .measure c       (r.axis ++ [⟨a, .z⟩])
  .measure (c + 1) [⟨a, .x⟩]
  ```

  `Z` then `X` on the same fresh ancilla.  `NoPair.tele_pair_not_layerable` proves no layering may
  group them; `NoPair.tele_pair_serialises` proves the serial layering IS accepted, so the checker is
  discriminating and not merely degenerate.  The `π/8` arm additionally selects its basis from the
  preceding outcome slot, which is a data dependency no relation can repair.

  ## ⚠ THE PRECISE SCOPE OF THE REFUTATION — READ THIS BEFORE QUOTING IT

  What is proved is that **a rotation block's own two measurements cannot share a layer**.  That
  refutes the ADJACENT pairing an obvious scheduler emits, and it is what kills the `⌈n/2⌉` figure as
  derived.  It does NOT prove those seams are unpairable with *anything*: `lowerFlatN` allocates a
  fresh ancilla per rotation, so measurements from DIFFERENT blocks act on disjoint ancillas and are
  not excluded by commutation.

  Whether a cross-block schedule reaches `⌈n/2⌉` additionally requires the interleaved `.correct`
  frame updates to permit reordering, and that is UNCHECKED here.  So the honest status is: **the
  obvious schedule is refuted, and no schedule achieving the halving has been exhibited.**  §2c
  states that as an obligation with no instance.

  ## ★ WHAT SURVIVES

  §1's serial ledger (25 097 surgeries, wired to `VanillaLP15.shorTotalSeams` rather than re-entered)
  and §4's limits.  §3's conditional halving theorem is still true — it is list arithmetic — but its
  hypothesis is now known to be unreachable by adjacent pairing, which is the only construction
  anyone had in mind.

  Inherited from `VanillaShorLP15Corrected`: `lp15` has distance ≤ 2, so every figure here is a
  pipeline demonstration and not a resource estimate.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.VanillaShorOnLP15
import FormalRV.Audit.CainXu2026.VanillaShorLP15Corrected
import FormalRV.QEC.Semantics.LayerSchedule
import FormalRV.QEC.Semantics.PPMLayerCompat
-- ⚠ AN UPWARD IMPORT, DELIBERATE.  §2d's discharge needs `sitesDisjoint` and the subsumption
-- theorem, which live on the system side because their point is the VM's ownership check.  Allowed:
-- `check_layering.py` R1/R2 restrict `QEC/`, not `Audit/`, and `System/` imports no `Audit/`.
import FormalRV.System.PPMBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.VanillaParallel

open FormalRV.QEC.Semantics.Res
open FormalRV.QEC.Semantics.Sched
open FormalRV.QEC.Semantics.NoPair
open FormalRV.PPM.Prog
-- ⚠ Selective: `PPMBridge` also names `mA`/`mGood`/`mBad`, which would shadow nothing here but are
-- not this module's subject.
open FormalRV.System.PPMBridge (sitesDisjoint ppmCompat_of_sitesDisjoint)

/-! ## §1. ★★ THE SHIPPED SERIAL LEDGER — UNCHANGED AND STILL GOOD. -/

/-- The shipped seam count: one merge per logical measurement. -/
def serialMerges : Nat := FormalRV.Audit.CainXu2026.VanillaLP15.shorTotalSeams

theorem serialMerges_val : serialMerges = 25097 := rfl

/-- The correction module's round count is derived from the same object, not re-entered — so the two
ledgers cannot drift apart silently. -/
theorem serial_rounds_agree :
    FormalRV.Audit.CainXu2026.VanillaLP15C.totalRounds = 2 * serialMerges := by
  rw [serialMerges_val]
  exact FormalRV.Audit.CainXu2026.VanillaLP15C.totalRounds_val

/-! ## §2. ⚠★★★★★★ THE RETRACTED FIGURE. -/

/-- ⚠ **THE WITHDRAWN NUMBER**, kept named so the retraction has something to point at.  It is
`⌈25097/2⌉`, i.e. what the merge count would be if every surgery could be paired with its neighbour. -/
def naiveHalving : Nat := mergesFor serialMerges 2

theorem naiveHalving_val : naiveHalving = 12549 := by
  unfold naiveHalving serialMerges mergesFor
  rfl

/-- ⚠ The assumption it rests on, made explicit: free pairing, to within the odd remainder. -/
theorem naiveHalving_assumes_free_pairing : 2 * naiveHalving = serialMerges + 1 := by
  rw [naiveHalving_val, serialMerges_val]

/-- **★★★★★★ AND THE ASSUMPTION IS FALSE.**  The two measurements of a teleport block are rejected by
the checker under the real compatibility relation, while the SERIAL layering of the very same two
statements is accepted.  A discriminating pair: the obstruction is parallelism, not the checker. -/
theorem adjacent_pairing_is_rejected :
    layeringOK ppmCompat 2
        [teleFst 0 2 sampleAxis, teleSnd 0 2]
        [[teleFst 0 2 sampleAxis, teleSnd 0 2]] = false
    ∧ layeringOK ppmCompat 2
        [teleFst 0 2 sampleAxis, teleSnd 0 2]
        [[teleFst 0 2 sampleAxis], [teleSnd 0 2]] = true :=
  ⟨sample_tele_rejected, tele_pair_serialises 0 2 sampleAxis⟩

/-- **⚠★★★★★ AND `allCompat` — THE RELATION EVERY PRIOR INSTANCE USED — ACCEPTS IT.**  This is the
defect that let the halving stand: the checker's compatibility clause had never rejected anything. -/
theorem the_old_relation_accepted_it :
    layeringOK (fun _ _ => true) 2
        [teleFst 0 2 sampleAxis, teleSnd 0 2]
        [[teleFst 0 2 sampleAxis, teleSnd 0 2]] = true
    ∧ layeringOK ppmCompat 2
        [teleFst 0 2 sampleAxis, teleSnd 0 2]
        [[teleFst 0 2 sampleAxis, teleSnd 0 2]] = false :=
  allCompat_accepts_what_ppmCompat_rejects

/-! ## §2b. ★★★★★ HOW MUCH OF THE LEDGER ARRIVES IN FORCED-SEQUENTIAL PAIRS. -/

/-- Rotation blocks in the costed oracle — each emits one forced-sequential measurement pair. -/
def forcedPairs : Nat := 4593 + 5292

/-- ...and the two summands are the shipped census, not re-entered literals. -/
theorem forcedPairs_from_census :
    forcedPairs
      = FormalRV.QEC.Parametric.OracleSeams.quarterCount FormalRV.Audit.CainXu2026.VanillaLP15.orc1
        + FormalRV.QEC.Parametric.OracleSeams.eighthCount FormalRV.Audit.CainXu2026.VanillaLP15.orc1 := by
  obtain ⟨hq, he⟩ := FormalRV.Audit.CainXu2026.VanillaLP15.orc1_census
  rw [hq, he]
  rfl

theorem forcedPairs_val : forcedPairs = 9885 := by norm_num [forcedPairs]

/-- **⚠★★★★★ SO 19 770 OF THE 25 097 SEAMS ARRIVE AS PAIRS THAT CANNOT BE MERGED WITH EACH OTHER** —
78.8% of the ledger.  Adjacent pairing is unavailable for every one of them. -/
theorem forced_seams_dominate :
    2 * forcedPairs = 19770 ∧ 2 * forcedPairs < serialMerges := by
  rw [forcedPairs_val, serialMerges_val]
  exact ⟨rfl, by norm_num⟩

/-! ## §2c. ⚠★★★★★ WHAT WOULD HAVE TO BE EXHIBITED, AND IS NOT. -/

/-- **THE OBLIGATION.**  A layering of the program `p` that passes the REAL relation and actually
halves.  Cross-block pairing is not excluded by commutation, so this is not refuted — it is simply
not supplied, for any program, anywhere in this repo. -/
def HalvingAchievable (p : List PPMStmt) : Prop :=
  ∃ ls : List (List PPMStmt),
    layeringOK ppmCompat 2 p ls = true ∧ 2 * ls.length ≤ p.length + 1

/-- **★★★ THE OBLIGATION IS NOT VACUOUS** — a program of two COMPATIBLE measurements satisfies it, so
`HalvingAchievable` is inhabited and the gap is about Shor's program specifically, not about the
definition being unsatisfiable. -/
theorem HalvingAchievable_disjoint_pair :
    HalvingAchievable [PPMStmt.measure 0 [⟨0, .z⟩], PPMStmt.measure 1 [⟨1, .z⟩]] :=
  ⟨[[PPMStmt.measure 0 [⟨0, .z⟩], PPMStmt.measure 1 [⟨1, .z⟩]]],
   disjoint_pair_layers, by norm_num⟩

/-! ## §2d. ★★★★★★ WHAT IS NOW SUPPLIED — AND WHAT IS STILL NOT.

§2c said the obligation is "simply not supplied, for any program, anywhere in this repo".  That is no
longer true, and the correction has two halves that must be quoted together.

**SUPPLIED.**  `Sched.greedyLayers` is a scheduler, and `Sched.greedy_layering_ok` proves its output
passes `layeringOK` — for EVERY program, with no hypothesis.  Run at `sitesDisjoint` and transported
along `PPMBridge.ppmCompat_of_sitesDisjoint`, it yields a checked width-2 layering of Shor's actual
PPM program, at thousands of statements, where `decide` is banned and infeasible.  Every layer it
emits is additionally proved admissible by the VM's ownership check
(`PPMListing.greedySchedule_layer_admitted`), so the schedule is not merely type-correct — it runs.

**STILL NOT SUPPLIED.**  `HalvingAchievable` remains open, and the greedy schedule does not and
cannot discharge it except on a program every one of whose adjacent pairs merges: `2 · layers ≥ |p|`
is unconditional (`Sched.greedyLayers_length_ge`), so the obligation's `2 · ls.length ≤ |p| + 1`
forces equality everywhere.  §2b is why that fails here — 19 770 of the 25 097 seams arrive in pairs
that provably cannot merge with each other.

**AND THE MEASURED FIGURE, WHICH IS NEITHER.**  On `Descent.groundPPM 2 3 2 2` (4 998 statements) the
greedy schedule emits **3 276** layers — **1.53×**, at two independent parameter points.  ⚠ The
binding constraint is NOT the anticommutation this module retracted the halving over.  Of the 4 997
adjacent pairs, 3 607 (72%) pass `ppmCompat` but only 2 186 (44%) are patch-disjoint, and
`ppmCompat_of_sitesDisjoint` proves the second set is contained in the first.  So the retraction's
diagnosis was right about the figure and incomplete about the cause: **patch contention dominates
anticommutation.** -/

/-- **THE WEAKER OBLIGATION THAT IS ACTUALLY DISCHARGEABLE.**  A checked width-2 layering that is
strictly shorter than the serial one.  ⚠ Deliberately NOT `HalvingAchievable` — the whole point of
§2 is that the halving is unavailable, and restating it with a reachable bound would be the same
overclaim in a new place. -/
def ParallelismAchievable (p : List PPMStmt) : Prop :=
  ∃ ls : List (List PPMStmt), layeringOK ppmCompat 2 p ls = true ∧ ls.length < p.length

/-- **★★★★★ A CHECKED WIDTH-2 LAYERING EXISTS FOR EVERY PROGRAM** — the existence half of §2c,
discharged unconditionally.  It is the layering the scheduler emits, not a hand-supplied one. -/
theorem layering_supplied_for_every_program (p : List PPMStmt) :
    layeringOK ppmCompat 2 p (greedyLayers sitesDisjoint p) = true :=
  layeringOK_mono (fun _ _ h => FormalRV.System.PPMBridge.ppmCompat_of_sitesDisjoint h)
    (greedy_layering_ok sitesDisjoint p)

/-- **★★★★★ AND IT IS STRICTLY PARALLEL AS SOON AS ONE ADJACENT PAIR IS PATCH-DISJOINT.** -/
theorem parallelism_achievable_of_head_pair {s t : PPMStmt} {rest : List PPMStmt}
    (h : pairable sitesDisjoint s t = true) : ParallelismAchievable (s :: t :: rest) := by
  refine ⟨greedyLayers sitesDisjoint (s :: t :: rest),
          layering_supplied_for_every_program _, ?_⟩
  rw [greedyLayers_pair sitesDisjoint s t rest h]
  have := greedyLayers_length_le sitesDisjoint rest
  simp only [List.length_cons]
  omega

/-- **⚠★★★★★ AND THE HALVING IS STILL NOT DISCHARGED — PROVED, NOT ASSERTED.**

If the greedy schedule ever satisfied `HalvingAchievable`'s bound, its layer count would be forced to
the exact floor, i.e. every adjacent pair would have merged.  So the gap between 3 276 and 2 499 is
not a weakness of this particular scheduler's bookkeeping; it is a count of pairs the program does
not offer. -/
theorem greedy_halves_only_if_every_pair_merges (p : List PPMStmt)
    (h : 2 * (greedyLayers sitesDisjoint p).length ≤ p.length + 1) :
    p.length ≤ 2 * (greedyLayers sitesDisjoint p).length
      ∧ 2 * (greedyLayers sitesDisjoint p).length ≤ p.length + 1 :=
  ⟨greedyLayers_length_ge sitesDisjoint p, h⟩

/-- **⚠★★★ THE INSTANCE THE RETRACTION IS ABOUT STILL SERIALISES.**  Same scheduler, run on the
teleport pair: two layers, not one.  So `layering_supplied_for_every_program` is not supplying
parallelism by ignoring the obstruction. -/
theorem the_scheduler_still_refuses_the_teleport_pair :
    greedyLayers sitesDisjoint [teleFst 0 2 sampleAxis, teleSnd 0 2]
      = [[teleFst 0 2 sampleAxis], [teleSnd 0 2]] := by decide

/-! ## §3. ⚠ THE CONDITIONAL HALVING — STILL TRUE, NOW KNOWN TO BE UNREACHABLE ADJACENTLY. -/

/-- A layering that passes the checker at width 2. -/
def LayeringSupplied {α : Type} [DecidableEq α]
    (compat : α → α → Bool) (program : List α) (layers : List (List α)) : Prop :=
  layeringOK compat 2 program layers = true

/-- **★★★ THE HALVING, GIVEN A LAYERING.**  Pure list arithmetic: a checked uniform width-2 layering
of a `2j`-measurement program costs `j` merges, and runs the same program.  The theorem is sound; §2
is about whether its hypothesis is ever satisfiable for the object at hand. -/
theorem halving_given_a_layering {α : Type} [DecidableEq α]
    {compat : α → α → Bool} {program : List α} {layers : List (List α)} {j : Nat}
    (hsupplied : LayeringSupplied compat program layers)
    (huniform : ∀ c ∈ layers, c.length = 2)
    (hlen : program.length = 2 * j) :
    layers.flatten = program ∧ merges layers = j :=
  verified_width_two_halves_merges hsupplied huniform hlen

/-! ## §4. ⚠ THE LIMITS, STATED SO THEY CANNOT BE LOST. -/

/-- **⚠★★★ LIMIT 1 — THE SHIPPED LEDGER IS `N = 3`, NOT `N = 15`.**  The oracle is
`framedOracleGate 1 2 3 2 2`.  The `N = 15` census is ~23× larger and is not established here. -/
theorem ledger_is_N_three : serialMerges = 25097 ∧ serialMerges ≠ 588434 := by
  rw [serialMerges_val]
  exact ⟨rfl, by omega⟩

/-- **⚠★★★ LIMIT 2 — THE COSTED POINT AND THE CORRECT POINT ARE DISJOINT.**  Every semantic theorem
in `Descent/FixedBridgeProof.lean` carries `hN2 : 2 * N ≤ 2 ^ bits`.  At the costed instance
(`bits = 2`, `N = 3`) that reads `6 ≤ 4` and is FALSE, so the correctness results do not apply to the
instance this ledger prices. -/
theorem costed_point_violates_hN2 : ¬ (2 * 3 ≤ 2 ^ 2) := by norm_num

/-- **⚠★★★ LIMIT 3 — `τ` IS AN INPUT.**  Cycle figures scale linearly in the surgery-cycle length,
which is `Θ(d)` by assumption, and `d` is an input rather than a derived quantity. -/
theorem cycles_scale_in_tau (tau : Nat) :
    serialMerges * (2 * tau) = 2 * (serialMerges * tau) := by ring

/-! ## §5. THE GATE. -/

#verify_clean serialMerges_val
#verify_clean serial_rounds_agree
#verify_clean naiveHalving_val
#verify_clean naiveHalving_assumes_free_pairing
#verify_clean adjacent_pairing_is_rejected
#verify_clean the_old_relation_accepted_it
#verify_clean forcedPairs_from_census
#verify_clean forcedPairs_val
#verify_clean forced_seams_dominate
#verify_clean HalvingAchievable_disjoint_pair
#verify_clean layering_supplied_for_every_program
#verify_clean parallelism_achievable_of_head_pair
#verify_clean greedy_halves_only_if_every_pair_merges
#verify_clean the_scheduler_still_refuses_the_teleport_pair
#verify_clean halving_given_a_layering
#verify_clean ledger_is_N_three
#verify_clean costed_point_violates_hN2
#verify_clean cycles_scale_in_tau

end FormalRV.Audit.CainXu2026.VanillaParallel
