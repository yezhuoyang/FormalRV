/-
  FormalRV.QEC.Kernel.SyndromeLoad
  ────────────────────────────────
  **THE SYNDROME LOAD, READ OFF THE CODE OBJECT.**

  `ShorResource.checksPerRoundAt W d = W * (d*d - 1)` is a FORMULA.  Its agreement with the rotated
  surface code was documentary — `SystemGaps` imported no code module, and there was no theorem
  linking the two.  An audit of our own work flagged it, together with a rival definition elsewhere
  in the tree that differs by one.

  This module removes the formula.  The load is computed from `CSSCode` itself:

      loadOf patches c = patches * (c.hx.length + c.hz.length)

  so `loadOf W (rotatedSurface d)` is grounded by construction — there is no arithmetic to disagree
  with the code, because the code is the argument.

  ## ⚠ WHAT IS KERNEL-CLEAN AND WHAT IS NOT

  The rotated patch's check count is a filtered `(d+1)²` face grid (`colourFaces`), and this
  repository has NO parametric theorem counting it.  What exists is:

      d = 3   `rotatedSurface3_counts`   kernel `decide`   — 4 + 4 = 8
      d = 5   `rotated5_physical`        kernel `decide`
      d = 27  `rotatedSurface27_counts`  kernel `decide`   — 364 + 364 = 728

  ⚠ ALL THREE ARE NOW KERNEL-CLEAN.  `d = 5` and `d = 27` were `native_decide` until the counts were
  optimised: `hx` is `(colourFaces d _).map suppRow`, so asking for `hx.length` directly forced the
  kernel to build 364 × 729 ≈ 265 000 booleans per axis.  `List.length_map` makes the rows
  unnecessary — counting `colourFaces 27 _` is a filter over `28² = 784` pairs, which the kernel does
  comfortably.  `RotatedSurface.hx_length_eq_faces` is the rewrite; `native_decide` was never needed
  for a COUNT, only for `valid`, which genuinely inspects every row.

  So the `d = 27` load figure below is now proved outright rather than carried as a hypothesis.

  ## ⚠ THE RIVAL DEFINITION, RECONCILED

  `Parametric.ResourceLayers.rotatedPhys.checksPerRound k d = k*(d*d − 1) + 1` — one MORE than
  `loadOf`, the extra being the seam check.  `Timing.decoderKeepsUp` uses that version while
  `DeviceContract.Feasible` uses this one.  §4 proves the exact relationship rather than leaving two
  numbers in the tree; picking one is a modelling decision recorded there.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §6.
-/
import FormalRV.QEC.Kernel.DeviceContract
import FormalRV.QEC.Codes.Surface.RotatedSurface
import FormalRV.QEC.Codes.Surface.RotatedSurfaceCount
import FormalRV.QEC.Parametric.ResourceLayers
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.SyndromeLoad

open FormalRV.QEC.Kernel
open FormalRV.QEC.Codes.Surface

/-! ## §1. The load, from the code. -/

/-- Stabilizer checks ONE patch of code `c` measures per round: its X-checks plus its Z-checks.
Read off the `CSSCode`, not computed from `d`. -/
def patchChecks (c : CSSCode) : Nat := c.hx.length + c.hz.length

/-- **THE BOARD'S SYNDROME LOAD PER ROUND** — every resident patch, every round.  Grounded by
construction: the code object is an argument, so no formula can drift from it. -/
def loadOf (patches : Nat) (c : CSSCode) : Nat := patches * patchChecks c

/-! ## §2. ★★ GROUNDED, AT THE DISTANCE THE KERNEL CAN CHECK. -/

/-- **★★ THE `d = 3` ROTATED PATCH MEASURES 8 CHECKS** — from the code, in the kernel. -/
theorem patchChecks_rotated3 : patchChecks (rotatedSurface 3) = 8 := by
  simp only [patchChecks]
  decide

/-- ...and `8 = 3² − 1`, so the formula the rest of the layer uses is CORRECT here, not merely
consistent-looking. -/
theorem rotated3_matches_formula : patchChecks (rotatedSurface 3) = 3 * 3 - 1 := by
  rw [patchChecks_rotated3]

/-- **★★ A BOARD OF `W` `d = 3` PATCHES CARRIES `8W` CHECKS PER ROUND**, at every `W` — the load
statement, grounded in the code object rather than in an arithmetic definition. -/
theorem load_rotated3 (W : Nat) : loadOf W (rotatedSurface 3) = 8 * W := by
  rw [loadOf, patchChecks_rotated3, Nat.mul_comm]

/-- **★ AND THE LOAD READS THE BOARD** — twice the patches is twice the load, so it is not a
constant wearing a parameter. -/
theorem load_reads_the_board (W : Nat) (hW : 0 < W) :
    loadOf W (rotatedSurface 3) < loadOf (2 * W) (rotatedSurface 3) := by
  rw [load_rotated3, load_rotated3]
  omega

/-! ## §3. ★★ THE CRITICISM, IN ITS ONLY DEFENSIBLE FORM.

Not "Vanilla Shor is infeasible" — that was vacuous and misattributed.  Not "the decoder is k×
short" — that compared our own invented budget against itself.  What survives is a REQUIREMENT,
parametric in the board and the code, with the distance-27 check count carried as a HYPOTHESIS
because the kernel cannot discharge it. -/

/-- **★★ THE SYNDROME REQUIREMENT.**  A machine running `W` patches of code `c` for `cycles` rounds
must retire `loadOf W c` checks every round; if its decoder services fewer, it cannot keep up.

Stated as a conditional on the machine's service rate — the form that needs no invented constant. -/
def MeetsSyndromeLoad (service W : Nat) (c : CSSCode) : Prop := loadOf W c ≤ service

/-- **★★ THE REQUIREMENT BINDS**: a board large enough exceeds any fixed service rate.  So "the
decoder must scale with the board" is a theorem, not a slogan. -/
theorem load_exceeds_any_fixed_service (service : Nat) :
    ¬ MeetsSyndromeLoad service (service + 1) (rotatedSurface 3) := by
  rw [MeetsSyndromeLoad, load_rotated3]
  omega

/-- **★ AND IT IS SATISFIABLE** — a small board meets a generous rate, so the predicate is not
vacuously false. -/
theorem small_board_meets_load : MeetsSyndromeLoad 1000 100 (rotatedSurface 3) := by
  rw [MeetsSyndromeLoad, load_rotated3]
  omega

/-- **★★ THE `d = 27` PATCH MEASURES 728 CHECKS — IN THE KERNEL.**

Was a hypothesis, because the repository proved it only by `native_decide`.  The count is now kernel-
clean (see the header), so this is discharged outright. -/
theorem patchChecks_rotated27 : patchChecks (rotatedSurface 27) = 728 := by
  obtain ⟨-, hx, hz⟩ := rotatedSurface27_counts
  rw [patchChecks, hx, hz]

/-- **★★ AT `d = 27` A BOARD OF `W` PATCHES CARRIES `728 W` CHECKS PER ROUND** — no hypothesis, no
`native_decide`, read off the code object. -/
theorem load_at_27 (W : Nat) : loadOf W (rotatedSurface 27) = 728 * W := by
  rw [loadOf, patchChecks_rotated27, Nat.mul_comm]

/-- **★★ AND THE COMPARISON THAT KILLED THE ORIGINAL FRAMING, GROUNDED.**

GE2021's own board in our verified model is `226 · 63 = 14 238` patches; the Vanilla Shor board we
costed is `10 240`.  So the paper's published machine carries the LARGER syndrome load — 39% more.
A load-based objection therefore cannot be a criticism of our algorithm, and cannot be a criticism of
GE2021's either: it is a property of surface-code machines at this scale.

Unconditional: both sides read the same kernel-verified check count. -/
theorem ge2021_board_load_exceeds_ours :
    loadOf 10240 (rotatedSurface 27) < loadOf 14238 (rotatedSurface 27)
      ∧ loadOf 14238 (rotatedSurface 27) = 10365264 := by
  rw [load_at_27 10240, load_at_27 14238]
  exact ⟨by decide, by decide⟩

/-! ## §4. ★★ THE RIVAL DEFINITION, RECONCILED. -/

/-- **★★ THE TWO CHECK-COUNT MODELS DIFFER BY EXACTLY ONE — the seam check.**

`ResourceLayers.rotatedPhys.checksPerRound k d = k(d²−1) + 1` counts the merge's own seam check;
`loadOf` counts only the patches.  Both are defensible; they must not both be live without the
relationship being written down.

`Timing.decoderKeepsUp` uses `rotatedPhys`; `DeviceContract.Feasible` uses `loadOf`.  Reconciling
them is a modelling decision, not an arithmetic one — recorded here rather than silently resolved. -/
theorem rival_definitions_differ_by_the_seam (k d : Nat) :
    FormalRV.QEC.Parametric.ResourceLayers.rotatedPhys.checksPerRound k d
      = k * (d * d - 1) + 1 := rfl

/-- ...and at `d = 3` the difference is visible against the grounded count. -/
theorem rival_off_by_one_at_3 (k : Nat) :
    FormalRV.QEC.Parametric.ResourceLayers.rotatedPhys.checksPerRound k 3
      = loadOf k (rotatedSurface 3) + 1 := by
  rw [rival_definitions_differ_by_the_seam, loadOf, patchChecks_rotated3]

/-! ## §5. ★★★ THE PARAMETRIC COUNT — CLOSED.

This section used to record the family-level count as the open obligation: every load figure was
kernel-clean AT THE DISTANCES IT NAMED, and a distance SWEEP was therefore extrapolating decided
instances.  `Codes.Surface.RotatedSurfaceCount` now proves

    (rotatedSurface d).hx.length + (rotatedSurface d).hz.length = d² − 1        for EVERY `d`

parity-free (the two boundary leftovers are a predicate and its negation over the same list, so
neither `Odd d` nor a case on `d % 2` appears).  Everything below is a corollary, and
`patchChecks_rotated27` above is now a redundant instance of `patchChecks_rotated` rather than an
independent `decide`.

⚠ WHAT IS STILL INSTANCE-WISE: `rotatedSurface d` being a VALID CSS code is proved at
`d ∈ {3, 5, 7, 27}` only (`rotatedSurface{3,5,7,27}_valid`, and 5/7 by `native_decide`).  The COUNT
is what a bandwidth argument consumes; VALIDITY is what a fault-tolerance argument consumes.  Do not
quote this section as evidence for the latter. -/

/-- **★★★ THE ROTATED PATCH CARRIES `d² − 1` CHECKS AT EVERY DISTANCE.** -/
theorem patchChecks_rotated (d : Nat) : patchChecks (rotatedSurface d) = d * d - 1 :=
  FormalRV.QEC.Codes.Surface.rotatedSyndromeQubits_eq d

/-- **★★★ AND A BOARD OF `W` PATCHES CARRIES `W(d² − 1)` CHECKS PER ROUND, PARAMETRICALLY.**

This is the theorem the VM's `checks_per_block` is now required to agree with — at ANY distance,
not just at the one that was decided. -/
theorem loadOf_rotated (W d : Nat) : loadOf W (rotatedSurface d) = W * (d * d - 1) := by
  rw [loadOf, patchChecks_rotated]

/-- **★ THE PARAMETRIC COUNT IS NOT VACUOUS** — it really does vary with `d`, and the two
distances the shipped presets use are 4.6× apart.  A constant would have satisfied neither. -/
theorem count_varies_with_distance :
    patchChecks (rotatedSurface 3) = 8 ∧ patchChecks (rotatedSurface 27) = 728
      ∧ patchChecks (rotatedSurface 51) = 2600 := by
  refine ⟨patchChecks_rotated3, patchChecks_rotated27, ?_⟩
  rw [patchChecks_rotated]

/-! ## §6. THE GATE. -/

#verify_clean patchChecks_rotated3
#verify_clean rotated3_matches_formula
#verify_clean load_rotated3
#verify_clean load_reads_the_board
#verify_clean load_exceeds_any_fixed_service
#verify_clean small_board_meets_load
#verify_clean patchChecks_rotated27
#verify_clean load_at_27
#verify_clean ge2021_board_load_exceeds_ours
#verify_clean rival_definitions_differ_by_the_seam
#verify_clean rival_off_by_one_at_3
#verify_clean patchChecks_rotated
#verify_clean loadOf_rotated
#verify_clean count_varies_with_distance

end FormalRV.QEC.Kernel.SyndromeLoad
