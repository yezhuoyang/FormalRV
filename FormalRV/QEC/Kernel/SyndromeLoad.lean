import FormalRV.QEC.Kernel.DeviceContract
import FormalRV.QEC.Codes.Surface.RotatedSurface
import FormalRV.QEC.Codes.Surface.RotatedSurfaceCount
import FormalRV.QEC.Parametric.ResourceLayers
import FormalRV.Verifier.ProofGate

/-!
# Syndrome load read off the code object

This module computes the syndrome load from the `CSSCode` itself: `patchChecks c` is the number of
X- and Z-checks one patch measures per round and `loadOf patches c = patches * patchChecks c`. It
proves the counts for the rotated surface code at `d = 3` and `d = 27` (`patchChecks_rotated3`,
`patchChecks_rotated27`, `load_at_27`: `728 * W`) and at every distance (`patchChecks_rotated`,
`loadOf_rotated`: `W * (d * d - 1)`). It states the requirement on a decoder's service as
`MeetsSyndromeLoad` and proves that the load exceeds any fixed service on a large enough board
(`load_exceeds_any_fixed_service`), and it relates the count
`ResourceLayers.rotatedPhys.checksPerRound`, which adds the seam check, to `loadOf`
(`rival_definitions_differ_by_the_seam`, `rival_off_by_one_at_3`).

Because the code is the argument, the load cannot disagree with the code: the formula
`W * (d * d - 1)` that `ShorResource.checksPerRoundAt` states is here a theorem about
`rotatedSurface d` (`loadOf_rotated`) rather than a documentary claim. Which of the two counts
(with or without the seam check) a consumer should use is a modelling decision; §4 only records
their exact relationship.

The fixed-distance counts are kernel `decide` proofs without `native_decide`. A rotated patch's
checks are a filtered `(d+1)²` face grid (`colourFaces`) and `hx` is that face list mapped to rows,
so `hx_length_eq_faces` rewrites the row count to a face count and the kernel never builds the
rows. Only `valid`, which inspects every row, needs them. The every-distance count comes from
`Codes.Surface.RotatedSurfaceCount`; it says nothing about validity, which is proved only at fixed
distances (see §5).
-/

namespace FormalRV.QEC.Kernel.SyndromeLoad

open FormalRV.QEC.Kernel
open FormalRV.QEC.Codes.Surface

/-! ## §1. The load, from the code. -/

/-- Stabilizer checks one patch of code `c` measures per round: its X-checks plus its Z-checks.
Read off the `CSSCode`, not computed from `d`. -/
def patchChecks (c : CSSCode) : Nat := c.hx.length + c.hz.length

/-- **The board's syndrome load per round** — every resident patch, every round.  Grounded by
construction: the code object is an argument, so no formula can drift from it. -/
def loadOf (patches : Nat) (c : CSSCode) : Nat := patches * patchChecks c

/-! ## §2. Grounded, at the distance the kernel can check. -/

/-- **The `d = 3` rotated patch measures 8 checks** — from the code, in the kernel. -/
theorem patchChecks_rotated3 : patchChecks (rotatedSurface 3) = 8 := by
  simp only [patchChecks]
  decide

/-- ...and `8 = 3² − 1`, so the formula the rest of the layer uses is correct here, not merely
consistent-looking. -/
theorem rotated3_matches_formula : patchChecks (rotatedSurface 3) = 3 * 3 - 1 := by
  rw [patchChecks_rotated3]

/-- **A board of `W` `d = 3` patches carries `8W` checks per round**, at every `W` — the load
statement, grounded in the code object rather than in an arithmetic definition. -/
theorem load_rotated3 (W : Nat) : loadOf W (rotatedSurface 3) = 8 * W := by
  rw [loadOf, patchChecks_rotated3, Nat.mul_comm]

/-- **And the load reads the board** — twice the patches is twice the load, so it is not a
constant wearing a parameter. -/
theorem load_reads_the_board (W : Nat) (hW : 0 < W) :
    loadOf W (rotatedSurface 3) < loadOf (2 * W) (rotatedSurface 3) := by
  rw [load_rotated3, load_rotated3]
  omega

/-! ## §3. The criticism, in its only defensible form.

Not "Vanilla Shor is infeasible" — that was vacuous and misattributed.  Not "the decoder is k×
short" — that compared our own invented budget against itself.  What survives is a requirement,
parametric in the board and the code, with the distance-27 check count carried as a hypothesis
because the kernel cannot discharge it. -/

/-- **The syndrome requirement.**  A machine running `W` patches of code `c` for `cycles` rounds
must retire `loadOf W c` checks every round; if its decoder services fewer, it cannot keep up.

Stated as a conditional on the machine's service rate — the form that needs no invented constant. -/
def MeetsSyndromeLoad (service W : Nat) (c : CSSCode) : Prop := loadOf W c ≤ service

/-- **The requirement binds**: a board large enough exceeds any fixed service rate.  So "the
decoder must scale with the board" is a theorem, not a slogan. -/
theorem load_exceeds_any_fixed_service (service : Nat) :
    ¬ MeetsSyndromeLoad service (service + 1) (rotatedSurface 3) := by
  rw [MeetsSyndromeLoad, load_rotated3]
  omega

/-- **And it is satisfiable** — a small board meets a generous rate, so the predicate is not
vacuously false. -/
theorem small_board_meets_load : MeetsSyndromeLoad 1000 100 (rotatedSurface 3) := by
  rw [MeetsSyndromeLoad, load_rotated3]
  omega

/-- **The `d = 27` patch measures 728 checks — in the kernel.**

Was a hypothesis, because the repository proved it only by `native_decide`.  The count is now kernel-
clean (see the header), so this is discharged outright. -/
theorem patchChecks_rotated27 : patchChecks (rotatedSurface 27) = 728 := by
  obtain ⟨-, hx, hz⟩ := rotatedSurface27_counts
  rw [patchChecks, hx, hz]

/-- **At `d = 27` a board of `W` patches carries `728 W` checks per round** — no hypothesis, no
`native_decide`, read off the code object. -/
theorem load_at_27 (W : Nat) : loadOf W (rotatedSurface 27) = 728 * W := by
  rw [loadOf, patchChecks_rotated27, Nat.mul_comm]

/-- **And the comparison that killed the original framing, grounded.**

GE2021's own board in our verified model is `226 · 63 = 14 238` patches; the Vanilla Shor board we
costed is `10 240`.  So the paper's published machine carries the larger syndrome load — 39% more.
A load-based objection therefore cannot be a criticism of our algorithm, and cannot be a criticism of
GE2021's either: it is a property of surface-code machines at this scale.

Unconditional: both sides read the same kernel-verified check count. -/
theorem ge2021_board_load_exceeds_ours :
    loadOf 10240 (rotatedSurface 27) < loadOf 14238 (rotatedSurface 27)
      ∧ loadOf 14238 (rotatedSurface 27) = 10365264 := by
  rw [load_at_27 10240, load_at_27 14238]
  exact ⟨by decide, by decide⟩

/-! ## §4. The rival definition, reconciled. -/

/-- **The two check-count models differ by exactly one — the seam check.**

`ResourceLayers.rotatedPhys.checksPerRound k d = k(d²−1) + 1` counts the merge's own seam check;
`loadOf` counts only the patches.  Both are defensible; they must not both be live without the
relationship being written down.

`Gadgets.progChecks ResourceLayers.rotatedPhys` (as `ShorD25` uses it) counts with `rotatedPhys`;
the `checksPerCycle` that `ShorFeasible` passes to `DeviceContract.Feasible` is `loadOf`.  Reconciling
them is a modelling decision, not an arithmetic one — recorded here rather than silently resolved. -/
theorem rival_definitions_differ_by_the_seam (k d : Nat) :
    FormalRV.QEC.Parametric.ResourceLayers.rotatedPhys.checksPerRound k d
      = k * (d * d - 1) + 1 := rfl

/-- ...and at `d = 3` the difference is visible against the grounded count. -/
theorem rival_off_by_one_at_3 (k : Nat) :
    FormalRV.QEC.Parametric.ResourceLayers.rotatedPhys.checksPerRound k 3
      = loadOf k (rotatedSurface 3) + 1 := by
  rw [rival_definitions_differ_by_the_seam, loadOf, patchChecks_rotated3]

/-! ## §5. The parametric count.

`Codes.Surface.RotatedSurfaceCount` proves

    (rotatedSurface d).hx.length + (rotatedSurface d).hz.length = d² − 1        for every `d`

parity-free (the two boundary leftovers are a predicate and its negation over the same list, so
neither `Odd d` nor a case on `d % 2` appears).  Everything below is a corollary, so a distance
sweep does not extrapolate decided instances, and `patchChecks_rotated27` above is an instance of
`patchChecks_rotated` rather than an independent `decide`.

What is still instance-wise: `rotatedSurface d` being a valid CSS code is proved at
`d ∈ {3, 5, 7, 27}` only (`rotatedSurface{3,5,7,27}_valid`, and 5/7 by `native_decide`).  The count
is what a bandwidth argument consumes; validity is what a fault-tolerance argument consumes.  Do not
quote this section as evidence for the latter. -/

/-- **The rotated patch carries `d² − 1` checks at every distance.** -/
theorem patchChecks_rotated (d : Nat) : patchChecks (rotatedSurface d) = d * d - 1 :=
  FormalRV.QEC.Codes.Surface.rotatedSyndromeQubits_eq d

/-- **And a board of `W` patches carries `W(d² − 1)` checks per round, parametrically.**

This is the theorem the VM's `checks_per_block` is required to agree with — at any distance. -/
theorem loadOf_rotated (W d : Nat) : loadOf W (rotatedSurface d) = W * (d * d - 1) := by
  rw [loadOf, patchChecks_rotated]

/-- **The parametric count is not vacuous** — it really does vary with `d`, and the two
distances the shipped presets use are 4.6× apart.  A constant would have satisfied neither. -/
theorem count_varies_with_distance :
    patchChecks (rotatedSurface 3) = 8 ∧ patchChecks (rotatedSurface 27) = 728
      ∧ patchChecks (rotatedSurface 51) = 2600 := by
  refine ⟨patchChecks_rotated3, patchChecks_rotated27, ?_⟩
  rw [patchChecks_rotated]

/-! ## §6. The gate. -/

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
