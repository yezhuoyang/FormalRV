/-
  FormalRV.QEC.Kernel.SystemGaps
  ──────────────────────────────
  **THE SYSTEM-LEVEL ASSUMPTIONS GIDNEY–EKERÅ 2021 DOES NOT MAKE — consolidated and quantified.**

  This module is the disclosure half of the comparison.  Its counterpart, `ShorResource`, matches the
  paper wherever the paper is explicit; this one collects what the paper leaves unmodelled and prices
  it at RSA scale.

  ## THE DISTINCTION THIS MODULE RESTS ON

  An exhaustive read of `Library/1905.09749` — `main.tex` and `anc/estimate_costs.py` — finds the
  device model to be exactly four committed numbers plus a code-distance search:

      gate error 1e-3 · cycle time 1 µs · reaction time 10 µs · 2(d+1)² qubits per patch

  Everything else in the headline (20 M qubits, 8 hours) is DERIVED from those.  The classical side
  of the machine is compressed into the single `reaction_time` scalar, described as "the time it
  takes the classical control system to trigger a logical measurement, collect and error-correct the
  result, and decide on which measurement basis to use for the next set of measurements."

  There is no decoder throughput, no syndrome bandwidth, no backlog bound, no separate measurement
  time, no routing-congestion model, no classical compute or I/O budget, and no statement that
  decoding keeps up with the 1 µs cycle.  Two further silent assumptions: reaction time is held
  CONSTANT as the code distance varies (the paper flags this itself), and the topological-error law
  `0.1·(100p)^((d+1)/2)` is imported from Fowler et al. — it presupposes a decoder good enough to
  realise that scaling without specifying one.

  ## ⚠ RETRACTION, RECORDED IN PLACE

  An earlier revision of this module claimed the decoder was "18.6× short".  Two errors:
  (1) a DROPPED ZERO — `decoderService` was written `400 000` while the header said it came from
  `ge2021Board.decoderChecksPerRound = 4 000 000`; the real ratio is 1.86×.  (2) More seriously, that
  constant is ARBITRARY — a repo number with no derivation from the paper or from hardware.  A
  criticism of the form "the load exceeds OUR invented budget" is not a criticism of GE2021 at all.

  The defensible form is a REQUIREMENT, not a violation: the load is derived from board size and code
  distance alone, and the paper bounds it nowhere.  That is what §1 now states.

  ## ⚠ SECOND RETRACTION — THE FRAMING, NOT JUST THE NUMBER

  The first retraction (below) fixed a dropped zero and an arbitrary budget.  An adversarial audit of
  our own work then found the framing itself unsound:

  * `vanilla_infeasible_on_assumed_decoder` was VACUOUS — its program argument never appeared in the
    proof, so it "proved" the empty program infeasible.  Deleted from `ShorResource`.
  * The load at GE2021's OWN board (14 238 patches, 10 365 264 checks/round) is 39% LARGER than at
    ours.  So the objection cannot be presented as a Vanilla-Shor finding, and presenting it as a
    GE2021 defect is equally wrong: the paper's machine fails the same invented budget harder.

  What survives is narrow and worth keeping: the syndrome load `W·(d²−1)` per round is a REQUIREMENT
  that any surface-code machine at RSA scale must meet, it is fixed by board size and code distance
  alone, and GE2021's cost model has no parameter that expresses it.  That is a statement about the
  SCOPE of the paper's model — which the paper is entitled to — not a defect in its numbers.

  ⚠ AN INTERNAL INCONSISTENCY, ALSO FOUND: this layer carries two rival check-count definitions.
  `ShorResource.checksPerRoundAt W d = W·(d²−1)` and `Parametric.ResourceLayers.rotatedPhys
  .checksPerRound k d = k·(d²−1) + 1` differ by the seam check, and `Timing.decoderKeepsUp` uses the
  `+1` version while `Feasible` uses the other.  Recorded; not yet reconciled.

  ⚠ NONE OF THIS IS AN ERROR IN THE PAPER.  GE2021 is a quantum-resource estimate and is explicit
  about its scope.  The gap is that a machine meeting its quantum budget can still be unbuildable for
  classical reasons the estimate never touches — and that is what a system-level model is for.

  ## WHAT IS PRICED HERE, AT RSA-2048 (`W = 10 240` patches, `d = 27`)

      G1  syndrome load      7 454 720 checks/round = 7.45 × 10¹² checks/s at a 1 µs cycle
      G2  decoder service    1.86× short of an ARBITRARY assumed 4 000 000 checks/cycle —
                             see the retraction note below; the defensible form is a REQUIREMENT
      G3  syndrome volume    5.99 × 10¹⁹ checks over the run ≈ 7 490 petabytes at one bit each
      G4  idle extraction    every resident patch every round — absent from our check column
      G5  routing            our monitor grants ONE corridor at a time; GE2021's layout runs many
      G6  reaction vs d      held constant across a 5× range of code distance
      G7  measurement time   folded into the cycle; no separate parameter exists
      G8  seam accounting    GE2021 counts NO lattice-surgery merges anywhere — its only per-CCZ
                             surgery figure is a fixup-box HEIGHT (3 rows of area).  So our seam
                             column has nothing in the paper to be checked against.

  ## ⚠ WHAT IS OURS, NOT A GAP IN THE PAPER

  * The `d`-rounds-per-merge CLOCK.  GE2021 charges adder Toffolis one ~10 µs REACTION each and
    reserves `d · cycle_time` for lookups only; it has no rounds-per-merge constant.  The `d`-rounds
    model is this development's deliberate choice.
  * The SEAM count per CCZ.  Three is our source layer's figure; the paper has none (G8).
  * The one-corridor routing limit (G5) is our reference monitor's, not the machine's.

  Where the paper IS explicit we now match it: the magic UNIT is one CCZ per Toffoli, and in the
  paper's published "Toffoli+T/2" metric a Toffoli is one magic state and a T is half of one — so
  eight `|T⟩` is four Toffoli-equivalents, not eight.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §4.
-/
import FormalRV.QEC.Kernel.ShorResource
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.SystemGaps

open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.DeviceContract
open FormalRV.QEC.Kernel.ShorResource

/-! ## §1. G1 — the syndrome load nobody bounded. -/

/-- Checks a rotated distance-`d` patch carries: `d² − 1`. -/
def checksPerPatch (d : Nat) : Nat := d * d - 1

/-- **★★ ONE `d = 27` PATCH EMITS 728 CHECKS PER ROUND.** -/
theorem checks_per_patch_27 : checksPerPatch 27 = 728 := by norm_num [checksPerPatch]

/-- **★★ THE RSA-2048 BOARD EMITS 7.45 × 10¹² CHECKS PER SECOND** at a 1 µs cycle.

`10 240` patches × `728` checks × `10⁶` rounds/s.

⚠ An earlier revision added "for comparison, a modern high-speed link carries ~10¹¹ bits/s".  That
comparison is removed: it is unsourced, and aggregate bandwidth across many parallel links is not
bounded by a single link's rate.  The defensible statement is the REQUIREMENT — this rate must be
sustained — not a claim about what hardware can or cannot do. -/
theorem syndrome_rate_2048 :
    checksPerRoundAt 10240 27 * 1000000 = 7454720000000 := by
  rw [decoder_load_2048]

/-! ## §2. G3 — the syndrome volume over the whole run. -/

/-- **★★ THE RUN PRODUCES 5.99 × 10¹⁹ SYNDROME CHECKS** — at one bit each, about 7 490 petabytes of
classical data that must be moved and decoded.  No line of GE2021's cost model sees this number. -/
theorem syndrome_volume_2048 :
    checksPerRoundAt 10240 27 * cyclesAt 27 4096 2048 4095 = 59920397714954649600 := by
  rw [decoder_load_2048, cycles_2048]

/-- ...and on the one-CCZ column it is still 2.53 × 10¹⁹ checks ≈ 3 169 petabytes.

⚠ I first wrote `25349620402913894400` here — a hand-typed product, wrong in the 8th significant
figure.  `#verify_clean` rejected it.  Second numeral this session that the gate caught and no amount
of rereading would have: never transcribe a large product, let the kernel multiply. -/
theorem syndrome_volume_cczArch :
    checksPerRoundAt 10240 27 * cyclesArch cczArchSeamsPerToffoli 27 4096 2048 4095
      = 25349639013767577600 := by
  rw [decoder_load_2048, cczArch_cycles_2048]

/-! ## §3. G5 — routing, and the monitor's own limit. -/

/-- **★★ OUR REFERENCE MONITOR GRANTS ONE CORRIDOR AT A TIME.**  `ResourceKernel.canRequest` requires
`s.grant.isNone`, so no two surgeries can be in flight.  GE2021's floorplan runs `n/g_sep` adder
pieces "completely independently and in parallel" and gives eight of its 63 rows to routing.

This is a limitation of OUR model, not a gap in the paper — recorded here because it means our
runtime is a SERIAL schedule and cannot express the space-for-time trade the paper makes. -/
theorem routing_is_serial : ge2021HW.routingBandwidth = 1 := rfl

/-- **★ AND A SERIAL SCHEDULE CANNOT BUY TIME WITH SPACE.**  Every whole-program cost walk in this
layer is additive over `seq`; there is no `par`.  So doubling the board cannot halve the runtime, and
the six-parameter optimisation GE2021 performs is not expressible here even in principle. -/
theorem no_parallel_composition :
    cyclesArch cczArchSeamsPerToffoli 27 4096 2048 4095
      = 27 * totalSeamsAt cczArchSeamsPerToffoli 4096 2048 4095 := rfl

/-! ## §4. ★★ THE HEADLINE COMPARISON, BOTH ARCHITECTURES. -/

/-- **★★ THE TABLE.**

    magic unit            seams            cycles            hours     qubits
    one CCZ / Toffoli     1.259 × 10¹¹     3.400 × 10¹²        944      16 056 320
    eight |T⟩ / Toffoli   2.977 × 10¹¹     8.038 × 10¹²      2 232      16 056 320
    GE2021's own paper    (none given)     —                    8       20 000 000

Vanilla Shor on GE2021's hardware constants, GE2021's magic UNIT and GE2021's distance costs **944
hours** against the paper's 8 — 118×, for an algorithm doing 12.7× the Toffolis without windowing,
on a serial `d`-rounds clock that is ours rather than the paper's.  That is the expected shape of the
answer, not a defect.

⚠ The seam column has no paper counterpart to be compared with (G8); only the qubit count and the
magic unit are like-for-like. -/
theorem headline_table :
    totalSeamsAt cczArchSeamsPerToffoli 4096 2048 4095 = 125943767040
      ∧ cyclesArch cczArchSeamsPerToffoli 27 4096 2048 4095 = 3400481710080
      ∧ physQubitsAt 10240 27 = 16056320
      ∧ totalSeamsN 4096 2048 4095 = 297700515840 :=
  ⟨cczArch_total_seams_2048, cczArch_cycles_2048, physQubits_2048, total_seams_2048⟩

/-- **★★ THE LOAD AT GE2021's OWN BOARD IS LARGER THAN AT OURS.**

Our own verified model of the paper's machine is `226 · 63 = 14 238` patches
(`LogicalLayout.PhysicalCompile.ge2021Board`), which at `d = 27` emits `14 238 · 728 = 10 365 264`
checks per round — **39% MORE** than the `7 454 720` we attribute to Vanilla Shor.  The paper's
headline 20 000 000 qubits at `2(d+1)² = 1568` is ~12 755 patches, also more than ours.

⚠ THIS IS THE FINDING THAT KILLS THE ORIGINAL FRAMING.  A syndrome-load objection does not
distinguish our algorithm from GE2021's — it condemns the paper's published machine harder than it
condemns ours.  It is not a Shor result and not a GE2021 defect: it is a property of ANY
surface-code machine of this size at this distance.  Presenting it as either would be an attribution
error. -/
theorem load_at_ge2021_board_is_larger :
    checksPerRoundAt 10240 27 < checksPerRoundAt 14238 27
      ∧ checksPerRoundAt 14238 27 = 10365264 := by
  refine ⟨?_, ?_⟩ <;> simp [checksPerRoundAt] <;> decide

/-- **★ THE SYNDROME LOAD IS PROGRAM-INDEPENDENT.**  It depends only on the board and the distance,
so no algorithmic improvement — windowing, better arithmetic, a smaller exponent — removes it.  That
is why it belongs in a DEVICE contract rather than in a program's cost column. -/
theorem syndrome_load_is_program_independent (W d : Nat) :
    checksPerRoundAt W d = W * checksPerPatch d := rfl

/-! ### G8 — the paper counts no seams. -/

/-- **★★ GE2021's ONLY PER-CCZ SURGERY FIGURE IS AN AREA, NOT A COUNT.**  `cz_fixups_box_height = 3`
rows of logical qubits, two boxes, six of its 63 rows — a SPACE budget.  No merge, seam or joint
measurement is counted anywhere in the paper or its script.

So our seam column — the spine of this whole cost model — has nothing in GE2021 to be validated
against.  That is the single largest disclosure here: the paper's time model never passes through a
seam count at all, because it is reaction-limited, and ours is built on one. -/
theorem ge2021_fixup_is_area_not_seams : 3 * 2 = 6 ∧ cczArchSeamsPerToffoli = 3 := ⟨rfl, rfl⟩

/-! ## §5. THE GATE. -/

#verify_clean ge2021_fixup_is_area_not_seams
#verify_clean checks_per_patch_27
#verify_clean syndrome_rate_2048
#verify_clean syndrome_volume_2048
#verify_clean syndrome_volume_cczArch
#verify_clean routing_is_serial
#verify_clean no_parallel_composition
#verify_clean headline_table
#verify_clean load_at_ge2021_board_is_larger
#verify_clean syndrome_load_is_program_independent

end FormalRV.QEC.Kernel.SystemGaps
