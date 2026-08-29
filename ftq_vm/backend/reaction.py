"""Reaction time, DERIVED from the classical system instead of assumed.

WHY THIS EXISTS
---------------
Both Gidney papers assume a surface-code cycle time of 1 us and, separately, a control-system
**reaction time of 10 us** (GE2021 L75; Gidney 2025 L91, L1223).  That constant carries the whole
runtime of a reaction-limited computation: GE2021's addition costs
`2(dsep+dpad) * 10us ~ 22 ms` (L873), and its factory bank is sized at 14 per piece precisely "to
run at the reaction limited rate" (L800).

It is an ASSUMPTION, not a derivation — and the paper says so itself:

    "it does not account for ... the spacetime tradeoffs being made hav[ing] to change due to the
     reaction time of the control system staying constant as the code distance changes"   (L1056)

That is the opening.  GE2021 defines the reaction time operationally (L1818):

    "the amount of time it takes the classical control system to TRIGGER a logical measurement,
     COLLECT and ERROR-CORRECT the result, and DECIDE on which measurement basis to use for the
     next set of measurements"

Four stages — and two of them are not constants at all.  Collecting the result means shipping
`rounds x checks` bits off the chip, and error-correcting it means processing that same volume.
Both scale as **d^3** (`d` rounds of `d^2 - 1` checks), while the assumed total stays at 10 us.

So we can do better than assume: given a readout bandwidth and a decoder throughput, the reaction
time FOLLOWS.  And running the derivation backwards gives something the papers never state — the
classical performance their 10 us silently requires.

WHAT IS DERIVED AND WHAT IS STILL ASSUMED
-----------------------------------------
DERIVED from declared machine parameters:  collect (volume / bandwidth), error-correct
(volume / throughput).
STILL ASSUMED, because they are genuinely constants of the apparatus:  trigger latency, signal
propagation, decide latency.  They are separate fields so that they cannot hide inside a headline.

⚠ The decoder term assumes throughput-limited decoding: work proportional to the syndrome volume,
at a declared rate.  A real decoder also has a latency floor and can be superlinear on hard
instances.  Those two push the true figure UP.

⚠⚠ AND THE STATED DIRECTION OF CONSERVATISM WAS BACKWARDS.  This used to say "a LOWER bound on the
reaction time, which is the honest direction", counting only the two effects above.  It is a lower
bound ONLY for a decoder that begins after the last round and never overlaps decoding with
acquisition.  A merge's syndrome is PRODUCED over `d` rounds -- `d * cycle_ns` = 27 us at d = 27 --
and a streaming / sliding-window decoder consumes it as it arrives, so its post-measurement latency
is ONE WINDOW's volume, not the merge's whole volume.  Measured against the merge's own duration,
`collect + correct` is 4,324.3 ns against 27,000 ns at d = 27 (0.16x), 29,172.0 against 51,000 at
d = 51 (0.57x), and 226,644.0 against 101,000 at d = 101 (2.24x).  So for every d <= 67 everything
charged here AFTER the measurement would fit underneath it, and `volume / throughput` is an UPPER
bound on a parallel-window decoder's reaction latency, not a lower one.

What IS safe in the conservative direction is the STREAMING THRESHOLD, which no decoder discipline
can dodge: the first `d` at which this GENEROUS loop cannot ship and decode one merge's syndrome in
real time is **d = 68** (69,160.1 ns against a 68,000 ns merge).  Quote that when the direction of
the bound has to carry weight.

⚠ AND THE d^3 RESULT IS CONDITIONAL ON FIXED CLASSICAL HARDWARE.  The rates below are declared once
for the whole machine and take neither `d` nor a patch count, so growing `d` grows the numerator and
leaves the denominator alone.  Normalised per unit of DEVICE AREA the requirement is essentially
d-INDEPENDENT: a patch emits `d^2 - 1` checks per round over `2(d+1)^2` physical qubits, i.e.
`(d-1)/(2(d+1))` = 0.4643 at d = 27, 0.4808 at d = 51, 0.4902 at d = 101, -> 1/2.  `area_scaled`
below makes that reading runnable rather than rhetorical, and it MOVES A PUBLISHED CLAIM: at
per-physical-qubit rates anchored at d = 27, d = 51 comes out at 8,858.2 ns -- UNDER the assumed
10 us -- so "d = 51 is 3.0x over" does not survive the per-area reading.  "d = 27 is defensible" and
"d = 101 is over" survive both.  Declaring rates per PATCH instead changes nothing at any d
(measured, byte-identical): the merge's check count carries the same `patches_per_merge` factor the
rate would.  The honest quantity is classical bandwidth PER UNIT DEVICE AREA.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass
class ReactionModel:
    """The classical control loop, in parts.

    Rates are per second; latencies in nanoseconds."""

    trigger_ns: int              # control system issues the logical measurement
    transit_ns: int              # round-trip signal propagation, chip <-> control
    decide_ns: int               # classical logic picking the next measurement basis
    #: ⚠ THESE ARE THE *MERGE-LATENCY* RATES, NOT THE BOARD'S STEADY-STATE PLANT.  `derive` divides
    #: ONE merge's syndrome by them, which is only meaningful if the whole plant is momentarily
    #: dedicated to that one merge.  `Machine.decoder_service` is the OTHER notion entirely --
    #: checks/cycle the board must retire in steady state over EVERY allocated patch.  The two lived
    #: in the same machine, were converted into one another by unit arithmetic alone, and differ by
    #: 894x at d = 27, 3,192x at d = 51 and 12,522x at d = 101.  See `board_plant_multiple`.
    link_bits_per_s: int         # readout bandwidth available to ONE merge's reaction
    decoder_checks_per_s: int    # decoder checks/s available to ONE merge's reaction
    bits_per_check: int = 1      # a lower bound; real links ship framing too

    #: How many patches' syndrome a single logical measurement outcome depends on.
    #: ⚠ OURS, AND A FLOOR.  Neither paper has a syndrome model (assumption A1), so neither states
    #: how much syndrome an outcome rests on.  2 is this repo's own routing convention -- the two
    #: DATA patches of a merge (`QEC/Parametric/RoutingContract.lean`: "Two patches per merge, a
    #: width-27 channel each"; `QEC/LogicalLayout/FixedBoard.lean`: "the two data patches and the
    #: highway segment").  It therefore EXCLUDES the highway tile, in the direction that flatters
    #: the papers.  This comment used to say "two data patches plus the seam between them" while the
    #: value counted two -- naming three things and counting two.  Sensitivity, measured: at 3 the
    #: derived reaction time is 6.89 us at d=27 (1.458x), 44.16 us at d=51 and 340.37 us at d=101,
    #: and the implied requirement rises from 8.19 to 12.29 Gbit/s.  Every claim keeps its sign.
    patches_per_merge: int = 2

    #: ⚠ `board_plant_multiple` WAS HERE AND IS GONE, REPLACED BY TWO NAMED COUNTS.  It said "how
    #: much larger the BOARD-WIDE classical plant is than the slice one merge's reaction gets", and
    #: shipping it at 1 asserted the two are the same size — the assumption that produced the "89x
    #: over" headline.  Two things were wrong with it beyond being undeclared.  It was ONE number
    #: doing the job of two: the readout plant and the decoder plant do not scale together (GE2021's
    #: headline board needs 90 lanes and 894 decoder instances at the same generous per-unit rates),
    #: so no single multiple can express both.  And it lived HERE, on the reaction model, while the
    #: quantity it multiplied was a property of the DEVICE.
    #:
    #: `SystemParams.readout_lanes` and `SystemParams.decoder_instances` are its replacement: two
    #: declared device counts, from which `syndrome_bandwidth` and `decoder_service` are derived.
    #: The rates below stay what they always were — PER MERGE, PER LANE, PER INSTANCE.


@dataclass
class Reaction:
    trigger_ns: float
    transit_ns: float
    collect_ns: float
    correct_ns: float
    decide_ns: float
    checks: int

    @property
    def total_ns(self) -> float:
        # ⚠ `transit_ns` WAS DECLARED AND NEVER SUMMED, which is the one failure mode this module's
        # docstring says the separate fields exist to prevent — a term "kept separate so it cannot
        # hide inside a headline" that was dropped from the headline instead.  It moved both quoted
        # directions the way that flatters the papers: the derived reaction time was 200 ns LOW
        # (4.52 us at d = 27, not 4.72), and `implied_requirement` handed the link and decoder a
        # budget 200 ns LARGER than the model's own parts list allows.
        return (self.trigger_ns + self.transit_ns + self.collect_ns
                + self.correct_ns + self.decide_ns)

    def parts(self) -> list:
        return [("trigger", self.trigger_ns), ("signal propagation", self.transit_ns),
                ("collect (readout)", self.collect_ns),
                ("error-correct (decode)", self.correct_ns), ("decide + return", self.decide_ns)]


def derive(rm: ReactionModel, d: int, checks_per_round: int) -> Reaction:
    """The reaction time implied by the declared classical system.

    `checks = d rounds x checks_per_round x patches` — the syndrome a single merge outcome rests
    on.  Note this grows as `d^3` for a surface code, where `checks_per_round = d^2 - 1`."""
    checks = d * checks_per_round * rm.patches_per_merge
    collect = checks * rm.bits_per_check * 1e9 / rm.link_bits_per_s
    correct = checks * 1e9 / rm.decoder_checks_per_s
    return Reaction(float(rm.trigger_ns), float(rm.transit_ns), collect, correct,
                    float(rm.decide_ns), checks)


def classical_service(rm: ReactionModel, cycle_ns: int) -> tuple:
    """`(checks per cycle ONE readout lane carries, checks per cycle ONE decoder instance retires)`.

    ⚠ THIS EXISTS BECAUSE THE TWO HALVES OF THE MACHINE DESCRIBED DIFFERENT COMPUTERS.  The board
    check charged every allocated patch a syndrome rate and compared it against
    `Machine.syndrome_bandwidth`; the reaction derivation shipped the same syndrome over
    `ReactionModel.link_bits_per_s`.  Nothing tied them together, and every shipped preset left the
    machine's side UNDECLARED — so `SyndromeOverflow` and `DecoderOverflow` could not fire on any
    checked-in configuration while the reaction figures were quoted as findings against the papers.

    One `ReactionModel` now feeds both.  The conversion is only unit arithmetic:

        checks/cycle = (bits/s / bits/check) x (cycle_ns x 1e-9 s/cycle)

    so a preset that declares a control loop cannot declare a link the reaction model does not
    have.

    ⚠ THE UNITS CONVERT; THE SEMANTICS DO NOT, AND THIS FUNCTION NO LONGER PRETENDS OTHERWISE.  It
    used to return `Machine.syndrome_bandwidth` and `Machine.decoder_service` directly -- BOARD-WIDE
    rates -- from rates that describe what ONE merge's reaction gets, multiplied by a single
    `board_plant_multiple` shipping at 1.  That equated a per-merge slice with the whole plant, and
    it is where the "894x" and "89x" figures came from.

    It now returns the PER-UNIT rates and nothing else.  How many units the device has is
    `SystemParams.readout_lanes` and `SystemParams.decoder_instances`, and the board-wide rates are
    derived there.  At GE2021's own generous loop that is 100,000 checks/cycle per lane and 10,000
    per instance -- so its headline board of 8,936,928 checks/cycle needs 90 lanes and 894
    instances, and the paper declares one control loop."""
    per_cycle = cycle_ns * 1e-9
    return (int(rm.link_bits_per_s / rm.bits_per_check * per_cycle),
            int(rm.decoder_checks_per_s * per_cycle))


def area_scaled(rm: ReactionModel, d: int, d_ref: int) -> ReactionModel:
    """`rm`'s rates re-declared PER UNIT DEVICE AREA, anchored at `d_ref`.

    ⚠ THE d^3 RESULT IS CONDITIONAL AND THIS IS THE CONDITION, AS CODE RATHER THAN AS PROSE.  `rm`
    declares one link and one decoder for the whole machine, fixed as the device grows; this scales
    both by the patch area `2(d+1)^2`, i.e. asks what happens if readout lines and decoder pool are
    bought per physical qubit -- which is how they would actually be built.

    Measured on `GENEROUS` at `d_ref = 27`: d=27 -> 4,724.3 ns (unchanged, by construction),
    d=51 -> 8,858.2 ns (UNDER the assumed 10 us), d=101 -> 17,478.9 ns.  The 10 us crossing moves
    from d = 51 to d = 58.  So the published "d = 51 is 3.0x over" is an artifact of the
    fixed-hardware reading; the d = 27 and d = 101 conclusions survive both."""
    import dataclasses
    scale = ((d + 1) ** 2) / ((d_ref + 1) ** 2)
    return dataclasses.replace(rm,
                               link_bits_per_s=int(rm.link_bits_per_s * scale),
                               decoder_checks_per_s=int(rm.decoder_checks_per_s * scale))


def implied_requirement(target_ns: float, d: int, checks_per_round: int,
                        rm: ReactionModel) -> dict:
    """Run the derivation BACKWARDS: what must the classical system do to hit `target_ns`?

    This is the number the papers do not state.  Assuming 10 us and then sizing a factory bank to
    match it is a claim about the classical hardware, and this makes that claim explicit."""
    checks = d * checks_per_round * rm.patches_per_merge
    fixed = rm.trigger_ns + rm.transit_ns + rm.decide_ns     # ⚠ transit_ns was omitted here too
    budget = target_ns - fixed
    if budget <= 0:
        return {"checks": checks, "feasible": False,
                "reason": f"trigger + propagation + decide alone ({fixed} ns) already "
                          f"exceed the {target_ns:,.0f} ns target"}
    # Split the remaining budget evenly between shipping the data and decoding it.  Any split is
    # a choice; an even one is the least self-serving and is stated rather than tuned.
    half = budget / 2
    return {"checks": checks, "feasible": True,
            "link_bits_per_s": checks * rm.bits_per_check * 1e9 / half,
            "decoder_checks_per_s": checks * 1e9 / half,
            "note": "budget split evenly between readout and decoding"}


#: A deliberately GENEROUS classical system, so the criticism cannot be blamed on pessimism.
#: 100 Gbit/s off-chip readout and a decoder retiring 10^10 checks/s are both well beyond anything
#: demonstrated; the trigger/propagation/decide latencies are order-of-magnitude figures for
#: room-temperature control electronics beside a dilution refrigerator.
GENEROUS = ReactionModel(
    trigger_ns=100,
    transit_ns=200,
    decide_ns=100,
    link_bits_per_s=100_000_000_000,
    decoder_checks_per_s=10_000_000_000,
)
