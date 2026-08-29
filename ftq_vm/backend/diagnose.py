"""The system-level diagnostic — what the numbers MEAN for the classical machine.

Kept separate from the VM core on purpose.  `parametric.py` and `summary.py` know about space,
time, ownership and finite service, and nothing else; they must not learn what a "T factory" is.
This module is where the raw counters become engineering quantities: data rates, factory
parallelism, decoder utilisation, storage volume.

Everything below is DERIVED from two things and nothing else:

  * a `Report` — counters both engines produce and `difftest` holds to exact agreement;
  * a `Machine` — the declared hardware.

⚠ WHERE AN ASSUMPTION ENTERS, IT IS LABELLED.  Turning "checks per cycle" into "bits per second"
needs a bits-per-check convention; turning a magic-state rate into a factory count needs Little's
law and the factory latency.  Those are stated at the point of use, not folded into a headline.
"""

from __future__ import annotations

from dataclasses import dataclass

from .parametric import (allocated_patches, bank_tiles, checks_for, effective_factory_period,
                         physical_for)

#: One syndrome check yields one measurement outcome.  Real hardware ships more (timestamps,
#: framing), so this is a LOWER bound on the link requirement, and labelled as one.
BITS_PER_CHECK = 1

#: |T> teleportations one CCZ is lowered to.  ⚠ DERIVED IN LEAN, NOT ASSUMED HERE:
#: `System.Compile.stmtDraws_eq` derives 8 from `QEC.Kernel.Compile.compileStmt`, which emits eight
#: `tBlock`s per `magicCCZ`; `kMerges .magicCCZ = 8` and `magicCCZ_emits_eight_measurements` agree.
#: The source layer's own figure is 3 (`Parametric.stmtMerges`), and
#: `eightT_model_differs_from_cczState_model` pins that the two models disagree on purpose.
T_PER_CCZ = 8


@dataclass
class Diagnosis:
    rows: list          # (section, label, value, note)

    def by_section(self) -> dict:
        out: dict = {}
        for sec, label, value, note in self.rows:
            out.setdefault(sec, []).append((label, value, note))
        return out


def _fmt_time(cycles: int, cycle_ns: int) -> str:
    ns = cycles * cycle_ns
    s = ns / 1e9
    if s < 1:
        return f"{s * 1000:,.3f} ms"
    if s < 3600:
        return f"{s:,.1f} s"
    if s < 86400 * 3:
        return f"{s / 3600:,.1f} hours"
    return f"{s / 86400:,.1f} days  ({s / 3600:,.0f} h)"


def _si(x: float, unit: str) -> str:
    for scale, suf in ((1e15, "P"), (1e12, "T"), (1e9, "G"), (1e6, "M"), (1e3, "k")):
        if abs(x) >= scale:
            return f"{x / scale:,.3f} {suf}{unit}"
    return f"{x:,.1f} {unit}"


def diagnose(report, machine, env: dict | None = None) -> Diagnosis:
    R, M = report, machine
    env = env or {}
    rows: list = []

    def add(sec, label, value, note=""):
        rows.append((sec, label, value, note))

    seconds = R.total_cycles * M.cycle_ns / 1e9
    per_s = 1e9 / M.cycle_ns          # cycles per second

    # -- SPACE ---------------------------------------------------------------
    #
    # !! UTILISATION IS PHYSICAL-AGAINST-PHYSICAL.  An earlier version printed "board utilisation
    # 0.04%" from peak-concurrent-sites / distinct-sites, which is a DUTY CYCLE, not an occupancy,
    # and read as if logical qubits were being divided by physical ones.  The real question is what
    # fraction of the DEVICE the program needs -- unanswerable until the machine declares a device
    # size, which it now does, or says plainly that it does not.
    # ⚠ THE DIAGNOSIS CONTRADICTED THE ENGINE.  `parametric.run` was fixed to charge the factory
    # bank (D1) and to charge syndrome on every allocated patch (D2), but this file kept dividing
    # by `distinct_qubits` alone — so the report printed a board and a data rate the VM itself no
    # longer believed.  Found by the provenance audit, not by any test: difftest compares the two
    # ENGINES, and the diagnosis is neither.
    patches = allocated_patches(M, R.distinct_qubits)
    need_phys = physical_for(M, patches)   # ⚠ whole blocks, not per-logical
    add("SPACE", "logical qubits required", f"{R.distinct_qubits:,}",
        "every site the program names; all of them exist for the whole run")
    # ⚠ THE NOTE DROPPED THE THIRD TERM.  `need_phys` comes from `allocated_patches` = program +
    # bank + ROUTING, but the note printed two of the three: on `ge2021-d27` it read
    # "(1 program + 2,548 factory) x 1,568" = 3,996,832 beside a VALUE of 9,005,024 -- a note
    # contradicting the number it annotates by 3,194 x 1,568.  The SYNDROME section has printed all
    # three since D2; this one now does too, and names an undeclared term as zero rather than
    # omitting it.
    add("SPACE", "physical qubits required", f"{need_phys:,}",
        f"({R.distinct_qubits:,} program + {bank_tiles(M):,} factory"
        + (f" + {M.routing_tiles:,} routing" if M.routing_tiles is not None
           else " + 0 routing (NOT DECLARED)")
        + f") x {M.qubits_per_logical:,}")
    if M.physical_qubits is None:
        add("SPACE", "device physical qubits", "NOT DECLARED",
            "so no occupancy can be computed -- declare `physical_qubits` on the machine")
    else:
        add("SPACE", "device physical qubits", f"{M.physical_qubits:,}", "")
        add("SPACE", "device occupancy", f"{need_phys / M.physical_qubits:.2%}",
            "physical required / physical available -- the only honest utilisation")
        add("SPACE", "headroom", f"{M.physical_qubits - need_phys:,} physical qubits",
            "a negative value would have raised BoardOverflow")
    # ⚠ D4.  THE RATIO THIS FILE ALREADY REMOVED ONCE CAME BACK UNDER A NEW LABEL.  The comment
    # above records deleting "board utilisation 0.04%" -- peak-concurrent over distinct-sites --
    # because it is a DUTY CYCLE and not an occupancy.  "logical duty cycle 0.039%" was the SAME
    # quotient (4 / 10,247), printed in the SAME section, directly beneath a board charge computed
    # from `distinct_qubits`.  Two numbers with different denominators, adjacent, inviting exactly
    # the comparison the earlier deletion was meant to prevent.
    #
    # The peak is kept -- it is a real measurement and it is what says the schedule is serial -- but
    # it is stated as a SCHEDULE property, with the reason the board cannot use it: the IR has no
    # alloc/free (assumption A2), so every named site is provisioned for the whole run whatever the
    # schedule holds at any instant.  The saving is not recoverable by reporting it.
    add("SPACE", "peak concurrent sites", f"{R.peak_qubits:,}",
        f"the SCHEDULE's peak, not a board size: {R.distinct_qubits:,} sites are provisioned for "
        f"the whole run because the IR has no alloc/free (A2)")

    # ── TIME ─────────────────────────────────────────────────────────────────
    add("TIME", "wall clock", _fmt_time(R.total_cycles, M.cycle_ns),
        f"{R.total_cycles:,} cycles at {M.cycle_ns} ns")
    add("TIME", "operations", f"{R.events:,}", f"of which {R.syscalls:,} are system calls")
    if seconds:
        add("TIME", "operation rate", _si(R.events / seconds, "op/s"), "averaged over the run")

    # ── ⚠ THE REACTION FLOOR OF *THIS LOWERING* — NOT of the algorithm ───────
    #
    #     inner_loop_time = adder_depth * reaction_time
    #                     + lookup_depth * code_distance * cycle_time / 2      (anc:305-310)
    #
    # Two ADDITIVE terms in different units.  Our schedule declares only cycle-denominated times,
    # so it has the second and not the first — which is why "830 days" and "8 hours" were never
    # comparable quantities.  A chain of `D` dependent measurements cannot run faster than
    # `D x reaction_time` however it is scheduled.
    #
    # ⚠ BUT `syscalls` COUNTS |T> TELEPORTATIONS, NOT CCZs, AND THE TWO DIFFER BY EXACTLY 8.
    # `Compile.stmtDraws (.magicCCZ) = 8` — DERIVED (`stmtDraws_eq`), not asserted — because
    # `QEC.Kernel.Compile.compileStmt` lowers one CCZ to eight `tBlock`s; `kMerges .magicCCZ = 8`
    # and `magicCCZ_emits_eight_measurements` say the same thing twice more.  GE2021's reaction
    # chain is ONE reaction per AutoCCZ fixup, so charging the reaction per |T> inflates the floor
    # by the lowering factor.  Reporting only the |T> figure and setting it beside "their 5.05 h"
    # mixes the vanilla-vs-windowed ALGORITHMIC gap with an 8x LOWERING artifact, and invites the
    # reader to attribute all of it to the algorithm.
    #
    # Both are printed, and neither is called a floor on the algorithm.  The honest statements are:
    # the |T> figure floors THIS LOWERING as scheduled; the CCZ figure is the comparable quantity
    # against a paper that reacts once per CCZ.
    #
    # ⚠ D is upper-bounded by the operation count and equals it only for a single chain.  Measured
    # on our modexp (`parallel.asap_expand`), depth/events rises 93.5% -> 97.5% as the nest grows,
    # so treating it as one chain is close and conservative in the direction that flatters our
    # schedule least.
    if M.assumed_reaction_ns and R.syscalls:
        floor_s = R.syscalls * M.assumed_reaction_ns / 1e9
        add("TIME", "reaction floor OF THIS LOWERING",
            _fmt_time(int(floor_s * 1e9 / M.cycle_ns), M.cycle_ns),
            f"{R.syscalls:,} |T> teleportations x {M.assumed_reaction_ns:,} ns -- our 8T lowering, "
            f"NOT a floor on the algorithm")
        ccz = R.syscalls // T_PER_CCZ
        if ccz:
            ccz_s = ccz * M.assumed_reaction_ns / 1e9
            add("TIME", "  the same floor per CCZ",
                _fmt_time(int(ccz_s * 1e9 / M.cycle_ns), M.cycle_ns),
                f"{ccz:,} CCZs x {M.assumed_reaction_ns:,} ns -- the comparable quantity: GE2021 "
                f"reacts once per AutoCCZ fixup, not once per |T> (stmtDraws magicCCZ = {T_PER_CCZ})")
        if seconds:
            add("TIME", "our schedule vs the |T> floor", f"{seconds / floor_s:.1f}x slower",
                "we serialise the factory wait where GE2021 pipelines it behind the reaction")

    # ── SYNDROME (the readout link) ──────────────────────────────────────────
    peak_checks_s = R.peak_syndrome_per_cycle * per_s
    add("SYNDROME", "checks per round per logical qubit", f"{M.checks_per_round:,}",
        "a property of the code, not the program")
    # ⚠ THIS SECTION USED TO CONTRADICT ITS OWN NUMBERS.  It printed the peak rate annotated
    # "= peak N live sites x 728", then re-derived an "all allocated patches" figure below it and
    # warned that the gate was "optimistic by Nx".  Both were left over from a BUSY-ONLY model that
    # the engines had already stopped using: `peak_syndrome_per_cycle` IS the all-allocated figure
    # now, so the correction factor computed to 1x and the warning printed "optimistic by 1x" beside
    # a rate it had itself produced.  `difftest` structurally cannot see this — it compares two
    # engines, and the diagnosis is neither.
    #
    # What is reported instead is the DECOMPOSITION, which is the part a reader has to check.
    add("SYNDROME", ">>> PEAK TRANSMISSION RATE <<<",
        f"{R.peak_syndrome_per_cycle:,} checks/cycle",
        f"= all {patches:,} allocated patches, charged in whole blocks -- an idle patch is "
        f"measured every round too, so this is NOT a busy-only figure")
    add("SYNDROME", "  the three terms", f"{R.distinct_qubits:,} program sites"
        + (f" + {M.factory_count * M.factory_tiles_each:,} factory bank"
           if M.factory_count and M.factory_tiles_each else " + 0 factory bank (NOT DECLARED)")
        + (f" + {M.routing_tiles:,} routing" if M.routing_tiles is not None
           else " + 0 routing (NOT DECLARED)"),
        "⚠ an undeclared DEMAND term is charged as ZERO, unlike an undeclared capacity")
    add("SYNDROME", "  as a link rate", _si(peak_checks_s * BITS_PER_CHECK, "bit/s"),
        f"ASSUMES {BITS_PER_CHECK} bit per check -- a LOWER bound on the real link")
    if M.syndrome_bandwidth is None:
        add("SYNDROME", "declared link capacity", "NOT DECLARED",
            "the SyndromeOverflow gate is INACTIVE; declare `link_bits_per_s` AND `readout_lanes` "
            "on the machine's `SystemParams` — the plant is a rate TIMES a count")
    else:
        add("SYNDROME", "declared link capacity", f"{M.syndrome_bandwidth:,} checks/cycle",
            ("FITS" if R.peak_syndrome_per_cycle <= M.syndrome_bandwidth else "EXCEEDS LINK by "
             f"{R.peak_syndrome_per_cycle / M.syndrome_bandwidth:,.1f}x"))
        # ⚠ THE PLANT IS A RATE TIMES A COUNT, AND THE COUNT USED NOT TO EXIST.  `syndrome_bandwidth`
        # was one number with no decomposition, so "the link is 89x too small" could not be read as
        # "the board needs 90 of the link the paper describes".  Both halves are printed because the
        # criticism is about the COUNT, not about the per-lane rate — which is deliberately generous.
        sp = getattr(M, "params", None)
        if sp is not None and sp.readout_lanes is not None:
            add("SYNDROME", "  = lanes x per-lane rate",
                f"{sp.readout_lanes:,} x {sp.checks_per_lane:,}",
                f"{sp.link_bits_per_s / 1e9:,.0f} Gbit/s per lane at {sp.bits_per_check} bit(s) "
                f"per check; the count is OURS, the rate is the papers' own generous figure")
            need = -(-R.peak_syndrome_per_cycle // sp.checks_per_lane)
            add("SYNDROME", "  lanes this program needs", f"{need:,}",
                f"{'within' if need <= sp.readout_lanes else 'OVER'} the {sp.readout_lanes:,} "
                f"declared")
    add("SYNDROME", "  total volume",
        _si(R.peak_syndrome_per_cycle * R.total_cycles * BITS_PER_CHECK / 8, "B"),
        "every patch, every round, whole run")

    # -- DECODER -------------------------------------------------------------
    #
    # !! NO RATIO AGAINST AN UNDECLARED CAPACITY.  This section used to print
    # "utilisation 0.0003%", computed against a `decoder_service` of 10**9 that was written into
    # the preset as a placeholder.  A percentage whose denominator nobody sourced is worse than no
    # percentage: it reads as a finding.
    req = R.peak_syndrome_per_cycle      # checks/cycle the decoders must retire in steady state
    add("DECODER", "required throughput", f"{req:,} checks/cycle",
        _si(req * per_s, "checks/s") + " -- every patch decoded every round")
    if M.decoder_service is None:
        add("DECODER", "declared service", "NOT DECLARED",
            "no utilisation computable; the DecoderOverflow gate is INACTIVE — declare "
            "`decoder_throughput` AND `decoder_instances`, from which the service is DERIVED")
    else:
        add("DECODER", "declared service", f"{M.decoder_service:,} checks/cycle",
            _si(M.decoder_service * per_s, "checks/s"))
        add("DECODER", "utilisation (required / declared)", f"{req / M.decoder_service:.2%}",
            "over 100% means the backlog diverges")
        # ⚠ NO "peak backlog" ROW.  It reported a hardcoded 0 as if measured.  Under a constant
        # syndrome load the backlog is either identically zero or divergent, and the divergent case
        # is `DecoderOverflow`; the utilisation above already says which side we are on.
        # ⚠ AND THE QUEUE NOW DECIDES WHEN, WHICH IS WHY IT IS PRINTED WITH A CYCLE.  It used to
        # appear only inside the fault's message while the fault fired regardless of the horizon.
        if M.decoder_queue is None:
            add("DECODER", "declared queue", "NOT DECLARED",
                "read as ZERO by `check_decoder`, so an over-subscribed decoder faults at cycle 1")
        else:
            over = req - M.decoder_service
            add("DECODER", "declared queue", f"{M.decoder_queue:,} checks",
                (f"absorbs the backlog until cycle {M.decoder_queue // over + 1:,}" if over > 0
                 else "the backlog is constant-zero below 100% utilisation"))
    # ⚠ THE DECODER COUNT WAS NOT A PARAMETER AT ALL: this row printed "instances needed" with
    # nothing to compare it to, so a board could need 894 decoders and declare none and the report
    # read the same either way.
    if M.decoder_throughput is None:
        add("DECODER", "instances needed", "NOT DERIVABLE",
            "declare `decoder_throughput` (checks/cycle per instance); 'one decoder per patch' "
            "was an assumption, not a derivation")
    else:
        need = -(-req // M.decoder_throughput)
        sp = getattr(M, "params", None)
        have = None if sp is None else sp.decoder_instances
        add("DECODER", "instances needed", f"{need:,}",
            f"{req:,} required / {M.decoder_throughput:,} per instance, rounded up")
        add("DECODER", "instances DECLARED",
            f"{have:,}" if have is not None else "NOT DECLARED",
            ("NOT DECLARED — the comparison above has one side" if have is None else
             f"{'within' if need <= have else 'OVER'} the declared plant"))
    add("DECODER", "explicit decode calls in flight",
        f"{R.peak_by_kind.get('decode_syndrome', 0):,}",
        "0 means this listing leaves decoding implicit rather than issuing syscalls")

    # ── MAGIC STATE FACTORIES ────────────────────────────────────────────────
    magic = R.events_by_kind.get("request_magic", 0)
    fac_par = R.peak_by_kind.get("request_magic", 0)
    # ⚠ D6.  This used to read the CONSUMER's hold time and call it the factory latency, after
    # `_durations` had already divided the bank size out of it — so F was divided out twice and the
    # row printed "21.55 factories needed" beside "bank size 28" as if that were headroom.  The
    # true per-factory latency is `period x count` (135 cycles for a CCZ factory, however many
    # you have), and the row is now COMPARED, not just printed.
    # ⚠ C5 — READ THE DECLARED LATENCY; DO NOT RECONSTRUCT IT.  This was
    # `(factory_period or 0) * (factory_count or 0)`, which tries to invert `period = ceil(L / F)`.
    # The rounding does not invert: at F = 28, `ceil(135/28) * 28 = 140 != 135`, so the row printed
    # 140 and inflated the Little's-law sizing beneath it by 3.70% on the shipped preset.
    # `Machine.factory_latency` was ADDED to fix this and then read by nothing — the declaration sat
    # beside the reconstruction, unused, while the wrong number kept printing.  It is read here now.
    per_factory = M.factory_latency or (
        ((M.factory_period or 0) * (M.factory_count or 0)) or None)
    latency_is_declared = M.factory_latency is not None
    add("FACTORY", "magic states consumed", f"{magic:,}", "one per request_magic call")
    add("FACTORY", "peak concurrent requests", f"{fac_par:,}",
        "read off the schedule, not assumed")
    add("FACTORY", "consumer hold time", f"{M.durations.get('request_magic', 0):,} cycles",
        "merge + reaction only; distillation latency lives in the bank, not here")
    if M.factory_count is None:
        # ⚠ THIS NAMED A DELETED CHECK.  `FactoryStarved` was removed when membership made it
        # unreachable, and the note outlived it — the same shape as every other stale comment this
        # file's neighbours pin as tests.  What an undeclared bank really switches off is the
        # MEMBERSHIP check (`FactoryOutOfRange`) and, since the period is derived from the count,
        # the whole supply ledger (`MagicNotReady`).
        add("FACTORY", "declared bank", "NOT DECLARED",
            "FactoryOutOfRange is INACTIVE, and with no bank size there is no delivery period, so "
            "the supply ledger checks nothing either")
    else:
        add("FACTORY", "declared bank", f"{M.factory_count:,} factories",
            f"one state every {M.factory_period:,} cycles" if M.factory_period else "")
        if per_factory:
            add("FACTORY", "per-factory latency", f"{per_factory:,} cycles",
                "DECLARED: cycles one factory takes to make one state, independent of how many "
                "you build" if latency_is_declared else
                "RECONSTRUCTED as period x count, which does not invert the ceiling -- declare "
                "`factory_latency` for the true figure")
    # ── distillation is probabilistic ────────────────────────────────────────
    if M.factory_success_num and M.factory_success_den:
        pnum, pden = M.factory_success_num, M.factory_success_den
        pr = pnum / pden
        eff = effective_factory_period(M)
        add("FACTORY", "per-attempt success", f"{pr:.4f}",
            f"{pnum}/{pden}; MEAN-RATE model — the effective interval is ceil(period/p), the "
            f"expected attempts-to-success, NOT the pessimistic period x ceil(1/p)")
        # ⚠ THE SAME `f"{None:,}"` CRASH AS THE REACTION SECTION, TWENTY-EIGHT LINES BELOW, AND IT
        # SURVIVED THE FIX THERE.  A machine may declare a success probability and NO period —
        # `effective_factory_period` then returns None and both slots formatted None.  Found by
        # fuzzing optional fields: 942 of 5,722 machines that reached the report died here, and it
        # reproduces end to end through the shipped CLI, which prints "OK no resource fault" and
        # then exits 1 on a TypeError.  Fixing one instance of a bug class and not grepping for the
        # rest is how the second one survives.
        if eff is None or M.factory_period is None:
            add("FACTORY", "effective delivery interval", "NOT DERIVABLE",
                "a success probability is declared but no `factory_period`, so there is no "
                "nominal interval to stretch")
        else:
            add("FACTORY", "effective delivery interval", f"{eff:,} cycles",
                f"{M.factory_period:,} nominal x {pden}/{pnum} for retries")
        if magic:
            attempts = magic * pden / pnum
            add("FACTORY", "distillation attempts", _si(attempts, ""),
                f"for {magic:,} usable states")
            add("FACTORY", "discarded attempts", _si(attempts - magic, ""),
                "⚠ variance is NOT modelled: a real bank has runs of bad luck this cannot see")

    if seconds and magic and per_factory:
        rate_per_cycle = magic / R.total_cycles
        need = rate_per_cycle * per_factory
        add("FACTORY", "consumption rate", f"{rate_per_cycle:.6f} states/cycle",
            _si(magic / seconds, "states/s"))
        add("FACTORY", "factories REQUIRED", f"{need:,.2f}",
            "Little's law: rate x per-factory latency")
        if M.factory_count is not None:
            add("FACTORY", "  vs declared bank",
                "FITS" if need <= M.factory_count else "EXCEEDS BANK",
                f"{need / M.factory_count:.1%} utilised" if M.factory_count else "")

    # -- REACTION (the control loop) -----------------------------------------
    #
    # Both Gidney papers ASSUME a 10 us reaction time and let it carry the runtime of a
    # reaction-limited computation.  GE2021 defines it operationally (L1818) as: trigger the
    # logical measurement, COLLECT the result, ERROR-CORRECT it, and DECIDE the next basis.  Two of
    # those four are not constants -- collecting and decoding both move `d x (d^2-1) x patches`
    # checks, i.e. they scale as d^3 -- and the paper flags exactly this gap itself (L1056).
    if M.distance is not None and M.reaction is None and M.assumed_reaction_ns is None:
        # ⚠ NO DECLARED REACTION IS NOT A ZERO REACTION — AND THIS USED TO CRASH.
        # `f"{None:,}"` raises TypeError, so this whole section was reachable only by a machine that
        # had already committed to GE2021's posture; the first machine that declared no reaction
        # took the reporting layer down.  `grep -ic reaction` returns 0 on Cain-Xu 2026
        # (Library/2603.28627/source/main.tex): its logic is Pauli-product measurement with a
        # tracked Clifford frame, and it states no control-loop latency at all.  There is no assumed
        # constant to print and nothing to derive against.  Printing `0 ns` would be an invention;
        # NOT DECLARED is the same rule §3.1 applies to capacities.
        # ⚠ AND IT MEANS `ReactionViolation` CANNOT FIRE ON SUCH A MACHINE.  A real loss of
        # coverage, said here rather than found later.
        add("REACTION", "assumed by this machine", "NOT DECLARED",
            "this machine's source states no reaction time; nothing to assume and nothing to "
            "derive against -- ReactionViolation is inactive here")
    elif M.distance is not None:
        add("REACTION", "assumed by the papers", f"{M.assumed_reaction_ns:,} ns",
            "GE2021 L75 / G25 L91; carries the reaction-limited runtime")
        # ⚠ BOTH READINGS, ALWAYS — this used to be an EITHER/OR and the pricing presets took the
        # branch that hid the derivation.  Now that every surface preset declares its control loop,
        # printing only one of them would drop a documented finding: the implied requirement
        # (8.19 Gbit/s at d = 27) is what assuming 10 us silently costs, and the derived total is
        # what the DECLARED loop actually delivers.  Which one this machine USES is a third fact,
        # printed as such.
        from .reaction import GENEROUS, derive, implied_requirement
        req2 = implied_requirement(float(M.assumed_reaction_ns), M.distance,
                                   M.checks_per_round, GENEROUS)
        if req2.get("feasible"):
            add("REACTION", "syndrome behind one outcome", f"{req2['checks']:,} checks",
                f"{M.distance} rounds x {M.checks_per_round:,} checks x "
                f"{GENEROUS.patches_per_merge} patches (OURS, not the papers': see A2b)")
            add("REACTION", "=> implied readout link", _si(req2["link_bits_per_s"], "bit/s"),
                "what assuming 10 us silently REQUIRES; the papers do not state it")
            add("REACTION", "=> implied decoder", _si(req2["decoder_checks_per_s"], "checks/s"),
                "same, for the error-correct stage (budget split evenly)")
        if M.reaction is None:
            add("REACTION", "derived from this machine", "NOT DERIVED",
                "no control loop declared -- declare trigger/propagation/decide and the rates")
        else:
            r = derive(M.reaction, M.distance, M.checks_per_round)
            for label, ns in r.parts():
                add("REACTION", f"  {label}", f"{ns:,.0f} ns", "")
            add("REACTION", "DERIVED total", f"{r.total_ns:,.0f} ns",
                f"{'within' if r.total_ns <= M.assumed_reaction_ns else 'EXCEEDS'} the assumed "
                f"{M.assumed_reaction_ns:,} ns"
                + ("" if r.total_ns <= M.assumed_reaction_ns
                   else f" by {r.total_ns / M.assumed_reaction_ns:.1f}x"))
            sp = getattr(M, "params", None)
            if sp is not None:
                add("REACTION", "this machine USES", f"{sp.reaction_ns:,} ns",
                    "DERIVED from its own control loop" if sp.derive_reaction else
                    "the papers' ASSUMED constant -- `derive_reaction` is off, which is their "
                    "posture and is a declared choice, not a default")

    # ── ROUTING / PER-KIND BREAKDOWN ─────────────────────────────────────────
    add("ROUTING", "peak concurrent operations", f"{sum(R.peak_by_kind.values()):,}",
        "simultaneous routes the interconnect must support (upper bound: kinds may not peak "
        "together)")
    # ⚠ THE ROUTING DEMAND WAS NEVER REPORTED, ONLY CHECKED — and it counted `transit` ops, which no
    # shipped listing contains.  A capacity whose demand is not printed cannot be sized against.
    add("ROUTING", ">>> PEAK CORRIDORS IN USE <<<", f"{R.peak_routing:,}",
        "concurrent lattice-surgery merges: every `transit`, and every multi-site "
        "gate2q/measure/request_magic (`parametric.routing_load`) -- a COUNT, not a geometry")
    if M.routing_channels is None:
        add("ROUTING", "declared channels", "NOT DECLARED",
            "the RoutingCongestion gate is INACTIVE")
    else:
        add("ROUTING", "declared channels", f"{M.routing_channels:,}",
            "FITS" if R.peak_routing <= M.routing_channels else "EXCEEDS the routing region")
    add("ROUTING", "peak live logical ops", f"{R.peak_live_logical:,}", "")
    for kind in sorted(R.events_by_kind):
        add("PER-KIND", kind, f"{R.events_by_kind[kind]:,} calls",
            f"peak {R.peak_by_kind.get(kind, 0):,} concurrent, "
            f"{M.durations.get(kind, 0):,} cycles each")

    return Diagnosis(rows)


def render(report, machine, env: dict | None = None, console=None) -> None:
    d = diagnose(report, machine, env)
    for sec, entries in d.by_section().items():
        line = f"\n  {sec}"
        print(line) if console is None else console.print(f"[bold]{line}[/]")
        for label, value, note in entries:
            body = f"    {label:38s} {value:>26s}"
            if note:
                body += f"   {note}"
            print(body) if console is None else console.print(
                f"    {label:38s} [bold]{value:>26s}[/]"
                + (f"   [dim]{note}[/]" if note else ""))
