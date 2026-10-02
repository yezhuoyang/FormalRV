"""The LP parallel-PPM listings, as regressions.

⚠ WHY A TEST AND NOT JUST A SCRIPT.  Nothing in `ftq_vm/` enumerates `listings/`; both existing
harnesses hardcode literal stems and close over a single GE2021 machine.  `shor_iqft_wide.sysprog`
has been emitted by Lean and read by zero Python since it was added.  Without this file the LP
listings would be inert in exactly the same way.
"""

from __future__ import annotations

from ftq_vm.backend import crosscheck_lp as X


def test_lp_listings_run_on_their_own_machine() -> None:
    assert X.check_lp_listings_run() == 0


def test_provenance_gate_discriminates_in_both_directions() -> None:
    """A gate that only ever fires one way is untested in the other."""
    assert X.check_provenance_gate_both_ways() == 0


def test_decode_faults_fire_on_a_shipped_artifact() -> None:
    """⚠ `DecodeOverdue` and `RoundsMismatch` were held by directed unit tests and by NO shipped
    listing, because every other listing is `request_magic`-only and `request_magic` is
    self-decoding (`docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` A7).  The LP listings are `measure` +
    `decode_syndrome`, so these now guard a real artifact."""
    assert X.check_faults_that_never_fired() == 0


def test_the_vm_cannot_separate_a_sound_from_an_unsound_layer() -> None:
    """A NEGATIVE result, pinned so it cannot be quietly lost: commutation is absent from the IR."""
    assert X.check_audit_boundary() == 0


def test_the_parallel_listings_are_actually_parallel() -> None:
    """⚠ The gap this closes.  Before it, every shipped LP listing was width 1 — 4 998 layers for
    4 998 statements — and the only parallel artifact was a two-statement demo.  A `LayeredPPM`
    with `width := 2` whose layers are all singletons satisfies every Lean theorem and buys
    nothing."""
    assert X.check_parallel_speedup() == 0


def test_the_speedup_was_not_bought_by_dropping_merges() -> None:
    """The one failure mode every other check in the file would pass."""
    assert X.check_parallel_did_not_drop_work() == 0


def test_the_greedy_schedule_is_cheaper_in_CYCLES_and_not_only_in_layers() -> None:
    """⚠ A layer count is a Lean-side number.  This is the VM pricing the same two programs and
    getting a smaller answer for the parallel one — the resource claim, on the resource model."""
    from ftq_vm.backend import parametric as P
    M = P.preset("cainxu-lp-d20")
    ser = P.run(X._load("shor_lp_ppm_serial"), M, {})
    gre = P.run(X._load("shor_lp_ppm_greedy"), M, {})
    assert ser.syscalls == gre.syscalls, "same work: the merge count must not change"
    assert gre.total_cycles < ser.total_cycles, (ser.total_cycles, gre.total_cycles)
    # ...and by no more than the proved factor of two (greedySchedule_cannot_beat_halving).
    assert 2 * gre.total_cycles >= ser.total_cycles, (ser.total_cycles, gre.total_cycles)


def test_the_end_to_end_qpe_listing_is_the_whole_program_not_the_multiplier() -> None:
    """⚠ THE OTHER OVERSTATEMENT THIS CLOSES.  `groundPPM` is `shorArith`, documented as
    "`shorProgram`'s loop body with the QPE `ctrl` wrapper removed" — no H layer, no inverse QFT, no
    phase readout.  The QPE listing is `ShorCapstoneWF.shorPPM`, which has all three, on the SAME
    oracle gate the 25 097-seam LP15 ledger is built from."""
    from ftq_vm.backend import parametric as P
    M = P.preset("cainxu-lp-d20")
    qpe = P.run(X._load("shor_lp_qpe_greedy"), M, {})
    mult = P.run(X._load("shor_lp_ppm_greedy"), M, {})
    assert qpe.syscalls > 7 * mult.syscalls, (qpe.syscalls, mult.syscalls)
    assert set(qpe.events_by_kind) == {"measure", "decode_syndrome"}


def test_the_parametric_listing_expands_to_the_flat_one() -> None:
    """The loop form is only worth anything if it still denotes the same schedule."""
    assert X.check_parametric_expands_to_flat() == 0


def test_the_summarizer_refuses_a_non_unit_wire_stride() -> None:
    """⚠ A CAPABILITY GAP IN THE FAST ENGINE, PINNED RATHER THAN LEFT AS FOLKLORE.

    The parametric listing's ancilla class is `40 + 3*k`, which IS injective in `k`. The summarizer
    reports it as "neither injective in its loop variables nor constant" and refuses, so it cannot
    lift the decode backlog and the expander has to carry the listing. That is the SAFE direction —
    it declines rather than guessing — but it means the two-engine cross-check does not cover any
    loop with a stride other than 1, which is every loop a real PPM schedule would emit.

    ⚠ If a future summarizer learns this case, this test flips and SHOULD be updated to assert
    agreement instead. It is here so that happens deliberately."""
    from ftq_vm.backend import parametric as P
    from ftq_vm.backend import summary as S
    M = P.preset("cainxu-lp-d20")
    prog = X._load("shor_lp_qpe_hlayer_param")
    P.run(prog, M, {})          # the expander is fine with it
    try:
        S.summarize(prog, M, {})
    except S.Unsupported as e:
        assert "injective" in str(e), str(e)
        return
    raise AssertionError("the summarizer now handles a non-unit wire stride — update this test "
                         "to assert engine AGREEMENT rather than refusal")


def test_the_lp_listings_are_measure_based_not_request_magic() -> None:
    """The property that makes item (3) possible.  If a future edit turns these back into
    `request_magic` listings, the decode faults silently stop guarding anything."""
    from ftq_vm.backend import parametric as P
    from ftq_vm.backend.parse_listing import parse
    M = P.preset("cainxu-lp-d20")
    rep = P.run(parse((X.LISTINGS / "shor_lp_ppm_serial.sysprog").read_text(encoding="utf-8")), M, {})
    assert set(rep.events_by_kind) == {"measure", "decode_syndrome"}, rep.events_by_kind
    assert rep.events_by_kind["measure"] == rep.events_by_kind["decode_syndrome"], \
        "every merge must carry exactly one decode"
