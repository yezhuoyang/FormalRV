"""The GE2021 coherent-QFT PPM listings, as regressions.

⚠ WHY A TEST AND NOT JUST A SCRIPT.  Nothing in `ftq_vm/` enumerates `listings/`, so a `.sysprog`
that no Python names is inert.  These four are the first listings in the repo that schedule a
paper's own program WITH ITS COHERENT QFT, and without this file they would be inert in exactly the
way `shor_iqft_wide.sysprog` was.
"""

from __future__ import annotations

from ftq_vm.backend import crosscheck_ge2021_ppm as X


def test_coherent_listings_run_on_their_own_machines() -> None:
    """The same PPM program, accepted on a surface machine AND a qLDPC one."""
    bad, reports = X.check_listings_run()
    assert bad == 0
    assert len(reports) == len(X.GE2021_PPM_LISTINGS)


def test_provenance_gate_discriminates_in_both_directions() -> None:
    """A surface listing must fault on the LP machine and vice versa; a gate that only ever fires
    one way is untested in the other."""
    assert X.check_provenance_gate_both_ways() == 0


def test_greedy_schedule_beats_serial_on_the_clock_but_not_by_more_than_2x() -> None:
    """⚠ THE UPPER BOUND IS THE ANTI-CHEAT.  `greedySchedule_cannot_beat_halving` (Lean) bounds the
    layer count below by |p|/2, so a speedup above 2x here would mean the emitter dropped work."""
    _, reports = X.check_listings_run()
    assert X.check_parallel_speedup(reports) == 0


def test_the_coherent_qft_is_not_free() -> None:
    """The ideal-QFT program must cost strictly more than the recycled one.  If it ever does not,
    the `cphaseC -> cphase` swap has been lost and the artifact is the wrong program."""
    _, reports = X.check_listings_run()
    assert X.check_coherent_vs_recycled(reports) == 0


def test_monotone_ancilla_allocation_overflows_the_ge2021_board() -> None:
    """⚠ THE SPACE FINDING, PINNED.  One fresh ancilla patch per rotation — what `lowerFlat` and
    `lowerFlatN` have always done — puts the toy-environment program 1.66x over the physical qubit
    count GE2021 reports.  If this test ever passes trivially the pooled allocator has become
    unnecessary and the report must say so."""
    assert X.check_monotone_allocation_is_refused() == 0
