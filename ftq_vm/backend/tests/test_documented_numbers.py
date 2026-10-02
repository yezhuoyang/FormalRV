"""A COMMENT THAT STATES A NUMBER MUST BE A TEST.

WHY THIS EXISTS
---------------
This codebase carries an unusually high comment-to-code ratio (2,395 : 7,057; `reaction.py` is
1.92 : 1) and that is deliberate — the comments are a design record, and they are the reason several
defects were traceable at all.  But they also function as a CHANGELOG EMBEDDED IN SOURCE, and that
has produced measurable drift three separate times:

  * a syndrome note reading "= peak 4 live sites x 728 checks" survived beside a value of
    7,526,064, because the model moved from busy-only to all-allocated and the note did not;
  * `_durations`' docstring explained `d + 12 + 135 = 174` while the body returned `d + 2`;
  * a `checks_for` docstring claimed `k x checks_per_round` reconstructs `n - k` EXACTLY while it
    actually inverts a ceiling and over-charges 6%.

All three were caught by review, none by a test, and each had been read past many times.  The rule
that fixes the class permanently is the one this file implements: **if a comment states a number,
that number is pinned here.**  When someone changes the model, this file fails and points at the
comment that is now lying.

⚠ THIS IS NOT A DUPLICATE OF `test_parametric_faults.py`.  That file pins BEHAVIOUR (which fault
fires, on which program).  This one pins the QUANTITIES the prose cites, including quantities no
fault depends on — which is exactly where drift hides, because nothing else reads them.
"""

from __future__ import annotations

import dataclasses

from ftq_vm.backend import parametric as P
from ftq_vm.backend import reaction as R


# ─────────────────────────────────────────────────────────────────────────────
# parametric.py — the code and board constants
# ─────────────────────────────────────────────────────────────────────────────


def test_surface_code_constants_cited_in_comments() -> None:
    """`2(d+1)^2 = 1568` physical per tile, `d^2-1 = 728` checks, and the 111-qubit tile-vs-patch
    gap the `Machine.checks_per_round` comment explains as spacing."""
    M = P.preset("ge2021-d27")
    assert M.qubits_per_logical == 2 * (27 + 1) ** 2 == 1568
    assert M.checks_per_round == 27 * 27 - 1 == 728
    assert 1568 - (2 * 27 * 27 - 1) == 111          # "the 111-qubit difference is the SPACING"


def test_ge2021_board_constants_cited_in_comments() -> None:
    """The board decomposition quoted in `Machine.factory_tiles_each` and `routing_tiles`."""
    assert P.GE2021_TILES_REGISTER == 6_534
    assert P.GE2021_TILES_FACTORY == 2_548 == 28 * 91
    assert P.GE2021_TILES_ROUTING == 3_194
    assert P.GE2021_TILES_TOTAL == 12_276 == 6_534 + 2_548 + 3_194
    assert P.GE2021_PHYSICAL_EXACT == 19_248_768 == 12_276 * 1_568
    # ⚠ the rounded figure the comment says must NOT be used as the board
    assert P.GE2021_PHYSICAL_HEADLINE == 20_000_000
    assert P.GE2021_PHYSICAL_HEADLINE > P.GE2021_PHYSICAL_EXACT


def test_the_factory_latency_does_not_invert(and_the_comment_says_so=None) -> None:
    """`⌈135/28⌉ × 28 = 140 ≠ 135`, the 3.70% inflation `diagnose.py` used to print."""
    assert P.CCZ_FACTORY_CYCLES == 135
    F28 = P.preset("ge2021-d27")
    assert F28.factory_period == -(-135 // 28) == 5
    assert F28.factory_period * F28.factory_count == 140        # the reconstruction
    assert F28.factory_latency == 135                            # the declaration
    assert abs(140 / 135 - 1 - 0.0370) < 0.0005                  # "a 3.70% inflation"


def test_the_block_charge_figures_cited_in_checks_for_and_physical_for() -> None:
    """`checks_for`'s docstring cites 139x / 27.8x / 0.9x / 1.9x for the qLDPC under-charge, and
    `physical_for`'s cites 800 vs 1,122.  Those were the numbers BEFORE the fix; what is pinned
    here is that the fix removed them — the charge is now exact at every fill level."""
    M = P.preset("cainxu-lp-d20")
    n, k = 1122, 148
    # ⚠ THE CHARGE IS `rows`, NOT `n - k`.  This asserted `checks_per_block == n - k == 974` and
    # that was the defect: `n - k` is the RANK, and a lifted product has REDUNDANT rows which are
    # still measured, still shipped over the readout link and still consumed by the decoder.
    # `LPCheckCount.patchChecks_lpproc` proves the row count is 990, and
    # `crosscheck_qec_codes` rebuilds the GF(2) matrices and recovers k = 148 by elimination, so
    # rank = 974 and 16 rows are redundant.  The decoder's input is 990.
    rows, rank = 990, n - k
    assert rank == 974 and rows - rank == 16
    assert M.logical_per_block == k and M.checks_per_block == rows
    for used in (1, 5, 148, 149, 300):
        blocks = -(-used // k)
        assert P.checks_for(M, used) == blocks * rows            # exact, every fill level
    # the pre-fix per-logical reading, quoted in the comments as the defect
    assert 1 * M.checks_per_round == 7
    assert rows / 7 > 139                                        # "139x at one logical qubit used"
    # and space: 800 was the old per-logical reading, 1,609 is the whole block
    assert 100 * M.qubits_per_logical == 1_100
    assert P.physical_for(M, 100) == 1_609


def test_surface_presets_are_untouched_by_the_block_model() -> None:
    """Every comment claiming "surface presets unchanged" rests on `logical_per_block is None`."""
    for name in ("ge2021-d27", "ge2021-d27-1factory", "ge2021-d27-derived", "d51-derived",
                 "unconstrained"):
        M = P.preset(name)
        assert M.logical_per_block is None
        assert P.physical_for(M, 10_000) == 10_000 * M.qubits_per_logical
        assert P.checks_for(M, 10_000) == 10_000 * M.checks_per_round


# ─────────────────────────────────────────────────────────────────────────────
# reaction.py — every figure its docstrings quote
# ─────────────────────────────────────────────────────────────────────────────


def test_the_factory_geometry_follows_the_distance() -> None:
    """⚠ `135` cycles and `91` tiles are the d=27 ROW of GE2021's `logical_factory_dimensions`,
    not constants, and they were applied at every distance — in OPPOSITE directions, since a larger
    `d` makes the factory slower and smaller.  `d51-derived` shipped with both d=27 values."""
    from ftq_vm.backend.factory_geometry import ccz_latency_cycles, ccz_tiles
    assert (ccz_latency_cycles(27), ccz_tiles(27)) == (135, 91)     # the documented figures
    assert (ccz_latency_cycles(51), ccz_tiles(51)) == (255, 54)
    assert (ccz_latency_cycles(101), ccz_tiles(101)) == (505, 36)
    # latency grows with d, area shrinks — the two hardcodes were wrong in opposite directions
    assert ccz_latency_cycles(101) > ccz_latency_cycles(27) > ccz_latency_cycles(19)
    assert ccz_tiles(101) < ccz_tiles(27) < ccz_tiles(19)
    # and the presets follow it
    assert P.preset("ge2021-d27").factory_latency == 135
    assert P.preset("d51-derived").factory_latency == 255
    assert P.preset("d51-derived").factory_tiles_each == 54


def test_the_derived_reaction_times() -> None:
    """4,724.3 / 29,572.0 / 227,044.0 ns — quoted in the module docstring, both design documents
    and `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` C5."""
    for d, cpr, want in ((27, 728, 4_724.3), (51, 2_600, 29_572.0), (101, 10_200, 227_044.0)):
        assert abs(R.derive(R.GENEROUS, d, cpr).total_ns - want) < 1.0


def test_the_per_area_reading_and_where_it_crosses() -> None:
    """`area_scaled`'s docstring: d=27 unchanged, d=51 -> 8,858.2 (UNDER 10 us), d=101 -> 17,478.9,
    and the crossing moves from d=36 to d=58.  The d=36 half is what the documents got wrong."""
    A = lambda d, c: R.derive(R.area_scaled(R.GENEROUS, d, 27), d, c).total_ns
    assert abs(A(27, 728) - 4_724.3) < 1.0
    assert abs(A(51, 2_600) - 8_858.2) < 1.0 and A(51, 2_600) < 10_000
    assert abs(A(101, 10_200) - 17_478.9) < 1.0
    # the crossing, both readings
    assert R.derive(R.GENEROUS, 35, 35 * 35 - 1).total_ns < 10_000 < \
        R.derive(R.GENEROUS, 36, 36 * 36 - 1).total_ns          # fixed hardware: d = 36
    assert A(57, 57 * 57 - 1) < 10_000 < A(58, 58 * 58 - 1)     # per area: d = 58


def test_the_streaming_threshold() -> None:
    """"the first d at which this GENEROUS loop cannot ship and decode one merge's syndrome in real
    time is d = 68" — the discipline-independent statement the docstring says to quote."""
    def post(d):
        r = R.derive(R.GENEROUS, d, d * d - 1)
        return r.collect_ns + r.correct_ns
    assert post(67) < 67_000                    # fits under the merge
    assert post(68) > 68_000                    # does not
    # and the ratios the same paragraph cites
    assert abs(post(27) / 27_000 - 0.16) < 0.01
    assert abs(post(51) / 51_000 - 0.57) < 0.01


def test_the_implied_requirement_and_the_transit_term() -> None:
    """8.19 Gbit/s at d=27, and `transit_ns` really is inside the total."""
    req = R.implied_requirement(10_000.0, 27, 728, R.GENEROUS)
    assert abs(req["link_bits_per_s"] - 8.19e9) < 1e7
    r = R.derive(R.GENEROUS, 27, 728)
    assert r.total_ns == sum(v for _n, v in r.parts())
    assert r.transit_ns == R.GENEROUS.transit_ns == 200


def test_the_two_decoder_notions_differ_by_the_quoted_factors() -> None:
    """894x at d=27, 3,192x at d=51, 12,522x at d=101 — the `board_plant_multiple` comment."""
    for d, cpr, tiles, want in ((27, 728, 12_276, 894), (51, 2_600, 12_276, 3_192),
                                (101, 10_200, 12_276, 12_522)):
        board = tiles * cpr                                   # checks/cycle the board demands
        merge_rate = R.classical_service(R.GENEROUS, 1000)[1]  # checks/cycle one merge gets
        assert abs(board / merge_rate / want - 1) < 0.02


def test_patches_per_merge_sensitivity() -> None:
    """"at 3 the derived reaction time is 6.89 us at d=27 (1.458x) ... 12.29 Gbit/s implied"."""
    three = dataclasses.replace(R.GENEROUS, patches_per_merge=3)
    base = R.derive(R.GENEROUS, 27, 728).total_ns
    assert abs(R.derive(three, 27, 728).total_ns - 6_886.5) < 1.0
    assert abs(R.derive(three, 27, 728).total_ns / base - 1.458) < 0.005
    assert abs(R.implied_requirement(10_000.0, 27, 728, three)["link_bits_per_s"] - 12.29e9) < 2e7


def test_the_generous_loop_cannot_carry_the_board() -> None:
    """"100 Gbit/s is 100,000 checks/cycle at a 1 us cycle; the headline board ... 8,936,928 —
    89x over"."""
    link, dec = R.classical_service(R.GENEROUS, 1000)
    assert (link, dec) == (100_000, 10_000)
    demand = P.GE2021_TILES_TOTAL * 728
    assert demand == 8_936_928
    assert 89 <= demand / link < 90


# ─────────────────────────────────────────────────────────────────────────────
# diagnose.py — the lowering factor
# ─────────────────────────────────────────────────────────────────────────────


# ─────────────────────────────────────────────────────────────────────────────
# system_params.py — the ONE declaration, and every figure its comments cite
# ─────────────────────────────────────────────────────────────────────────────


def test_the_plant_the_ge2021_board_demands() -> None:
    """`readout_lanes`'s comment and A13: 8,936,928 checks/cycle, 90 lanes, 894 instances.

    ⚠ THE TWO COUNTS DIFFER BY TEN, which is the whole reason one `board_plant_multiple` could not
    express them and why it was replaced by two named device counts."""
    demand = P.GE2021_TILES_TOTAL * 728
    assert demand == 12_276 * 728 == 8_936_928
    per_lane, per_instance = R.classical_service(R.GENEROUS, 1000)
    assert (per_lane, per_instance) == (100_000, 10_000)     # PER LANE, PER INSTANCE
    assert -(-demand // per_lane) == 90
    assert -(-demand // per_instance) == 894
    assert 894 // 90 == 9                                    # "a factor of ten apart"
    for name in ("ge2021-d27", "ge2021-d27-1factory"):
        sp = P.preset_params(name)
        assert (sp.readout_lanes, sp.decoder_instances) == (90, 894)
        assert sp.syndrome_bandwidth == 9_000_000
        assert sp.decoder_service == 8_940_000
    # the papers' own posture, which is what `-derived` prices and why it overflows
    d = P.preset_params("ge2021-d27-derived")
    assert (d.readout_lanes, d.decoder_instances) == (1, 1)
    assert d.syndrome_bandwidth == 100_000 and d.decoder_service == 10_000


def test_the_margins_A13_quotes() -> None:
    """A13's three percentages, which are the evidence that the plant was NOT sized to clear the
    program: 83.6% for vanilla Shor at one factory, 99.3% / 99.97% for GE2021's own board, and
    1.30x OVER for the 28-factory layout vanilla Shor actually needs."""
    sb, ds = 9_000_000, 8_940_000
    assert abs(10_338 * 728 / sb - 0.836) < 0.001            # 7,526,064 — the reported figure
    assert abs(12_276 * 728 / sb - 0.993) < 0.001
    assert abs(12_276 * 728 / ds - 0.9997) < 0.0002
    assert abs(15_989 * 728 / sb - 1.293) < 0.002            # "1.30x over", and it faults
    assert 15_989 * 728 > sb


def test_the_factory_period_is_derived_and_the_reconstruction_still_does_not_invert() -> None:
    """`factory_latency`'s comment: `ceil(135/28) x 28 = 140 != 135`, and the pair is now
    UNCONSTRUCTIBLE — `SystemParams` has no `factory_period` field at all."""
    import dataclasses as _dc
    from ftq_vm.backend.system_params import SystemParams
    assert "factory_period" not in SystemParams.__dataclass_fields__
    sp = P.preset_params("ge2021-d27")
    assert sp.factory_latency == 135 and sp.factory_count == 28
    assert sp.factory_period == -(-135 // 28) == 5
    assert sp.factory_period * sp.factory_count == 140 != 135
    # and an undeclared bank has no period, which is what `unconstrained` means
    assert P.preset_params("unconstrained").factory_count is None
    assert P.preset_params("unconstrained").factory_period is None
    assert _dc.replace(sp, factory_count=None).factory_period is None


def test_the_hold_table_has_exactly_one_definition() -> None:
    """⚠ `_durations` BUILT THE TABLE AND SO DID THE PRESET CONSTRUCTOR.  `roundtrip.py` reads the
    first and every priced figure reads the second; two copies of one quantity is the defect this
    module's whole header is about.  `_durations` forwards now, and this pins that it does."""
    from ftq_vm.backend.system_params import surface_holds
    for d in (15, 27, 51):
        assert P._durations(d) == surface_holds(d)
        assert dict(P.preset_params("ge2021-d27").op_cycles) == surface_holds(27)
    assert surface_holds(27)["request_magic"] == 29 == 27 + 2
    assert surface_holds(27)["gate2q"] == 27


def test_the_routing_load_model() -> None:
    """A15: one corridor per `transit`, and per multi-site merge; nothing for the rest.

    And the peak on the shipped listings, which is what the declared channel counts are sized
    against — 1 for every Shor listing, 2 for Cain-Xu's parallel PPM one."""
    assert P.routing_load("transit", 1) == 1                 # a move is a corridor even alone
    assert P.routing_load("gate2q", 2) == 1
    assert P.routing_load("measure", 3) == 1                 # a Pauli-PRODUCT measurement
    assert P.routing_load("measure", 1) == 0                 # transversal
    assert P.routing_load("request_magic", 4) == 1
    assert P.routing_load("request_magic", 1) == 0
    for kind in ("decode_syndrome", "request_ancilla", "pauli_frame_update", "gate1q"):
        assert P.routing_load(kind, 3) == 0                  # classical or local
    assert P.preset_params("ge2021-d27-1factory").routing_channels == 1      # = factory_count
    assert P.preset_params("ge2021-d27").routing_channels == 28
    assert P.preset_params("cainxu-lp-d20").routing_channels == 2            # the width-2 scheduler


def test_the_lowering_factor_is_eight() -> None:
    """`T_PER_CCZ = 8`, cited in `diagnose.py` and in C5's per-|T> vs per-CCZ correction, and
    DERIVED in Lean by `stmtDraws_eq` rather than asserted in Python."""
    from ftq_vm.backend.diagnose import T_PER_CCZ
    assert T_PER_CCZ == 8
    syscalls = 297_700_515_840
    assert syscalls % T_PER_CCZ == 0
    assert syscalls // T_PER_CCZ == 37_212_564_480          # "37.2e9 CCZs"
    # 34.5 days per |T> against 4.3 days per CCZ, at the assumed 10 us
    assert abs(syscalls * 10_000 / 1e9 / 86_400 - 34.5) < 0.1
    assert abs(syscalls // T_PER_CCZ * 10_000 / 1e9 / 86_400 - 4.3) < 0.1
