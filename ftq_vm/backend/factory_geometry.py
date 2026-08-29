"""The CCZ factory's geometry and latency, as functions of the code distances.

⚠ WHY THIS EXISTS: TWO d = 27 CONSTANTS WERE HARDCODED AND USED AT EVERY DISTANCE.

`CCZ_FACTORY_CYCLES = 135` and `factory_tiles_each = 91` are not universal constants — they are
`logical_factory_dimensions` evaluated at the GE2021 headline `(d1, d2) = (15, 27)`:

    135 = depth(5) x d2(27)          the CCZ factory's delivery latency, in cycles
     91 = width(13) x height(7)      the tiles one factory occupies

Both move with the distance, and in opposite directions — a larger `d2` makes the factory SLOWER
(latency grows linearly) and SMALLER (a level-1 factory shrinks relative to a level-2 tile):

    d2      factory      depth   latency        tiles
    15      21 x 20      5.75     86.2 cy        420
    27      13 x  7      5.00    135.0 cy         91     <- the shipped hardcodes
    51       9 x  6      5.00    255.0 cy         54
   101       6 x  6      5.00    505.0 cy         36

So a distance sweep built on the constants is wrong by up to 3.7x on latency and 4.6x on area, in
OPPOSITE directions, which is exactly the regime a "distance vs time" and "distance vs qubits"
figure lives in.  `d51-derived` shipped with the d = 27 latency.

⚠ TRANSCRIBED FROM THE PAPER'S OWN SCRIPT, AND CHECKED AGAINST IT.  This is a line-by-line
transcription of `logical_factory_dimensions` in
`Library/1905.09749/source/anc/estimate_costs.py`, so that a distance sweep is GE2021's geometry
rather than ours.  Transcription is the weak link — the repo has been bitten by a transcribed
constant before (91 was once "corrected" to a wrong 120) — so
`crosscheck_scale.check_factory_geometry` runs the real script and compares across a range of
distances whenever `Library/` is present.  If they ever disagree, believe the script.
"""

from __future__ import annotations

import math

#: GE2021's headline level-1 distance.  ⚠ NOT 17: the paper disowns its own section-6 layout at
#: main.tex:928-932 ("the level 1 code distance ... can be reduced from 17 to 15"), and the headline
#: run that `eh_rsa(2048, 1e-3)` selects has d1 = 15.
GE2021_L1_DISTANCE = 15


def logical_factory_dimensions(l1_distance: int, l2_distance: int,
                               use_t_t_distillation: bool = False) -> tuple:
    """`(width, height, depth)` of one CCZ factory, in level-2 tiles and level-2 rounds.

    Transcribed from `anc/estimate_costs.py`.  The `depth` is a float there and is kept a float
    here: `5.75 * l1/l2` is not integral in general, and rounding it early is how a latency ends up
    off by a cycle at every distance."""
    if use_t_t_distillation:
        return 12 * 2, 8 * 2, 6.0

    t1_height = 4 * l1_distance / l2_distance
    t1_width = 8 * l1_distance / l2_distance
    t1_depth = 5.75 * l1_distance / l2_distance

    ccz_depth = 5
    ccz_height = 6
    ccz_width = 3
    storage_width = 2 * l1_distance / l2_distance

    ccz_rate = 1 / ccz_depth
    t1_rate = 1 / t1_depth
    t1_factories = int(math.ceil((ccz_rate * 8) / t1_rate))
    t1_factory_column_height = t1_height * math.ceil(t1_factories / 2)

    width = int(math.ceil(t1_width * 2 + ccz_width + storage_width))
    height = int(math.ceil(max(ccz_height, t1_factory_column_height)))
    depth = max(ccz_depth, t1_depth)
    return width, height, depth


def ccz_latency_cycles(d: int, l1_distance: int = GE2021_L1_DISTANCE) -> int:
    """Cycles ONE factory takes to deliver ONE CCZ state, at level-2 distance `d`.

    `estimate_costs.py:board_logical_dimensions` computes
    `ccz_time = factory_depth * cycle_time * code_distance`, so in CYCLES (the unit this VM works
    in) the clock drops out and the latency is `depth * d`.

    ⚠ THIS IS WHERE `CCZ_FACTORY_CYCLES = 135` CAME FROM, and why it must not be a constant:
    `ccz_latency_cycles(27) = 135`, but `ccz_latency_cycles(51) = 255`."""
    _w, _h, depth = logical_factory_dimensions(l1_distance, d)
    return math.ceil(depth * d)


def ccz_tiles(d: int, l1_distance: int = GE2021_L1_DISTANCE) -> int:
    """Level-2 tiles ONE factory occupies at distance `d`.  `ccz_tiles(27) = 91 = 13 x 7`."""
    w, h, _depth = logical_factory_dimensions(l1_distance, d)
    return w * h
