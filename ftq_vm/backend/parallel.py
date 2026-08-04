"""How much parallelism is available WITHOUT reordering anything.

THE RULE
--------
Two operations may overlap in time iff they touch DISJOINT qubits.  Then they commute — on every
qubit, the sequence of operations is exactly what the program wrote — so the result is unchanged.
Nothing is reassociated, nothing is reordered, no arithmetic identity is used.  This is the weakest
possible optimisation and therefore the one that needs no correctness argument beyond disjointness,
which the VM already checks.

TWO ENGINES, SAME DISCIPLINE AS EVERYWHERE ELSE
----------------------------------------------
`asap_expand`  — earliest-start schedule over the expanded event list.  Obviously right, hopeless at
                 scale.  On each qubit it keeps a strict FIFO, so per-qubit order is preserved by
                 construction.
`asap_symbolic`— the same answer from the loop structure, via the minimum initiation interval: for
                 each loop, how far apart must consecutive trips be before they stop sharing a
                 qubit?  Independent of trip counts.

They are checked against each other in `crosscheck_parallel.py`.

WHAT THE INITIATION INTERVAL IS
-------------------------------
For a loop with body span `S`, trips `i` and `i + d` can overlap iff they share no qubit.  If the
smallest sharing distance is `d_min`, then a period of `ceil(S / d_min)` is enough: trip `i` and
trip `i + d_min` are then separated by `S`, and every closer pair is disjoint so may overlap freely.
If no distance shares anything, the loop is fully parallel and its period is bounded only by
hardware, not by correctness.

⚠ THE ANSWER IS OFTEN "NONE", AND THAT IS THE POINT.  A loop whose every trip touches one common
wire has `d_min = 1` and admits no compression at all.  Reporting that honestly is more useful than
a speedup that quietly reorders a carry chain.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from .expr import Affine
from .parametric import Loop, Machine, Op, VMError, expand
from .solver import UNSAT, Constraint, Domain, Undecided, solve
from .summary import Unsupported, bound_cons, collect_sites, linearise, range_sign, rename_vars


def asap_expand(prog, M: Machine, env: dict | None = None) -> dict:
    """Earliest-start schedule over the expanded events, preserving per-qubit order.

    `start(e) = max over q in e.qubits of (end of the last event that used q)`.  Each qubit is a
    FIFO, so the sequence on every wire is exactly the program's.  Every event is as early as its
    own predecessors allow, so the makespan is the length of the critical path."""
    last_end: dict = {}
    depth: dict = {}            # reaction layers along the chain reaching this wire
    makespan = 0
    reaction_depth = 0
    n = 0
    declared = 0
    for e in expand(prog, M, env):
        n += 1
        declared = max(declared, e.end)
        d = e.end - e.start
        s = max((last_end.get(q, 0) for q in e.qubits), default=0)
        # ⚠ REACTION DEPTH — the metric GE2021 actually prices by.
        #
        #     inner_loop_time = adder_depth * reaction_time
        #                     + lookup_depth * code_distance * cycle_time / 2
        #                     + ...                        (anc/estimate_costs.py:307-311)
        #
        # Two ADDITIVE terms in different units: a chain of dependent measurements charged at the
        # 10 us reaction time, and a cycle-limited part charged at d cycles.  GE2021 defines it as
        # "the length of the longest chain of dependent measurements, which determines the reaction
        # limited runtime" (main.tex:1680).  The VM had only the cycle term, which is why our
        # 830 days and their 8 hours were never comparable quantities.
        lay = max((depth.get(q, 0) for q in e.qubits), default=0)
        if e.kind not in ("gate1q", "pauli_frame_update"):
            lay += 1            # this operation's outcome must be resolved before the next
        for q in e.qubits:
            last_end[q] = s + d
            depth[q] = lay
        reaction_depth = max(reaction_depth, lay)
        makespan = max(makespan, s + d)
    return {"events": n, "declared_makespan": declared, "asap_makespan": makespan,
            "reaction_depth": reaction_depth,
            "speedup": (declared / makespan) if makespan else 1.0}


# ─────────────────────────────────────────────────────────────────────────────
# Scalable bounds: what ASAP can be, without expanding
# ─────────────────────────────────────────────────────────────────────────────
#
# ⚠ A MINIMUM-INITIATION-INTERVAL ANALYSIS WAS WRITTEN HERE AND DELETED.  It computed each loop's
# body span with `Domain.bounds_of`, i.e. the worst case over EVERY binding rather than one trip, so
# on the triangular IQFT it reported minimum periods 250x LARGER than the declared ones — a
# "speedup" of 0.01x.  It was wrong in the direction that flatters nothing, which is how it got
# caught, but wrong all the same.  What replaces it is two bounds that are exact and cheap:
#
#   SERIAL TOTAL  = sum of all durations.       An upper bound on ASAP, and ACHIEVED whenever some
#                                               wire is touched by every operation.
#   BUSIEST WIRE  = max over qubits of the time     A lower bound on ANY order-preserving schedule:
#                   that qubit is occupied.         that wire must do its work sequentially.
#
# ASAP lies between them.  Both are computed from the site table, so both are independent of trip
# counts; the expander checks them at small scale.


@dataclass
class Bounds:
    serial_total: int = 0        # exact: sum of all durations.  An upper bound on ASAP.
    events: int = 0
    common_wire: str | None = None   # a wire EVERY event touches, if one exists


def bounds(prog, M: Machine, env: dict | None = None) -> Bounds:
    """Exact, scalable facts about how parallel the program can possibly be.

    ⚠ A BUSIEST-WIRE LOWER BOUND WAS WRITTEN HERE AND DELETED.  It counted a site's fibre as the
    product of the free loop ranges — the BOX — which overcounts a triangular domain sixfold, and it
    duly reported a "lower bound" on the IQFT six times larger than the measured ASAP makespan.  The
    expander caught it immediately.  Counting integer points of a relational domain per wire is a
    real problem and I am not going to fake it.

    What survives is exact:

      serial_total  sum over kinds of (count x duration).  The counts come from the same symbolic
                    summation as everything else, so this holds for triangular nests too.
      common_wire   a qubit expression that is CONSTANT and appears in every site.  If one exists,
                    every event touches it, so on that wire alone the events are totally ordered and
                    ASAP = serial_total EXACTLY.  No expansion needed, at any scale."""
    env = dict(env or {})
    sites: list = []
    collect_sites(prog, M, env, Domain(), Affine.of(0, {}), sites, [0])
    b = Bounds()
    if not sites:
        return b

    from .summary import _count
    counts, _q = _count(prog, M, env, Domain())
    b.events = sum(v.as_int() for v in counts.values())
    b.serial_total = sum(v.as_int() * M.dur(k) for k, v in counts.items())

    # A constant index expression shared by every site pins every event onto one wire.
    consts = None
    for s_ in sites:
        here = {q.const for q in s_.qubits if q.is_const()}
        consts = here if consts is None else (consts & here)
        if not consts:
            break
    if consts:
        b.common_wire = f"qubit {min(consts)}"
    return b
