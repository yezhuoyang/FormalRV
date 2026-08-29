"""The fast engine: exact resource summary in time independent of trip counts.

WHY A SECOND ENGINE
-------------------
`parametric.run` expands every event.  Vanilla Shor's modular exponentiation at RSA-2048 is
`R*A*T*8 ~ 2.7e11` events — no constant factor rescues enumeration.  This module computes the SAME
summary and raises the SAME faults by walking the PROGRAM (a dozen AST nodes) instead.

It is not a replacement for the expander; it is a claim the expander can check.  Every disagreement
between them is a bug in this file, and `difftest.py` hunts for them on random programs.

WHAT MAKES IT EXACT
-------------------
Four structural facts, each CHECKED here rather than assumed:

1. **Counts are closed forms.**  For a box nest, a product of trip counts.  For a TRIANGULAR nest —
   Shor's inverse QFT, `for k in 0 ..< i` with `2*(i-k) - 2` rotations — a nested symbolic
   summation (`poly.py`), which turns `sum_i sum_k (2i-2k-2)` into `(R^3 - 3R^2 + 2R)/3`.  Each
   loop raises the polynomial degree by one, so the degree is bounded by the nesting depth.

2. **Occupancy repeats.**  For a loop of `n` trips at period `P` whose body spans `S <= P`, the
   trips are time-DISJOINT translates, so the peak is the body's peak WHATEVER `n` is — which is
   exactly why `n = 10^10` costs the same as `n = 3`, and why a binding-dependent trip count costs
   nothing here.  ⚠ This used to claim a second mechanism, a clamped backlog recurrence iterated to
   a fixed point.  That code existed and was never reached; it is deleted, and the deletion note
   where it stood explains why nothing replaces it.  The decoder needs no profile at all once the
   syndrome load is constant — see fact 5.

3. **Ownership is a small feasibility question.**  Two events conflict iff some binding makes their
   qubit indices equal AND their intervals overlap: an affine system over bounded integers, solved
   by `solver.solve`.  Its size depends on loop DEPTH, not on trip counts.

4. **The iteration space is a POLYHEDRON, not a box.**  `k < i` is a fact about every binding, and
   `solver.Domain` carries it.  Without it `2*i - 2*k - 2` is a truncated subtraction that might go
   negative and the engine must refuse; with it the sign is decided at once.  This is the whole
   difference between pricing the inverse QFT and refusing it.

⚠ Fact 2's profile counts qubits by `len(op.qubits)`, which is why ONE profile serves every trip
even though the qubit IDs differ per trip.  That is sound only because the conflict check has
already established that time-overlapping events hold DISJOINT qubits, so the counts add rather
than needing a union.  The conflict pass therefore runs FIRST, and not only to report faults.

EXACT OR REFUSE
---------------
`Unsupported` is raised for anything this method cannot decide exactly; the caller falls back to
the expander.  Refusing is the honesty mechanism, not a failure — but a summarizer that refuses the
programs we care about is useless, so `difftest.py` reports the refusal rate too.

⚠ KNOWN REFUSALS THAT MATTER, said plainly rather than papered over:
  * A loop range that can go NEGATIVE over its domain (`hi < lo` somewhere and `hi > lo` elsewhere).
    Python truncates to zero trips there and the summation formula does not, so the count is
    genuinely piecewise.  A range that merely reaches ZERO is fine and common — the IQFT's `k` loop
    is empty at `i = 0` — and is NOT refused.
  * A subtraction that truncates on part of the domain and not the rest.
  * A loop period that varies with an enclosing loop variable: the trips are then not translates.
  * Loop trips that OVERLAP in time (`period < body span`) are materialised, so they are priced
    only up to `BP_CAP` breakpoints.  Every loop in the Shor schedule has `period >= span`.
  * A loop variable that SHADOWS an enclosing one.  The iteration space is keyed by name, so the
    two bindings cannot be told apart; this was a silent under-count before it was a refusal.
"""

from __future__ import annotations

from dataclasses import dataclass

from .expr import Affine, Expr
from .parametric import (SYSCALLS, check_board, check_decoder, check_routing, allocated_patches,
                         checks_for,
                         check_provenance,
                         NEEDS_ALLOCATION, NEEDS_COLOCATION,
                         effective_factory_period,
                         routing_load,
                         Loop, Machine, Op, Report, VMError)
from .poly import Poly, sum_over
from .solver import UNSAT, Constraint, Domain, Undecided, solve

#: Enumerate a site's image only if its box is at most this big.
ENUM_CAP = 1_000_000
#: Materialise a mixed-stride union of site images only up to this many ids.
MATERIALIZE_CAP = 5_000_000
#: Breakpoints allowed in an explicit profile.
BP_CAP = 400_000


class Unsupported(VMError):
    def __init__(self, detail: str) -> None:
        super().__init__("Unsupported", detail)


# ─────────────────────────────────────────────────────────────────────────────
# Linearisation
# ─────────────────────────────────────────────────────────────────────────────


def linearise(e, dom: Domain, env: dict, what: str) -> Affine:
    """`e` as an affine function of the LOOP variables, with parameters folded into the constant.

    Parameters are concrete in `env`, so they enter as singleton ranges — which also lets `Sub`
    decide its truncation exactly instead of refusing.

    ⚠ The domain's RELATIONAL constraints are carried into the affine analysis, and that is what
    makes the inverse QFT tractable: `2*i - 2*k - 2` is a truncated subtraction whose sign is
    undecidable from the ranges of `i` and `k` alone, and decidable at once from `k <= i - 1`."""
    if isinstance(e, int):
        return Affine.of(e, {})
    if not isinstance(e, Expr):
        raise Unsupported(
            f"{what} is an opaque {type(e).__name__}; the summarizer needs a symbolic expression "
            f"(a closure cannot be asked for its coefficient on a loop variable)")
    ranges = {v: (0, 0) for v in e.vars()}       # an unbound name reads 0, as in Lean
    ranges.update({p: (val, val) for p, val in env.items()})
    ranges.update(dom.ranges)                    # a loop variable shadows a parameter
    a = e.affine(Domain(ranges, dom.cons))
    if a is None:
        raise Unsupported(f"{what} = {e.pretty()!r} is not affine over the loop ranges")
    const, coef = a.const, {}
    for v, c in a.coef:
        if v in dom.ranges:
            coef[v] = c
        else:
            const += c * env.get(v, 0)
    return Affine.of(const, coef)


def _reject_shadowing(prog, bound: frozenset = frozenset()) -> None:
    """Refuse a loop variable that shadows an ENCLOSING LOOP variable.

    ⚠ THIS WAS A SILENT WRONG ANSWER, not a refusal, and it under-counted.  Every walker below
    threads the iteration space as a `Domain` keyed by variable NAME, so `for t in 0 ..< 3 / for t
    in 0 ..< t` re-binds `t`'s range while `bound_cons` emits the inner bound `t <= t - 1` against
    the SAME name.  That is `1 <= 0`: the domain goes empty and the whole nest vanishes.  The
    summarizer returned `events = 0` for a program the expander expands to 3 — an under-count, which
    is the direction that flatters a resource claim, and `difftest` cannot generate it because its
    generator draws each loop variable from the names not already in scope.

    Renaming would work and is not worth it: `SysProg.pretty` never emits a shadowed binder, so this
    can only arrive in a hand-written listing.  Refusing keeps the contract exact.

    ⚠ A loop variable shadowing a PARAMETER is fine and is not rejected — `linearise` gives the loop
    variable precedence over `env` on purpose, matching the expander."""
    for item in prog:
        if isinstance(item, Loop):
            if item.var in bound:
                raise Unsupported(
                    f"loop variable `{item.var}` shadows an enclosing loop of the same name; the "
                    f"iteration space is keyed by name, so the two cannot be told apart")
            _reject_shadowing(item.body, bound | {item.var})


def _const(a: Affine, what: str) -> int:
    if not a.is_const():
        raise Unsupported(f"{what} varies with an enclosing loop variable ({a.pretty()}), so the "
                          f"trips are not translates of one another")
    return a.const


# ─────────────────────────────────────────────────────────────────────────────
# Site table — one row per Op node, carrying its whole iteration space
# ─────────────────────────────────────────────────────────────────────────────


@dataclass
class Site:
    node: int
    kind: str
    dur: int
    logical: bool
    start: Affine       # ABSOLUTE start, affine in the enclosing loop variables
    qubits: tuple
    dom: Domain         # the iteration space: ranges AND relational constraints
    trips: int
    params: tuple = ()  # opcode operands (rounds=, factory=, ...), no longer discarded


def bound_cons(var: str, lo: Affine, hi: Affine) -> list:
    """`lo <= var <= hi - 1`, as constraints — but ONLY when the bounds are genuinely relational.

    ⚠ A constant bound is already carried by the variable's range, and adding it again is not
    harmless: the redundant constraints mention one loop variable each, which breaks the solver's
    difference substitution (it needs every constraint to see `u` and `v` with exactly opposite
    coefficients).  Adding them unconditionally made every RSA-scale conflict query fall through to
    the DFS and exhaust its node budget — an engine that had worked, refusing."""
    if lo.is_const() and hi.is_const():
        return []
    return [Constraint(lo + Affine.of(0, {var: -1}), "le"),
            Constraint(Affine.of(1, {var: 1}) + hi.neg(), "le")]


def range_sign(lo: Affine, hi: Affine, dom: Domain) -> str:
    """Is `hi - lo` positive, zero-or-less, or does it change sign over the domain?

    Loop bounds are truncated — `range(lo, hi)` is empty when `hi <= lo` — so a bound that
    straddles is genuinely two different programs on two parts of the domain, and the summation
    formulas do not apply.  Answering 'mixed' is a refusal, not a guess."""
    d = hi + lo.neg()
    b = dom.bounds_of(d)
    if b is None:
        return "empty"
    if b[1] <= 0:
        return "empty"          # never any trips
    if b[0] >= 0:
        return "pos"
    # ⚠ ONLY A NEGATIVE RANGE IS UNDECIDABLE.  A range that reaches zero is a perfectly ordinary
    # empty loop — `range(lo, hi)` yields nothing and `sum_over` contributes nothing, and the two
    # agree.  Demanding `hi - lo >= 1` everywhere rejected Shor's inverse QFT outright, because its
    # `for k in 0 ..< i` is empty at `i = 0` and non-empty after.  What genuinely cannot be summed
    # is `hi < lo`, where Python truncates to zero trips and the closed form does not.
    return "mixed"


def collect_sites(prog, M: Machine, env: dict, dom: Domain, base: Affine, out: list, counter: list):
    """Flatten the program to sites.  Mirrors `expand`'s traversal exactly, including that a loop's
    bounds and period are evaluated BEFORE its variable is bound (so an expression naming the loop's
    own variable reads the shadowed outer value) and that the offset uses the ABSOLUTE index."""
    for item in prog:
        if isinstance(item, Op):
            if not dom.nonempty():
                counter[0] += 1
                continue                          # an empty enclosing loop: never reached
            dur = M.dur_of(item.kind, len(item.qubits))   # ⚠ ZeroDuration, in program order
            at = linearise(item.at, dom, env, f"op {counter[0]} start time")
            qs = tuple(linearise(q, dom, env, f"op {counter[0]} qubit {i}")
                       for i, q in enumerate(item.qubits))
            out.append(Site(counter[0], item.kind, dur, item.logical, base + at, qs, dom, 0,
                            tuple((k, linearise(v, dom, env, f"op {counter[0]} {k}"))
                                  for k, v in item.params)))
            counter[0] += 1
        elif isinstance(item, Loop):
            lo = linearise(item.lo, dom, env, "loop lower bound")
            hi = linearise(item.hi, dom, env, "loop upper bound")
            per = _const(linearise(item.period, dom, env, "loop period"), "loop period")
            sign = range_sign(lo, hi, dom)
            if sign == "empty":
                continue
            if sign == "mixed":
                raise Unsupported(
                    f"loop `{item.var}` runs 0 ..< {hi.pretty()} from {lo.pretty()}, which is "
                    f"sometimes empty and sometimes not over the enclosing ranges; the trip count "
                    f"is piecewise and this engine will not pick a branch")
            lob = dom.bounds_of(lo)
            hib = dom.bounds_of(hi)
            inner = dom.with_var(item.var, (lob[0], hib[1] - 1),
                                 bound_cons(item.var, lo, hi))
            collect_sites(item.body, M, env, inner,
                     base + Affine.of(0, {item.var: per}), out, counter)
        else:
            raise Unsupported(f"unknown program node {item!r}")


def _count(prog, M: Machine, env: dict, dom: Domain) -> dict:
    """`(per-kind event counts, qubit-cycles)`, as POLYNOMIALS in the enclosing loop variables.

    Recursion is innermost-first, which is what symbolic summation needs: a loop turns its body's
    polynomial into a polynomial one degree higher.  For a box nest this reproduces the product of
    trip counts; for a triangular nest it is the only way to get the number at all."""
    acc: dict = {}
    qcyc = Poly()
    rbits = Poly()
    wbits = Poly()
    for item in prog:
        if isinstance(item, Op):
            acc[item.kind] = acc.get(item.kind, Poly()) + Poly.const(1)
            # ⚠ THE DECLARED RECORD BANDS RIDE ON THE SAME SUMMATION as the occupancy integral, so
            # they are exact over a triangular nest too.  A band length may be an expression in the
            # loop variables; `linearise` refuses anything this engine cannot sum exactly rather
            # than approximating it.
            for b, into in ((item.reads, "r"), (item.writes, "w")):
                for band in b:
                    ln = linearise(band.length, dom, env, "record band length")
                    if into == "r":
                        rbits = rbits + Poly.of_affine(ln)
                    else:
                        wbits = wbits + Poly.of_affine(ln)
            # Occupancy integrated over time rides on the SAME summation, so it is exact over a
            # triangular nest too — where a per-site "trips x weight" product would not be, because
            # a site inside `for k in 0 ..< i` has no single trip count.
            qcyc = qcyc + Poly.const(len(item.qubits) * M.dur_of(item.kind, len(item.qubits)))
        elif isinstance(item, Loop):
            lo = linearise(item.lo, dom, env, "loop lower bound")
            hi = linearise(item.hi, dom, env, "loop upper bound")
            sign = range_sign(lo, hi, dom)
            if sign == "empty":
                continue
            if sign == "mixed":
                raise Unsupported(f"loop `{item.var}` has a trip count that changes sign")
            lob, hib = dom.bounds_of(lo), dom.bounds_of(hi)
            inner = dom.with_var(item.var, (lob[0], hib[1] - 1),
                                 bound_cons(item.var, lo, hi))
            body, bq, br, bw = _count(item.body, M, env, inner)
            lp, hp = Poly.of_affine(lo), Poly.of_affine(hi)
            for kind, bp in body.items():
                acc[kind] = acc.get(kind, Poly()) + sum_over(bp, item.var, lp, hp)
            qcyc = qcyc + sum_over(bq, item.var, lp, hp)
            rbits = rbits + sum_over(br, item.var, lp, hp)
            wbits = wbits + sum_over(bw, item.var, lp, hp)
        else:
            raise Unsupported(f"unknown program node {item!r}")
    return acc, qcyc, rbits, wbits


# ─────────────────────────────────────────────────────────────────────────────
# Occupancy profiles
# ─────────────────────────────────────────────────────────────────────────────


class Prof:
    lo: int
    hi: int
    peak_q: int
    peak_l: int

    @property
    def span(self) -> int:
        return self.hi - self.lo


@dataclass
class PEmpty(Prof):
    lo: int = 0
    hi: int = 0
    peak_q: int = 0
    peak_l: int = 0


@dataclass
class PExplicit(Prof):
    """A step function, as sorted `(t, delta_qubits, delta_logical)` breakpoints."""

    bps: list
    lo: int
    hi: int
    peak_q: int
    peak_l: int

    @staticmethod
    def of(bps: list) -> Prof:
        if not bps:
            return PEmpty()
        if len(bps) > BP_CAP:
            raise Unsupported(f"profile would need {len(bps)} breakpoints (cap {BP_CAP})")
        merged: dict = {}
        for t, dq, dl in bps:
            a, b = merged.get(t, (0, 0))
            merged[t] = (a + dq, b + dl)
        pts = sorted(merged.items())
        q = ell = pq = pl = 0
        for _t, (dq, dl) in pts:
            q += dq
            ell += dl
            pq, pl = max(pq, q), max(pl, ell)
        return PExplicit([(t, dq, dl) for t, (dq, dl) in pts], pts[0][0], pts[-1][0], pq, pl)

    def segments(self):
        """`(start, end, qubit count)`, the count constant on each."""
        q = 0
        prev = None
        for t, dq, _dl in self.bps:
            if prev is not None and t > prev:
                yield prev, t, q
            prev = t
            q += dq


@dataclass
class PRep(Prof):
    """`n` TIME-DISJOINT copies of `body` at offsets `first + i*period`, `i` in `[0, n)`."""

    body: Prof
    period: int
    n: int
    first: int
    lo: int
    hi: int
    peak_q: int
    peak_l: int

    @staticmethod
    def of(body: Prof, period: int, n: int, first: int) -> Prof:
        if n <= 0 or isinstance(body, PEmpty):
            return PEmpty()
        return PRep(body, period, n, first, first + body.lo,
                    first + (n - 1) * period + body.hi, body.peak_q, body.peak_l)


@dataclass
class PSeq(Prof):
    """Time-DISJOINT fragments, in order.  Kept lazy.

    The whole algorithm is `modexp ; iqft`, and the inverse QFT starts after the exponentiation
    ends — so merging them into one breakpoint list is both unnecessary and impossible (the modexp
    alone is 4095 x 16385 breakpoints).  Disjointness is checked, not assumed; overlapping siblings
    still have to merge."""

    parts: list
    lo: int
    hi: int
    peak_q: int
    peak_l: int

    @staticmethod
    def of(parts: list) -> Prof:
        parts = sorted(parts, key=lambda p: p.lo)
        for a, b in zip(parts, parts[1:]):
            if a.hi > b.lo:
                return None            # they overlap: the caller must merge instead
        return PSeq(parts, parts[0].lo, parts[-1].hi,
                    max(p.peak_q for p in parts), max(p.peak_l for p in parts))


def _materialize(p: Prof) -> Prof:
    """Expand a compressed loop back into breakpoints, when that is affordable.

    Needed only when two siblings of a `seq` overlap in time and must genuinely merge.  Refuses
    rather than allocating: the whole point of `PRep` is that some loops cannot be expanded."""
    if isinstance(p, (PEmpty, PExplicit)):
        return p
    if isinstance(p, PSeq):
        bps = []
        for q in p.parts:
            m = _materialize(q)
            if isinstance(m, PExplicit):
                bps.extend(m.bps)
        return PExplicit.of(bps)
    if isinstance(p, PRep):
        body = _materialize(p.body)
        if isinstance(body, PEmpty):
            return body
        if p.n * len(body.bps) > BP_CAP:
            raise Unsupported(
                f"two sibling fragments overlap in time and must be merged, but one is a loop of "
                f"{p.n} trips x {len(body.bps)} breakpoints (cap {BP_CAP})")
        bps = []
        for j in range(p.n):
            off = p.first + j * p.period
            bps.extend((t + off, dq, dl) for t, dq, dl in body.bps)
        return PExplicit.of(bps)
    raise Unsupported(f"cannot materialize profile {type(p).__name__}")


#: Selectors for `_profile`.  ⚠ A SELECTOR IS A PREDICATE ON THE `Op`, NOT A KIND STRING, because
#: the routing demand is not a property of the opcode alone: a `measure` naming one site is
#: transversal and a `measure` naming three is a merge through a corridor (`routing_load`).  The
#: kind-string form is kept as `_by_kind`, so `peak_by_kind` is unchanged.
def _by_kind(kind: str):
    return lambda op: op.kind == kind


def _is_routing(op) -> bool:
    return routing_load(op.kind, len(op.qubits)) > 0


def _profile(prog, M: Machine, env: dict, dom: Domain, base: int, varying: list,
             select=None, weight=None) -> Prof:
    """⚠ `dom` must carry the ENCLOSING loop variables with their real ranges.  It is not
    decoration: with an empty domain, `linearise` folds a loop variable into the constant as if it were
    an unbound parameter worth 0, so an `at` that varies per trip is silently read as `at(0)` and
    the trips are treated as translates when they are not.  That was a real bug, caught by
    `difftest` on two random programs whose peak occupancy the summarizer overcounted.

    `varying[0]` is set when any loop's trip count depends on an enclosing variable.  The occupancy
    PEAK survives that (disjoint trips have the body's peak whatever their number), but the backlog
    recurrence does not, so the caller must then take an exact shortcut or refuse."""
    parts: list = []
    for item in prog:
        if isinstance(item, Op):
            at = _const(linearise(item.at, dom, env, "op start time"), "an op's start time")
            if select is not None and not select(item):
                continue          # a filtered-out op contributes no breakpoints at all, so it
                #                   cannot distort the span the disjointness test uses
            s = base + at
            d = M.dur_of(item.kind, len(item.qubits))
            # With a selector the counter is OPS, not qubits: `peak_by_kind['request_magic']` is how
            # many factories must run at once.  No disjointness argument is needed for that — ops
            # simply add — which is why it is a separate walk rather than a field of the main one.
            #
            # ⚠ `weight` EXISTS BECAUSE A HARD-CODED 1 WAS A LATENT ENGINE DIVERGENCE.  This read
            # `w = 1 if select is not None else len(item.qubits)`, so the routing walk took only the
            # SIGN of `routing_load` while the expander (parametric.py: `w = routing_load(...)`)
            # took its VALUE.  The two agreed only because the shipped model returns 0 or 1 — and
            # `routing_load`'s own docstring contemplates the refinement that breaks it ("a `k`-patch
            # merge arguably needs `k-1` corridor segments").  MEASURED under that refinement, on one
            # 5-site merge: expander 4, summarizer 1.  `difftest` could never have caught it,
            # because no generator can make the current `routing_load` return more than 1.
            w = (weight(item) if weight is not None
                 else (1 if select is not None else len(item.qubits)))
            parts.append(PExplicit.of([(s, w, 1 if item.logical else 0),
                                       (s + d, -w, -1 if item.logical else 0)]))
        elif isinstance(item, Loop):
            lo_a = linearise(item.lo, dom, env, "loop lower bound")
            hi_a = linearise(item.hi, dom, env, "loop upper bound")
            per = _const(linearise(item.period, dom, env, "loop period"), "loop period")
            sign = range_sign(lo_a, hi_a, dom)
            if sign == "empty":
                continue
            if sign == "mixed":
                raise Unsupported(f"loop `{item.var}` has a trip count that changes sign")
            lob, hib = dom.bounds_of(lo_a), dom.bounds_of(hi_a)
            fixed_bounds = lo_a.is_const() and hi_a.is_const()
            if not fixed_bounds:
                varying[0] = True
            # Worst case over the enclosing bindings — what disjointness must be tested against.
            n_max, first_min = hib[1] - lob[0], base + lob[0] * per
            inner = dom.with_var(item.var, (lob[0], hib[1] - 1),
                                 bound_cons(item.var, lo_a, hi_a))
            try:
                body = _profile(item.body, M, env, inner, 0, varying, select)
                uniform = True
            except Unsupported:
                # The body is not the same shape on every trip — typically an `at` that varies with
                # this loop's own variable, so the trips stretch instead of translating.  Not a
                # reason to give up: bind the variable and build each trip separately.
                body, uniform = None, False

            if uniform:
                if isinstance(body, PEmpty):
                    continue
                if per > 0 and per >= body.span:
                    # Disjoint trips: the peak is the body's, whatever the trip count — which is
                    # why a variable trip count costs nothing here.
                    parts.append(PRep.of(body, per, n_max, first_min))
                    continue
                if not fixed_bounds:
                    raise Unsupported(
                        f"loop `{item.var}` has both a variable trip count and trips that overlap "
                        f"in time; the aggregate occupancy is then binding-dependent")
                body = _materialize(body)
                if isinstance(body, PEmpty):
                    continue
                n = hib[1] - lob[0]
                if n * len(body.bps) > BP_CAP:
                    raise Unsupported(
                        f"{n} trips x {len(body.bps)} breakpoints exceeds {BP_CAP}; this engine "
                        f"compresses only trips that are disjoint in time (period >= body span)")
                bps = []
                for j in range(n):
                    off = first_min + j * per
                    bps.extend((t + off, dq, dl) for t, dq, dl in body.bps)
                parts.append(PExplicit.of(bps))
            else:
                if not fixed_bounds or n_max > BP_CAP // 8:
                    raise Unsupported(
                        f"loop `{item.var}`'s body differs from trip to trip, so its {n_max} trips "
                        f"would have to be built one at a time")
                bps = []
                for i in range(lob[0], hib[1]):
                    per_trip = dom.with_var(item.var, (i, i))
                    t_prof = _materialize(
                        _profile(item.body, M, env, per_trip, base + i * per, varying, select))
                    if isinstance(t_prof, PExplicit):
                        bps.extend(t_prof.bps)
                    if len(bps) > BP_CAP:
                        raise Unsupported(
                            f"per-trip expansion of this loop exceeded {BP_CAP} breakpoints")
                parts.append(PExplicit.of(bps))
        else:
            raise Unsupported(f"unknown program node {item!r}")

    parts = [p for p in parts if not isinstance(p, PEmpty)]
    if not parts:
        return PEmpty()
    if len(parts) == 1:
        return parts[0]
    lazy = PSeq.of(parts)
    if lazy is not None:
        return lazy                 # disjoint in time: no merge needed, and none affordable
    bps = []
    for p in parts:                 # they really do overlap, so they really do have to merge
        m = _materialize(p)
        if isinstance(m, PExplicit):
            bps.extend(m.bps)
    return PExplicit.of(bps)


# ─────────────────────────────────────────────────────────────────────────────
# ⚠ THE CLAMPED BACKLOG RECURRENCE WAS DELETED HERE
#
# `_sim`, `_sim_segments` and their `SETTLE_CAP` cycle detection lived at this point and were
# UNREACHABLE: each was referenced only from inside itself, and nothing in `summarize` called them.
# They implemented fact 2's second half — "the backlog recurrence is one map applied `n` times ...
# once a backlog value repeats, every later trip is identical" — which stopped being needed when the
# syndrome load became constant (charged on every ALLOCATED patch, and the IR has no alloc/free).
# A constant arrival rate against a constant service does not need a recurrence: it either never
# backlogs or diverges, and the divergent case is `DecoderOverflow`, decided by one comparison.
#
# Deleted rather than left in place because dead code that mirrors a documented argument is worse
# than absent code — the module docstring's fact 2 and the design document both cited it as the
# mechanism that makes `n = 10^10` cost the same as `n = 3`, and it had not run in either engine.
# The claim survives without it, for the simpler reason stated in fact 2's first half: disjoint
# trips are time-translates, so the PEAK is the body's peak whatever `n` is.
# ─────────────────────────────────────────────────────────────────────────────


# ─────────────────────────────────────────────────────────────────────────────
# Site images — distinct_qubits without enumerating the qubits
# ─────────────────────────────────────────────────────────────────────────────


def _unit_in(dom: Domain, v: str) -> bool:
    """Does every relational constraint mention `v` with coefficient ±1?

    When it does, eliminating `v` by Fourier-Motzkin is exact over the integers (the real shadow
    equals the dark shadow), so the domain's projection onto `v` is the plain interval between its
    exact minimum and maximum — no gaps.  Checked, not assumed; if it fails we enumerate instead."""
    return all(abs(c.a.d.get(v, 0)) in (0, 1) for c in dom.cons)


def _image(a: Affine, dom: Domain):
    """The set of values `a` takes over the domain: `('iv', lo, hi)` or `('set', frozenset)`."""
    box = dom.ranges
    fixed = a.const + sum(c * box[v][0] for v, c in a.coef if box[v][1] == box[v][0])
    live = [(v, c) for v, c in a.coef if box[v][1] > box[v][0]]
    if not live:
        return ("iv", fixed, fixed)

    if not dom.cons:
        if len(live) == 1:
            v, c = live[0]
            lo, hi = box[v]
            ends = sorted((fixed + c * lo, fixed + c * hi))
            if abs(c) == 1:
                return ("iv", ends[0], ends[1])
            return ("set", frozenset(range(ends[0], ends[1] + 1, abs(c))))
        size = 1
        for v, _c in live:
            size *= box[v][1] - box[v][0] + 1
            if size > ENUM_CAP:
                raise Unsupported(
                    f"site {a.pretty()} spans {len(live)} loop variables over {size}+ bindings; "
                    f"its image is not one progression and enumerating it is not affordable")
        vals = {fixed}
        for v, c in live:
            lo, hi = box[v]
            vals = {x + c * i for x in vals for i in range(lo, hi + 1)}
        return ("set", frozenset(vals))

    # Relational domain: the corners of the box need not be reachable, so use exact optimisation.
    b = dom.bounds_of(a)
    if b is None:
        return ("set", frozenset())
    if len(live) == 1 and abs(live[0][1]) == 1 and _unit_in(dom, live[0][0]):
        return ("iv", b[0], b[1])
    # Otherwise enumerate the live variables and keep the bindings the domain actually admits.
    size = 1
    for v, _c in live:
        size *= box[v][1] - box[v][0] + 1
        if size > ENUM_CAP:
            raise Unsupported(
                f"site {a.pretty()} lives on a constrained domain over {size}+ bindings and its "
                f"projection is not provably an interval; enumerating it is not affordable")
    vals = set()
    keys = [v for v, _c in live]

    def rec(i: int, assign: dict):
        if i == len(keys):
            if solve(list(dom.cons) + [Constraint(Affine.of(-assign[k], {k: 1}), "eq")
                                       for k in keys], box) is not UNSAT:
                vals.add(a.eval({**{v: box[v][0] for v in box}, **assign}))
            return
        v = keys[i]
        for x in range(box[v][0], box[v][1] + 1):
            rec(i + 1, {**assign, v: x})

    rec(0, {})
    return ("set", frozenset(vals))


def _union_size(images) -> int:
    ivs = sorted((im[1], im[2]) for im in images if im[0] == "iv")
    sets = [im[1] for im in images if im[0] == "set"]
    if not sets:
        total, clo, chi = 0, None, None
        for lo, hi in ivs:
            if clo is None or lo > chi + 1:
                if clo is not None:
                    total += chi - clo + 1
                clo, chi = lo, hi
            else:
                chi = max(chi, hi)
        return total + (chi - clo + 1 if clo is not None else 0)
    n = sum(hi - lo + 1 for lo, hi in ivs) + sum(len(s) for s in sets)
    if n > MATERIALIZE_CAP:
        raise Unsupported(f"the site union mixes strides over {n} ids (cap {MATERIALIZE_CAP})")
    acc: set = set()
    for lo, hi in ivs:
        acc.update(range(lo, hi + 1))
    for s in sets:
        acc.update(s)
    return len(acc)


# ─────────────────────────────────────────────────────────────────────────────
# Fault checks
# ─────────────────────────────────────────────────────────────────────────────


def rename_vars(a: Affine, box: dict) -> Affine:
    return Affine.of(a.const, {(v + "'" if v in box else v): c for v, c in a.coef})


def _check_alias(sites):
    for s in sites:
        for i in range(len(s.qubits)):
            for j in range(i + 1, len(s.qubits)):
                try:
                    w = solve(list(s.dom.cons)
                              + [Constraint(s.qubits[i] + s.qubits[j].neg(), "eq")],
                              s.dom.ranges)
                except Undecided as e:
                    raise Unsupported(f"aliasing query undecided: {e}") from e
                if w is not UNSAT:
                    raise VMError(
                        "AliasedSites",
                        f"{s.kind} at cycle {s.start.eval(w)} names qubit {s.qubits[i].eval(w)} in "
                        f"slots {i} and {j} — two operands are the same physical wire"
                        + (f" (at {', '.join(f'{k}={v}' for k, v in sorted(w.items()))})"
                           if w else ""))


def _check_conflicts(sites):
    flat = [(s, r) for s in sites for r in range(len(s.qubits))]
    for x in range(len(flat)):
        sa, ra = flat[x]
        for y in range(x, len(flat)):
            sb, rb = flat[y]
            box = dict(sa.dom.ranges)
            box.update({v + "'": rng for v, rng in sb.dom.ranges.items()})
            qa, qb = sa.qubits[ra], rename_vars(sb.qubits[rb], sb.dom.ranges)
            ta, tb = sa.start, rename_vars(sb.start, sb.dom.ranges)
            cons = [Constraint(qa + qb.neg(), "eq"),
                    Constraint(ta + tb.neg() + Affine.of(1 - sb.dur, {}), "le"),
                    Constraint(tb + ta.neg() + Affine.of(1 - sa.dur, {}), "le")]
            # Both sides must stay inside their own iteration space — including the RELATIONAL part,
            # without which a triangular nest would be searched over bindings it never visits.
            cons += list(sa.dom.cons)
            cons += [Constraint(rename_vars(c.a, sb.dom.ranges), c.kind) for c in sb.dom.cons]
            # Two slots of ONE event are an alias, not a conflict, and aliasing has already been
            # excluded — so when both sides are the same Op node the bindings must genuinely
            # differ.  "Differ" is a disjunction, so it becomes one query per variable per
            # direction; that is complete, since two distinct bindings differ somewhere.
            if sa is sb:
                splits = [[Constraint(Affine.of(1, {v: sgn, v + "'": -sgn}), "le")]
                          for v in sa.dom.ranges for sgn in (1, -1)]
                if not splits:
                    continue                     # one event cannot conflict with itself
            else:
                splits = [[]]
            for extra in splits:
                try:
                    w = solve(cons + extra, box)
                except Undecided as e:
                    raise Unsupported(f"conflict query undecided: {e}") from e
                if w is not UNSAT:
                    s1, s2 = ta.eval(w), tb.eval(w)
                    raise VMError(
                        "ResourceConflict",
                        f"qubit {qa.eval(w)} held by {sa.kind} over [{s1},{s1 + sa.dur}) and by "
                        f"{sb.kind} over [{s2},{s2 + sb.dur})")


# ─────────────────────────────────────────────────────────────────────────────
# Entry point
# ─────────────────────────────────────────────────────────────────────────────


def summarize(prog, M: Machine, env: dict | None = None) -> Report:
    """The `Report` `parametric.run` would produce, without expanding.

    Raises the same faults, in the same order, or `Unsupported` if the program is outside the
    method — in which case the caller must fall back to the expander."""
    env = dict(env or {})
    check_provenance(M, prog)          # ⚠ A7: same check, same order, in both engines
    _reject_shadowing(prog)
    sites: list = []
    collect_sites(prog, M, env, Domain(), Affine.of(0, {}), sites, [0])
    if not sites:
        return Report()

    _check_alias(sites)
    _check_conflicts(sites)

    # ⚠ CAUSALITY IS PER-RECORD, AND THIS ENGINE IS PER-PROGRAM.  Syndrome backlog and factory
    # buffer occupancy are running totals over events in TIME order; verifying them symbolically
    # over a compressed loop is a separate problem from counting.  Rather than skip the checks —
    # which would let the summarizer accept what the expander rejects, and silently make the fast
    # path the unsound one — it REFUSES any program whose correctness depends on them.  The Shor
    # listings are entirely `request_magic`, which is self-decoding, so they are unaffected.
    # ⚠ THE ORDER MATTERS AND IS NOT COSMETIC.  `difftest` compares the fault KIND, so if the two
    # engines check in different orders a program that violates two things reports differently and
    # the comparison fails.  This is the expander's order in `parametric.run`, verbatim:
    # alias -> conflict -> board -> factory -> distance -> reaction -> decode -> magic -> syndrome -> decoder -> routing.
    distinct = _union_size([_image(q, s.dom) for s in sites for q in s.qubits])
    check_board(M, distinct)
    _check_factory_ownership_symbolic(M, sites)
    from .causality import check_distance_rounds
    check_distance_rounds(M, [type("E", (), {"kind": s_.kind, "start": 0, "end": s_.dur})()
                              for s_ in sites])
    _check_reaction_symbolic(sites, M)
    # ⚠ CO-LOCATION IS NOT LIFTED, IT IS REFUSED.  `check_colocation` is a stateful walk over
    # operand GROUPS in time order — routing A to C silently dissolves the A-B group — and lifting
    # that from one loop body to `R` trips is the same class of argument that was UNSOUND for the
    # decode backlog and cost 89 mismatches on 800 random programs before it was narrowed. Rather
    # than repeat it, this engine declines the program and the caller falls back to the expander,
    # which is exact by construction. `Unsupported` is not a fault: it is this engine saying the
    # program is outside its method.
    _check_causality(sites, M, env)
    # ⚠ AFTER `_check_causality`, NOT BEFORE.  `causality.check` runs syndrome flow and THEN
    # allocation, so a program that is both over-backlogged and un-allocated must be reported
    # as `DecodeOverdue` by BOTH engines.  Placed first, this raised `NotAllocated` and
    # `test_both_engines_agree_under_every_perturbation` caught the disagreement on the
    # `transit` probe.  Fault ORDER is part of the contract, not a detail.
    _check_alloc_route_symbolic(prog, M, env)
    _check_magic_supply_symbolic(sites, M)

    varying = [False]
    prof = _profile(prog, M, env, Domain(), 0, varying)

    # ⚠ D2, mirrored exactly.  Syndrome is charged on every ALLOCATED patch — program sites plus
    # the factory bank — not on the ones an op happens to be holding.  Constant over the run,
    # because the IR has no alloc/free, which is why the decoder needs no profile any more.
    patches = allocated_patches(M, distinct)
    peak_syn = checks_for(M, patches)       # ⚠ N1: whole blocks, not per-logical
    if M.syndrome_bandwidth is not None and peak_syn > M.syndrome_bandwidth:
        raise VMError(
            "SyndromeOverflow",
            f"{peak_syn:,} checks/cycle over all {patches:,} allocated patches exceeds the link "
            f"capacity of {M.syndrome_bandwidth:,}")

    # ⚠ THE HORIZON IS COMPUTED HERE, NOT AT THE END, because `check_decoder` now reads it: a run
    # that finishes before the backlog passes the queue has not overflowed.  This is the SAME
    # expression that becomes `total_cycles` below, and it must stay the same expression — the two
    # engines' agreement on `total_cycles` is what makes the shared queue model meaningful.
    horizon = max(s.dom.bounds_of(s.start)[1] + s.dur for s in sites)
    check_decoder(M, peak_syn, horizon)

    counts, qcyc, rbits, wbits = _count(prog, M, env, Domain())
    events_by_kind = {k: v.as_int() for k, v in counts.items() if v.as_int()}
    # ⚠ GLOBAL SUPPLY BOUND — sound and base-independent.  Production over the whole run cannot
    # exceed `initial + horizon / effective_period`, so consuming more than that is starvation
    # whatever the schedule.  Checked here rather than per group because it needs the total.
    _P = effective_factory_period(M)
    if _P is not None:
        _total = events_by_kind.get("request_magic", 0)
        _horizon = max(s.dom.bounds_of(s.start)[1] + s.dur for s in sites)
        _avail = (M.factory_initial or 0) + _horizon // _P
        if _total > _avail:
            raise VMError(
                "MagicNotReady",
                f"the program consumes {_total:,} magic states but the bank can deliver at most "
                f"{_avail:,} by cycle {_horizon:,} ({M.factory_initial or 0} banked + one every "
                f"{_P} cycles)")

    peak_by_kind = {}
    for kind in events_by_kind:
        peak_by_kind[kind] = _profile(prog, M, env, Domain(), 0, [False], _by_kind(kind)).peak_q
    # ⚠ ROUTING NEEDS ITS OWN WALK, and it cannot be recovered from `peak_by_kind`.  A corridor is
    # charged per multi-site MERGE, so `peak_by_kind['measure']` counts single-patch measurements
    # that occupy nothing, and summing the routing kinds' peaks would over-count anyway (kinds need
    # not peak together).  Same profile machinery, one predicate.
    peak_route = _profile(prog, M, env, Domain(), 0, [False], _is_routing,
                          weight=lambda op: routing_load(op.kind, len(op.qubits))).peak_q
    check_routing(M, peak_route)
    return Report(
        qubit_cycles=qcyc.as_int(),
        decoded_parity_bits=rbits.as_int(),
        extracted_parity_bits=wbits.as_int(),
        peak_by_kind=peak_by_kind,
        events_by_kind=events_by_kind,
        peak_qubits=prof.peak_q,
        distinct_qubits=distinct,
        total_cycles=horizon,
        events=sum(events_by_kind.values()),
        syscalls=sum(n for k, n in events_by_kind.items() if k in SYSCALLS),
        peak_syndrome_per_cycle=peak_syn,
        peak_live_logical=prof.peak_l,
        peak_routing=peak_route,
    )


# ─────────────────────────────────────────────────────────────────────────────
# Causality, symbolically: check the BODY once and lift
# ─────────────────────────────────────────────────────────────────────────────
#
# The expander tracks a running per-qubit round backlog in time order.  That is a sequential
# computation and it cannot be run at RSA scale.  But it does not need to be, for the same reason
# the conflict check does not: what matters is one loop body plus how consecutive trips interact.
#
# THE ARGUMENT, and it is the load-bearing one:
#
#   If, for EVERY binding, the events on a given wire inside one body leave that wire's backlog
#   exactly as they found it -- every round accumulated is retired by a decode in the same body,
#   and no decode ever retires more than has accumulated at its moment -- then by induction over
#   trips the backlog is bounded by the body's own peak at every trip count, whatever that count is.
#
# So the check is LOCAL: balance and ordering within the body.  A body that is NOT balanced is not
# refused either -- an imbalance is a per-trip drift, and the trip at which it breaches the limit
# is arithmetic.
#
# ⚠ WHAT MAKES THIS EXACT RATHER THAN A HOPEFUL LIFTING: the wire classes below are proved
# pairwise non-aliasing with the same integer solver the conflict check uses.  If two classes could
# ever denote one physical wire, their backlogs would interact and the per-class argument would be
# unsound -- so that case is detected and refused rather than assumed away.


def _wire_classes(sites):
    """Partition (site, slot) pairs by the qubit expression they name.

    Slots with syntactically equal expressions over equal domains touch exactly the same set of
    wires with the same multiplicity; slots in different classes must be proved never to collide."""
    classes: dict = {}
    for s_ in sites:
        for r, q in enumerate(s_.qubits):
            key = (q.const, q.coef, tuple(sorted(s_.dom.ranges.items())))
            classes.setdefault(key, []).append((s_, r, q))
    return classes


def _classes_are_independent(classes) -> bool:
    """No two distinct classes may ever denote the same wire."""
    keys = list(classes)
    for i in range(len(keys)):
        for j in range(i + 1, len(keys)):
            sa, _ra, qa = classes[keys[i]][0]
            sb, _rb, qb = classes[keys[j]][0]
            box = dict(sa.dom.ranges)
            box.update({v + "'": r for v, r in sb.dom.ranges.items()})
            cons = [Constraint(qa + rename_vars(qb, sb.dom.ranges).neg(), "eq")]
            cons += list(sa.dom.cons)
            cons += [Constraint(rename_vars(c.a, sb.dom.ranges), c.kind) for c in sb.dom.cons]
            try:
                if solve(cons, box) is not UNSAT:
                    return False
            except Undecided:
                return False
    return True



def _wire_id(q) -> str:
    """Syntactic identity of a site.  Two ops name the SAME wire iff they name the same expression."""
    return q.pretty() if hasattr(q, "pretty") else str(q)


def _mentions(expr_txt: str, var: str) -> bool:
    import re as _re
    return _re.search(r"" + _re.escape(var) + r"", expr_txt) is not None


def _check_alloc_route_symbolic(prog, M, env) -> None:
    """⚠ ALLOCATION AND CO-LOCATION, WITHOUT EXPANDING — because otherwise they are UNREACHABLE.

    The expander checks these exactly, by walking every event in time order.  It cannot run at the
    scale that matters: the flagship is super-cubic in the register size (measured: R=64 gives
    1,115,520 events in 7.7 s, and RSA-2048 is R=4096).  So if this engine merely REFUSED whenever a
    machine declared what routing and allocation cost — which is what it did when the checks first
    landed — then declaring those costs would make the flagship unverifiable, and two checks that
    cannot run on the only artifact anyone prices are not checks.  That is the exact vacuity this
    file exists to avoid.

    ⚠ THE ARGUMENT THAT MAKES ONE BODY ENOUGH.  Sites are identified SYNTACTICALLY: `q[i]` inside a
    loop over `i` denotes a different wire every trip, and `q[0]` denotes the same one.  So:

      * a wire whose expression MENTIONS the loop variable is fresh at every trip — nothing it
        established survives into the next — so checking the body once IS checking every trip;
      * a wire that does NOT mention it is the same wire at every trip, so whatever the body did to
        it persists, and the body must be checked against the state it inherits.

    On entry to a loop this drops exactly the loop-varying wires from the inherited state, and on
    exit it drops whatever the body touched that varies.  Anything else — a wire that is neither
    clearly per-trip nor clearly invariant — is REFUSED rather than guessed at.

    ⚠ AND IT IS NARROWER THAN THE EXPANDER'S CHECK BY DESIGN.  Where they can disagree, this one
    refuses; `difftest` then compares the expander against a fallback rather than against a guess."""
    if M.alloc_latency_base is None and M.routing_latency_base is None:
        return

    def walk(items, fresh: set, zones: dict, loopvars: tuple) -> None:
        for item in items:
            if isinstance(item, Op):
                ids = [_wire_id(q) for q in item.qubits]
                if M.alloc_latency_base is not None and item.kind in NEEDS_ALLOCATION:
                    for k in ids:
                        if k not in fresh:
                            raise VMError(
                                "NotAllocated",
                                f"{item.kind} uses {k}, which has not been made fresh at this "
                                f"point in the program; emit an `alloc_ancilla` naming it first")
                if M.routing_latency_base is not None and (
                        item.kind in NEEDS_COLOCATION and len(ids) > 1):
                    zs = [zones.get(k) for k in ids]
                    if any(z is None for z in zs) or len(set(zs)) != 1:
                        raise VMError(
                            "NotColocated",
                            f"{item.kind} acts jointly on {sorted(ids)}, which are not all in one "
                            f"routing zone at this point; emit a `route` covering them first")
                if item.kind == "alloc_ancilla":
                    fresh.update(ids)
                # ⚠ THE WIRES THE PROGRAM SAYS IT DESTROYS, not every operand of a merge.
                fresh.difference_update(_wire_id(q) for q in item.consumes)
                if item.kind == "route":
                    g = frozenset(ids)
                    for k in ids:
                        zones[k] = g
            elif isinstance(item, Loop):
                v = item.var
                # A wire mentioning `v` is a DIFFERENT wire each trip: nothing it established
                # carries in, and nothing carries out.
                inner_fresh = {k for k in fresh if not _mentions(k, v)}
                inner_zones = {k: z for k, z in zones.items() if not _mentions(k, v)}
                # A zone that MIXES loop-varying and invariant wires cannot be split soundly.
                for k, z in list(inner_zones.items()):
                    if any(_mentions(m, v) for m in z):
                        raise Unsupported(
                            f"a routing zone spans wires that do and do not vary with `{v}`, so "
                            f"which trips share it is not a simple fibre")
                # ⚠ SNAPSHOT THE INVARIANT STATE BEFORE THE BODY RUNS.  See below.
                before_fresh = set(inner_fresh)
                before_zones = dict(inner_zones)
                walk(item.body, inner_fresh, inner_zones, loopvars + (v,))

                # ⚠⚠ THE TRIP BOUNDARY, WHICH THIS ENGINE USED TO SKIP — AND THAT MADE THE FAST PATH
                # THE UNSOUND ONE, the single thing summary.py must never be.
                #
                # Walking the body ONCE checks trip 0 against the state at loop ENTRY.  For a wire
                # that MENTIONS `v` that is the whole story: every trip touches a different wire, so
                # nothing carries over.  For a LOOP-INVARIANT wire it is not: whatever the body did
                # to it is the state trip 1 starts from, and trip 1 was never checked.
                #
                # Measured exploit (found by an adversarial sweep, reproduced end to end): a body
                # whose last op is `route [q0, q2]` moves q0 out of the (q0,q1) zone, so the NEXT
                # trip's `request_magic [q0, q1]` is illegal.  The expander raised `NotColocated`;
                # this engine ACCEPTED, and the CLI prefers this engine.
                #
                # The fix is the narrow one, matching `_check_causality`'s philosophy: if the body
                # CHANGES any loop-invariant wire's state, the trips are not independent and one
                # walk cannot stand for all of them -- so REFUSE and let the expander, which is
                # exact, decide.  A body that leaves invariant state untouched (which is what a
                # well-formed per-trip schedule does: allocate, route and use wires that carry the
                # loop variable) is lifted as before, at full speed.
                if inner_fresh != before_fresh or inner_zones != before_zones:
                    changed = ((inner_fresh ^ before_fresh)
                               | {k for k in set(inner_zones) | set(before_zones)
                                  if inner_zones.get(k) != before_zones.get(k)})
                    raise Unsupported(
                        f"the body of `{v}` changes the allocation or routing state of "
                        f"{sorted(changed)}, which do not vary with `{v}` — so trip 1 does not start "
                        f"where trip 0 did and checking one body cannot stand for every trip")

                # Whatever the body did to INVARIANT wires persists; to varying wires it does not.
                for k in list(inner_fresh):
                    if not _mentions(k, v):
                        fresh.add(k)
                for k in list(fresh):
                    if _mentions(k, v):
                        fresh.discard(k)
                for k, z in inner_zones.items():
                    if not _mentions(k, v):
                        zones[k] = z
            else:
                raise Unsupported(f"unknown program node {item!r}")

    walk(prog, set(), {}, ())


def _check_causality(sites, M, env):
    """Syndrome-decode causality, without expanding.

    ⚠ AN EARLIER VERSION OF THIS WAS UNSOUND AND `difftest` FOUND IT: 89 mismatches on 800 random
    programs.  It walked every member of a wire class as one sequence, which is wrong in BOTH
    directions — for `q[i]` each trip touches a DIFFERENT wire so the backlogs must not be pooled,
    and for `q[0]` every trip touches the SAME wire so one body's worth is not enough.  What is
    kept below is only the part that is provably right:

      * a class with no record-producing and no decode op cannot have a backlog at all -- skipped,
        and this is what makes the Shor listings (entirely self-decoding `request_magic`) verify;
      * an INJECTIVE class (one loop variable, unit coefficient, no free variables) gives each wire
        exactly one binding's events, so checking the body once IS checking every wire.  This is
        the local check inside one loop;
      * a CONSTANT class (no loop variable) puts every binding on one wire, so the per-body delta
        repeats and the breach trip is arithmetic.

    Anything else is refused.  A narrow check that is right beats a broad one that is not."""
    from .causality import SELF_DECODING, PRODUCES_RECORD

    classes = _wire_classes(sites)
    interesting = {k: v for k, v in classes.items()
                   if any(s_.kind in PRODUCES_RECORD or s_.kind == "decode_syndrome"
                          for s_, _r, _q in v)}
    if not interesting:
        return                      # nothing can accumulate: no backlog exists anywhere

    if not _classes_are_independent(classes):
        raise Unsupported(
            "two wire classes can denote the same physical qubit, so their decode backlogs "
            "interact; refusing rather than checking them separately")

    leftovers: list = []
    faults: list = []
    for _key, members in interesting.items():
        s0, _r0, q0 = members[0]
        support = {v for v, c in q0.coef}
        loops = set(s0.dom.ranges)
        free = 1
        for v in loops - support:
            lo, hi = s0.dom.ranges[v]
            free *= hi - lo + 1
        injective = (free == 1 and len(support) == 1
                     and abs(dict(q0.coef)[next(iter(support))]) == 1)
        # ⚠ A CONSTANT WIRE WITH MANY BINDINGS IS REFUSED, NOT MULTIPLIED.  One body walk times
        # `free` is not the same sequence the expander sees: the passes INTERLEAVE, so which fault
        # comes first (a decode of nothing on pass 1, or an overdue backlog on pass k) depends on
        # the interleaving.  `difftest` found exactly 3 such cases in 800 and they all disagreed on
        # the fault KIND.  Multiplying a single pass is an approximation of a sequential process,
        # and approximating is what this engine must not do.
        constant = not support and free == 1
        if not (injective or constant):
            raise Unsupported(
                f"wire class {q0.pretty()} is neither injective in its loop variables nor "
                f"constant, so how many bindings share one wire is not a simple fibre; the "
                f"decode backlog cannot be lifted from one body")

        base = s0.start
        seq = []
        for s_, r, _q in members:
            d = s_.start + base.neg()
            if not d.is_const():
                raise Unsupported(
                    f"ops on one wire are not at a constant offset ({d.pretty()}), so their "
                    f"order depends on the binding")
            seq.append((d.const, s_, r))
        seq.sort(key=lambda t: t[0])

        backlog = peak = 0
        for _off, s_, _slot in seq:
            if s_.kind == "decode_syndrome":
                rounds = None
                for k, v in s_.params:
                    if k == "rounds":
                        if not v.is_const():
                            raise Unsupported("a decode's round count varies with the binding")
                        rounds = v.const
                t0 = s_.dom.bounds_of(s_.start)[0]
                if backlog == 0:
                    faults.append((t0, _slot, "DecodeOfNothing",
                                   f"decode_syndrome on {q0.pretty()} has no undecoded syndrome "
                                   f"to retire"))
                elif rounds is not None and rounds != backlog:
                    faults.append((t0, _slot, "RoundsMismatch",
                                   f"decode_syndrome declares rounds={rounds} but {backlog} "
                                   f"rounds have accumulated on {q0.pretty()}"))
                backlog = 0
            elif s_.kind not in SELF_DECODING:
                backlog += s_.dur
                peak = max(peak, backlog)
                if M.max_undecoded_rounds is not None and backlog > M.max_undecoded_rounds:
                    t0 = s_.dom.bounds_of(s_.start)[0]
                    faults.append((t0, _slot, "DecodeOverdue",
                                   f"{backlog} undecoded rounds on {q0.pretty()}, over the limit "
                                   f"of {M.max_undecoded_rounds}"))

        # ⚠ LEFTOVER BACKLOG IS AN END-OF-PROGRAM CHECK, AND MUST BE DEFERRED.  The expander walks
        # ALL events in global time order and only looks for leftovers once everything has run, so
        # a `DecodeOfNothing` on some other wire at cycle 16 is reported before a leftover on this
        # one.  Raising here, mid-loop, reversed that on 5 of 1200 random programs.  Collect and
        # raise after every class has been walked.
        if backlog and M.max_undecoded_rounds is not None:
            leftovers.append((q0, backlog))
    # ⚠ RAISE THE EARLIEST FAULT, NOT THE FIRST CLASS'S.  The expander walks every event in one
    # global time order, so which of a program's several faults it names is decided by TIME.
    # Walking wire class by wire class reverses that whenever a later class holds an earlier event
    # -- 1 case in 1500 random programs, and it is a real disagreement, not a cosmetic one.
    if faults:
        # ⚠ TIE-BREAK ON THE SLOT INDEX, not the duration.  The expander walks `for q in
        # e.qubits` in LIST order, so on one operation it reports the fault of the FIRST offending
        # operand.  Sorting classes by time alone let a later slot's RoundsMismatch outrank an
        # earlier slot's DecodeOfNothing on the same op — the same fault-ordering family as the
        # earlier three, found at 2000 random cases.
        faults.sort(key=lambda f: (f[0], f[1]))
        raise VMError(faults[0][2], faults[0][3])
    if leftovers:
        q0, backlog = leftovers[0]
        raise VMError(
            "DecodeOverdue",
            f"the program ends with undecoded syndrome on {len(leftovers)} wire class(es) "
            f"(worst: {q0.pretty()}, {backlog} rounds): every merge must be decoded")


def _check_factory_ownership_symbolic(M, sites):
    """⚠ D4, symbolically: a factory is one position and cannot serve two requests at once.

    Same shape as the qubit conflict check, but the namespace is the `factory=` operand rather than
    a wire — so it needs no qubit-equality constraint, only that the two hold times overlap.

    ⚠ A8, and it must be raised in the SAME ORDER as the expander or `difftest` breaks: membership
    before double-booking, both before the pairwise sweep."""
    mag = [s_ for s_ in sites if any(k == "factory" for k, _v in s_.params)]
    if M.factory_count is not None:
        for s_ in mag:
            f = next(v for k, v in s_.params if k == "factory")
            if not f.is_const():
                lo, hi = s_.dom.bounds_of(f) or (None, None)
                if lo is None:
                    raise Unsupported("a `factory` operand varies and its range is undecidable")
            else:
                lo = hi = f.const
            if lo < 0 or hi >= M.factory_count:
                raise VMError(
                    "FactoryOutOfRange",
                    f"a {s_.kind} names factory {lo if lo < 0 or lo >= M.factory_count else hi}, "
                    f"but the bank declares {M.factory_count:,} factories "
                    f"(valid indices 0..{M.factory_count - 1})")
    for x in range(len(mag)):
        for y in range(x, len(mag)):
            sa, sb = mag[x], mag[y]
            fa = next(v for k, v in sa.params if k == "factory")
            fb = next(v for k, v in sb.params if k == "factory")
            if not (fa.is_const() and fb.is_const()) or fa.const != fb.const:
                continue
            box = dict(sa.dom.ranges)
            box.update({v + "'": r for v, r in sb.dom.ranges.items()})
            ta, tb = sa.start, rename_vars(sb.start, sb.dom.ranges)
            cons = [Constraint(ta + tb.neg() + Affine.of(1 - sb.dur, {}), "le"),
                    Constraint(tb + ta.neg() + Affine.of(1 - sa.dur, {}), "le")]
            cons += list(sa.dom.cons)
            cons += [Constraint(rename_vars(c.a, sb.dom.ranges), c.kind) for c in sb.dom.cons]
            splits = ([[Constraint(Affine.of(1, {v: sg, v + "'": -sg}), "le")]
                       for v in sa.dom.ranges for sg in (1, -1)] if sa is sb else [[]])
            if sa is sb and not splits:
                continue
            for extra in splits:
                try:
                    w = solve(cons + extra, box)
                except Undecided as e:
                    raise Unsupported(f"factory-ownership query undecided: {e}") from e
                if w is not UNSAT:
                    raise VMError(
                        "FactoryConflict",
                        f"factory {fa.const} is held by two requests at once (around cycle "
                        f"{ta.eval(w)}); a factory is one position")


def _check_magic_supply_symbolic(sites, M):
    """The factory buffer, without expanding.

    A running total looks sequential, but for a PERIODIC consumer it is not.  Consumption repeats
    with the innermost loop's period, so two facts decide everything:

      STEADY STATE   consumptions per repeat <= production per repeat (`period / factory_period`),
                     or the buffer drains without bound and the starvation cycle is arithmetic;
      TRANSIENT      within one repeat the worst prefix deficit is
                     `max_j (j + 1 - floor(offset_j / factory_period))`, and the warm start must
                     cover it.  This is exactly what a pre-running factory buys.

    ⚠ THE CAPACITY ARGUMENT HAS A HOLE AT THE WARM START, AND IT WAS A REAL MISMATCH.  This used to
    read "the cap only matters if the buffer ever FILLS, and a buffer that fills is not one that
    starves".  True of a buffer that fills from BELOW; false of one that STARTS above the cap.  The
    expander clamps `buf = min(buf, C)` at the first consumer, so `factory_initial = 1000` with
    `factory_capacity = 1` really has one state — and the summarizer, carrying `B = 1000`, answered
    `OK` where the expander raised `MagicNotReady`.  The fast engine permissive again.

    `difftest` could not find it: `_machine` never generated `factory_capacity` at all, and every
    shipped preset sets `factory_initial = factory_capacity = factories`, so the clamp is a no-op
    there.  Both gaps are closed — the generator draws a capacity, and the cases the model cannot
    track are REFUSED rather than approximated."""
    P = effective_factory_period(M)
    if P is None:
        return
    mag = [s_ for s_ in sites if s_.kind in ("request_magic",)]
    if not mag:
        return
    B = M.factory_initial or 0
    C = M.factory_capacity
    if C is not None:
        # ⚠ THE CLAMP THE EXPANDER APPLIES AND THIS MODEL DOES NOT.  `run` does
        # `buf = min(buf + produced, C)` at every consumer; the arithmetic below carries an
        # UNCLAMPED running total, so it over-states the buffer exactly when the clamp bites — the
        # permissive direction.  Two cases, both refused rather than guessed:
        #   * the warm start already exceeds the cap (the mismatch that was found), and
        #   * production outruns consumption, so the unclamped total climbs to the cap mid-run.
        # Neither arises on a shipped preset: `_surface` sets initial == capacity == factories and
        # the Shor listings consume exactly what the bank delivers per repeat, so the total is flat.
        if B > C:
            raise Unsupported(
                f"the warm start ({B}) exceeds the declared buffer capacity ({C}), so the bank is "
                f"clamped before the first draw; this engine carries an unclamped running total")

    # ⚠⚠ THIS ENGINE COUNTS SITES; THE BANK IS DRAINED BY EVENTS.  A `Site` is ONE syntactic node
    # carrying its whole iteration space, and `_supply_group` turns each into ONE offset
    # (`offsets = sorted(s_.start.const - base ...)`).  Exact only while distinct trips start at
    # distinct cycles.  A loop of period 0 whose body's `at` does not mention the loop variable puts
    # EVERY trip at the same instant — the site's `start` then carries no coefficient on that
    # variable — so `n` simultaneous consumers were counted as one and the summarizer returned
    # `OK, events=3` on a program the expander faults with `MagicNotReady`.
    #
    # That is the FAST ENGINE BEING PERMISSIVE: the one direction the two-engine argument exists to
    # exclude, and precisely what `summarize`'s own comment says this check refuses rather than
    # commits to.  `difftest` could not reach it — its generator attaches a `factory=` operand to
    # every `request_magic`, so `FactoryConflict` fires two checks earlier and masks it.
    #
    # REFUSED, not counted.  Counting would need the number of integer points the domain
    # contributes at a single instant; over-approximating that makes the summarizer STRICTER than
    # the expander, which is equally a disagreement.  Every shipped listing has strictly positive
    # periods, so nothing priceable is lost.
    for s_ in mag:
        for v, (lo, hi) in s_.dom.ranges.items():
            if hi > lo and not any(w == v for w, _c in s_.start.coef):
                raise Unsupported(
                    f"a magic request repeats over `{v}` but its start time does not depend on "
                    f"`{v}`, so every trip draws on the bank at the same instant; this engine "
                    f"counts sites, not simultaneous consumers")

    # ⚠ GROUP BY LOOP SIGNATURE FIRST.  `shor_full` is two phases — a modexp nest and an IQFT nest
    # — with different repeat structures and a base offset between them.  Lumping every
    # `request_magic` into one pattern made the whole program look aperiodic and refused it.
    groups: dict = {}
    for s_ in mag:
        groups.setdefault(s_.start.coef, []).append(s_)
    spans = []
    for sig, members in groups.items():
        lo = min(m.dom.bounds_of(m.start)[0] for m in members)
        hi = max(m.dom.bounds_of(m.start)[1] + m.dur for m in members)
        spans.append((lo, hi))
    spans.sort()
    for (a1, b1), (a2, _b2) in zip(spans, spans[1:]):
        if b1 > a2:
            raise Unsupported(
                "two groups of magic requests overlap in time, so they draw on the bank "
                "concurrently; that joint pattern is not checked")
    for sig, members in groups.items():
        _supply_group(members, M, P, B)
    return


def _supply_group(mag, M, P, B):
    coefs = {abs(c) for s_ in mag for _v, c in s_.start.coef if c}
    repeat = min(coefs) if coefs else None
    base = min(s_.start.const for s_ in mag)
    offsets = sorted(s_.start.const - base for s_ in mag)
    if repeat is None:
        # No loop: a single burst, so the consumer list is FINITE and small — one event per site,
        # guaranteed by the site-vs-event refusal in the caller.  Run the expander's own recurrence
        # rather than a closed form.
        #
        # ⚠ THIS WAS A CLOSED FORM AND THE CLOSED FORM WAS WRONG UNDER A DECLARED CAPACITY.
        # It tested `j + 1 > B + t // P`, an UNCLAMPED cumulative production, while the expander
        # does `buf = min(buf + produced, C)` at every consumer.  With `C = 1`, two requests at the
        # same instant cannot both be served — the expander raises `MagicNotReady` and the
        # summarizer saw "100 states produced by cycle 100" and passed.  The permissive direction.
        #
        # ⚠ AND IT WAS THE THIRD TIME IN ONE SESSION that a repair landed on one of the several
        # branches consuming a quantity: `physical_for`/`checks_for`, then the expander's clamp vs
        # the summarizer's, then this branch vs the periodic one.  When you add a clamp, grep for
        # EVERY branch that consumes the clamped quantity.  Simulating exactly here removes the
        # divergence rather than patching it: there is now no second model of this to keep in step.
        C = M.factory_capacity
        buf, last_t = B, 0
        for j, off in enumerate(offsets):
            t = base + off
            buf += (t // P) - (last_t // P)
            if C is not None:
                buf = min(buf, C)
            last_t = t
            if buf <= 0:
                raise VMError(
                    "MagicNotReady",
                    f"request #{j + 1} at cycle {t} finds the factory buffer empty: the bank "
                    f"delivers one state every {P} cycles from an initial {B}"
                    + (f", capped at {C}" if C is not None else ""))
            buf -= 1
        return
    if any(o < 0 or o >= repeat for o in offsets):
        raise Unsupported(
            "magic requests are not confined to one repeat period, so the consumption pattern is "
            "not simply periodic")

    k = len(offsets)
    produced = repeat // P
    if M.factory_capacity is not None and k < produced:
        raise Unsupported(
            f"each {repeat}-cycle repeat delivers {produced} states against {k} consumed, so the "
            f"buffer climbs to the declared capacity ({M.factory_capacity}) and is clamped there; "
            f"this engine carries an unclamped running total")
    # ⚠ A PER-REPEAT DEFICIT IS NOT YET A FAULT.  The warm start absorbs it for `B / deficit`
    # repeats, so a short loop never notices.  `difftest` caught exactly that: three requests
    # against five banked states, reported as starvation.  What IS sound and base-independent is
    # the GLOBAL bound — production over the whole run cannot exceed `B + horizon / P` — and that
    # is checked by the caller.  Here a deficit only means the answer depends on a running total.
    if k > produced:
        raise Unsupported(
            f"each {repeat}-cycle repeat consumes {k} magic states against {produced} delivered, "
            f"so whether the bank starves depends on how long the warm start lasts — a running "
            f"total this engine does not track")
    worst = max((j + 1) - ((base + off) // P) for j, off in enumerate(offsets))
    if worst > B:
        if base == 0:
            raise VMError(
                "MagicNotReady",
                f"within one repeat the bank falls {worst} states behind, but only {B} are banked "
                f"at the start; a warm factory would need {worst}")
        raise Unsupported(
            f"this group of magic requests starts at cycle {base}, so the carried-in buffer "
            f"decides its transient; that is a running total across groups")


def _adaptive(s_) -> bool:
    """Is this site's `adaptive` marker SET — the VALUE, not the presence of the key?

    ⚠ THE TWO ENGINES READ THIS DIFFERENTLY AND SO DISAGREED.  `causality.check_reaction` tests
    `if e.param("adaptive")`, the evaluated value; this file tested only that the key appeared in
    `params`.  So `adaptive=0` — which the printed grammar accepts, because the operand is an
    arbitrary expression — raised `ReactionViolation` in the summarizer and passed in the expander.
    `difftest` could not see it: its generator only ever emits `adaptive=1`.

    A marker that varies with a loop variable is refused rather than guessed: the expander decides
    it per event, and a whole-site answer would be wrong on some trips either way."""
    for k, v in s_.params:
        if k != "adaptive":
            continue
        if not v.is_const():
            raise Unsupported(
                f"`adaptive` on this {s_.kind} is {v.pretty()}, which varies with a loop variable; "
                f"whether the reaction obligation applies is then a per-trip question")
        return v.const != 0
    return False


def _check_reaction_symbolic(sites, M):
    """The reaction obligation, as a PAIRWISE feasibility question.

    An adaptive operation `b` depends on `a` iff they share a wire and `b` starts inside `a`'s
    resolve window — `a.start <= b.start < a.start + a.dur + resolve(a)`.  That is the conflict
    check's shape with a longer window, so it reuses the same solver and the same distinctness
    split, and needs no wire-class partition at all.

    ⚠ THIS REPLACED TWO BUGGY CLASS-BASED VERSIONS, both found in review.  The first compared only
    pairs WITHIN a syntactic class and so missed `q[a]` aliasing `q[2]` — the fast engine accepting
    what the reference rejects.  The second bolted on a class-independence refusal, which was sound
    but far too blunt: the modexp and the IQFT legitimately SHARE the exponent register and the
    magic band, so it refused the flagship listing outright.  Sharing a wire is not the question;
    sharing it AT THE WRONG MOMENT is, and that is what this asks."""
    if not any(_adaptive(s_) for s_ in sites):
        return
    flat = [(s_, r) for s_ in sites for r in range(len(s_.qubits))]
    for sa, ra in flat:
        window = sa.dur + M.resolve(sa.kind)
        if window <= 0:
            continue
        for sb, rb in flat:
            if not _adaptive(sb):
                continue
            box = dict(sa.dom.ranges)
            box.update({v + "'": rng for v, rng in sb.dom.ranges.items()})
            qa, qb = sa.qubits[ra], rename_vars(sb.qubits[rb], sb.dom.ranges)
            ta, tb = sa.start, rename_vars(sb.start, sb.dom.ranges)
            cons = [Constraint(qa + qb.neg(), "eq"),          # same wire
                    Constraint(ta + tb.neg(), "le"),          # a starts no later than b
                    Constraint(tb + ta.neg() + Affine.of(1 - window, {}), "le")]  # b before resolve
            cons += list(sa.dom.cons)
            cons += [Constraint(rename_vars(c.a, sb.dom.ranges), c.kind) for c in sb.dom.cons]
            if sa is sb:
                splits = [[Constraint(Affine.of(1, {v: sgn, v + "'": -sgn}), "le")]
                          for v in sa.dom.ranges for sgn in (1, -1)]
                if not splits:
                    continue                      # one event cannot depend on itself
            else:
                splits = [[]]
            for extra in splits:
                try:
                    w = solve(cons + extra, box)
                except Undecided as e:
                    raise Unsupported(f"reaction query undecided: {e}") from e
                if w is not UNSAT:
                    raise VMError(
                        "ReactionViolation",
                        f"an adaptive {sb.kind} at cycle {tb.eval(w)} chooses its basis from "
                        f"{sa.kind} on qubit {qa.eval(w)}, whose outcome does not resolve until "
                        f"cycle {ta.eval(w) + window}")


# ⚠ A DUPLICATE `_check_magic_supply_symbolic` / `_supply_group` PAIR STOOD HERE, byte-identical
# to the definitions above and shadowing them.  Harmless only by luck: the same shape once hid a
# STALE `_check_reaction_symbolic` whose older body won at import time.  Two copies of a checker
# in one module means an edit can land in the dead one and every test still passes.
