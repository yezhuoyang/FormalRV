"""Exact integer feasibility over bounded variables — the primitive both fault checks need.

Every question the summarizer asks about a program reduces to the same shape:

    do these affine constraints have an integer solution inside this box, and if so, which one?

  * AliasedSites     — does  q_r(x) = q_r'(x)  hold for some binding x of the enclosing loops?
  * ResourceConflict — does  q_r(x) = q_r'(y)  hold for bindings whose time intervals overlap?
  * distinct sites   — is this site expression's image an interval, and does it meet that one?

So it is written once, here.

EXACT OR REFUSE
---------------
`solve` returns a witness dict, `UNSAT`, or raises `Undecided`.  It never returns "probably".
A wrong SAT invents a fault that is not there; a wrong UNSAT hides one that is.  Both are worse
than falling back to the expander, so anything the method cannot decide raises.

THE FOUR STEPS, IN ORDER, EACH EXACT
------------------------------------
1. Unit-coefficient elimination.  An equality with a +-1 coefficient on some variable determines it;
   substituting is a bijection on integer points, so feasibility is preserved exactly.
2. Difference substitution.  If two variables have EQUAL domains and appear with exactly opposite
   coefficients in every remaining constraint, only their difference matters.  Replacing the pair by
   d = u - v over [lo-hi, hi-lo] is exact because every such d is achieved by some (u, v) in the box
   and the constraints cannot distinguish which.  ⚠ This step is what makes the real Shor queries
   terminate: the time constraint there is  da*P_a + dt*P_t + c  with  a_x, a_y  otherwise free, and
   without it the search must branch over 4095 x 2048 pairs it can never need.
3. Interval propagation to a fixpoint.  Standard bound tightening; each step is a valid implication,
   so an emptied domain is a genuine UNSAT.  On the real Shor conflict queries this alone decides
   everything: the periods are separated enough that  |da*P_a| >= P_a  exceeds the whole range of
   the other terms, so `da` is pruned to {0} without a single branch.
4. Bounded DFS.  Finite domains, so exhaustive search is exact.  A node budget bounds the cost; if
   it runs out, `Undecided`.
"""

from __future__ import annotations

from math import gcd

from .expr import Affine

UNSAT = object()

#: DFS node budget per query.  Exhausting it is a refusal, never a silent "no".
NODE_BUDGET = 200_000
#: Propagation rounds before giving up on the fixpoint (it is monotone, so this only caps cost).
PROP_ROUNDS = 40


class Undecided(Exception):
    """The method could not decide this query.  The caller must fall back, not guess."""


class Constraint:
    """`a == 0` (kind 'eq') or `a <= 0` (kind 'le')."""

    __slots__ = ("a", "kind")

    def __init__(self, a: Affine, kind: str) -> None:
        self.a, self.kind = a, kind

    def __repr__(self) -> str:
        return f"{self.a.pretty()} {'==' if self.kind == 'eq' else '<='} 0"


def _bounds(a: Affine, dom: dict) -> tuple[int, int]:
    lo = hi = a.const
    for v, c in a.coef:
        vlo, vhi = dom[v]
        lo += c * vlo if c > 0 else c * vhi
        hi += c * vhi if c > 0 else c * vlo
    return lo, hi


def _subst(a: Affine, var: str, rep: Affine) -> Affine:
    d = a.d
    c = d.pop(var, 0)
    if c == 0:
        return a
    return Affine.of(a.const, d) + rep.scaled(c)


def _eliminate(cons: list[Constraint], dom: dict) -> tuple[list[Constraint], dict, list]:
    """Step 1: use +-1-coefficient equalities to remove variables.  Records the substitutions so a
    witness can be lifted back."""
    cons, dom, trail = list(cons), dict(dom), []
    changed = True
    while changed:
        changed = False
        for i, c in enumerate(cons):
            if c.kind != "eq":
                continue
            for v, k in c.a.coef:
                if abs(k) != 1:
                    continue
                # k*v + rest = 0  =>  v = -rest/k = -k*rest  (k = +-1, so 1/k = k)
                rest = Affine.of(c.a.const, {w: cc for w, cc in c.a.coef if w != v})
                rep = rest.scaled(-k)
                lo, hi = dom.pop(v)
                cons = [Constraint(_subst(x.a, v, rep), x.kind)
                        for j, x in enumerate(cons) if j != i]
                # v's own box becomes two inequalities on the substituted form
                cons.append(Constraint(Affine.of(lo, {}) + rep.neg(), "le"))   # lo - rep <= 0
                cons.append(Constraint(rep + Affine.of(-hi, {}), "le"))        # rep - hi <= 0
                trail.append((v, rep))
                changed = True
                break
            if changed:
                break
    return cons, dom, trail


def _difference_substitution(cons: list[Constraint], dom: dict) -> tuple[list, dict, list]:
    """Step 2.  Exact: see the module docstring."""
    trail = []
    changed = True
    while changed:
        changed = False
        names = sorted(dom)
        for i, u in enumerate(names):
            for v in names[i + 1:]:
                if dom[u] != dom[v]:
                    continue
                ok = True
                for c in cons:
                    d = c.a.d
                    if d.get(u, 0) != -d.get(v, 0):
                        ok = False
                        break
                if not ok or all(c.a.d.get(u, 0) == 0 for c in cons):
                    continue
                lo, hi = dom[u]
                dname = f"%d{len(trail)}"
                new = []
                for c in cons:
                    d = c.a.d
                    k = d.pop(u, 0)
                    d.pop(v, None)
                    if k:
                        d[dname] = d.get(dname, 0) + k
                    new.append(Constraint(Affine.of(c.a.const, d), c.kind))
                cons = new
                del dom[u]
                del dom[v]
                dom[dname] = (lo - hi, hi - lo)
                trail.append((dname, u, v, (lo, hi)))
                changed = True
                break
            if changed:
                break
    return cons, dom, trail


def _fdiv(a: int, b: int) -> int:
    return a // b            # Python's // is floor division, for either sign of b


def _cdiv(a: int, b: int) -> int:
    return -((-a) // b)      # ceil(a/b), for either sign of b


def _introduce_differences(cons: list[Constraint], dom: dict):
    """Add `d = u - v` as an auxiliary variable and rewrite the constraints that only see the pair.

    Step 2 (`_difference_substitution`) REMOVES `u` and `v`, which it may do only when nothing else
    constrains them.  In a triangular nest something does: `k <= i - 1` mentions `k` alone, so the
    pair `(k, k')` is not removable and the time constraint stays in terms of two large-domain
    variables the search cannot enumerate.

    This weaker step keeps `u` and `v` and merely gives the solver the difference to reason about.
    That is enough: in the inverse QFT the periods are mixed-radix, so
    `|d_k * P_k| >= P_k > |d_u * 174|` and bound propagation pins `d_k = 0` — and then the
    distinctness constraint, itself now a statement about `d_k`, contradicts it outright.  Without
    this the RSA-scale conflict queries exhausted the DFS budget and the engine refused."""
    pairs = set()
    for c in cons:
        d = c.a.d
        for u in d:
            for v in d:
                if u < v and d[u] != 0 and d[u] == -d[v] and u in dom and v in dom:
                    pairs.add((u, v))
    if not pairs:
        return cons, dom, []

    dom = dict(dom)
    trail, defs = [], []
    rewrites = {}
    for u, v in sorted(pairs):
        name = f"%D{len(trail)}"
        ulo, uhi = dom[u]
        vlo, vhi = dom[v]
        dom[name] = (ulo - vhi, uhi - vlo)
        defs.append(Constraint(Affine.of(0, {name: 1, u: -1, v: 1}), "eq"))
        rewrites[(u, v)] = name
        trail.append((name, u, v))

    out = []
    for c in cons:
        d = c.a.d
        for (u, v), name in rewrites.items():
            k = d.get(u, 0)
            if k and d.get(v, 0) == -k:
                d.pop(u)
                d.pop(v)
                d[name] = d.get(name, 0) + k
        out.append(Constraint(Affine.of(c.a.const, d), c.kind))
    return out + defs, dom, trail


def _propagate(cons: list[Constraint], dom: dict) -> bool:
    """Step 3.  Returns False if a domain empties — which is a genuine UNSAT, since every
    tightening below is a necessary consequence of the constraint."""
    for _ in range(PROP_ROUNDS):
        tightened = False
        for c in cons:
            lo, hi = _bounds(c.a, dom)
            if c.kind == "eq":
                if lo > 0 or hi < 0:
                    return False
                g = 0
                for _v, k in c.a.coef:
                    g = gcd(g, abs(k))
                if g and c.a.const % g != 0:
                    return False  # linear Diophantine: unsolvable over Z, bounds aside
            elif lo > 0:
                return False

            for v, k in c.a.coef:
                vlo, vhi = dom[v]
                rest = Affine.of(c.a.const, {w: kk for w, kk in c.a.coef if w != v})
                rlo, rhi = _bounds(rest, dom)
                # k*v + rest (== or <=) 0, and rest ranges over [rlo, rhi]:
                #   eq  =>  k*v in [-rhi, -rlo]
                #   le  =>  k*v <= -rlo
                upper = -rlo
                lower = -rhi if c.kind == "eq" else None
                nlo, nhi = vlo, vhi
                if k > 0:
                    nhi = min(nhi, _fdiv(upper, k))
                    if lower is not None:
                        nlo = max(nlo, _cdiv(lower, k))
                else:
                    nlo = max(nlo, _cdiv(upper, k))
                    if lower is not None:
                        nhi = min(nhi, _fdiv(lower, k))
                if nlo > nhi:
                    return False
                if nlo > vlo or nhi < vhi:
                    dom[v] = (nlo, nhi)
                    tightened = True
        if not tightened:
            break
    return True


def _check(cons: list[Constraint], assign: dict) -> bool:
    for c in cons:
        val = c.a.eval(assign)
        if (c.kind == "eq" and val != 0) or (c.kind == "le" and val > 0):
            return False
    return True


def _dfs(cons: list[Constraint], dom: dict, budget: list) -> "dict | None":
    if not dom:
        return {} if _check(cons, {}) else None
    var = min(dom, key=lambda v: dom[v][1] - dom[v][0])
    lo, hi = dom[var]
    for val in range(lo, hi + 1):
        budget[0] -= 1
        if budget[0] < 0:
            raise Undecided("DFS node budget exhausted")
        sub = [Constraint(_subst(c.a, var, Affine.of(val, {})), c.kind) for c in cons]
        rest = {k: v for k, v in dom.items() if k != var}
        if not _propagate(sub, rest):
            continue
        got = _dfs(sub, rest, budget)
        if got is not None:
            got[var] = val
            return got
    return None


class Domain:
    """An iteration space: per-variable ranges PLUS relational constraints.

    A product of intervals cannot express Shor's inverse QFT.  Its middle loop is `for k in 0 ..< i`,
    so `k < i` is a FACT about every binding, and without it the engine cannot see that
    `2*i - 2*k - 2` is non-negative — the rotation count would be rejected as a truncated
    subtraction that might go negative, which is how the IQFT got refused.

    Behaves as a mapping from variable to range, so it can be passed anywhere a box was."""

    __slots__ = ("ranges", "cons", "_cache")

    def __init__(self, ranges: dict | None = None, cons: list | None = None) -> None:
        self.ranges = dict(ranges or {})
        self.cons = list(cons or [])
        self._cache: dict = {}

    # mapping protocol, so `expr.affine` can take a Domain wherever it took a box
    def __getitem__(self, k):
        return self.ranges[k]

    def __contains__(self, k):
        return k in self.ranges

    def get(self, k, default=None):
        return self.ranges.get(k, default)

    def keys(self):
        return self.ranges.keys()

    def items(self):
        return self.ranges.items()

    def values(self):
        return self.ranges.values()

    def with_var(self, var: str, rng: tuple, extra: list | None = None) -> "Domain":
        d = Domain(self.ranges, self.cons)
        d.ranges[var] = rng
        d.cons = list(self.cons) + list(extra or [])
        return d

    def _crude(self, a: Affine):
        lo = hi = a.const
        for v, c in a.coef:
            if v not in self.ranges:
                return None
            vlo, vhi = self.ranges[v]
            if vlo > vhi:
                return None
            lo += c * vlo if c > 0 else c * vhi
            hi += c * vhi if c > 0 else c * vlo
        return lo, hi

    def bounds_of(self, a: Affine):
        """EXACT integer min and max of `a` over the domain, or None if it is empty.

        With no relational constraints this is the interval computation (an affine function on a box
        attains its extremes at the corners).  With them, it is a binary search on feasibility —
        `O(log range)` solver calls, each tiny — because the corners of the box need not lie in the
        domain at all."""
        crude = self._crude(a)
        if crude is None or not self.cons:
            return crude
        key = (a.const, a.coef)
        if key in self._cache:
            return self._cache[key]
        clo, chi = crude
        if solve(list(self.cons), self.ranges) is UNSAT:
            self._cache[key] = None
            return None

        def feasible(extra: Constraint) -> bool:
            return solve(list(self.cons) + [extra], self.ranges) is not UNSAT

        # max: largest v with (v - a <= 0) feasible
        lo, hi = clo, chi
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if feasible(Constraint(a.neg() + Affine.of(mid, {}), "le")):
                lo = mid
            else:
                hi = mid - 1
        amax = lo
        # min: smallest v with (a - v <= 0) feasible
        lo, hi = clo, chi
        while lo < hi:
            mid = (lo + hi) // 2
            if feasible(Constraint(a + Affine.of(-mid, {}), "le")):
                hi = mid
            else:
                lo = mid + 1
        amin = lo
        self._cache[key] = (amin, amax)
        return (amin, amax)

    def nonempty(self) -> bool:
        for lo, hi in self.ranges.values():
            if lo > hi:
                return False
        return solve(list(self.cons), self.ranges) is not UNSAT

    def __repr__(self) -> str:
        return f"Domain({self.ranges}, {self.cons})"


def solve(cons: list[Constraint], box: dict):
    """A witness dict over `box`'s variables, or `UNSAT`.  Raises `Undecided` if it cannot tell."""
    for v, (lo, hi) in box.items():
        if lo > hi:
            return UNSAT  # an empty loop range: no binding exists at all
    work, dom, elim = _eliminate(cons, box)
    work, dom, diffs = _difference_substitution(work, dom)
    work, dom, _aux = _introduce_differences(work, dom)
    if not _propagate(work, dom):
        return UNSAT
    got = _dfs(work, dom, [NODE_BUDGET])
    if got is None:
        return UNSAT

    # Lift the witness back through the substitutions, newest first.
    for dname, u, v, (lo, hi) in reversed(diffs):
        d = got.pop(dname)
        # any (u, v) in [lo,hi]^2 with u - v = d
        u_val = min(hi, lo + max(0, d))
        got[u], got[v] = u_val, u_val - d
    for var, rep in reversed(elim):
        got[var] = rep.eval(got)
    return {v: got.get(v, box[v][0]) for v in box}
