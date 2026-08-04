"""Multivariate polynomials with exact rational coefficients — for counting a triangular nest.

WHY
---
Shor's inverse QFT is not a box.  It is

    for i in 0 ..< R:            R = 4096
      for k in 0 ..< i:          <-- bound depends on the ENCLOSING variable
        for u in 0 ..< 2*i - 2*k - 2:

so the event count is not a product of trip counts, it is

    sum_{i=0}^{R-1} sum_{k=0}^{i-1} (2i - 2k - 2)

Iterating the two outer loops would be 8.4 million bindings — survivable but pointless, and hopeless
the moment a nest goes one level deeper.  Summing symbolically is exact and instant: each `sum` over
a loop variable raises the polynomial degree by one, and the degree is bounded by the nesting depth.

Coefficients are `Fraction`, not float.  Faulhaber's formulas have denominators (sum of `v` is
`n(n-1)/2`), and a float would quietly lose the low bits of a count near `10^11`.  Every published
count here must be the exact integer.
"""

from __future__ import annotations

from fractions import Fraction

#: A monomial is a sorted tuple of (variable, exponent) with exponent > 0.  () is the constant 1.
Mono = tuple


class Poly:
    __slots__ = ("terms",)

    def __init__(self, terms: dict | None = None) -> None:
        self.terms = {m: c for m, c in (terms or {}).items() if c != 0}

    # ── constructors ─────────────────────────────────────────────────────────
    @staticmethod
    def const(c) -> "Poly":
        return Poly({(): Fraction(c)})

    @staticmethod
    def var(name: str) -> "Poly":
        return Poly({((name, 1),): Fraction(1)})

    @staticmethod
    def of_affine(a) -> "Poly":
        """From an `expr.Affine`."""
        p = Poly.const(a.const)
        for v, c in a.coef:
            p = p + Poly.var(v) * Poly.const(c)
        return p

    # ── arithmetic ───────────────────────────────────────────────────────────
    def __add__(self, o: "Poly") -> "Poly":
        t = dict(self.terms)
        for m, c in o.terms.items():
            t[m] = t.get(m, Fraction(0)) + c
        return Poly(t)

    def __neg__(self) -> "Poly":
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, o: "Poly") -> "Poly":
        return self + (-o)

    def __mul__(self, o: "Poly") -> "Poly":
        t: dict = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in o.terms.items():
                d = dict(m1)
                for v, e in m2:
                    d[v] = d.get(v, 0) + e
                m = tuple(sorted(d.items()))
                t[m] = t.get(m, Fraction(0)) + c1 * c2
        return Poly(t)

    # ── queries ──────────────────────────────────────────────────────────────
    def is_zero(self) -> bool:
        return not self.terms

    def degree_in(self, var: str) -> int:
        return max((dict(m).get(var, 0) for m in self.terms), default=0)

    def vars(self) -> set:
        return {v for m in self.terms for v, _e in m}

    def eval(self, env: dict) -> Fraction:
        total = Fraction(0)
        for m, c in self.terms.items():
            term = c
            for v, e in m:
                term *= env.get(v, 0) ** e
            total += term
        return total

    def as_int(self) -> int:
        """The value, when the polynomial is a constant.  Raises if it is not an exact integer —
        a count that came out fractional means the summation was wrong, and silently rounding it
        would hide exactly the bug worth catching."""
        if any(m for m in self.terms):
            raise ValueError(f"not a constant: {self}")
        c = self.terms.get((), Fraction(0))
        if c.denominator != 1:
            raise ValueError(f"count is not an integer: {c}")
        return int(c)

    def subst(self, var: str, val: "Poly") -> "Poly":
        out = Poly()
        for m, c in self.terms.items():
            d = dict(m)
            e = d.pop(var, 0)
            base = Poly({tuple(sorted(d.items())): c})
            for _ in range(e):
                base = base * val
            out = out + base
        return out

    def coeffs_in(self, var: str) -> list:
        """`[c_0, c_1, ...]` with `self = sum_p c_p * var^p`, each `c_p` free of `var`."""
        deg = self.degree_in(var)
        out = [Poly() for _ in range(deg + 1)]
        for m, c in self.terms.items():
            d = dict(m)
            e = d.pop(var, 0)
            out[e] = out[e] + Poly({tuple(sorted(d.items())): c})
        return out

    def __repr__(self) -> str:
        if not self.terms:
            return "0"
        parts = []
        for m, c in sorted(self.terms.items()):
            s = "*".join(f"{v}^{e}" if e > 1 else v for v, e in m)
            parts.append(f"{c}" if not s else (s if c == 1 else f"{c}*{s}"))
        return " + ".join(parts)


# ─────────────────────────────────────────────────────────────────────────────
# Power sums — S_p(n) = sum_{v=0}^{n-1} v^p, as a polynomial in n of degree p+1
# ─────────────────────────────────────────────────────────────────────────────

_S_CACHE: dict = {}


def power_sum(p: int) -> Poly:
    """`S_p(n) = 0^p + 1^p + ... + (n-1)^p`, exactly, as a polynomial in the variable `n`.

    Built by Lagrange interpolation through `p + 2` points, which is exact over the rationals and
    avoids hand-transcribing Bernoulli numbers — the kind of table where one wrong sign produces a
    count that is plausible and wrong."""
    if p in _S_CACHE:
        return _S_CACHE[p]
    pts = [(x, sum(v ** p for v in range(x))) for x in range(p + 2)]
    acc = Poly()
    for xi, yi in pts:
        term = Poly.const(yi)
        for xj, _ in pts:
            if xj == xi:
                continue
            term = term * (Poly.var("n") - Poly.const(xj)) * Poly.const(Fraction(1, xi - xj))
        acc = acc + term
    _S_CACHE[p] = acc
    return acc


def sum_over(body: Poly, var: str, lo: Poly, hi: Poly) -> Poly:
    """`sum_{var=lo}^{hi-1} body`, exactly.

    ⚠ The caller must have established `hi >= lo` over the domain.  Loop bounds are truncated
    (`range(lo, hi)` is empty when `hi <= lo`), and this formula is NOT: it would return a negative
    count.  `summary.py` checks the sign with the integer solver before calling, and refuses when it
    straddles rather than guessing a branch."""
    out = Poly()
    for p, c in enumerate(body.coeffs_in(var)):
        if c.is_zero():
            continue
        S = power_sum(p)
        out = out + c * (S.subst("n", hi) - S.subst("n", lo))
    return out
