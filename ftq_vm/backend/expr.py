"""Index and time expressions, as a symbolic AST.

WHY THIS REPLACED CALLABLES
---------------------------
The first engine stored index expressions as Python lambdas.  A lambda can be evaluated and nothing
else.  It cannot be asked

    "is your coefficient on the loop variable `t` zero?"      (is the body a TRANSLATE per trip?)
    "what is your range as `t` runs over [0, T)?"             (does this band overflow?)
    "do you and that other expression ever collide?"          (is there a resource conflict?)

Every question the fast summarizer must answer is a question about the STRUCTURE of the expression,
so the structure has to survive.  Evaluation is one method here, not the representation.

WHAT IS EXACT
-------------
`affine(box)` returns an exact affine normal form, or None.  It never approximates: an expression it
cannot prove affine over the given box is refused, and the caller falls back to expansion.

The subtle case is TRUNCATED SUBTRACTION.  These are Nat expressions, so `a - b` means
`max(0, a - b)`, which is NOT affine in general — but it IS affine on any box where `a >= b`
throughout.  `Sub.affine` computes exact bounds for `a - b` over the box and returns the affine form
only when the minimum is provably >= 0.  Otherwise: None.  (Lean's `IdxExpr.sub` has exactly this
semantics, and `rotWeight e = 2*e - 2` in the IQFT is exactly this hazard: at `e = 0` it truncates.)
"""

from __future__ import annotations

from dataclasses import dataclass

#: A box constrains each variable to an inclusive integer range.  Variables absent from the box are
#: unconstrained, which makes every bound-dependent question unanswerable — so `affine` refuses.
Box = dict  # str -> (lo, hi) inclusive


class Expr:
    """Base class.  Subclasses implement `eval`, `affine`, `pretty`, `vars`."""

    def eval(self, env: dict) -> int:
        raise NotImplementedError

    def affine(self, box: Box) -> "Affine | None":
        raise NotImplementedError

    def pretty(self) -> str:
        raise NotImplementedError

    def vars(self) -> set:
        raise NotImplementedError

    def __repr__(self) -> str:
        return self.pretty()


@dataclass(frozen=True)
class Affine:
    """`const + sum(coef[v] * v)`.  Exact — this is a normal form, not a bound."""

    const: int
    coef: tuple  # sorted tuple of (var, coefficient), coefficient != 0

    @staticmethod
    def of(const: int, coef: dict) -> "Affine":
        return Affine(const, tuple(sorted((v, c) for v, c in coef.items() if c != 0)))

    @property
    def d(self) -> dict:
        return dict(self.coef)

    def __add__(self, o: "Affine") -> "Affine":
        d = self.d
        for v, c in o.coef:
            d[v] = d.get(v, 0) + c
        return Affine.of(self.const + o.const, d)

    def scaled(self, k: int) -> "Affine":
        return Affine.of(self.const * k, {v: c * k for v, c in self.coef})

    def neg(self) -> "Affine":
        return self.scaled(-1)

    def bounds(self, box: Box) -> "tuple[int, int] | None":
        """Exact min and max over the box.

        For a plain box this is corner arithmetic: an affine function attains its extremes at the
        corners, independently per coordinate.  For a RELATIONAL domain (`solver.Domain`) the
        corners may not be in the domain at all, so it delegates — duck-typed rather than imported,
        to keep this module free of the solver."""
        oracle = getattr(box, "bounds_of", None)
        if oracle is not None:
            return oracle(self)
        lo = hi = self.const
        for v, c in self.coef:
            if v not in box:
                return None
            a, b = box[v]
            if a > b:  # empty range: the expression is never evaluated
                return None
            lo += c * a if c > 0 else c * b
            hi += c * b if c > 0 else c * a
        return lo, hi

    def eval(self, env: dict) -> int:
        return self.const + sum(c * env.get(v, 0) for v, c in self.coef)

    def is_const(self) -> bool:
        return not self.coef

    def pretty(self) -> str:
        parts = ([str(self.const)] if self.const or not self.coef else [])
        parts += [(f"{c}*{v}" if c != 1 else v) for v, c in self.coef]
        return " + ".join(parts)


@dataclass(frozen=True)
class Lit(Expr):
    n: int

    def eval(self, env):
        return self.n

    def affine(self, box):
        return Affine.of(self.n, {})

    def pretty(self):
        return str(self.n)

    def vars(self):
        return set()


@dataclass(frozen=True)
class Var(Expr):
    name: str

    def eval(self, env):
        # ⚠ An unbound name reads 0, silently.  This mirrors Lean's `IdxExpr.eval`, which has the
        # same default, deliberately: if the two disagreed the cross-check would be meaningless.
        return env.get(self.name, 0)

    def affine(self, box):
        # A variable pinned to a single value IS a constant.  This matters more than it looks:
        # every free parameter (R, N, T, ...) enters as a singleton range, so without this
        # `j * N` — a loop variable times a parameter — would be rejected as a product of two
        # unknowns, and almost every real index expression contains one.
        rng = box.get(self.name)
        if rng is not None and rng[0] == rng[1]:
            return Affine.of(rng[0], {})
        return Affine.of(0, {self.name: 1})

    def pretty(self):
        return self.name

    def vars(self):
        return {self.name}


@dataclass(frozen=True)
class Add(Expr):
    a: Expr
    b: Expr

    def eval(self, env):
        return self.a.eval(env) + self.b.eval(env)

    def affine(self, box):
        x, y = self.a.affine(box), self.b.affine(box)
        return None if x is None or y is None else x + y

    def pretty(self):
        return f"{self.a.pretty()} + {self.b.pretty()}"

    def vars(self):
        return self.a.vars() | self.b.vars()


@dataclass(frozen=True)
class Sub(Expr):
    """TRUNCATED subtraction: `max(0, a - b)`, matching Nat."""

    a: Expr
    b: Expr

    def eval(self, env):
        return max(0, self.a.eval(env) - self.b.eval(env))

    def affine(self, box):
        x, y = self.a.affine(box), self.b.affine(box)
        if x is None or y is None:
            return None
        diff = x + y.neg()
        bnd = diff.bounds(box)
        if bnd is None:
            return None
        if bnd[0] >= 0:
            return diff              # the truncation never bites on this box
        if bnd[1] < 0:
            return Affine.of(0, {})  # it always bites: the value is the constant 0
        # It bites on part of the box and not the rest, so `a - b` is genuinely piecewise here.
        # Refuse rather than pick a side.  `rotWeight e = 2*e - 2` at e = 0 is exactly this.
        return None

    def pretty(self):
        return f"{self.a.pretty()} - {self.b.pretty()}"

    def vars(self):
        return self.a.vars() | self.b.vars()


@dataclass(frozen=True)
class Mul(Expr):
    a: Expr
    b: Expr

    def eval(self, env):
        return self.a.eval(env) * self.b.eval(env)

    def affine(self, box):
        x, y = self.a.affine(box), self.b.affine(box)
        if x is None or y is None:
            return None
        if x.is_const():
            return y.scaled(x.const)
        if y.is_const():
            return x.scaled(y.const)
        return None  # variable * variable is not affine

    def pretty(self):
        return f"{self.a.pretty()}*{self.b.pretty()}"

    def vars(self):
        return self.a.vars() | self.b.vars()


@dataclass(frozen=True)
class Pow(Expr):
    a: Expr
    b: Expr

    def eval(self, env):
        return self.a.eval(env) ** self.b.eval(env)

    def affine(self, box):
        x, y = self.a.affine(box), self.b.affine(box)
        if x is None or y is None or not y.is_const():
            return None
        if y.const == 0:
            return Affine.of(1, {})
        if y.const == 1:
            return x
        if x.is_const():
            return Affine.of(x.const ** y.const, {})
        return None  # a non-constant base raised to a power is not affine

    def pretty(self):
        return f"{self.a.pretty()}^{self.b.pretty()}"

    def vars(self):
        return self.a.vars() | self.b.vars()


def const(e: Expr, box: Box) -> "int | None":
    """The value of `e`, if it is constant over the box."""
    a = e.affine(box)
    return a.const if a is not None and a.is_const() else None
