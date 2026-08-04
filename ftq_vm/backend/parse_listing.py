"""Parse the Lean printer's listing back into a runnable parametric program.

This closes the loop:

    Lean  SysProg.pretty  ──▶  listing  ──▶  this parser  ──▶  FTQ-VM  ──▶  resources

The parser is written against the PRINTED FORM, not against the Lean source.  That is deliberate:
a parser derived from the same definitions it is meant to check would be no evidence.  If the
printer emits something this cannot read, the listing is not an audit artifact and we want to know.

GRAMMAR (exactly what `SysProg.prettyAt` emits)

    line   := INDENT (loop | op | "skip")
    loop   := "for " VAR " in " expr " ..< " expr " every " time ":"
    op     := "@" time "  " kind "  " "[" site ("," site)* "]"
    site   := "q[" expr "]"
    time   := expr ("cy" | "ns")
    kind   := "gate1q   gate=" N   | "gate2q   gate=" N
            | "measure  basis=" N  | "transit  channel=" N
            | "request_ancilla"    | "request_magic  factory=" N
            | "decode_syndrome  rounds=" expr
            | "pauli_frame_update"
    expr   := infix + - * ^ over identifiers and literals, standard precedence

Structure comes from INDENTATION: a loop owns every following line indented deeper than itself.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

from .expr import Add, Expr, Lit, Mul, Pow, Sub, Var
from .parametric import OPERANDS, UNIVERSAL_OPERANDS, Loop, Op, VMError


class ParseError(VMError):
    def __init__(self, detail: str) -> None:
        super().__init__("ParseError", detail)


# ─────────────────────────────────────────────────────────────────────────────
# Expressions
# ─────────────────────────────────────────────────────────────────────────────

_TOKEN = re.compile(r"\s*(\d+|[A-Za-z_%][A-Za-z_0-9%]*|\*\*|[+\-*^()])")


def _tokens(s: str) -> list[str]:
    out, i = [], 0
    while i < len(s):
        m = _TOKEN.match(s, i)
        if not m:
            if s[i].isspace():
                i += 1
                continue
            raise ParseError(f"bad character {s[i]!r} in expression {s!r}")
        out.append(m.group(1))
        i = m.end()
    return out


class _P:
    def __init__(self, toks: list[str]) -> None:
        self.t, self.i = toks, 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self):
        v = self.peek()
        self.i += 1
        return v

    def expr(self, prec: int = 0) -> Expr:
        lhs = self.atom()
        while True:
            op = self.peek()
            if op == "+" or op == "-":
                if prec > 10:
                    break
                self.take()
                rhs = self.expr(11)
                lhs = Add(lhs, rhs) if op == "+" else Sub(lhs, rhs)
            elif op == "*":
                if prec > 20:
                    break
                self.take()
                lhs = Mul(lhs, self.expr(21))
            elif op == "^" or op == "**":
                # ⚠ `**` used to tokenize but never parse, so `2 ** 3` died as "trailing '**'"
                # while the module docstring advertised exponentiation.  Accept both spellings.
                if prec > 30:
                    break
                self.take()
                lhs = Pow(lhs, self.expr(30))
            else:
                break
        return lhs

    def atom(self) -> Expr:
        tok = self.take()
        if tok is None:
            raise ParseError("expression ended early")
        if tok == "(":
            e = self.expr(0)
            if self.take() != ")":
                raise ParseError("missing )")
            return e
        if tok.isdigit():
            return Lit(int(tok))
        if tok in ("+", "-", "*", "^", "**", ")"):
            raise ParseError(f"expected a value, found {tok!r}")
        return Var(tok)


def parse_expr(s: str) -> Expr:
    """Parse into the symbolic AST of `expr.py`.

    Not a closure: the summarizer must be able to ask an expression for its coefficient on a loop
    variable, which is the one question a lambda cannot answer.  `Expr.eval` reproduces Lean's
    `IdxExpr.eval` exactly, including the silent 0 for an unbound name and truncated subtraction."""
    p = _P(_tokens(s))
    e = p.expr(0)
    if p.peek() is not None:
        raise ParseError(f"trailing {p.peek()!r} in {s!r}")
    return e


# ─────────────────────────────────────────────────────────────────────────────
# Lines
# ─────────────────────────────────────────────────────────────────────────────

_LOOP = re.compile(r"for (\S+) in (.+?) \.\.< (.+?) every (.+?)(cy|ns):$")
_OP = re.compile(r"@(.+?)(cy|ns)\s\s(.+?)\s\s\[(.*)\]$")

#: Opcodes, and which operand names each accepts.  ⚠ Parsed GENERICALLY as `opcode key=value...`
#: rather than by one fixed regex per shape: the fixed table could not express an opcode with TWO
#: operands, which is what `request_magic  factory=0  adaptive=1` needs.
#: ⚠ S5 — ONE TABLE, IN `parametric.py`, BESIDE THE TYPE IT CONSTRAINS.  This used to be a second
#: copy living only here, so a directly-constructed `Op` (difftest, every hand-built test program)
#: was unchecked while a parsed one was.  Two tables of one fact is the same defect this repo
#: records for the decoder and the factory latency.
_OPCODES = {k: acc for k, (acc, _req) in OPERANDS.items()}
#: Accepted on any opcode.
_UNIVERSAL = UNIVERSAL_OPERANDS

#: Operands whose ABSENCE would silently disable a check, so the grammar REQUIRES them.
#: ⚠ An optional operand is not a weaker check, it is NO check.  `decode_syndrome [q[0]]` with no
#: `rounds=` retired 27 accumulated rounds unchallenged on both engines, and `request_magic` with no
#: `factory=` cannot be tested for double-booking.  Lean's printer always emits both; the parser used
#: to accept listings without them, and §1.6 puts hand-written listings in scope by design.
_REQUIRED = {k: req for k, (_acc, req) in OPERANDS.items() if req}

_LOGICAL = {"request_ancilla", "request_magic"}


def _kind_of(s: str):
    """`(kind, params)` — every operand is PARSED AND KEPT, not discarded."""
    toks = s.split()
    if not toks or toks[0] not in _OPCODES:
        raise ParseError(f"unknown op {s.strip()!r}")
    kind = toks[0]
    allowed = _OPCODES[kind] | _UNIVERSAL
    params = []
    for t in toks[1:]:
        name, sep, val = t.partition("=")
        if not sep:
            raise ParseError(f"operand {t!r} of {kind} is not name=value")
        if name not in allowed:
            raise ParseError(f"{kind} has no operand {name!r}; it accepts "
                             f"{', '.join(sorted(allowed)) or 'none'}")
        params.append((name, parse_expr(val)))
    missing = _REQUIRED.get(kind, set()) - {n for n, _ in params}
    if missing:
        raise ParseError(f"{kind} needs operand{'s' if len(missing) > 1 else ''} "
                         f"{', '.join(sorted(missing))}: without it the check it feeds is skipped, "
                         f"not relaxed")
    return kind, tuple(params)


def _sites(s: str):
    s = s.strip()
    if not s:
        return ()
    parts = [p.strip() for p in s.split(",")]
    out = []
    for p in parts:
        m = re.match(r"^q\[(.+)\]$", p)
        if not m:
            raise ParseError(f"site {p!r} is not of the form q[expr] — qubits must be named")
        out.append(parse_expr(m.group(1)))
    return tuple(out)


@dataclass
class _Line:
    ind: int
    text: str


class Program(tuple):
    """The parsed listing, plus the parameters it was COMPILED AT.

    ⚠ A7.  A LISTING'S LITERALS ENCODE A MACHINE, AND NOTHING RECORDED WHICH ONE.  The block spacing
    135 and the period 1080 in `shor_full.sysprog` are literals computed at `d = 27, react = 10,
    F = 1`.  Run that text against a `d = 51` machine and the VM priced it without complaint: a
    d=27 schedule accepted as a d=51 schedule.  `MergeTooShort` cannot catch it because
    `request_magic` leaves no measurement record.

    This is the same class of error as the `12000`-vs-`135` bug the `Time` type was introduced to
    prevent — the UNIT travels with the magnitude, but the DISTANCE and REACTION it was computed at
    did not.  A provenance header makes them travel too."""

    provenance: "dict | None" = None
    holds: "dict | None" = None

    def __new__(cls, items, provenance=None, holds=None):
        self = super().__new__(cls, items)
        self.provenance = provenance
        self.holds = holds
        return self


#: `# schedule d=27 react=10 factories=1` — emitted by `scripts/DumpListings.lean`.
_PROVENANCE = re.compile(r"^#\s*schedule\s+(.*)$")
#: ⚠ SEAM 2 — the COMPILER's duration model, emitted so the VM can check it rather
#: than assume it agrees with `Machine.durations`.
_HOLDS = re.compile(r"^#\s*holds\s+(.*)$")


def _holds_of(lines: list) -> "dict | None":
    """The compiler's own per-opcode hold table, if the listing declares one."""
    for raw in lines:
        m = _HOLDS.match(raw.strip())
        if not m:
            continue
        out: dict = {}
        for tok in m.group(1).split():
            k, sep, v = tok.partition("=")
            if not sep or not v.isdigit():
                raise ParseError(f"hold field {tok!r} is not name=<integer>")
            out[k] = int(v)
        return out
    return None


def _provenance_of(lines: list) -> "dict | None":
    for raw in lines:
        m = _PROVENANCE.match(raw.strip())
        if not m:
            continue
        out: dict = {}
        for tok in m.group(1).split():
            k, sep, v = tok.partition("=")
            if not sep or not v.lstrip("-").isdigit():
                raise ParseError(f"provenance field {tok!r} is not name=<integer>")
            out[k] = int(v)
        return out
    return None


def parse(listing: str, units: str = "cy"):
    """Parse a listing into a program the VM can run.

    ``units`` is the unit the caller expects; a line in a different unit is an error rather than
    a silent conversion — the mistake that produced two contradictory magic-bank definitions.

    A leading ``# schedule d=… react=… factories=…`` line is read as PROVENANCE and checked by the
    engines against the machine (A7).  Other ``#`` lines are comments.
    """
    prov = _provenance_of(listing.splitlines())
    holds = _holds_of(listing.splitlines())
    lines = [
        _Line(len(ln) - len(ln.lstrip(" ")), ln.strip())
        for ln in listing.splitlines()
        if ln.strip() and not ln.lstrip().startswith("#")
    ]

    def block(i: int, ind: int):
        out, j = [], i
        while j < len(lines) and lines[j].ind >= ind:
            ln = lines[j]
            if ln.ind > ind:  # pragma: no cover - printer never emits this
                raise ParseError(f"unexpected indent at {ln.text!r}")
            m = _LOOP.match(ln.text)
            if m:
                var, lo, hi, per, u = m.groups()
                if u != units:
                    raise ParseError(f"loop period in {u!r} but {units!r} expected: {ln.text!r}")
                body, j = block(j + 1, ln.ind + 2)
                out.append(Loop(var=var, lo=parse_expr(lo), hi=parse_expr(hi),
                                period=parse_expr(per), body=tuple(body)))
                continue
            m = _OP.match(ln.text)
            if m:
                at, u, kind_s, sites = m.groups()
                if u != units:
                    raise ParseError(f"time in {u!r} but {units!r} expected: {ln.text!r}")
                k, params = _kind_of(kind_s)
                out.append(Op(kind=k, qubits=_sites(sites), at=parse_expr(at),
                              logical=k in _LOGICAL, params=params))
                j += 1
                continue
            if ln.text == "skip":
                j += 1
                continue
            raise ParseError(f"unparseable line {ln.text!r}")
        return out, j

    prog, end = block(0, 0)
    if end != len(lines):  # pragma: no cover
        raise ParseError("trailing lines")
    return Program(prog, prov, holds)
