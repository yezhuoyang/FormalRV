# ============================================================================
# ⚠⚠⚠ RETIRED: THIS PARSER SPEAKS A DIALECT THE SYSTEM LANGUAGE NO LONGER HAS.
#
# MEASURED, not inferred:
#   • 0 of the 11 shipped FormalRV/System/Exercises/*.sysprog parse here.
#   • 0 of the 26 listings this parser was fed contained ANY current construct
#     (≤, µs, call, gadget, resource {, spec {, machine {, idle_extract, d[, a[).
#   • its cost model is in CYCLES and disagrees with QParamSpecSys.opHoldNs by up to
#     60x per opcode (gate2q 3000 vs 50 ns; request_magic 5000 vs 135000 — UNDER by 27x).
#
# ⚠⚠ THE 26 LISTINGS ARE **KEPT**, AND DELETING THEM WAS ATTEMPTED AND REVERTED.
#   `git status` showed THIRTEEN modified files in `ftq_vm/` that belong to another session,
#   including +148 uncommitted lines in `causality.py`.  Committed work is recoverable from
#   history; UNCOMMITTED work is not.  Removing the corpus this parser is pinned to would have
#   destroyed that session's working state, so it was restored.
#   ★ Retiring this path is correct and still owed — it needs to happen when that tree is
#     QUIESCENT, and the ns cost model must be ported BEFORE the grammar either way.
# ★ THE ROUND-TRIP IS CHECKED IN LEAN: `#sys_roundtrip` in QParamSys/ExampleCorpus.lean,
#   all 11 listings, character-for-character, in CI in the cache-proof spelling.
# ★ The .dp/YAML engine (loader.py, models.py) is UNAFFECTED and is what ftq_vm keeps.
# ============================================================================

"""Parse the Lean printer's listing back into a runnable parametric program.

This closes the loop:

    Lean  SysProg.pretty  ──▶  listing  ──▶  this parser  ──▶  FTQ-VM  ──▶  resources

The parser is written against the PRINTED FORM, not against the Lean source.  That is deliberate:
a parser derived from the same definitions it is meant to check would be no evidence.  If the
printer emits something this cannot read, the listing is not an audit artifact and we want to know.

⚠⚠⚠ **THIS READS THE *LEGACY* DIALECT.  `SysProg.prettyAt` NO LONGER EMITS IT.**

The header below used to read "exactly what `SysProg.prettyAt` emits" and that claim is now FALSE.
The system layer's printed form changed and this reader did not follow it.  Measured, not assumed:
all ELEVEN listings under `FormalRV/System/Exercises/*.sysprog` fail to parse here, and the
26 files under `ftq_vm/listings/` are stale output of an emitter (`scripts/DumpListings.lean`,
which calls `SysProg.pretty`) that today would print something this parser rejects.

⚠ THE DIVERGENCES, EACH ONE A HARD PARSE FAILURE — do not "fix" one in isolation.  The engine
behind this parser prices every hold in SURFACE-CODE CYCLES (`system_params.surface_holds`:
`gate2q = d`), while the current language is REAL TIME IN NANOSECONDS (`opHoldNs`: `gate2q = 50`).
Widening the grammar alone would let a current listing parse and then be priced on the cycle model
— a silent ~1000x error, strictly worse than the clean refusal below.

    what this reads (LEGACY)              what `SysProg.prettyAt` emits NOW
    ────────────────────────────────      ─────────────────────────────────────────────
    "for v in lo ..< hi every T:"         "for lo ≤ v < hi every T:"
    time  := expr ("cy" | "ns")           time := expr " " ("ns"|"µs"|"ms"|"s")  ← SPACE, 4 units
    site  := "q[" expr "]"                site := ("q"|"d"|"a") "[" expr "]"     ← 3 registers
    "gate1q  gate=0" / "gate2q  gate=0"   "H" / "S" / "X" / "Z" / "CNOT" / "CZ"  ← named gates
    (no such opcode)                      "idle_extract  patches=E  rounds=E"
    (no such statement)                   "@t  call g(e, …)"  and  "gadget g(f, …) spans T:"
    (no such statement)                   "resource { … }" / "spec { … }" / "machine { … }"
    (no such statement)                   "params P" / "witness P=4"

GRAMMAR (the legacy form this parser accepts)

    line   := INDENT (loop | op | "skip")
    loop   := "for " VAR " in " expr " ..< " expr " every " time ":"
    op     := "@" time "  " kind "  " "[" site ("," site)* "]" records?
    site   := "q[" expr "]"
    records:= ("  -> [" band ("," band)* "]")?     records this op PRODUCES
              ("  <- [" band ("," band)* "]")?     records this op CONSUMES
              ("  consumes [" site ("," site)* "]")?   QUBITS this op DESTROYS
    band   := "s[" expr ":" expr "]"               base : LENGTH, i.e. how many parity bits
    time   := expr ("cy" | "ns")
    kind   := "gate1q   gate=" N   | "gate2q   gate=" N
            | "measure  basis=" N  | "transit  channel=" N
            | "request_ancilla"    | "alloc_ancilla"    | "route"
            | "request_magic  factory=" N
            | "decode_syndrome  rounds=" expr
            | "pauli_frame_update"
    expr   := infix + - * ^ over identifiers and literals, standard precedence

Structure comes from INDENTATION: a loop owns every following line indented deeper than itself.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

from .expr import Add, Expr, Lit, Mul, Pow, Sub, Var
from .parametric import Band, OPERANDS, UNIVERSAL_OPERANDS, Loop, Op, VMError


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
_OP = re.compile(r"@(.+?)(cy|ns)\s\s(.+?)\s\s\[(.*?)\](?:\s+->\s*\[(.*?)\])?(?:\s+<-\s*\[(.*?)\])?(?:\s+consumes\s*\[(.*?)\])?\s*$")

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


#: `s[base:len]` — a run of classical measurement records.  `len` is the BIT COUNT, syntactically.
_BAND = re.compile(r"^s\[(.+?):(.+)\]$")


def _bands(s: str):
    """⚠ THE DECODER'S INPUT SIZE IS PARSED, NOT RECONSTRUCTED.

    `s[0:2]` is two parity bits because it says two — at any code distance.  Nothing here consults a
    `Machine`, which is the whole point: a quantity the listing does not state cannot be verified,
    only assumed, and the previous model assumed `rounds x patches x checks_per_round`."""
    s = s.strip()
    if not s:
        return ()
    out = []
    for p in (x.strip() for x in s.split(",")):
        m = _BAND.match(p)
        if not m:
            raise ParseError(
                f"record band {p!r} is not of the form s[base:len] — syndrome records must be "
                f"named, and their COUNT must be written down rather than inferred from the code")
        out.append(Band(base=parse_expr(m.group(1)), length=parse_expr(m.group(2))))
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


#: `schedule d=27 react=10 factories=1` — emitted by `scripts/DumpListings.lean`.  Owner decision
#: 2026-10-02: program files carry no `#` comments by default, so the header is a DECLARATION; the
#: older comment spelling `# schedule …` is still read.
_PROVENANCE = re.compile(r"^(?:#\s*)?schedule\s+(.*)$")
#: ⚠ SEAM 2 — the COMPILER's duration model, emitted so the VM can check it rather
#: than assume it agrees with `Machine.durations`.  `holds k=v …`, or the older `# holds k=v …`.
_HOLDS = re.compile(r"^(?:#\s*)?holds\s+(.*)$")


def _is_declaration(text: str) -> bool:
    """A `schedule …`/`holds …` declaration line (not a statement of the program body)."""
    m = _PROVENANCE.match(text) or _HOLDS.match(text)
    return bool(m) and not text.startswith("#") and _is_header_body(m.group(1))


def _is_header_body(body: str) -> bool:
    """Does this look like a machine-emitted `name=value ...` header rather than PROSE?

    ⚠ A COMMENT THAT BEGINS WITH THE HEADER'S KEYWORD WAS READ AS THE HEADER.  `_PROVENANCE` matches
    `# schedule <rest>` anywhere in the file and `_provenance_of` took the FIRST match, so a prose
    line — `#   schedule shape, and on a serial listing that property was implied by ...`, which is
    a real line of `ParallelExtraction_d3.sysprog` — hijacked the header and raised
    `provenance field 'shape,' is not name=<integer>` while the genuine `# schedule d=3 react=10000
    factories=1` sat four lines below, unread.

    ★ THE STRICTNESS IS KEPT EXACTLY WHERE IT MATTERS.  A line whose tokens all carry `=` is a
    header ATTEMPT, and a bad value in one still raises — a typo'd `react=x` must not pass silently.
    A line with a bare word in it was never a header, so it is prose and we keep scanning."""
    toks = body.split()
    return bool(toks) and all("=" in t for t in toks)


def _holds_of(lines: list) -> "dict | None":
    """The compiler's own per-opcode hold table, if the listing declares one."""
    for raw in lines:
        m = _HOLDS.match(raw.strip())
        if not m or not _is_header_body(m.group(1)):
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
        if not m or not _is_header_body(m.group(1)):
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

    A ``schedule d=… react=… factories=…`` declaration (or the older ``# schedule …`` comment) is
    read as PROVENANCE and checked by the engines against the machine (A7); ``holds …`` likewise.
    Other ``#`` lines are comments.
    """
    prov = _provenance_of(listing.splitlines())
    holds = _holds_of(listing.splitlines())
    lines = [
        _Line(len(ln) - len(ln.lstrip(" ")), ln.strip())
        for ln in listing.splitlines()
        if ln.strip() and not ln.lstrip().startswith("#") and not _is_declaration(ln.strip())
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
                at, u, kind_s, sites, writes, reads, consumes = m.groups()
                if u != units:
                    raise ParseError(f"time in {u!r} but {units!r} expected: {ln.text!r}")
                k, params = _kind_of(kind_s)
                out.append(Op(kind=k, qubits=_sites(sites), at=parse_expr(at),
                              logical=k in _LOGICAL, params=params,
                              writes=_bands(writes or ""), reads=_bands(reads or ""),
                              consumes=_sites(consumes or "")))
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
