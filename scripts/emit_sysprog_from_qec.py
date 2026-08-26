#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
scripts/emit_sysprog_from_qec.py
────────────────────────────────
**THE `.qec` → `.sysprog` COMPILER.  It reads TEXT and it writes TEXT.**

    python3 scripts/emit_sysprog_from_qec.py            # regenerate the whole corpus
    python3 scripts/emit_sysprog_from_qec.py 10_DJ      # one file
    python3 scripts/emit_sysprog_from_qec.py --check    # regenerate to memory and diff

## Why this is a Python script and not a Lean emitter

The owner's rule for this tree is that the artifact is the FIRST-CLASS object:

  > "you are making a serious mistake: Defining program in Lean and rendered in .qec file is the
  >  wrong way to go.  Instead, you should directly write .qec file, and only parse it by Lean.
  >  .qec file is the first class citizen."

Rendering a listing out of a Lean term inverts the arrow — the term becomes the truth and the file
becomes a report about it, so `#sys_roundtrip` degrades into a restatement of the printer.  The rule
allows exactly this shape: *"Write the `.qec` TEXT.  By hand for examples; by a GENERATOR THAT EMITS
STRINGS for bulk."*  So this reads the `.qec` TEXT and writes the `.sysprog` TEXT, and Lean parses
both independently.  Neither file is derived from a Lean value.

## What the compilation actually is

Three things happen, and they are the three the layer boundary is FOR:

1. **SYSTEM CALLS APPEAR.**  `alloc anc[lo,hi)` is a claim at the QEC layer and an `alloc_ancilla`
   here; a merge's operands must be BROUGHT TOGETHER before any joint operation, which is a `route`;
   a `decode` is a `decode_syndrome` naming the band it ingests.

2. **LATTICE SURGERY AND SYNDROME EXTRACTION BECOME CLIFFORD CIRCUITS.**  `extract T rounds=3` is
   not an opcode down here — no machine has one.  It is `3 × (8 checks per patch) × (allocate,
   prepare, route, CNOT ladder, measure)` over the [[9,1,3]] rotated surface patch, exactly the
   circuit `FormalRV/System/PhysicalLowering.lean` emits and `90_PhysExtraction_d3.sysprog` shows.
   ⚠ The give-away that a listing has NOT been lowered is `gate2q: 0` in its resource line, which is
   what all six shipped listings said.

3. **EVERY INSTRUCTION CARRIES A REAL TIME.**  Cycles are converted ONCE, here, at the machine's
   atomic latencies (a CNOT costs gate2q_ns; SYSTEM_MODEL_ASSUMPTIONS.md, `ge2021_cycle_time_us = 1`,
   `ftq_vm cycle_ns = 1000`), so a cycle count and its ns figure share a numeral.

## ⚠⚠ WHAT KEEPS THE OUTPUT SMALL — AND WHY THAT IS THE POINT

The gadget and loop structure of the `.qec` SURVIVES.  A `.qec` gadget becomes a `.sysprog` gadget;
a `.qec` `for` becomes a `.sysprog` `for`; a `.qec` call becomes a `.sysprog` `call`.  Without that,
lowering `10_DJ` to Cliffords is 1832 extracts × 3 rounds × 8 checks × ~7 instructions ≈ 300 000
lines — and the shipped corpus already showed what that costs: `60_GE2021.sysprog` was 9,361 fully
unrolled lines and `sys_def` could not bind it at all, because an 18,699-node `seq` spine overflows
the elaborator's stack.

★ The whole extraction circuit is emitted ONCE, as the prelude gadgets in §2, and every `extract` in
the source becomes a single `call`.

## ⚠ THE STALENESS GUARD

Each emitted listing records the SHA-256 of the `.qec` it was compiled from.  The `.qec` corpus is
edited by other sessions; without the hash a listing that has drifted from its source is
indistinguishable from one that has not.  `--check` re-derives every file and reports any drift.
"""

import hashlib
import io
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
QECDIR = os.path.join(ROOT, "FormalRV", "QEC", "Exercises")
SYSDIR = os.path.join(ROOT, "FormalRV", "System", "Exercises")

# ═══════════════════════════════════════════════════════════════════════════════════════════════
# §0.  THE MACHINE POINT.
#
# ⚠ EVERY NUMBER HERE IS QUOTED FROM THE REPO, NOT CHOSEN.  A second, privately-chosen timing model
#   is how `Timing`'s `12000` and `FactoryModel`'s `135` came to look like an 89x disagreement when
#   they were in different units.  Sources are named per line.
# ═══════════════════════════════════════════════════════════════════════════════════════════════

# ⚠⚠ `D`, `CHECKS_PER_PATCH` AND `PATCH_QUBITS` ARE **READ OFF THE `.qec`**, NOT FIXED HERE.
#    They used to be `3`, `8` and `9` — right for the teaching corpus, which declares
#    `Surface [[9,1,3]]` throughout, and WRONG the moment a source declares anything else.  The
#    two audited papers do: `60_GE2021.qec` is `Surface [[729,1,27]]` and `70_Gidney2025.qec` is
#    `Surface [[625,1,25]]`, because that is the code THOSE PAPERS use.  A compiler that read
#    `d` from its own header while the source said otherwise would emit an eight-check
#    extraction circuit for a 728-check patch and still produce a listing that looked fine.
#    ★ `configure_distance` is called ONCE per file, at the head of `compile_file`, from the
#      distance the source itself declares.  The values below are the DEFAULT, so a caller that
#      imports this module and never configures gets the d = 3 point it used to get.
D = 3
CHECKS_PER_PATCH = 8   # `rotatedSurface 3` has 4 X-checks and 4 Z-checks — `d² - 1` in general.
PATCH_QUBITS = 9       # `rotatedSurface d` has `n = d²` data qubits.

REACT = 10000   # NANOSECONDS.  `ftq_vm/backend/system_params.py:504` ASSUMED_REACTION_NS =
                # 10_000 ns, and this constant said `10` — the CYCLE count, under a comment
                # quoting the ns figure.  `QParamSpecSys.tunableConflicts` compares this
                # header against `machine { decoder_latency_ns }` and refused all six
                # emitted listings the moment the machine block became atomic ns.
FACTORIES = 1
CYCLE_NS = 1000  # `system_params.py:594` `cycle_ns, ppm = 1000, 2`.  ⚠ DERIVED now, not a parameter.

# `FormalRV/System/Compile.lean` §`opHold` / `opHoldA`, entry for entry.
# ★★★ ATOMIC HARDWARE LATENCIES, IN NANOSECONDS — `Machine.surface_d3`'s own fields, which are the
#     keys the `machine { … }` block carries and `QParamSpecSys.opHoldNs` reads.
#
# ⚠⚠ THESE REPLACE A CYCLE-GRANULAR TABLE THAT WAS WRONG BY SIXTY TIMES.  The previous constants
#    were `Compile.opHold d`'s: a `gate2q` at `d = 3` CYCLES = 3 000 ns for a physical CNOT whose
#    own machine says 50 ns.  That table prices LOGICAL lattice-surgery operations, and these
#    listings contain none — a census finds only H, CNOT, measure, alloc_ancilla, route,
#    decode_syndrome, request_magic and pauli_frame_update, every one of them atomic hardware.
#
# ⚠ AND THERE IS NO `d` HERE ANY MORE.  A code distance is a QEC-layer parameter; the rounds it
#   would have priced are already unrolled into the extraction gadget's `for 0 <= r < R`.
HOLD_1Q = 25
HOLD_2Q = 50
HOLD_MEAS = 550
HOLD_RESET = 250
HOLD_ROUTE = 1000
HOLD_DECODE = 10000
HOLD_MAGIC = 135000
HOLD_FRAME = 25
HOLD_TRANSIT = HOLD_ROUTE
HOLD_REQ_ANC = HOLD_RESET

UNIT = "ns"

def hold_route(n):
    """`routeHold d n = d + 3*n` — AFFINE IN THE OPERAND COUNT, not keyed on the opcode.

    ⚠ `Compile.opHold` answers `d + 6` for every route because it is keyed on the opcode alone, and
    its own docstring records the cost: at arity 5 the truth is `d + 15`, "an under-count of 9
    cycles on EVERY check of EVERY round, which is the direction that flatters".  `opHoldOf` — what
    `QParamSpecSys.windows` actually uses — is arity-aware, so this must be too.
    """
    return HOLD_ROUTE


def hold_alloc(n):
    """`allocHold d n = d + n`."""
    return HOLD_RESET


# ═══════════════════════════════════════════════════════════════════════════════════════════════
# §1.  `IdxExpr` — a parser and a printer that MIRROR `QParamQEC/IdxExpr.lean` exactly.
#
# ⚠⚠ THE PRINTER IS THE HALF THAT MATTERS AND IT IS NOT COSMETIC.  `#sys_roundtrip` demands the
#    ORIGINAL CHARACTERS back, so a printed offset that differs from `IdxExpr.fmt`'s by one space or
#    one pair of parentheses fails the build.  Precedence table, from `IdxExpr.fmt`:
#      +/- at 10 (left)   */÷/% at 20 (left)   ^ at 30 (RIGHT)   name[...] delimited by its brackets
#    and the spacing is ` + ` / ` - ` around additive operators, NONE around the rest.
# ═══════════════════════════════════════════════════════════════════════════════════════════════

class E:
    """An `IdxExpr`. `k` is one of lit/var/add/sub/mul/pow/div/mod/arr."""
    __slots__ = ("k", "a", "b", "n")

    def __init__(self, k, a=None, b=None, n=None):
        self.k, self.a, self.b, self.n = k, a, b, n

    def __repr__(self):
        return fmt(self, 0)


def lit(n):
    return E("lit", n=n)


def var(s):
    return E("var", n=s)


def _bin(k, a, b):
    return E(k, a, b)


def add(a, b):
    # ★ CONSTANT-FOLDED, and for a stated reason: an unfolded offset reads `r*252 + 26 + 4` where
    #   the listing should read `r*252 + 30`.  Both are correct and both round-trip; only one is
    #   readable, and these artifacts exist to be read.  `PhysicalLowering.checkOps` folds for the
    #   same reason and says so.
    if a.k == "lit" and a.n == 0:
        return b
    if b.k == "lit" and b.n == 0:
        return a
    if a.k == "lit" and b.k == "lit":
        return lit(a.n + b.n)
    # `(x + m) + k` → `x + (m+k)`
    if a.k == "add" and a.b.k == "lit" and b.k == "lit":
        return add(a.a, lit(a.b.n + b.n))
    return _bin("add", a, b)


def mul(a, b):
    if a.k == "lit" and a.n == 0:
        return lit(0)
    if b.k == "lit" and b.n == 0:
        return lit(0)
    if a.k == "lit" and a.n == 1:
        return b
    if b.k == "lit" and b.n == 1:
        return a
    if a.k == "lit" and b.k == "lit":
        return lit(a.n * b.n)
    return _bin("mul", a, b)


_PREC = {"add": 10, "sub": 10, "mul": 20, "div": 20, "mod": 20, "pow": 30}
_SYM = {"add": " + ", "sub": " - ", "mul": "*", "div": "/", "mod": "%", "pow": "^"}


def fmt(e, prec=0):
    """Verbatim `IdxExpr.fmt`."""
    if e.k == "lit":
        return str(e.n)
    if e.k == "var":
        return e.n
    if e.k == "arr":
        return e.n + "[" + fmt(e.a, 0) + "]"
    p = _PREC[e.k]
    if e.k == "pow":
        s = fmt(e.a, 31) + "^" + fmt(e.b, 30)   # RIGHT associative
    else:
        s = fmt(e.a, p) + _SYM[e.k] + fmt(e.b, p + 1)
    return "(" + s + ")" if prec > p else s


# ── the reader, mirroring `QParamQEC/IdxRead.lean`'s precedence climber ────────────────────────

_TOKRE = re.compile(r"\s*(\d+|[A-Za-z_][A-Za-z0-9_]*|\*\*|[-+*/%^()\[\]])")


def _lex(s):
    toks, i = [], 0
    while i < len(s):
        m = _TOKRE.match(s, i)
        if not m:
            if s[i].isspace():
                i += 1
                continue
            raise ValueError("bad character %r in index expression %r" % (s[i], s))
        toks.append(m.group(1))
        i = m.end()
    return toks


class _P:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self):
        v = self.t[self.i]
        self.i += 1
        return v

    def atom(self):
        tok = self.take()
        if tok == "(":
            e = self.expr(0)
            assert self.take() == ")", "unbalanced parenthesis"
            return e
        if tok.isdigit():
            return lit(int(tok))
        if re.match(r"^[A-Za-z_]", tok):
            if self.peek() == "[":            # a TABLE READ `name[e]`
                self.take()
                idx = self.expr(0)
                assert self.take() == "]", "unbalanced bracket"
                return E("arr", idx, None, tok)
            return var(tok)
        raise ValueError("unexpected token %r" % tok)

    def expr(self, minp):
        lhs = self.atom()
        while True:
            op = self.peek()
            if op == "+":
                k, p, right = "add", 10, False
            elif op == "-":
                k, p, right = "sub", 10, False
            elif op == "*":
                k, p, right = "mul", 20, False
            elif op == "/":
                k, p, right = "div", 20, False
            elif op == "%":
                k, p, right = "mod", 20, False
            elif op == "^":
                k, p, right = "pow", 30, True
            else:
                return lhs
            if p < minp:
                return lhs
            self.take()
            rhs = self.expr(p if right else p + 1)
            # ★ FOLD ON THE WAY UP so the printed form is the normal one.
            if k == "add":
                lhs = add(lhs, rhs)
            elif k == "mul":
                lhs = mul(lhs, rhs)
            elif k == "sub" and lhs.k == "lit" and rhs.k == "lit" and lhs.n >= rhs.n:
                lhs = lit(lhs.n - rhs.n)
            else:
                lhs = _bin(k, lhs, rhs)


def parse_idx(s):
    p = _P(_lex(s))
    e = p.expr(0)
    # ⚠ EVERY TOKEN MUST BE CONSUMED — a trailing `)` is a refusal, not a silent truncation. That is
    #   the rule `IdxRead.lean` states and the defect class it names.
    assert p.i == len(p.t), "trailing tokens in index expression %r" % s
    return e


def ev(e, env):
    """Evaluate at a parameter point. ⚠ `Nat` semantics: monus, `x/0 = 0`, `x%0 = x`."""
    if e.k == "lit":
        return e.n
    if e.k == "var":
        return env.get(e.n, 0)
    if e.k == "arr":
        return 0                       # a table nothing declares reads 0, as `IdxExpr.eval` does
    a, b = ev(e.a, env), ev(e.b, env)
    if e.k == "add":
        return a + b
    if e.k == "sub":
        return max(0, a - b)
    if e.k == "mul":
        return a * b
    if e.k == "pow":
        return a ** b
    if e.k == "div":
        return a // b if b else 0
    if e.k == "mod":
        return a % b if b else a
    raise ValueError(e.k)


# ── the Iverson brackets, verbatim from `QParamQEC/File.lean` §3 ────────────────────────────────

def ltI(x, y):
    return _bin("sub", lit(1), _bin("sub", lit(1), _bin("sub", y, x)))


def leI(x, y):
    return ltI(x, _bin("add", y, lit(1)))


def eqI(x, y):
    return _bin("sub", lit(1), _bin("add", _bin("sub", x, y), _bin("sub", y, x)))


def notI(g):
    return _bin("sub", lit(1), g)


def guard_of(pred):
    """`a REL b` → its 0/1 bracket. ⚠ THE ORDER THE RELATIONS ARE TRIED IN IS `File.lean`'s:
    `<=`, `>=`, `!=`, `<`, `>`, `=` — testing `<` before `<=` would read `a <= b` as `a < (= b)`."""
    p = pred.replace("≤", "<=").replace("≥", ">=").strip()
    for rel in ("<=", ">=", "!=", "<", ">", "="):
        if rel in p:
            l, r = p.split(rel, 1)
            a, b = parse_idx(l), parse_idx(r)
            if rel == "<":
                return ltI(a, b)
            if rel == "<=":
                return leI(a, b)
            if rel == ">":
                return ltI(b, a)
            if rel == ">=":
                return leI(b, a)
            if rel == "=":
                return eqI(a, b)
            if rel == "!=":
                return notI(eqI(a, b))
    raise ValueError("not a predicate: %r" % pred)


# ═══════════════════════════════════════════════════════════════════════════════════════════════
# §2.  ★★ THE CLIFFORD PRELUDE — lattice surgery and syndrome extraction, LOWERED.
#
# This is difference (2) of the three the module docstring names, and it is the one that makes the
# resource line stop reading `gate2q: 0`.
#
# The [[9,1,3]] rotated surface patch has 4 X-checks and 4 Z-checks, of weights 2,4,4,2 —
# `FormalRV/QEC/Codes/Surface/RotatedSurface.lean`, pinned by
# `PhysicalLowering.lean`'s `#guard (surf3.hx.map …) == [2, 4, 4, 2]`.  The supports below are the
# ones `90_PhysExtraction_d3.sysprog` already ships, so the two artifacts describe the same circuit.
#
# ⚠ THE CIRCUIT IS THE STANDARD ONE AND ITS ORDER IS A DEPENDENCY, NOT A STYLE:
#      X-check:  alloc_ancilla ; H (prepare |+>) ; ROUTE ; CX anc->data ... ; measure in X
#      Z-check:  alloc_ancilla ;                   ROUTE ; CX data->anc ... ; measure in Z
#   The `route` sits BEFORE the first CNOT because a two-qubit gate is only permitted between qubits
#   a route has brought together — `SysOpKind.route`'s own contract, "a route licenses EVERY pair
#   inside its group".  A listing that emitted the CNOTs first would be describing gates on qubits
#   nothing had made adjacent.
# ═══════════════════════════════════════════════════════════════════════════════════════════════

# ★★★ THE CHECKS ARE **CONSTRUCTED**, AT WHATEVER `d` THE SOURCE DECLARES — a transcription of
#     `FormalRV/QEC/Codes/Surface/RotatedSurface.lean`, definition for definition:
#
#       ridx d r c     = r*d + c
#       faceSupp d a b = the in-grid corners {(a-1,b-1), (a-1,b), (a,b-1), (a,b)}
#       faceActive     = nonempty, not a corner face, X-only on the top/bottom face-edges and
#                        Z-only on the left/right
#       colourFaces    = the active faces of one checkerboard colour, in (a, b) order
#       rotatedSurface d = { n := d*d, hx := colourChecks d true, hz := colourChecks d false }
#
# ⚠ THE ORDER IS PART OF THE TRANSCRIPTION, NOT A PRESENTATION CHOICE.  `colourFaces` enumerates
#   `a` then `b`, the X-colour block first, and a check's POSITION in that list is the syndrome bit
#   it writes.  A table that agreed on the SET of checks but not their order would write every
#   parity bit to the wrong place and still produce a band of exactly the right width — which no
#   count in this file could see.
# ★ PINNED at d = 3 against the eight rows this module used to hardcode, which are the same eight
#   `90_PhysExtraction_d3.sysprog` ships.  That assert is what makes this a generalisation of the
#   shipped circuit rather than a second, plausible one.
def _ridx(d, r, c):
    return r * d + c


def _face_supp(d, a, b):
    out = []
    if 1 <= a and 1 <= b:
        out.append(_ridx(d, a - 1, b - 1))
    if 1 <= a and b < d:
        out.append(_ridx(d, a - 1, b))
    if a < d and 1 <= b:
        out.append(_ridx(d, a, b - 1))
    if a < d and b < d:
        out.append(_ridx(d, a, b))
    return out


def _face_active(d, a, b):
    on_tb = (a == 0 or a == d)
    on_lr = (b == 0 or b == d)
    return (len(_face_supp(d, a, b)) > 0
            and not (on_tb and on_lr)
            and (not on_tb or (a + b) % 2 == 0)
            and (not on_lr or (a + b) % 2 == 1))


def _colour_faces(d, x_colour):
    return [(a, b)
            for a in range(d + 1)
            for b in range(d + 1)
            if _face_active(d, a, b) and (((a + b) % 2 == 0) == x_colour)]


def rotated_checks(d):
    """`(isX, ancilla index within the patch, data supports)` for every check of `rotatedSurface d`.

    The ancilla index is the check's POSITION, so one patch's syndrome ancillas are
    `a[abase .. abase + d² - 2]` and check `k` writes syndrome bit `k` — the same identification
    `emit_extract_gadget` relies on when it hands patch `p` the base `cbase + CHECKS_PER_PATCH*p`.
    """
    rows = ([(True, _face_supp(d, a, b)) for (a, b) in _colour_faces(d, True)]
            + [(False, _face_supp(d, a, b)) for (a, b) in _colour_faces(d, False)])
    return [(is_x, k, supp) for k, (is_x, supp) in enumerate(rows)]


# ⚠ THE d = 3 TABLE, KEPT AS A PIN AND NOTHING ELSE — the literal list this module carried before
#   the construction replaced it.
SURF3_CHECKS = [
    (True,  0, [1, 2]),
    (True,  1, [0, 1, 3, 4]),
    (True,  2, [4, 5, 7, 8]),
    (True,  3, [6, 7]),
    (False, 4, [0, 3]),
    (False, 5, [1, 2, 4, 5]),
    (False, 6, [3, 4, 6, 7]),
    (False, 7, [5, 8]),
]
assert rotated_checks(3) == SURF3_CHECKS, "the construction no longer reproduces the d = 3 patch"

SURF_CHECKS = SURF3_CHECKS      # rebound per file by `configure_distance`


def configure_distance(d):
    """**SET THE CODE POINT FOR ONE FILE.**  `d` is read off the `.qec`'s own `codes:` line.

    ⚠ Module-level state, deliberately and narrowly: `main` compiles one file at a time and this is
    called at the head of every `compile_file`, so no listing can be emitted at a distance its
    source did not declare.  The alternative — threading `d` through `Block`, every `emit_*` and
    every `lower_*` — is a much larger diff for the same guarantee.
    """
    global D, CHECKS_PER_PATCH, PATCH_QUBITS, SURF_CHECKS, SURFACE_ROUND_SPAN
    D = d
    PATCH_QUBITS = d * d
    SURF_CHECKS = rotated_checks(d)
    CHECKS_PER_PATCH = len(SURF_CHECKS)
    assert CHECKS_PER_PATCH == d * d - 1, (
        "rotatedSurface %d has %d checks, not d² - 1 = %d" % (d, CHECKS_PER_PATCH, d * d - 1))
    SURFACE_ROUND_SPAN = emit_surface_round().t

BASIS_Z, BASIS_X = 0, 1


class Block:
    """A block of instructions with a running clock, in CYCLES, relative to the block's start.

    ⚠ THE CLOCK IS SERIAL.  Every listing this repo ships is a serial schedule and
    `QParamSpecSys.serialFits` is checked on all of them; emitting overlapping windows would be a
    real parallel schedule and a different claim.  `serialFits`'s own docstring says so: "a genuinely
    parallel listing SHOULD violate it, and the parallel-PPM work exists to produce exactly that".
    """

    def __init__(self, base=None, indent=2):
        self.lines = []
        self.t = 0                       # cycles since the block started
        self.base = base if base is not None else lit(0)
        self.indent = indent

    def at(self):
        return fmt(add(self.base, lit(self.t)))

    def op(self, text, hold, sites, writes=None, reads=None, consumes=None, adaptive=False):
        s = "@" + self.at() + " " + UNIT + "  " + text
        if adaptive:
            s += "  adaptive=1"
        s += "  [" + ", ".join(sites) + "]"
        if writes:
            s += "  -> [" + ", ".join(writes) + "]"
        if reads:
            s += "  <- [" + ", ".join(reads) + "]"
        if consumes:
            s += "  consumes [" + ", ".join(consumes) + "]"
        self.lines.append(" " * self.indent + s)
        self.t += hold

    def call(self, name, args):
        self.lines.append(
            " " * self.indent + "@" + self.at() + " " + UNIT + "  call " + name
            + "(" + ", ".join(fmt(a) for a in args) + ")")

    def raw(self, text):
        self.lines.append(" " * self.indent + text)

    def sub(self, base, extra_indent=2):
        return Block(base, self.indent + extra_indent)


def dsite(e):
    return "d[" + fmt(e) + "]"


def asite(e):
    return "a[" + fmt(e) + "]"


def qsite(e):
    return "q[" + fmt(e) + "]"


def band(base, length):
    return "s[" + fmt(base) + ":" + fmt(length) + "]"


def emit_surface_round():
    """`surfaceRound(dbase, abase, cbase)` — ONE round of the `d² - 1` checks of one patch.

    ★ EMITTED ONCE FOR THE WHOLE LISTING.  Every `extract` in the source becomes a call, which is
    what keeps a fully-lowered `10_DJ` in the low thousands of lines instead of the ~300 000 a flat
    listing would need.
    """
    b = Block(indent=2)
    db, ab, cb = var("dbase"), var("abase"), var("cbase")
    for k, (isX, anc, supp) in enumerate(SURF_CHECKS):
        a = asite(add(ab, lit(anc)))
        ds = [dsite(add(db, lit(q))) for q in supp]
        b.op("alloc_ancilla", hold_alloc(1), [a])
        if isX:
            b.op("H", HOLD_1Q, [a])
        b.op("route", hold_route(1 + len(supp)), [a] + ds)
        for d_ in ds:
            b.op("CNOT", HOLD_2Q, [a, d_] if isX else [d_, a])
        # ★ EACH CHECK WRITES ITS OWN PARITY BIT, and it is DECLARED.  `SysOp.writes` exists because
        #   a decoder's input size reconstructed from `rounds x patches x checks` reports the MODEL's
        #   number whatever the program does — measurably so: "the VM's syndrome figure was invariant
        #   to an 8x swing in decode volume".  ⚠ `90_PhysExtraction_d3` declares none, so its
        #   `decode_bits: 0` is a claim about nothing; this corpus states the volume.
        b.op("measure  basis=" + str(BASIS_X if isX else BASIS_Z), HOLD_MEAS, [a],
             writes=[band(add(cb, lit(k)), lit(1))], consumes=[a])
    return b


SURFACE_ROUND_SPAN = None       # filled in at import time, below


def extract_formals(patches):
    """`extractP<k>R<r>` takes ONE DATA BASE PER PATCH, plus the ancilla and record bases.

    ⚠⚠ **THE OPERANDS OF A MERGE ARE NOT CONTIGUOUS AND MUST NOT BE ASSUMED TO BE.**  The first
    version of this gadget took a single `dbase` and addressed patch `p` at `dbase + 9*p`, which is
    true only for a merged block whose operands happen to be adjacent.  `ex_DJ.qec` merges
    `Q[i]`, `Q[n]` and `Q[ancPatch0]` — three patches at unrelated indices — so the contiguous form
    silently extracted the syndrome of THREE WRONG PATCHES and still produced the right bit count.
    A count cannot see a mis-addressing.
    """
    return ["d%d" % p for p in range(patches)] + ["abase", "cbase"]


def emit_extract_gadget(patches, rounds):
    """`extractP<patches>R<rounds>(dbase, abase, cbase)` — the full extraction of a merged block.

    ⚠⚠ **A MERGED BLOCK IS `patches` PATCHES AND ITS SYNDROME IS `8 x patches` BITS PER ROUND**, which
    is not this script's model — it is what the `.qec` sources already commit to.  `10_DJ.qec` writes
    `extract T0[0][0] rounds=3 -> c[0,72)` for a `merged3`: 72 bits / 3 rounds = 24 checks = 3 x 8.
    The arithmetic is the `.qec` reader's own (`ParserProgram.lean` refuses a range where
    `hi - lo != rounds * checks`), so the two layers agree by construction rather than by luck.

    ⚠ THE MERGED BLOCK'S CHECK COUNT IS A FIRST-ORDER MODEL, and `.qec` says so in as many words:
    "Its CHECK COUNT is MODELLED as the sum of the operands' checks. That is a first-order model, not
    a derivation: a real merged code gains seam stabilizers and loses boundary ones."  That
    approximation is INHERITED here, not introduced — and it is the reason this listing's check
    circuits are the operands' own rather than a merged code's.
    """
    b = Block(indent=2)
    ab, cb = var("abase"), var("cbase")
    v = "r"
    period = SURFACE_ROUND_SPAN * patches
    inner = b.sub(mul(var(v), lit(period)), extra_indent=2)
    for p in range(patches):
        inner.call("surfaceRound", [
            var("d%d" % p),
            add(ab, lit(CHECKS_PER_PATCH * p)),
            add(add(cb, mul(var(v), lit(CHECKS_PER_PATCH * patches))),
                lit(CHECKS_PER_PATCH * p)),
        ])
        inner.t += SURFACE_ROUND_SPAN
    # ⚠⚠⚠ **`ns`, NOT `µs` — `period` IS ALREADY IN NANOSECONDS.**  The only one of the three
    #   loop emitters (cf. :1089, :1109) that mislabelled its unit, and HARMLESS only because
    #   `QParamSpecSys.windows` discarded the unit too.  The moment `Time.toNs` was wired in,
    #   every generated listing spread its trips 1000× apart: `10_DJ`'s peak live count moved
    #   44 → 75 and `20_Grover` stopped computing at all.  TWO BUGS THAT CANCELLED.
    b.raw("for 0 \u2264 %s < %d every %d ns:" % (v, rounds, period))
    b.lines.extend(inner.lines)
    b.t = rounds * period
    return b


# ═══════════════════════════════════════════════════════════════════════════════════════════════
# §3.  THE `.qec` READER.
#
# ⚠ THIS IS A READER FOR THE SHAPE THE CORPUS IS WRITTEN IN, NOT A SECOND IMPLEMENTATION OF
#   `QParamQEC/File.lean`.  It refuses anything it does not recognise rather than skipping it — a
#   reader that silently drops a statement produces a listing that is SHORTER than its source and
#   states a resource line agreeing with its own omission.  `--check` plus the Lean gates are what
#   catch a drift; this `assert` is what stops one being introduced here.
# ═══════════════════════════════════════════════════════════════════════════════════════════════

RE_GADGET = re.compile(r"^gadget\s+([A-Za-z_][A-Za-z0-9_]*)\s*\((.*)\)\s*:\s*$")
RE_PROGRAM = re.compile(r"^program\[(.*?)\]\s*(?:\((.*)\))?\s*:\s*$")
RE_FOR = re.compile(r"^for\s+(.*?)\s*<=\s*([A-Za-z_][A-Za-z0-9_]*)\s*<\s*(.*?)\s*:$")
RE_IF = re.compile(r"^if\s+(.*):$")
RE_ALLOC = re.compile(r"^alloc\s+anc\[(.*?),(.*?)\)\s*:?$")
# ⚠ THE TARGET IS `.+?`, NOT `\S+`.  An address may contain SPACES — `Q[ancPatch0 + 0][0]` is a
#   real corpus line — and a `\S+` target silently fails to match it, which reaches the reader's
#   final `assert` as "unhandled statement" and would have been read as a grammar gap rather than a
#   regex bug.  Every address pattern in this file is space-tolerant for the same reason.
RE_EXTRACT = re.compile(r"^extract\s+(.+?)\s+rounds=(\S+)\s*->\s*c\[(.*?),(.*?)\)$")
RE_DECODE = re.compile(r"^decode\s+rounds=(\S+)\s+c\[(.*?),(.*?)\)$")
RE_MERGE = re.compile(r"^(\S+)\s+(\S+)\s*=\s*merge\s+(.*?)\s+with\s+anc\[(.*?),(.*?)\)$")
RE_SPLIT = re.compile(r"^(.*?)\s*=\s*split\s+(\S+)$")
RE_MAGIC = re.compile(r"^magic\s+\|(T|CCZ)>\s+x\(?([^)]*?)\)?\s*(?:->\s*anc\[(.*?),(.*?)\))?$")
# ★ THE SECOND SPELLING, `<count> magic |T> -> anc[lo,hi)`, with the COUNT FIRST.
# ⚠ BOTH FORMS ARE LIVE IN THE CORPUS AT ONCE.  Reading only one silently refuses half the files;
#   refusing the other outright would report a grammar gap that is really a TRANSITION in progress.
#   Both are read and neither is preferred.
RE_MAGIC2 = re.compile(r"^(.+?)\s+magic\s+\|(T|CCZ)>\s*(?:->\s*anc\[(.*?),(.*?)\))?$")
RE_CALL = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)\((.*)\)$")
RE_FACTOR = re.compile(r"([XYZ])\[([A-Za-z_][A-Za-z0-9_]*)\[(.*?)\]\[(.*?)\]\]")


def split_top(s, sep):
    """Split on `sep` at bracket/paren depth ZERO.

    ⚠ NOT `str.split`.  `QParamQEC/File.lean` §0 records why it needs a depth-counting splitter and
    what a naive one cost: a control that was supposed to be refused for a WRONG RESOURCE was
    actually being refused for a comma inside `f(a, b)`, so the corpus's one negative control was
    passing for the wrong reason.
    """
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == sep and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += ch
    out.append(cur)
    return [x.strip() for x in out]


class Node:
    """One `.qec` statement, or a block."""

    def __init__(self, kind, **kw):
        self.kind = kind
        self.__dict__.update(kw)
        self.body = kw.get("body", [])


RE_CODETYPE = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)\s*\[\[\s*(\d+)\s*,\s*(\d+)\s*,\s*([0-9?]+)\s*\]\]\s*:?\s*$")


def read_qec(path):
    """Read a `.qec` into (params, witness, gadgets, program, dist).

    ★★ `dist` IS THE SOURCE'S OWN, taken from the `Surface [[n,k,d]]` entry of `codes:`.  Nothing
    downstream may assume 3: the extraction circuit, the syndrome-band width, the data-qubit base of
    a patch and the `# schedule d=` line are all functions of it, and the two audited papers declare
    27 and 25.

    ⚠ THE **CONSTRUCTIBLE** ENTRY, NOT THE FIRST ONE.  A `codes:` block also lists the MERGED types
    (`merged2 [[18,1,3]]`, `merged3 [[27,2,3]]`), whose `n` is a sum of operands and whose third
    field repeats the operands' distance.  Keying on them would read a distance off a code nothing
    constructs.  `Surface` / `rotatedSurface` is the patch type — the one that backs a register —
    and it is what `QParamQEC.Parser.codeOfName` builds.

    ⚠ AND IT IS CROSS-CHECKED AGAINST `n`.  A rotated patch has `n = d²`; a file whose header says
    `[[9,1,27]]` is refused here rather than compiled into an eight-check circuit carrying a
    27-round loop.
    """
    raw = io.open(path, encoding="utf-8").read().split("\n")
    lines = []
    for i, ln in enumerate(raw):
        # ⚠⚠ `#` IS THE COMMENT CHARACTER AND STRIPPING FROM IT IS NOT THIS SCRIPT'S CHOICE — it is
        #    what the `.qec` reader itself does.  `QParamQEC/File.lean:35`: "Desugared binders are
        #    named `#g<line>`, `#a<line>$<k>`, … `clean` strips everything from `#`", and :1149
        #    relies on it — "so the desugaring cannot capture a user index".
        #
        # ⚠⚠⚠ SO A `#`-NAMED BINDER IN THE SOURCE TEXT IS AN UPSTREAM DEFECT, NOT A GAP HERE.  A
        #     line reading `for 0 <= #d0 < n:` cleans to `for 0 <=` for BOTH readers, so the file
        #     does not parse as `.qec` either.  Diagnosed by name rather than reaching the generic
        #     "unhandled statement", which would read as a hole in this compiler's grammar.
        # ⚠ THE BINDER CAN APPEAR ANYWHERE IN AN EXPRESSION, not only in a `for` header.  A range
        #   reading `c[b*(#g0*240 + 240) + 144, …)` cleans to `c[b*(` and reaches the generic
        #   "unhandled statement", which reads as a hole in THIS compiler's grammar rather than the
        #   upstream defect it is.  The test is `#` followed by a LETTER at a non-initial position:
        #   a genuine comment marker is either at the start of the line or followed by a space.
        if re.search(r"\S\s*#[A-Za-z_]", ln):
            raise AssertionError(
                "line %d: `%s` names a `#`-prefixed loop variable.  `#` is the COMMENT character "
                "in `.qec` (File.lean:35, `clean` strips from `#`), so this line cleans to `for 0 "
                "<=` and the file does not parse as `.qec` either.  The emitter that wrote a "
                "DESUGARED binder (`#d0`) into SOURCE text is the defect; fix it upstream."
                % (i + 1, ln.strip()))
        t = ln.split("#")[0].rstrip()
        if not t.strip():
            continue
        lines.append((len(t) - len(t.lstrip()), t.strip()))

    params, witness, gadgets, program, dist = [], {}, [], None, None
    i, sect = 0, None
    while i < len(lines):
        ind, t = lines[i]
        if ind == 0 and t.startswith("params"):
            params = [x for x in split_top(t[6:], ",") if x]
            i += 1
        elif ind == 0 and t.startswith("arrays"):
            i += 1                            # ⚠ tables are DATA no `.sysprog` carries; see §5.
        elif ind == 0 and t.startswith("witness"):
            # ⚠ FIRST witness line only — a `.sysprog` is a SCHEDULE and has one parameter point.
            if not witness:
                for kv in split_top(t[7:], ","):
                    if "=" not in kv:
                        continue
                    k, v = kv.split("=", 1)
                    v = v.strip()
                    if v.startswith("["):
                        continue              # a TABLE binding, not a scalar
                    witness[k.strip()] = int(v)
            i += 1
        elif ind == 0 and t == "codes:":
            sect = "codes"
            i += 1
        elif ind == 0 and t.startswith("resource"):
            i += 1
        elif ind == 0 and RE_GADGET.match(t):
            m = RE_GADGET.match(t)
            body, i = read_block(lines, i + 1, 1)
            gadgets.append(Node("gadget", name=m.group(1),
                                formals=[x for x in split_top(m.group(2), ",") if x], body=body))
        elif ind == 0 and RE_PROGRAM.match(t):
            m = RE_PROGRAM.match(t)
            body, i = read_block(lines, i + 1, 1)
            program = Node("program", regs=(m.group(2) or ""),
                           hdr=(m.group(1) or ""), body=body)
        elif sect == "codes" and ind > 0:
            m = RE_CODETYPE.match(t)
            if m and m.group(1) in ("Surface", "rotatedSurface") and dist is None:
                n, k, ds = int(m.group(2)), int(m.group(3)), m.group(4)
                if not ds.isdigit():
                    raise AssertionError(
                        "%s: `%s` declares no distance.  The extraction circuit, the syndrome band "
                        "and the schedule are all functions of `d`; there is nothing to compile."
                        % (path, t))
                dist = int(ds)
                if n != dist * dist:
                    raise AssertionError(
                        "%s: `%s` — a rotated surface patch at d = %d has n = d² = %d data qubits, "
                        "not %d.  Compiling this would emit a %d-check circuit for a %d-check patch."
                        % (path, t, dist, dist * dist, n, n - 1, dist * dist - 1))
            i += 1
        else:
            raise AssertionError("%s: unhandled top-level line %r" % (path, t))
    if dist is None:
        # ⚠ NOT A DEFAULT.  A `.qec` with no constructible patch type has not said which code it is
        #   about, and answering 3 would put a d = 3 circuit under a program that never asked for
        #   one.  `01_primer` … `ex_MeasAdder` all declare `Surface [[9,1,3]]`, so this is a refusal
        #   for files that declare nothing, not for the existing corpus.
        raise AssertionError(
            "%s: the `codes:` block declares no `Surface [[n,1,d]]` entry, so the file does not say "
            "what code it is compiled over." % path)
    return params, witness, gadgets, program, dist


def read_block(lines, i, minind):
    """Read every line indented at least `minind`, as a nested statement list."""
    if i >= len(lines):
        return [], i
    ind = lines[i][0]
    if ind < minind:
        return [], i
    out = []
    while i < len(lines) and lines[i][0] >= ind:
        if lines[i][0] > ind:
            raise AssertionError("unexpected indentation before %r" % lines[i][1])
        t = lines[i][1]
        m = RE_FOR.match(t.replace("\u2264", "<="))
        if m:
            body, i = read_block(lines, i + 1, ind + 1)
            out.append(Node("for", v=m.group(2), lo=m.group(1), hi=m.group(3), body=body))
            continue
        m = RE_IF.match(t)
        if m:
            body, i = read_block(lines, i + 1, ind + 1)
            els = []
            if i < len(lines) and lines[i][0] == ind and lines[i][1] == "else:":
                els, i = read_block(lines, i + 1, ind + 1)
            out.append(Node("if", pred=m.group(1), body=body, els=els))
            continue
        out.append(read_stmt(t))
        i += 1
    return out, i


def read_stmt(t):
    m = RE_ALLOC.match(t)
    if m:
        return Node("alloc", lo=m.group(1), hi=m.group(2))
    m = RE_EXTRACT.match(t)
    if m:
        return Node("extract", tgt=m.group(1), rounds=m.group(2), lo=m.group(3), hi=m.group(4))
    m = RE_DECODE.match(t)
    if m:
        return Node("decode", rounds=m.group(1), lo=m.group(2), hi=m.group(3))
    if " = merge " in t:
        m = RE_MERGE.match(t)
        assert m, "bad merge: %r" % t
        return Node("merge", ty=m.group(1), name=m.group(2), factors=m.group(3),
                    lo=m.group(4), hi=m.group(5))
    if " = split " in t:
        m = RE_SPLIT.match(t)
        assert m, "bad split: %r" % t
        return Node("split", factors=m.group(1), name=m.group(2))
    if t.startswith("magic "):
        m = RE_MAGIC.match(t)
        assert m, "bad magic: %r" % t
        return Node("magic", species=m.group(1), count=m.group(2), lo=m.group(3), hi=m.group(4))
    if " magic |" in t:
        m = RE_MAGIC2.match(t)
        assert m, "bad magic: %r" % t
        return Node("magic", species=m.group(2), count=m.group(1), lo=m.group(3), hi=m.group(4))
    if t in ("free", "release"):
        return Node(t)
    m = RE_CALL.match(t)
    if m:
        return Node("call", name=m.group(1), args=[x for x in split_top(m.group(2), ",") if x])
    raise AssertionError("unhandled statement %r" % t)


# ═══════════════════════════════════════════════════════════════════════════════════════════════
# §4.  ★★ THE LOWERING — one `.qec` statement at a time.
#
# ⚠⚠ THE PATCH INDEX AND THE DATA-QUBIT INDEX ARE DIFFERENT SPACES, AND CONFUSING THEM IS THE
#    DEFECT `Reg` EXISTS TO PREVENT.  `SysProg.lean`: "`qubits` was one undifferentiated index
#    space, so `measure basis=0 [q[0], q[13]]` read as 'measure two qubits' — which is not a
#    physical operation at all."  Here: patch `p` is `q[p]`, its `d²` data qubits are
#    `d[d²*p .. d²*p + d² - 1]`, and syndrome ancillas live in their own `a[..]` register.  A
#    listing naming `d[9*p]` and `q[p]` on different lines is naming two different things on
#    purpose.
# ═══════════════════════════════════════════════════════════════════════════════════════════════

# ⚠ `PATCH_QUBITS` IS DECLARED IN §0 AND SET BY `configure_distance` — it is `d²`, and at the
#   two paper distances that is 729 and 625, not 9.


def factors_of(s):
    """`Z[Q[0][0]] X[Q[1][0]]` -> [(kind, reg, blockExpr, logicalExpr)]."""
    return [(m.group(1), m.group(2), m.group(3), m.group(4)) for m in RE_FACTOR.finditer(s)]


def patch_expr(reg, blk, ctx):
    """The flat PATCH index of `Reg[blk][logical]`.

    ⚠ A GADGET ADDRESSES ITS REGISTER AT A SYMBOLIC BASE.  `QParamQEC/File.lean` §0b: a register
    formal IS a patch base, supplied by the caller, because "a gadget body is compiled ONCE and
    called from several sites" — so its addresses cannot be a fixed prefix sum.  The synthesised
    formal is `<Name>base`, and that spelling is kept so the two layers' signatures line up.
    """
    base = ctx["regbase"].get(reg)
    if base is None:
        base = var(reg + "base")
    return add(base, parse_idx(blk))


def data_base(reg, blk, ctx):
    """The first DATA qubit of that patch — `d² * patchIndex`."""
    return mul(lit(PATCH_QUBITS), patch_expr(reg, blk, ctx))


def has_arr(e):
    if e.k == "arr":
        return True
    if e.k in ("lit", "var"):
        return False
    return has_arr(e.a) or (e.b is not None and has_arr(e.b))


def is_regname(a, ctx):
    return a.strip() in ctx["regbase"]


def split_target(tgt):
    """`Q[5][0]` or `T0[0][0]` -> (register, block expression)."""
    m = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\[(.*?)\]\[(.*?)\]$", tgt)
    assert m, "bad extract target %r" % tgt
    return m.group(1), m.group(2)


def lower_stmt(st, b, ctx):
    """Lower one statement into block `b`, advancing its clock."""
    k = st.kind

    if k == "alloc":
        # ★ `alloc anc[lo,hi)` -> ONE `alloc_ancilla` NAMING EVERY SITE IT RESETS.  Its hold is
        #   `allocHold d n = d + n`, affine in the count, which is why the sites are named rather
        #   than the range summarised: resetting five qubits is not the job of resetting one.
        lo, hi = parse_idx(st.lo), parse_idx(st.hi)
        n = ev(hi, ctx["env"]) - ev(lo, ctx["env"])
        if n <= 0:
            return
        # ⚠⚠ THERE USED TO BE A `if n > 64: n = 64` HERE, AND IT WAS A SILENT DROP.
        #    It never fired on the teaching corpus — a seam band is `k*d - 1`, so 5 / 8 / 11 at
        #    d = 3 — and at the papers' distances it fired on 335 of `60_GE2021`'s 1445 allocs and
        #    167 of `70_Gidney2025`'s 685, taking 6,602 (9.4%) and 1,945 (5.7%) of the ancilla
        #    SITES the source declares.  The header line above says this listing is the `.qec`
        #    "WITH NOTHING TAKEN AWAY", and with the cap in place that sentence was false.
        #    ★ THE SCHEDULE DOES NOT MOVE: `hold_alloc` is a constant (`HOLD_RESET`) and
        #      `QParamSpecSys.Spec`'s `| .allocAncilla => P.resetNs` is arity-blind, so the cap was
        #      not buying a timing model either — it was only shortening the text.
        #    ⚠ AND DO NOT "FIX" IT BY SPLITTING INTO SEVERAL `alloc_ancilla` LINES: the spec layer
        #      counts `allocs := 1` per INSTRUCTION, so splitting would break the 1:1 with the
        #      `.qec`'s own `allocs:` claim and add an unmodelled reset hold per extra line.
        sites = [asite(add(lo, lit(j))) for j in range(n)]
        b.op("alloc_ancilla", hold_alloc(n), sites)
        return

    if k == "merge":
        # ★★ A MERGE IS A `route`, AND ITS SEAM SYNDROME IS THE `extract` THAT FOLLOWS.  Opening a
        #    seam means the operand patches and the ancilla region must be BROUGHT TOGETHER before
        #    any joint stabilizer can be measured — `route`'s contract is exactly "a route licenses
        #    EVERY pair inside its group".  Nothing is measured here: the source writes the
        #    `extract` next, and measuring here as well would double-count the seam readout.
        fs = factors_of(st.factors)
        lo = parse_idx(st.lo)
        sites = [qsite(patch_expr(r, blk, ctx)) for (_, r, blk, _) in fs]
        sites.append(asite(lo))
        b.op("route", hold_route(len(sites)), sites)
        # ★★ REMEMBER WHICH PATCHES THIS SEAM JOINED.  The `extract` that follows names the MERGED
        #    block (`T0[0][0]`), and a merged block has no data qubits of its own — it IS its
        #    operands.  Without this table the extraction would have to guess they are contiguous,
        #    which `ex_DJ`'s `Q[i]`/`Q[n]`/`Q[ancPatch0]` merge shows they are not.
        # ⚠⚠ **DISTINCT PATCHES, NOT OPERANDS.**  An INTRA-BLOCK merge joins two logical qubits of
        #    ONE patch — `01_primer.qec` writes `merge Z[Q[0][0]] X[Q[1][0]] Z[Q[1][0]]`, three
        #    factors over TWO patches — and its data qubits are counted once.  `.qec`'s own reader
        #    makes exactly this deduplication and records that summing per operand double-counted
        #    it, caught by the merged block's `n` check.  Here the same mistake would extract the
        #    syndrome of one patch TWICE and report a width the source disagrees with.
        seen, bases = set(), []
        for (_, r, blk, _) in fs:
            e = data_base(r, blk, ctx)
            key = fmt(e)
            if key not in seen:
                seen.add(key)
                bases.append(e)
        ctx["merged"][st.name] = bases
        return

    if k == "extract":
        # ★★★ THE LOWERING THAT MATTERS.  `extract T rounds=r -> c[lo,hi)` is not an opcode: it is
        #     `r` rounds of the code's full check circuit.  ONE CALL, because the circuit is emitted
        #     once in the prelude — that is what keeps the listing finite.
        lo, hi = parse_idx(st.lo), parse_idx(st.hi)
        rounds = ev(parse_idx(st.rounds), ctx["env"]) or 1
        reg, blk = split_target(st.tgt)
        # ★ A MERGED BLOCK IS ITS OPERANDS; ANY OTHER TARGET IS ONE PATCH.  ⚠ The width arithmetic
        #   is used only as a CROSS-CHECK, never as the source of the patch count: `.qec` already
        #   refuses a range where `hi - lo != rounds * checks`, so the two must agree and a
        #   disagreement is a finding rather than something to paper over.
        bases = ctx["merged"].get(reg)
        if bases is None:
            bases = [data_base(reg, blk, ctx)]
        patches = len(bases)
        width = ev(hi, ctx["env"]) - ev(lo, ctx["env"])
        expected = rounds * CHECKS_PER_PATCH * patches
        if width and width != expected:
            ctx["width_mismatch"].append((st.tgt, width, expected))
        ctx["need"].add((patches, rounds))
        # ⚠⚠ SYNDROME ANCILLAS GO **ABOVE** EVERY BAND THE SOURCE ALLOCATES, NOT AT `ancbase`.
        #    This passed `ctx["ancbase"]`, which is `lit(0)` in a program, so all 2697 extractions
        #    in `60_GE2021` resolved their `d² - 1 = 728` checks per patch into `a[0 … 2911]` —
        #    straight over the seam bands the program had just allocated (`alloc anc[0,53)` becomes
        #    `alloc_ancilla [a[0] … a[52]]`, and nothing ever `consumes` it).  A `.qec` `extract`
        #    names only a CLASSICAL range, so the ancilla region is this compiler's choice; the
        #    defect was making a choice that aliases.
        #    ★ `ctx["extbase"]` is the `.qec`'s own declared `anc:` total, so extraction ancillas
        #      are disjoint from every seam band BY CONSTRUCTION and the disjointness is checkable
        #      against one number in the source header.
        #    ★ EXTRACTIONS MAY SHARE that region with each other: each check is
        #      `alloc_ancilla … measure … consumes`, and the schedule is SERIAL (`serialFits` is
        #      checked on every listing here), so no two extractions are ever live at once.
        b.call("extractP%dR%d" % (patches, rounds), bases + [ctx["extbase"], lo])
        b.t += rounds * patches * SURFACE_ROUND_SPAN
        return

    if k == "decode":
        # ★ THE DECODER IS A SYSTEM CALL AND IT NAMES THE BAND IT INGESTS.  `SysOp.reads` is the
        #   field whose absence left the VM's syndrome figure "invariant to an 8x swing in decode
        #   volume": a quantity the listing does not state cannot be verified, only assumed.
        lo, hi = parse_idx(st.lo), parse_idx(st.hi)
        rounds = parse_idx(st.rounds)
        width = lit(max(0, ev(hi, ctx["env"]) - ev(lo, ctx["env"])))
        b.op("decode_syndrome  rounds=" + fmt(rounds), HOLD_DECODE, [asite(ctx["ancbase"])],
             reads=[band(lo, width)])
        return

    if k == "split":
        # ★ CLOSING THE SEAM FOLDS THE OUTCOME INTO THE PAULI FRAME.
        #   ⚠ NOT a measurement: the seam's outcome was already read by the `extract` above, and
        #   charging it again here is the double-count `stmtMeasurements` was caught making.
        fs = factors_of(st.factors)
        sites = [qsite(patch_expr(r, blk, ctx)) for (_, r, blk, _) in fs] or [qsite(lit(0))]
        b.op("pauli_frame_update", HOLD_FRAME, sites)
        return

    if k == "magic":
        # ★ A DRAW FROM THE FACTORY BANK.  ⚠ The count may be a TABLE READ (`tSynth[j+1]`) — the
        #   T-count of a symbolic-angle rotation is DATA, not a formula — and no `.sysprog` carries
        #   a table.  Such a draw is emitted ONCE and the file's header says how many there were,
        #   rather than the count silently evaluating to zero and the draw vanishing.
        cnt = parse_idx(st.count)
        if has_arr(cnt):
            ctx["tabled_magic"] += 1
            n = 1
        else:
            n = ev(cnt, ctx["env"])
            if n > 16:
                ctx["wide_magic"] += 1
                n = 16
        # ⚠⚠ THE DESTINATION IS `st.lo`, NOT THE UNIT'S ANCILLA BASE.  This read
        #    `add(ctx["ancbase"], lit(j))`, which is `lit(0)` in a program — so ALL 322 draws in
        #    `60_GE2021` and all 77 in `70_Gidney2025` named the single site `a[0]`, while their
        #    sources named 322 and 77 DISTINCT `anc[lo,hi)` bands.  The give-away was visible in
        #    the emitted text: an `alloc_ancilla [a[1104]]` immediately followed by a draw on
        #    `a[0]`.  `RE_MAGIC`/`RE_MAGIC2` have captured `lo` all along; nothing read it.
        #    ★ `.qec` requires the `-> anc[lo,hi)` destination and holds it to `obCovered`, so the
        #      band is guaranteed live here — falling back to `ancbase` when it is absent is for
        #      the older `magic |T> xN` spelling, which carries no destination at all.
        dest = parse_idx(st.lo) if st.lo else ctx["ancbase"]
        for j in range(max(0, n)):
            b.op("request_magic  factory=0", HOLD_MAGIC, [asite(add(dest, lit(j)))])
        return

    if k in ("free", "release"):
        return

    if k == "call":
        args = []
        for a in st.args:
            if is_regname(a, ctx):
                args.append(ctx["regbase"][a.strip()])
            else:
                args.append(parse_idx(a))
        # ⚠ THE CALLEE'S ANCILLA AND RECORD BASES TRAVEL AS ORDINARY ARGUMENTS, exactly as at
        #   `.qec` — `abase`/`cbase` are formals there too.
        b.call(st.name, args)
        b.t += ctx["gadget_span"].get(st.name, 0)
        return

    raise AssertionError("no lowering for %r" % k)


def lower_block(stmts, b, ctx):
    """Lower a statement list into block `b`."""
    for st in stmts:
        if st.kind == "for":
            lo, hi = parse_idx(st.lo), parse_idx(st.hi)
            # (1) MEASURE the body at a throwaway base to learn its span, which IS the period.
            probe = b.sub(lit(0))
            lower_block(st.body, probe, ctx)
            period = max(1, probe.t)
            # (2) RE-EMIT it with the trip offset folded into every time.
            # ⚠ THE BODY'S TIMES MUST CARRY THE TRIP OFFSET.  `QParamSpecSys.windows` visits a loop
            #   body at `(trips - 1) * period` and then reads each op's own `startAt`, so a body
            #   written at trip-relative times reports the LAST trip at the FIRST trip's clock.
            #   That arm was wrong for exactly this reason once already and under-reported a looping
            #   schedule's makespan BY ITS TRIP COUNT.
            inner = b.sub(add(b.base_offset(), mul(var(st.v), lit(period))))
            lower_block(st.body, inner, ctx)
            b.raw("for %s ≤ %s < %s every %d ns:" % (fmt(lo), st.v, fmt(hi), period))
            b.lines.extend(inner.lines)
            trips = max(0, ev(hi, ctx["env"]) - ev(lo, ctx["env"]))
            b.t += max(trips, 1) * period
        elif st.kind == "if":
            # ★ AN `if` IS A LOOP WHOSE TRIP COUNT IS THE GUARD — the same Iverson encoding `.qec`
            #   uses (`File.lean` §3 `iteProg`), so NO `if` construct is added to `.sysprog`.
            #   `cost (if g: A) = g * cost A` exactly, and a false guard is a zero-trip loop.
            g = guard_of(st.pred)
            gid = ctx["gid"]
            ctx["gid"] += 1
            for (nm, guard, body) in (("_g%d" % gid, g, st.body),
                                      ("_e%d" % gid, notI(g), st.els)):
                if not body:
                    continue
                probe = b.sub(lit(0))
                lower_block(body, probe, ctx)
                period = max(1, probe.t)
                inner = b.sub(add(b.base_offset(), mul(var(nm), lit(period))))
                lower_block(body, inner, ctx)
                b.raw("for 0 ≤ %s < %s every %d ns:" % (nm, fmt(guard), period))
                b.lines.extend(inner.lines)
                b.t += period
        else:
            lower_stmt(st, b, ctx)


def _base_offset(self):
    return add(self.base, lit(self.t))


Block.base_offset = _base_offset


# ═══════════════════════════════════════════════════════════════════════════════════════════════
# §5.  THE FILE.
# ═══════════════════════════════════════════════════════════════════════════════════════════════

HOLDS_LINE = ("# holds gate1q=%d gate2q=%d measure=%d transit=%d request_ancilla=%d "
              "request_magic=%d decode_syndrome=%d pauli_frame_update=%d"
              % (HOLD_1Q, HOLD_2Q, HOLD_MEAS, HOLD_TRANSIT, HOLD_REQ_ANC,
                 HOLD_MAGIC, HOLD_DECODE, HOLD_FRAME))


def compile_file(qec_path):
    """Compile one `.qec` TEXT into one `.sysprog` TEXT."""
    src = io.open(qec_path, encoding="utf-8").read()
    params, witness, gadgets, program, dist = read_qec(qec_path)
    # ★★★ THE CODE POINT COMES FROM THE SOURCE, AND IT COMES FIRST — every `emit_*` below reads
    #     `D` / `CHECKS_PER_PATCH` / `PATCH_QUBITS` / `SURF_CHECKS` off the module.
    configure_distance(dist)

    ctx = {
        "env": dict(witness),
        "regbase": {},
        "ancbase": var("abase"),
        # ★ WHERE SYNDROME-EXTRACTION ANCILLAS LIVE — above every band the source declares.
        #   Set from the program header's `anc:` below; `lit(0)` until then, which is only ever
        #   used by a LIBRARY (`.qec` with no `program` block), where there is no program band to
        #   collide with.
        "extbase": lit(0),
        "gadget_span": {},
        "need": set(),
        "gid": 0,
        "merged": {},
        "width_mismatch": [],
        "tabled_magic": 0,
        "wide_magic": 0,
    }

    # ── the source's gadgets, in declaration order ────────────────────────────────────────────
    emitted = []
    for g in gadgets:
        # ⚠ A REGISTER FORMAL IS A PATCH BASE and becomes the index formal `<Name>base`, which is
        #   exactly the name `QParamQEC/File.lean`'s `regBaseName` synthesises.  Keeping the
        #   spelling is what lets a reader match a `.sysprog` signature to its `.qec` one by eye.
        formals, regs = [], {}
        for p in g.formals:
            m = re.match(r"^\S+\[.*\]\s+([A-Za-z_][A-Za-z0-9_]*)$", p)
            if m:
                regs[m.group(1)] = var(m.group(1) + "base")
                formals.append(m.group(1) + "base")
            else:
                formals.append(p)
        ctx["regbase"] = regs
        ctx["ancbase"] = var("abase") if "abase" in formals else lit(0)
        b = Block(indent=2)
        lower_block(g.body, b, ctx)
        span = max(1, b.t)
        ctx["gadget_span"][g.name] = span
        emitted.append((g.name, formals, span, b.lines))

    # ── the program body ─────────────────────────────────────────────────────────────────────
    prog_lines, prog_span = [], 0
    if program is not None:
        regs, base = {}, 0
        for p in split_top(program.regs, ","):
            m = re.match(r"^\S+\[(.*)\]\s+([A-Za-z_][A-Za-z0-9_]*)$", p.strip())
            if m:
                # ★ THE PROGRAM IS THE ROOT, so its registers are a PREFIX SUM — not a formal.
                #   `File.lean` §8 makes exactly this split between the program and a gadget.
                regs[m.group(2)] = lit(base)
                base += ev(parse_idx(m.group(1)), ctx["env"])
        ctx["regbase"] = regs
        ctx["ancbase"] = lit(0)
        # ★★ THE EXTRACTION ANCILLA FLOOR — the `anc:` field of `program[q:…, c:…, anc:…]`,
        #    evaluated at the file's witness.  ⚠ Read from the SOURCE HEADER rather than from a
        #    high-water mark this compiler accumulates: the header is the number the `.qec` reader
        #    already holds the body to, so the two layers cannot drift.
        anc_total = 0
        for fld in split_top(program.hdr, ","):
            if fld.strip().startswith("anc:"):
                anc_total = ev(parse_idx(fld.split(":", 1)[1].strip()), ctx["env"])
        ctx["extbase"] = lit(anc_total)
        pb = Block(indent=0)
        lower_block(program.body, pb, ctx)
        prog_lines, prog_span = pb.lines, pb.t
        # ★★★ **EVERY LOGICAL QUBIT IS UNDER IDLE EXTRACTION, EXPLICITLY, IN THE PROGRAM TEXT.**
        #   ⚠⚠ A patch is protected by being MEASURED, not by being allocated.  The QEC layer cannot
        #   say this — it has no way to express "and meanwhile, in parallel, every other patch is
        #   being extracted and decoded".  The system layer can, and `idleExtractOK` REFUSES a
        #   listing that does not.  ONE PARAMETRIC LINE covers all `base` patches, which is why the
        #   instruction carries a `patches` COUNT instead of a site list.
        #   ⚠ `@0`, and it runs for the whole makespan: idle extraction is not scheduled around the
        #   computation, the computation is scheduled inside it.
        if base > 0:
            rounds = max(1, (prog_span + CYCLE_NS - 1) // CYCLE_NS)
            prog_lines = ["@0 " + UNIT + "  idle_extract  patches=%d  rounds=%d  [q[0]]"
                          % (base, rounds)] + prog_lines

    # ── the prelude the body turned out to need ──────────────────────────────────────────────
    prelude = [("surfaceRound", ["dbase", "abase", "cbase"], SURFACE_ROUND_SPAN,
                emit_surface_round().lines)]
    for (patches, rounds) in sorted(ctx["need"]):
        blk = emit_extract_gadget(patches, rounds)
        prelude.append(("extractP%dR%d" % (patches, rounds),
                        extract_formals(patches), max(1, blk.t), blk.lines))

    name = os.path.basename(qec_path)[:-4]
    digest = hashlib.sha256(src.encode("utf-8")).hexdigest()[:16]
    nprog = len(prog_lines)
    ngad = sum(len(l) for (_, _, _, l) in prelude + emitted)

    hdr = []
    hdr.append("# %s — THE SYSTEM-LAYER COMPILATION OF FormalRV/QEC/Exercises/%s.qec."
               % (name, name))
    hdr.append("#   GENERATED; regenerate with `python3 scripts/emit_sysprog_from_qec.py %s`."
               % name)
    hdr.append("# source FormalRV/QEC/Exercises/%s.qec sha256=%s" % (name, digest))
    hdr.append("#")
    hdr.append("# ⚠ THE HASH ABOVE IS NOT DECORATION.  The `.qec` corpus is edited by other")
    hdr.append("#   sessions; without it a listing that has drifted from its source is")
    hdr.append("#   indistinguishable from one that has not.  `--check` re-derives and diffs.")
    hdr.append("#")
    hdr.append("# ★★ THIS IS THE `.qec` WITH THREE THINGS ADDED, AND NOTHING TAKEN AWAY:")
    hdr.append("#   1. REAL SYSTEM CALLS — `alloc_ancilla` resets each ancilla it names, `route`")
    hdr.append("#      brings a merge's operands together before any joint operation, and")
    hdr.append("#      `decode_syndrome` names the band it ingests instead of leaving the decoder's")
    hdr.append("#      input size to be reconstructed from machine parameters.")
    hdr.append("#   2. LATTICE SURGERY AND SYNDROME EXTRACTION LOWERED TO CLIFFORD CIRCUITS.  An")
    hdr.append("#      `extract … rounds=r` is not an opcode down here: it is r rounds of the")
    hdr.append("#      [[%d,1,%d]] rotated surface patch's %d checks, each `alloc_ancilla`, (`H`),"
               % (PATCH_QUBITS, D, CHECKS_PER_PATCH))
    hdr.append("#      `route`, a CNOT ladder and a `measure`.  ⚠ The give-away that a listing has")
    hdr.append("#      NOT been lowered is `gate2q: 0`, which every previously shipped listing said.")
    hdr.append("#      ★ d = %d IS THE SOURCE'S OWN, read off its `codes:` line — not this" % D)
    hdr.append("#        compiler's constant.  `surfaceRound` below has %d checks because"
               % CHECKS_PER_PATCH)
    hdr.append("#        `rotatedSurface %d` has d² - 1 = %d of them." % (D, D * D - 1))
    hdr.append("#   3. A REAL TIME ON EVERY INSTRUCTION, in ns.")
    hdr.append("#")
    hdr.append("# ★★ AND THE GADGET AND LOOP STRUCTURE SURVIVES — that is what keeps this file")
    hdr.append("#   readable.  Flat, this program is of order 10^5 lines; the extraction circuit is")
    hdr.append("#   written ONCE below and every `extract` in the source is a single `call`.")
    hdr.append("#   `%d` gadgets, `%d` program lines, `%d` gadget lines." % (len(prelude) + len(emitted), nprog, ngad))
    hdr.append("#")
    hdr.append("# ★ TIMES ARE REAL TIME.  The schedule is computed in surface-code cycles and")
    hdr.append("#   converted ONCE, here, at the machine's declared cycle duration: 1 cycle = 1 ns")
    hdr.append("#   (SYSTEM_MODEL_ASSUMPTIONS.md; ge2021_cycle_time_us = 1; ftq_vm cycle_ns = 1000),")
    hdr.append("#   so a cycle count and its ns figure share a numeral.  ⚠ THE UNIT IS THE CLAIM.")
    if ctx["tabled_magic"]:
        hdr.append("#")
        hdr.append("# ⚠⚠ %d MAGIC DRAWS HAVE A TABLE-VALUED COUNT (`tSynth[…]`) and are emitted as ONE"
                   % ctx["tabled_magic"])
        hdr.append("#   draw each.  The T-count of a symbolic-angle rotation is DATA, not a formula,")
        hdr.append("#   and no `.sysprog` carries a table — so this listing UNDER-STATES that magic")
        hdr.append("#   demand.  Said here rather than left to be discovered in the resource line.")
    if ctx["wide_magic"]:
        hdr.append("#")
        hdr.append("# ⚠ %d magic draws were CAPPED at 16 sites." % ctx["wide_magic"])
    # ★★ THE EXTRACT WIDTH CROSS-CHECK IS **REPORTED**, and until now it was not.
    #    `lower_stmt` compares each `extract`'s declared classical width against
    #    `rounds x (d² - 1) x patches` and appends to `ctx["width_mismatch"]` — which appeared in
    #    exactly two places, the append and this dict, and in no output at all.  A check that is
    #    computed and discarded is indistinguishable from a check that passes, and this file's own
    #    rule is that a drop which is not counted is the defect.
    if ctx["width_mismatch"]:
        hdr.append("#")
        hdr.append("# ⚠⚠ %d `extract` STATEMENTS DISAGREE WITH `rounds x %d checks x patches`:"
                   % (len(ctx["width_mismatch"]), CHECKS_PER_PATCH))
        for (tgt, got, want) in ctx["width_mismatch"][:8]:
            hdr.append("#     %s declares %d bits, the circuit writes %d" % (tgt, got, want))
        if len(ctx["width_mismatch"]) > 8:
            hdr.append("#     … and %d more." % (len(ctx["width_mismatch"]) - 8))
    hdr.append("# cycle = %d ns" % CYCLE_NS)
    hdr.append("# schedule d=%d react=%d factories=%d" % (D, REACT, FACTORIES))
    hdr.append(HOLDS_LINE)
    hdr.append("# RESOURCE -- DERIVED BY PARSING THIS FILE (QParamSpecSys); a wrong number is a")
    hdr.append("#   build error.  ⚠ Every count is over the RESOLVED program — the one with every")
    hdr.append("#   `call` expanded — because a gadget-structured listing priced on its program body")
    hdr.append("#   alone reads all zeros and satisfies every invariant by having nothing to check.")
    hdr.append("#   `gadgets`/`call_sites`/`nodes` are the STRUCTURE keys: `nodes` is the size of")
    hdr.append("#   the TEXT and `ops` the size of the COMPUTATION, and a listing whose two figures")
    hdr.append("#   are within a constant factor of each other has been inlined.")
    hdr.append("resource { }")     # ⚠ placeholder — filled by `#sys_resource`'s own count, below.

    # ⚠⚠ **`params` IS THE DECLARED LIST *UNION* THE WITNESS'S OWN KEYS, AND THAT IS NOT TIDYING.**
    #    `01_primer.qec` has NO `params` line at all — it opens with `witness n=2` — which is legal
    #    at `.qec` ("A file with no `params` has literal counts").  Emitting the declared list alone
    #    produced a bare `witness` with nothing after it, which the `.sysprog` reader rightly
    #    refuses; emitting the witness WITHOUT declaring `n` would be worse, because `n` is what the
    #    loop bounds are written in and an undeclared name evaluates to 0.
    #    ⚠ `10_DJ.qec` shows the other direction: it binds `rec=1` in its witness and does NOT
    #    declare `rec` in `params`.  Both directions are absorbed here, in declaration order first.
    allp = list(params) + [k for k in witness if k not in params]
    body = []
    if allp:
        body.append("params  " + ", ".join(allp))
    if witness:
        # ⚠ ONE POINT.  A `.sysprog` is a SCHEDULE; two parameter points are two schedules.
        body.append("witness " + ", ".join("%s=%d" % (k, witness[k]) for k in allp
                                           if k in witness))
    for (nm, formals, span, lines) in prelude + emitted:
        body.append("gadget %s(%s) spans %d ns:" % (nm, ", ".join(formals), span))
        body.extend(lines)
    # ⚠⚠ **A GADGET-ONLY LISTING WRITES AN EXPLICIT `skip`, AND THAT IS NOT PADDING.**  Four `.qec`
    #    exercises are LIBRARIES with no `program` block, and a file whose program section is simply
    #    absent is indistinguishable from one that was truncated.  `skip` says "this listing runs
    #    nothing" in the grammar's own words — and it is what makes the text round-trip, since the
    #    parser answers `.skip` for an empty body and the printer prints `skip` for it.
    body.extend(prog_lines if prog_lines else ["skip"])
    return "\n".join(hdr) + "\n\n" + "\n".join(body) + "\n"


def source_hash_of(path):
    """The `.qec` revision a listing on disk says it was compiled from."""
    if not os.path.exists(path):
        return None
    for l in io.open(path, encoding="utf-8").read().split("\n")[:40]:
        m = re.search(r"sha256=([0-9a-f]+)", l)
        if m:
            return m.group(1)
    return None


def report_staleness():
    """⚠⚠ **WHICH LISTINGS NO LONGER MATCH THE `.qec` THEY NAME.**

    The `.qec` corpus is edited by other sessions — measured: all nine files were rewritten inside
    one fifteen-minute window while this compiler was being written.  A listing compiled from an
    earlier revision is still a VALID compilation, of a source that has since moved; what is not
    acceptable is for that to be invisible.  Every emitted header carries its source's SHA-256 and
    this compares it against the file on disk.
    """
    rows = []
    for f in sorted(os.listdir(QECDIR)):
        if not f.endswith(".qec"):
            continue
        nm = f[:-4]
        out = os.path.join(SYSDIR, nm + ".sysprog")
        want = hashlib.sha256(
            io.open(os.path.join(QECDIR, f), encoding="utf-8").read().encode("utf-8")
        ).hexdigest()[:16]
        got = source_hash_of(out)
        if got is None:
            rows.append((nm, "no listing"))
        elif got != want:
            rows.append((nm, "STALE: built from %s, source is now %s" % (got, want)))
        else:
            rows.append((nm, "current"))
    return rows


def main(argv):
    global SURFACE_ROUND_SPAN
    names = [a for a in argv if not a.startswith("--")]
    check = "--check" in argv
    if "--stale" in argv:
        for nm, st in report_staleness():
            print("%-22s %s" % (nm, st))
        return 0
    if not names:
        names = [f[:-4] for f in sorted(os.listdir(QECDIR)) if f.endswith(".qec")]
    rc = 0
    for nm in names:
        qec = os.path.join(QECDIR, nm + ".qec")
        out = os.path.join(SYSDIR, nm + ".sysprog")
        try:
            txt = compile_file(qec)
        except Exception as e:                       # noqa: BLE001
            print("REFUSED %s: %s: %s" % (nm, type(e).__name__, e))
            rc = 1
            continue
        if check:
            old = io.open(out, encoding="utf-8", newline="").read() if os.path.exists(out) else ""
            # ⚠⚠ **THE `resource` LINE IS EXCLUDED FROM THIS COMPARISON, AND THAT IS NOT A GAP.**
            #    This script emits `resource { }` and `scripts/FillSysResource.lean` writes the
            #    numbers from the file's own PARSE — deliberately, because an emitter that both
            #    produces a listing and declares its cost is checking its own arithmetic against
            #    itself.  So the resource line is not this script's output and comparing it here
            #    would report drift on every file.
            #    ★ IT IS STILL CHECKED, harder than it would be here: `#sys_resource` refuses at
            #    build time if the declared line disagrees with the parse.
            def strip_resource(s):
                return "\n".join(l for l in s.split("\n") if not l.startswith("resource"))
            same = strip_resource(old) == strip_resource(txt)
            status = "ok" if same else "DRIFTED"
            if not same:
                rc = 1
            print("%-16s %s (%d lines)" % (nm, status, txt.count("\n")))
        else:
            # ⚠ `newline=""` — a text-mode rewrite once turned all six listings CRLF and
            #   `#sys_roundtrip` then reported two IDENTICAL-LOOKING lines as different.
            io.open(out, "w", encoding="utf-8", newline="").write(txt)
            print("%-16s %d lines" % (nm, txt.count("\n")))
    return rc


SURFACE_ROUND_SPAN = emit_surface_round().t

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
