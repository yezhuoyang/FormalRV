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

   ★★★ AND THE TIME IS A **GREEDY LIST SCHEDULE**, NOT A SERIAL CLOCK.  §1b is the scheduler and
   `FormalRV/QParamSpecSys/Schedule.lean` is the model it mirrors AND the checker that grades it.
   Every instruction starts at the earliest instant at or after its dependence release at which it
   fits inside the machine's five ceilings.  ⚠ The seriality this replaced was ONE LINE —
   `self.t += hold` — and removing it cut `surfaceRound` from 15 700 ns to 6 525 and `10_DJ`'s
   makespan from 6 766 975 ns to 2 821 875 while every `resource` count stayed identical: the WORK
   did not change, only when it happens.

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

import bisect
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

# ★★★ THE MACHINE'S SUPPLY — the five ceilings the greedy scheduler places against.
#
# ⚠⚠ EVERY NUMBER IS `FormalRV/System/Machine.lean`'s `surface_d3`, FIELD FOR FIELD, and that is the
#    same record `scripts/FillSysResource.lean` writes into each listing's `machine { … }` block.
#    A privately-chosen ceiling here would produce a schedule the checker prices against a DIFFERENT
#    supply — which is the two-rails shape this layer spent forty-six modules learning to avoid.
#
# ⚠ `None` MEANS UNBOUNDED, AND IT IS NOT THE SAME AS A LARGE NUMBER.  `QParamSpecSys.Schedule.capOf`
#   returns `Option Nat` for exactly this reason: an axis with no declared ceiling can never witness
#   a block, so every tightness certificate resting on it passes for free.  Keep the `None` arm.
#
# ⚠ `qubits` / `maxPatches` IS DELIBERATELY ABSENT — `Schedule.lean` §1 says why: a qubit's lifetime
#   runs `alloc_ancilla` → `consumes`, spanning many windows, so it is not an instantaneous additive
#   weight.  `peakLive ≤ machine.qubits` stays a separate `machineFits` column, checked post-hoc.
#   ⇒ A SCHEDULE THIS FILE CALLS FEASIBLE MAY STILL FAIL `machineFits` ON SPACE.
RES = ("gates", "routes", "decoders", "factories", "bandwidth")
NRES = len(RES)
#           gates routes decoders factories bandwidth
#           ↑maxParallelGates=4   ↑decoderService=8   ↑syndromeBandwidth=1024
#                 ↑routingBandwidth=4     ↑factoryCount=1
CAP = (4, 4, 8, 1, 1024)

# ★★★ **THE CAPS ARE SWEEPABLE, AND THAT IS AN EXPERIMENT, NOT A CONVENIENCE.**
#   `SYSCAP=gates=1,decoders=2` overrides them for ONE run.  The point is FALSIFIABILITY: if
#   `max_parallel_gates` were not actually constraining the scheduler, the emitted makespan would
#   be INVARIANT to this knob — and a bound nothing responds to is a bound in name only.  Sweeping
#   it is the only way to tell a live constraint from a decorative one.
#   ⚠ A cap of 0 is REFUSED: it admits no schedule at all, and an infeasible sweep point would
#     present as a hang rather than as an answer.
_capenv = os.environ.get("SYSCAP", "").strip()
if _capenv:
    _c = list(CAP)
    for _kv in _capenv.split(","):
        _k, _v = _kv.split("=")
        _k = _k.strip()
        if _k not in RES:
            raise SystemExit("SYSCAP: unknown axis %r; expected one of %s" % (_k, list(RES)))
        _n = int(_v)
        if _n <= 0:
            raise SystemExit("SYSCAP: %s=%d — a cap of 0 admits no schedule" % (_k, _n))
        _c[RES.index(_k)] = _n
    CAP = tuple(_c)

# ★ AND AN OUTPUT DIRECTORY.  A sweep must NEVER write the shipped corpus: another session (or a
#   subagent) may be measuring it, and two runs writing one file is how a measurement gets silently
#   spoiled.  That has already happened twice on this rail.
_outdir = os.environ.get("SYSOUT", "").strip()

# ⚠ A REGISTER LETTER IS PART OF THE SITE KEY.  `QParamSpecSys.Schedule.SiteKey` is `Reg × Nat`:
#   `a[0]` and `d[0]` are DIFFERENT QUBITS and a scheduler that keys on the index alone draws an
#   edge between two things that never touch.  Small ints so the key hashes deterministically —
#   Python randomises STRING hashing per process, and a set iteration order that moves between runs
#   would make this emitter non-reproducible.
REGK = {"q": 0, "d": 1, "a": 2}

# ⚠ A SENTINEL ABOVE EVERY `idx`, so a `bisect` on `(fin, idx, node)` splits exactly at `fin > x`
#   and never reaches the third component — a `_Node` has no ordering and comparing two is a
#   `TypeError` that would only fire on the one input where two tasks share a `fin` and an `idx`.
MAXIDX = float("inf")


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
    # ⚠ THE CLIFFORD PRELUDE IS SCHEDULED UNDER THIS FILE'S OWN `ENV`/`BG`, so `configure_distance`
    #   must run AFTER they are set.  `compile_file` orders it that way; the import-time call at the
    #   foot of this module gets the empty point, which is the d = 3 library default it always got.
    GADGETS.clear()
    GADGETS["surfaceRound"] = Gadget("surfaceRound", ["dbase", "abase", "cbase"],
                                     emit_surface_round())
    SURFACE_ROUND_SPAN = GADGETS["surfaceRound"].span

BASIS_Z, BASIS_X = 0, 1


# ═══════════════════════════════════════════════════════════════════════════════════════════════
# §1b.  ★★★ THE GREEDY LIST SCHEDULER — where a `.sysprog` stops being one-instruction-at-a-time.
#
# ⚠⚠ WHAT THIS REPLACED WAS **ONE LINE**: `self.t += hold` after every instruction.  Everything else
#    in this file was already parallel-ready — the times are absolute, the sites are named, the
#    record bands are declared — so the seriality was never a modelling limitation.  It was an
#    emitter that never asked whether two instructions could run at once.
#
# ★★★ **THE MODEL IS `FormalRV/QParamSpecSys/Schedule.lean`, AND THAT FILE IS THE CHECKER FOR WHAT
#     THIS EMITS.**  Every definition below names the Lean one it mirrors.  A divergence in the EDGE
#     RULES produces a listing this emitter believes legal and the checker refuses, and there is no
#     mechanism closing that gap — it is watched by the refusal ladder alone (SYSTEM_SCHEDULE_PLAN.md
#     §9 item 9).  So the mirroring is literal, including the places where it is conservative.
#
# ⚠⚠ **THE TWO `fitsAt`s ARE DIFFERENT PREDICATES, AND THAT IS DELIBERATE AND SOUND IN ONE DIRECTION
#    ONLY.**  This emitter tests a candidate instant against the tasks it has ALREADY PLACED; the
#    checker tests it against ALL OTHER tasks.  The all-others set is a superset of the placed
#    prefix, and both the resource load and the site occupancy are monotone in the task set, so
#
#        ¬fits_prefix(t)  ⟹  ¬fits_all(t)
#
#    and greedy output therefore satisfies `tightAt`.  ★ THE CONVERSE DOES NOT HOLD AND IS NOT
#    CLAIMED.  `Schedule.lean`'s own module header states the same thing from the other side.
#
# ★ NO HEURISTICS.  No priority reordering, no lookahead, no backtracking.  Each task is placed at
#   the FIRST instant ≥ its dependence release at which it fits, in lowering order — which is
#   already a topological order of the dependence graph, because `depBetween` returns `none` for
#   `a.idx ≥ b.idx`.  A priority rule would place a task later than an earlier-feasible instant and
#   `tightAt` would fail at that instruction; the tightness certificate is what forbids cleverness.
#
# ⚠ AND GREEDY IS NOT OPTIMAL, AND NO OPTIMALITY IS CLAIMED.  `tightAt` is a NO-LEFT-SHIFT (active
#   schedule) property: no node could start earlier HOLDING EVERY OTHER NODE FIXED.  An earlier
#   greedy choice can consume the axis a later critical node needed.
# ═══════════════════════════════════════════════════════════════════════════════════════════════

# ★ THE FILE'S PARAMETER POINT AND ITS BACKGROUND LOAD — module-level for exactly the reason
#   `configure_distance` is: `main` compiles ONE FILE AT A TIME and threading them through `Block`,
#   every `emit_*` and every `lower_*` is a much larger diff for the same guarantee.
ENV = {}
# ⚠⚠ **`idle_extract` IS SEEDED, NEVER SCHEDULED** — `Schedule.lean` §4 `backgroundOf`.  It runs at
#    `@0` for the whole makespan and consumes `patches` decoder lanes CONTINUOUSLY, but a GADGET BODY
#    contains no `idle_extract`, so a region scheduled against the machine's full `decoders` and then
#    called under the program's background would exceed the cap.  Effective capacity is
#    `cap − background`, UNIFORMLY, IN EVERY REGION.  It is excluded from the task list and from site
#    exclusion, exactly as `occsOf` excludes it.
BG = (0,) * NRES
# ★ THE GADGET TABLE.  A `call` is ONE task whose duration is the callee's DECLARED span and whose
#   footprint/demand are the callee's own — the callee is NOT inlined.  `.call` REPRESENTS,
#   `resolve` COSTS is this layer's identity and it is what makes that legitimate.
GADGETS = {}

# ⚠⚠⚠ **THE FILE THAT CANNOT BE SCHEDULED AT ALL, NAMED — AND LEFT SERIAL RATHER THAN FAKED.**
#
# `None` normally.  A STRING when this file's BACKGROUND ALONE exceeds a machine ceiling, in which
# case no instant of any schedule admits any instruction, `fitsAt` is identically FALSE, and a greedy
# pass degenerates into scanning every breakpoint for every task and then giving up — O(n²) of
# candidate testing to produce the serial answer anyway.
#
# ★ MEASURED, and it is a REAL PROPERTY OF THE ARTIFACT, not a scheduler limitation:
#     `60_GE2021` declares **1192** logical patches and `70_Gidney2025` **681**, so their
#     `idle_extract` lines demand 1192 / 681 decoder lanes CONTINUOUSLY against `surface_d3`'s
#     `decoders: 8`.  Those two listings do not fit this machine before a single instruction is
#     placed.  `SYSTEM_SCHEDULE_PLAN.md` §1 predicted exactly this and says what to do about it:
#     *"that is a finding to report, not to absorb by widening the preset"*.
#
# ⇒ Such a file keeps the SERIAL clock, and its header says so in its own text.  Widening `CAP`
#   until it fits, or dropping the offending axis, would turn an infeasible artifact into a green
#   one — which is the exact vacuity this layer exists to refuse.
SERIAL_REASON = None


class Site(str):
    """A named qubit — and its own printed form.

    ⚠⚠ IT CARRIES THE `(register, index-EXPRESSION)` PAIR, not just the text.  `Schedule.SiteKey` is
    `Reg × Nat` with the index **EVALUATED**: `d[9*Qbase]` at `Qbase = 0` and `d[0]` are the same
    physical qubit and must collide, and comparing the printed `IdxExpr` would make them different
    and the dependence edge between them would never be drawn.  Subclassing `str` keeps every
    `", ".join(sites)` in this file working unchanged while the scheduler reads `.reg` / `.e`.
    """
    def __new__(cls, reg, e):
        s = str.__new__(cls, reg + "[" + fmt(e) + "]")
        s.reg, s.e = reg, e
        return s


class Band(str):
    """A record band, and its own printed form.  `(base, len)` — half-open `[base, base+len)`."""
    def __new__(cls, base, length):
        s = str.__new__(cls, "s[" + fmt(base) + ":" + fmt(length) + "]")
        s.base, s.length = base, length
        return s


def dsite(e):
    return Site("d", e)


def asite(e):
    return Site("a", e)


def qsite(e):
    return Site("q", e)


def band(base, length):
    return Band(base, length)


def _keys(sites, env):
    """`Schedule.Sched.siteKeys` — `(reg, idx.eval env)`, evaluated, deduplicated."""
    return set((REGK[s.reg], ev(s.e, env)) for s in sites)


def _ivs(bands, env):
    """`Schedule.Sched.bandIvs` — evaluated half-open `(base, len)` intervals."""
    return [(ev(b.base, env), ev(b.length, env)) for b in bands]


def _bands_overlap(x, y):
    """`Schedule.bandsOverlap`."""
    return x[0] < y[0] + y[1] and y[0] < x[0] + x[1]


def demand_of(kind, hold, read_bits):
    """**THE DEMAND OF ONE INSTRUCTION ON ONE AXIS** — `Schedule.demandOf`, arm for arm.

    ⚠ MEASUREMENT AND RESET ARE NOT GATES, and that is `wGate`'s modelling choice, not an oversight:
    they run on the readout chain, which the `bandwidth` axis already bounds.  Counting them here
    would bound one physical resource twice.

    ⚠ `bandwidth` IS BITS PER µs AND THE DIVISOR IS IN ns — `opSyndromeRate`, ceiling, not
    truncation: a decode carrying 24 bits in a 3 µs window needs 8 bits/µs and one carrying 25
    needs 9.  Rounding down is the direction that under-sizes the link.
    """
    return (1 if kind in ("gate1q", "gate2q") else 0,                     # wGate
            1 if kind == "route" else 0,                                  # wRoute
            1 if kind == "decodeSyndrome" else 0,                         # wDecodeAt
            1 if kind == "requestMagic" else 0,                           # wMagic
            read_bits if hold == 0                                        # opSyndromeRate
            else (read_bits * 1000 + hold - 1) // hold)


def _peak_of(nodes):
    """`Spec.peakOf`, per axis at once — the peak concurrent demand over a region's own schedule.

    ⚠ HALF-OPEN `[s, e)`, so an instruction ending at `t` does NOT overlap one starting at `t`, and
    ENDS ARE PROCESSED FIRST at a shared instant.  Ordering starts first would report an overlap of
    one on every back-to-back pair — it would make every SERIAL region look parallel.
    """
    evs = []
    for n in nodes:
        evs.append((n.start, 1, n.demand))
        evs.append((n.start + n.dur, 0, n.demand))
    evs.sort(key=lambda e: (e[0], e[1]))
    cur = [0] * NRES
    peak = [0] * NRES
    for (_, is_start, d) in evs:
        for i in range(NRES):
            cur[i] += d[i] if is_start else -d[i]
            if cur[i] > peak[i]:
                peak[i] = cur[i]
    return tuple(peak)


class _Node(object):
    """**ONE SCHEDULING NODE** — `Schedule.Task`, field for field.

    `siteHold == dur` ALWAYS.  ⚠ THE ROUTE GUARD IS NOT MODELLED, and `Schedule.Sched.taskOfOp`
    states the honest reason: no `licenses [...]` clause exists in the grammar, so a corridor's
    licence window cannot be read off the line.  In practice (D1) covers the common case — a route
    names the qubits it brings together and the CNOT it licenses names them too — but a THIRD
    instruction could still be scheduled between them without the corridor being held.  Stated here,
    not silently assumed away, and mirrored rather than unilaterally strengthened: an emitter that
    held corridors the checker does not would place instructions LATER than `tightAt` permits.
    """
    __slots__ = ("idx", "start", "dur", "sites", "writes", "reads",
                 "adaptive", "is_decode", "demand")

    def render(self, base, indent):
        raise NotImplementedError

    def footprint(self, env):
        raise NotImplementedError

    def emit_key(self):
        """**THE TIME OF THIS NODE'S FIRST *RESOLVED* WINDOW** — the emission order key.

        ⚠⚠ **NOT `start`, AND THE DIFFERENCE IS MEASURED, NOT STYLISTIC.**  `Spec.peakOf` sorts its
        sweep events with `insertDesc`, an insertion sort whose recursion depth is how far each
        element travels — and `Spec.lean` says in as many words that it is O(n) only because
        *"`windows` yields events in PROGRAM ORDER, and a listing's start times are non-decreasing
        down the text … A future listing that is both large AND badly out of order would degrade."*
        THIS IS THAT LISTING.  Measured on the regenerated corpus, emitting in plain `start` order:

            10_DJ  depth 486 · 30_MeasAdder 536 · **20_Grover 8 769**

        and `20_Grover` KILLED the interpreter — `deep recursion was detected at 'interpreter'`,
        `#sys_resource` dead before it printed a line.

        ★ THE CAUSE IS `resolve` + `windows`, NOT THE EMISSION ORDER PER SE.  A `forRange` is visited
        at its **LAST trip**, `(n-1) * period`, so a loop's windows land far later than the loop's
        own `start`; anything the scheduler placed concurrently with the loop is emitted BEFORE it
        and its window then sits thousands of events back.  Keying on the first resolved window puts
        a loop where its windows actually are.

        ★ AND IT IS STILL SAFE — re-parsing recovers the same dependence graph.  For every edge
        `a → b` the schedule guarantees `b.start ≥ a.fin`, and `a.fin > a.emit_key()` for a loop
        (`n*period > (n-1)*period`) and `a.fin ≥ a.emit_key()` otherwise, while
        `b.emit_key() ≥ b.start`.  So every edge still points forward in emission order and
        `depBetween`'s `a.idx < b.idx` guard admits exactly the same pairs.

        ⚠ IT DOES NOT MAKE THE SEQUENCE ASCENDING, AND IT CANNOT.  A `call` expands IN PLACE into
        windows spanning its whole declared span, so an op the scheduler placed concurrently with a
        call must land out of order by up to the callee's resolved window count.  MEASURED RESIDUAL,
        with `emit_key` + `emit_reach` in force:

            01_primer 0 · 10_DJ / ex_DJ 104 · 20_Grover 156 · 30_MeasAdder / ex_MeasAdder 156
            (serial baseline: 0 everywhere — the sequence was perfectly ascending)

        so the depth is bounded by ONE `surfaceRound` expansion and no longer scales with the
        program.  A future listing whose gadgets are much larger would need `Spec.sortBy` to stop
        being an insertion sort, which is a CHECKER change and out of this step's scope.
        """
        return self.start

    def emit_reach(self):
        """How far past `emit_key()` this node's LAST resolved window starts.

        ★ THE TIE-BREAK, AND IT IS WORTH ONE LINE: at a shared `emit_key` there can be no
        dependence edge (an edge forces `b.start ≥ a.fin > a.emit_key()`), so any order is legal —
        and emitting the SHORT node first costs the short node nothing while emitting it last costs
        it a travel of the long node's whole resolved window count.  On `20_Grover` that single
        distinction is most of the 8 769.
        """
        return 0


class _Op(_Node):
    """One instruction."""
    __slots__ = ("text", "site_txt", "w_txt", "r_txt", "c_txt")

    def __init__(self, idx, text, hold, sites, writes, reads, consumes, adaptive, kind):
        self.idx, self.dur, self.start = idx, hold, 0
        self.text, self.site_txt = text, sites
        self.w_txt, self.r_txt, self.c_txt = writes or [], reads or [], consumes or []
        self.adaptive = adaptive
        self.is_decode = (kind == "decodeSyndrome")
        if SERIAL_REASON:
            # ⚠ NOT AN OPTIMIZATION DRESSED AS A SHORTCUT: on a file that cannot be scheduled the
            #   footprint is never consulted, and computing it is what makes `60_GE2021` (2 697
            #   extractions × a 1 457-site `rotatedSurface 27` footprint) take minutes.
            self.sites, self.writes, self.reads = frozenset(), [], []
            self.demand = (0,) * NRES
        else:
            self.sites, self.writes, self.reads = self.footprint(ENV)
            self.demand = demand_of(kind, hold, sum(l for (_, l) in self.reads))

    def footprint(self, env):
        # ⚠⚠ `qubits ++ consumes`, WHICH IS A **SUPERSET** OF WHAT `occsOf` USES, DELIBERATELY.
        #    `occsOf` maps `qubits` alone; disjointness on supersets implies it on subsets, so a
        #    schedule this file calls feasible is one `siteExclusive` also accepts.  It is NOT "the
        #    same predicate reused" and must not be documented as such.
        return (_keys(self.site_txt, env) | _keys(self.c_txt, env),
                _ivs(self.w_txt, env), _ivs(self.r_txt, env))

    def render(self, base, indent):
        s = "@" + fmt(add(base, lit(self.start))) + " " + UNIT + "  " + self.text
        if self.adaptive:
            s += "  adaptive=1"
        s += "  [" + ", ".join(self.site_txt) + "]"
        if self.w_txt:
            s += "  -> [" + ", ".join(self.w_txt) + "]"
        if self.r_txt:
            s += "  <- [" + ", ".join(self.r_txt) + "]"
        if self.c_txt:
            s += "  consumes [" + ", ".join(self.c_txt) + "]"
        return [" " * indent + s]


class _Call(_Node):
    """**A CALL IS ONE TASK, AND THE CALLEE IS NOT INLINED** — `Schedule.Sched.callTask`.

    - **Duration** is the callee's DECLARED span, which `gadgetSpanOK` already refuses when short.
    - **Demand** is the callee's own PEAK per axis.  ⚠ Two concurrent calls therefore demand
      `peak(A) + peak(B)`, an over-estimate since peaks need not align.  It can only over-serialize,
      never admit an infeasible schedule.
    - **The footprint is flattened in time**: the call holds every site it will ever touch for its
      whole span.  Conservative, and the price of not inlining.  It is also what makes a gadget's
      reuse of a fixed ancilla base across trips DISCOVERED as a serializing dependence rather than
      surviving by luck.

    ⚠⚠ AN UNKNOWN CALLEE IS A HARD ERROR, NOT A ZERO-COST TASK.  This used to be
    `ctx["gadget_span"].get(name, 0)`; pricing an unresolvable call at zero is how a whole gadget
    disappears from a cost with the check still green.
    """
    __slots__ = ("name", "args", "gad")

    def __init__(self, idx, name, args, gad):
        self.idx, self.name, self.args, self.gad = idx, name, args, gad
        self.start, self.dur = 0, gad.span
        self.adaptive, self.is_decode = gad.adaptive, gad.is_decode
        self.demand = gad.peak
        if SERIAL_REASON:
            self.sites, self.writes, self.reads = frozenset(), [], []
            self.demand = (0,) * NRES
        else:
            self.sites, self.writes, self.reads = self.footprint(ENV)

    def emit_reach(self):
        return self.gad.span

    def footprint(self, env):
        # ★ RESOLVED AT **THIS** CALL SITE'S ACTUAL ARGUMENTS.  `ev(subst(e, σ), env)` is
        #   `ev(e, env ∘ σ)`, so binding each formal to its evaluated actual is exactly what
        #   `resolveStep` + `IdxExpr.eval` compute — with no substitution walk.
        return self.gad.footprint(tuple(ev(a, env) for a in self.args), env)

    def render(self, base, indent):
        return [" " * indent + "@" + fmt(add(base, lit(self.start))) + " " + UNIT
                + "  call " + self.name + "(" + ", ".join(fmt(a) for a in self.args) + ")"]


class _Loop(_Node):
    """**A `forRange` IS ONE MACRO-TASK** — `Schedule.Sched.loopTask`.

    `dur = max(trips,1) × period`, `demand` = the body's own peak, `sites` = the body's footprint
    with the loop variable unbound (⇒ `0`, which is what `env` gives it in the checker too).

    ⚠ NO SOFTWARE PIPELINING: `period := bodySpan`, so trips never overlap.  `windows` visits only
    the LAST trip, so a shorter period is unstatable to this checker anyway — loop-level parallelism
    is left on the table, deliberately and visibly.
    """
    __slots__ = ("header", "inner", "trip", "lag")

    def __init__(self, idx, header, inner, var_name, period, trips):
        self.idx, self.header, self.inner = idx, header, inner
        self.trip = mul(var(var_name), lit(period))
        self.start, self.dur = 0, max(trips, 1) * period
        # ★ WHERE `windows` ACTUALLY VISITS THIS LOOP: the LAST trip, `(n-1) * period`.  See
        #   `_Node.emit_key` for why the emitter has to know that.
        self.lag = max(trips - 1, 0) * period
        self.adaptive, self.is_decode = inner.adaptive, inner.is_decode
        self.demand = inner.peak
        if SERIAL_REASON:
            self.sites, self.writes, self.reads = frozenset(), [], []
            self.demand = (0,) * NRES
        else:
            self.sites, self.writes, self.reads = self.footprint(ENV)

    def footprint(self, env):
        return self.inner.footprint(env)

    def emit_key(self):
        return self.start + self.lag

    def emit_reach(self):
        # `windows` visits ONE trip, so the reach is the body's span, not the loop's.
        return self.inner.t

    def render(self, base, indent):
        # ★ THE BODY'S TIMES CARRY THE TRIP OFFSET.  `QParamSpecSys.windows` visits a loop body at
        #   `(trips - 1) * period` and then reads each op's own `startAt`, so a body written at
        #   trip-relative times reports the LAST trip at the FIRST trip's clock.
        return ([" " * indent + self.header]
                + self.inner.render(add(add(base, lit(self.start)), self.trip)))


class Block:
    """**ONE REGION** — a gadget body, the program body, or a loop body — and its greedy schedule.

    ⚠⚠ EACH REGION IS SCHEDULED INDEPENDENTLY, ON ITS OWN RELATIVE CLOCK, and nothing is scheduled
    ACROSS regions.  `Schedule.lean` §8 gives the three reasons, all fatal to the alternative: a
    gadget called from two hundred sites cannot be tight at all of them; `releaseOf` is quadratic and
    `20_Grover` resolves to ~39 000 ops; and a loop body's `startAt` is TRIP-relative.

    `op()` RECORDS a pending instruction — it no longer advances a clock.  `finalize()` runs the
    greedy pass and assigns starts; `render()` emits the `@t` lines IN START ORDER; `self.t` ends up
    as the region's MAKESPAN, so gadget `spans` and loop periods stay correct.

    ★ EMISSION ORDER IS NOT COSMETIC — see `_Node.emit_key`, which is where the key is chosen and
    where the 8 769-deep insertion sort that killed `#sys_resource` on `20_Grover` is recorded.
    """

    def __init__(self, base=None, indent=2):
        self.nodes = []
        self.raws = []
        self.t = 0                       # ⇒ the region's MAKESPAN, after `finalize()`
        self.base = base if base is not None else lit(0)
        self.indent = indent
        self.peak = (0,) * NRES
        self.adaptive = False
        self.is_decode = False
        self.over_cap = 0                # ⚠ tasks that alone exceed a ceiling — see `_place`
        self._final = False

    # ── recording ────────────────────────────────────────────────────────────────────────────
    def op(self, text, hold, sites, writes=None, reads=None, consumes=None, adaptive=False,
           kind=None):
        assert kind is not None, "every instruction must name its `SysOpKind` — the demand is keyed on it"
        self.nodes.append(_Op(len(self.nodes), text, hold, sites, writes, reads, consumes,
                              adaptive, kind))

    def call(self, name, args, gad=None):
        if gad is None:
            gad = GADGETS.get(name)
        assert gad is not None, (
            "call to an UNDECLARED gadget %r.  Pricing an unresolvable call at zero is how a whole "
            "gadget disappears from a cost with the check still green; the `.sysprog` parser refuses "
            "it too." % name)
        self.nodes.append(_Call(len(self.nodes), name, args, gad))

    def loop(self, header, inner, var_name, period, trips):
        """Record a `for` as ONE macro-task.  `inner` must already be `finalize()`d."""
        self.nodes.append(_Loop(len(self.nodes), header, inner, var_name, period, trips))

    def raw(self, text):
        """A LITERAL line, unscheduled.  ⚠ Emitted after every scheduled line of this region, in
        insertion order — it occupies no time and names no site, so the scheduler has nothing to
        place it against.  The `for` header travels inside `_Loop` now, which is what keeps a loop's
        header adjacent to its own body."""
        self.raws.append(" " * self.indent + text)

    def sub(self, base=None, extra_indent=2):
        return Block(base, self.indent + extra_indent)

    # ── the greedy pass ──────────────────────────────────────────────────────────────────────
    def finalize(self):
        """**PLACE EVERY TASK AT THE EARLIEST INSTANT ≥ ITS RELEASE AT WHICH IT FITS.**"""
        if self._final:
            return self
        self._final = True
        if SERIAL_REASON:
            # ⚠⚠ THE OLD CLOCK, KEPT ON PURPOSE AND ONLY HERE.  `self.t += hold` after every
            #    instruction — see `SERIAL_REASON` for the one condition under which this is the
            #    honest answer rather than the thing this section replaced.
            clock = 0
            for b in self.nodes:
                b.start = clock
                clock += b.dur
            self.t = clock
            self.peak = _peak_of(self.nodes)
            self.adaptive = any(n.adaptive for n in self.nodes)
            self.is_decode = any(n.is_decode for n in self.nodes)
            return self
        # ★★ `placed` IS KEPT SORTED BY `fin`, AND THAT IS A COMPLEXITY FIX, NOT A STYLE ONE.
        #    Every predicate below cares only about tasks still RUNNING at the instant being tested
        #    (`a.fin > t`), and a task placed long ago never is.  Scanning the whole prefix makes
        #    `finalize` quadratic in the region's size, and `surfaceRound` at the two PAPER distances
        #    is ~5 000 instructions (`rotatedSurface 27` has 728 checks), where the quadratic form
        #    does not finish.  ⚠ The `idx` in the key is what keeps the tuples comparable — it is
        #    unique, so `bisect` never has to compare two `_Node`s.
        placed = []                      # (fin, idx, node), ascending by fin
        banded = []                      # the subset declaring a record band — same order
        site_last = {}                   # site key → the greatest `siteFin` among placed holders
        for b in self.nodes:
            rel = self._release(placed, banded, site_last, b)
            b.start = self._place(placed, b, rel)
            fin = b.start + b.dur
            for k in b.sites:
                if fin > site_last.get(k, 0):
                    site_last[k] = fin
            bisect.insort(placed, (fin, b.idx, b))
            if b.writes or b.reads:
                bisect.insort(banded, (fin, b.idx, b))
        self.t = max([n.start + n.dur for n in self.nodes] or [0])
        self.peak = _peak_of(self.nodes)
        self.adaptive = any(n.adaptive for n in self.nodes)
        self.is_decode = any(n.is_decode for n in self.nodes)
        return self

    @staticmethod
    def _release(placed, banded, site_last, b):
        """**THE EARLIEST INSTANT `b` COULD LEGALLY START, IGNORING RESOURCES** — `releaseOf`.

        (D1) SITE, λ = 0.  Any shared `(reg, idx)`.  There is no commuting analysis at this layer:
             `SysOp.qubits` is one undifferentiated list with no per-site mode, so RAW, WAR and WAW
             are indistinguishable and every op on a qubit is read-modify-write.
        (D2) RECORD, λ = 0.  Overlapping evaluated bands, in ALL THREE directions.  ★ This is the
             first time `->` / `<-` are LOAD-BEARING — nothing in this repo read `writes` as a
             dependency before.  Under the single-assignment record discipline WAW and WAR should
             never fire, so a hit there is a DEFECT in this emitter's band allocation.
        (D3) REACTION, λ = react.  An `adaptive` instruction after ANY earlier decode.  ⚠ DEAD ON
             THIS CORPUS — nothing here sets `adaptive` — and written anyway so the emitter does not
             quietly diverge from the checker the day something does.

        ⚠ NO OPCODE SPECIAL CASE APPEARS ANYWHERE IN HERE.

        ★ THE SITE TERM IS A DICTIONARY LOOKUP, NOT A SCAN, AND IT IS EXACT.  `relEnd .site = siteFin`
          and `siteHold == dur` in this model, so a site edge and a record edge release at the same
          instant and `max` over the two is the same number the fold computes.
        """
        rel = 0
        for k in b.sites:
            f = site_last.get(k, 0)
            if f > rel:
                rel = f
        if b.writes or b.reads:
            # ⚠ ONLY THE SUFFIX WITH `fin > rel` CAN RAISE THE RELEASE, so the rest is skipped —
            #   an EXACT optimization, not an approximation: `max(rel, fin) = rel` when `fin ≤ rel`.
            for (fin, _, a) in banded[bisect.bisect_right(banded, (rel, MAXIDX, None)):]:
                if (any(_bands_overlap(r, w) for r in b.reads for w in a.writes)
                        or any(_bands_overlap(w, x) for w in b.writes for x in a.writes)
                        or any(_bands_overlap(w, r) for w in b.writes for r in a.reads)):
                    if fin > rel:
                        rel = fin
        if b.adaptive:
            for (fin, _, a) in placed:
                if not a.is_decode:
                    continue
                if a.sites & b.sites:
                    continue            # a SITE edge already orders them, at λ = 0
                if fin + REACT > rel:
                    rel = fin + REACT
        return rel

    def _place(self, placed, b, rel):
        """The first candidate instant ≥ `rel` at which `b` fits — `candidates` + `fitsAt`.

        ★★★ THIS IS WHAT MAKES `tightAt` TRUE BY CONSTRUCTION.  Either `start == rel`, or every
        earlier candidate was infeasible.  The candidate set is the release plus every breakpoint
        above it, and the breakpoints are exactly where the load can jump — so testing them is
        complete: if ANY instant in `[rel, start)` fitted, a CANDIDATE would (`Schedule.lean` §6,
        `candidate_witnesses_earlier_start`).
        """
        if self._fits(placed, b, rel):
            return rel
        # ⚠ ONLY BREAKPOINTS ABOVE `rel` ARE CANDIDATES, and a task with `fin ≤ rel` contributes
        #   neither of its two (its start is ≤ its fin ≤ rel) — so the ACTIVE SUFFIX is the whole
        #   candidate set, exactly.
        act = placed[bisect.bisect_right(placed, (rel, MAXIDX, None)):]
        cands = sorted(set(u for (fin, _, a) in act for u in (a.start, fin) if u > rel))
        for c in cands:
            if self._fits(placed, b, c):
                return c
        # ⚠⚠ NOTHING FITS ANYWHERE — the task ALONE exceeds a ceiling, so no schedule of any shape
        #    admits it.  Placed after everything (where the load is the background alone) and
        #    COUNTED, because a placement that cannot be honoured is a finding, not a rounding.
        self.over_cap += 1
        return placed[-1][0] if (placed and placed[-1][0] > rel) else rel

    @staticmethod
    def _fits(placed, b, t):
        """**COULD `b` RUN OVER `[t, t + dur)` WITHOUT VIOLATING ANYTHING?** — `fitsAt`.

        ⚠ WHOLE-WINDOW, NOT SINGLE-INSTANT.  A placed task may START inside `b`'s window, so the
        load is not maximal at `t` and testing `t` alone would certify a placement that
        oversubscribes halfway through.  Finite because the load only jumps at starts and ends —
        and only STARTS can raise it, which is why the sweep below is exact.

        ⚠⚠ `b` IS EXCLUDED FROM ITS OWN LOAD.  Here that is free (it is not in `placed` yet); in the
        checker it is the single line `others` and without it `scheduleFeasible` is identically
        FALSE on any op that names a qubit — i.e. every op in the corpus.
        """
        hi = t + b.dur
        cur = list(BG)
        evs = []
        # ★ THE ACTIVE SUFFIX ONLY — a task already finished by `t` is in neither the load nor the
        #   site conjunct, and `placed` is ordered by `fin`, so it is one slice.
        act = placed[bisect.bisect_right(placed, (t, MAXIDX, None)):]
        for (afin, _, a) in act:
            if a.start > t and a.start >= hi:
                continue
            if a.start <= t:
                for i in range(NRES):
                    cur[i] += a.demand[i]
                if afin < hi:
                    evs.append((afin, 0, a.demand))
            else:
                evs.append((a.start, 1, a.demand))
                if afin < hi:
                    evs.append((afin, 0, a.demand))
        peak = list(cur)
        if evs:
            evs.sort(key=lambda e: (e[0], e[1]))   # ENDS before STARTS at a shared instant
            for (_, is_start, d) in evs:
                for i in range(NRES):
                    cur[i] += d[i] if is_start else -d[i]
                    if cur[i] > peak[i]:
                        peak[i] = cur[i]
        for i in range(NRES):
            c = CAP[i]
            if c is not None and peak[i] + b.demand[i] > c:
                return False
        # ⚠ THE SITE CONJUNCT.  It can never bite against the PLACED PREFIX — `rel` already
        #   dominates every shared site's `siteFin` — but it is written because the predicate it
        #   mirrors has it, and because the day `siteHold > dur` (a route guard with a `licenses`
        #   clause) it starts biting and its absence would be silent.
        for (afin, _, a) in act:
            if t + b.dur <= a.start:
                continue
            if b.sites & a.sites:
                return False
        return True

    # ── the footprint of the whole region, at an arbitrary parameter point ────────────────────
    def footprint(self, env):
        sites, writes, reads = set(), [], []
        for n in self.nodes:
            s, w, r = n.footprint(env)
            sites |= s
            writes += w
            reads += r
        return sites, writes, reads

    # ── rendering ────────────────────────────────────────────────────────────────────────────
    def render(self, base=None):
        """The region's lines, **IN START ORDER**, `(start, idx)`-sorted."""
        self.finalize()
        b = self.base if base is None else base
        out = []
        for n in sorted(self.nodes, key=lambda n: (n.emit_key(), n.emit_reach(), n.idx)):
            out.extend(n.render(b, self.indent))
        return out + self.raws

    @property
    def lines(self):
        return self.render()


class Gadget:
    """A callable region: its formals, its scheduled body, and the summary a caller prices it by.

    ⚠ THE SPAN, THE PEAK, `adaptive` AND `isDecode` ARE ARGUMENT-INDEPENDENT — every hold here is a
    machine constant and every declared band length is a literal — so they are computed ONCE.  Only
    the FOOTPRINT moves with the arguments, and that is cached per evaluated argument tuple.
    """
    __slots__ = ("name", "formals", "block", "span", "peak", "adaptive", "is_decode", "_fp")

    def __init__(self, name, formals, block):
        block.finalize()
        self.name, self.formals, self.block = name, formals, block
        self.span = max(1, block.t)
        self.peak, self.adaptive, self.is_decode = block.peak, block.adaptive, block.is_decode
        self._fp = {}

    def footprint(self, actuals, env):
        # ⚠ THE AMBIENT ENV IS PART OF THE KEY.  A gadget body should reference only its own formals
        #   and loop variables, but "should" is not a check: if a free name in the body resolves
        #   differently under two callers' envs, a key on the actuals alone would hand the second
        #   caller the FIRST one's footprint and the dependence edges would be about the wrong
        #   qubits.  `env` is small (the witness plus the enclosing formals), so this costs nothing.
        key = (actuals, tuple(sorted(env.items())))
        hit = self._fp.get(key)
        if hit is None:
            e2 = dict(env)
            for (f, a) in zip(self.formals, actuals):
                e2[f] = a
            hit = self.block.footprint(e2)
            self._fp[key] = hit
        return hit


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
        b.op("alloc_ancilla", hold_alloc(1), [a], kind="allocAncilla")
        if isX:
            b.op("H", HOLD_1Q, [a], kind="gate1q")
        b.op("route", hold_route(1 + len(supp)), [a] + ds, kind="route")
        for d_ in ds:
            b.op("CNOT", HOLD_2Q, [a, d_] if isX else [d_, a], kind="gate2q")
        # ★ EACH CHECK WRITES ITS OWN PARITY BIT, and it is DECLARED.  `SysOp.writes` exists because
        #   a decoder's input size reconstructed from `rounds x patches x checks` reports the MODEL's
        #   number whatever the program does — measurably so: "the VM's syndrome figure was invariant
        #   to an 8x swing in decode volume".  ⚠ `90_PhysExtraction_d3` declares none, so its
        #   `decode_bits: 0` is a claim about nothing; this corpus states the volume.
        b.op("measure  basis=" + str(BASIS_X if isX else BASIS_Z), HOLD_MEAS, [a],
             writes=[band(add(cb, lit(k)), lit(1))], consumes=[a], kind="measure")
    return b.finalize()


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
    inner = b.sub(extra_indent=2)
    for p in range(patches):
        inner.call("surfaceRound", [
            var("d%d" % p),
            add(ab, lit(CHECKS_PER_PATCH * p)),
            add(add(cb, mul(var(v), lit(CHECKS_PER_PATCH * patches))),
                lit(CHECKS_PER_PATCH * p)),
        ])
    # ★ THE PERIOD IS THE BODY'S **SCHEDULED** SPAN now, not `patches × SURFACE_ROUND_SPAN`.
    #   ⚠⚠ AND ON THIS CORPUS THE TWO ARE EQUAL, FOR A REASON WORTH STATING: the `patches` calls sit
    #      on distinct FORMALS `d0`, `d1`, … which the site key EVALUATES, and an unbound formal
    #      evaluates to `0` — so every one of them names `d[0 … d²-1]` and (D1) serializes them.  A
    #      design note predicted these would "collapse to concurrent calls bounded only by gates and
    #      routes"; that prediction is REFUTED by the evaluated-key rule, and the rule is the
    #      CHECKER's.  Scheduling them concurrently here would emit a region `Schedule.lean` refuses.
    inner.finalize()
    period = max(1, inner.t)
    # ⚠⚠⚠ **`ns`, NOT `µs` — `period` IS ALREADY IN NANOSECONDS.**  The only one of the three
    #   loop emitters (cf. `lower_block`) that mislabelled its unit, and HARMLESS only because
    #   `QParamSpecSys.windows` discarded the unit too.  The moment `Time.toNs` was wired in,
    #   every generated listing spread its trips 1000× apart: `10_DJ`'s peak live count moved
    #   44 → 75 and `20_Grover` stopped computing at all.  TWO BUGS THAT CANCELLED.
    b.loop("for 0 \u2264 %s < %d every %d ns:" % (v, rounds, period), inner, v, period, rounds)
    return b.finalize()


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
        b.op("alloc_ancilla", hold_alloc(n), sites, kind="allocAncilla")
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
        b.op("route", hold_route(len(sites)), sites, kind="route")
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
        #    ⚠⚠ **THE "EXTRACTIONS MAY SHARE THAT REGION" ARGUMENT USED TO REST ON THE SERIAL CLOCK
        #       AND NO LONGER DOES.**  It read: "each check is `alloc_ancilla … measure … consumes`
        #       and the schedule is SERIAL, so no two extractions are ever live at once."  The clock
        #       is a GREEDY SCHEDULER now, so that premise is gone — and the sharing is still sound,
        #       for a better reason: two extraction calls at the same `extbase` name the same
        #       `a[…]` sites, so (D1) draws a SITE EDGE between them and the scheduler serializes
        #       them on the ancillas they actually contend for.  It is DISCOVERED, not assumed.
        # ★ THE GADGET IS BUILT ON DEMAND, HERE, because the caller needs its SPAN and its FOOTPRINT
        #   to place the call — and the prelude is assembled from the same table afterwards, so the
        #   text and the schedule cannot describe two different gadgets.
        gname = "extractP%dR%d" % (patches, rounds)
        if gname not in GADGETS:
            GADGETS[gname] = Gadget(gname, extract_formals(patches),
                                    emit_extract_gadget(patches, rounds))
        b.call(gname, bases + [ctx["extbase"], lo], GADGETS[gname])
        return

    if k == "decode":
        # ★ THE DECODER IS A SYSTEM CALL AND IT NAMES THE BAND IT INGESTS.  `SysOp.reads` is the
        #   field whose absence left the VM's syndrome figure "invariant to an 8x swing in decode
        #   volume": a quantity the listing does not state cannot be verified, only assumed.
        lo, hi = parse_idx(st.lo), parse_idx(st.hi)
        rounds = parse_idx(st.rounds)
        width = lit(max(0, ev(hi, ctx["env"]) - ev(lo, ctx["env"])))
        b.op("decode_syndrome  rounds=" + fmt(rounds), HOLD_DECODE, [asite(ctx["ancbase"])],
             reads=[band(lo, width)], kind="decodeSyndrome")
        return

    if k == "split":
        # ★ CLOSING THE SEAM FOLDS THE OUTCOME INTO THE PAULI FRAME.
        #   ⚠ NOT a measurement: the seam's outcome was already read by the `extract` above, and
        #   charging it again here is the double-count `stmtMeasurements` was caught making.
        fs = factors_of(st.factors)
        sites = [qsite(patch_expr(r, blk, ctx)) for (_, r, blk, _) in fs] or [qsite(lit(0))]
        b.op("pauli_frame_update", HOLD_FRAME, sites, kind="pauliFrameUpdate")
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
            b.op("request_magic  factory=0", HOLD_MAGIC, [asite(add(dest, lit(j)))],
                 kind="requestMagic")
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
        # ⚠⚠ **`ctx["gadget_span"].get(st.name, 0)` STOOD HERE AND PRICED AN UNKNOWN CALLEE AT ZERO.**
        #    A gadget nobody could resolve cost nothing, occupied nothing and named no site — so it
        #    disappeared from the schedule, from the makespan and from every dependence edge with
        #    every check still green.  `Block.call` now REFUSES an undeclared callee, which is what
        #    the `.sysprog` parser does too.
        b.call(st.name, args)
        return

    raise AssertionError("no lowering for %r" % k)


def lower_block(stmts, b, ctx):
    """Lower a statement list into block `b`."""
    for st in stmts:
        if st.kind == "for":
            lo, hi = parse_idx(st.lo), parse_idx(st.hi)
            # ★★ A LOOP BODY IS ITS OWN REGION, SCHEDULED ON ITS OWN RELATIVE CLOCK, and the
            #    PERIOD IS ITS SCHEDULED SPAN — the same probe idiom as before, except that the probe
            #    now `finalize()`s (greedy) instead of reporting a serial sum.  `periodCoversBody`
            #    is the obligation this discharges: `windows` visits only the LAST trip, so a period
            #    shorter than the body silently overlaps trips that no column ever compares.
            # ★ AND IT IS LOWERED **ONCE**.  The old shape lowered the body twice — a throwaway probe
            #   for the span, then again with the trip offset folded into every time — because the
            #   offset had to be baked into the text at lowering time.  A region now renders LAZILY
            #   from a base supplied at emission, so one lowering answers both questions.
            #   ⚠ THAT ALSO ENDS A DOUBLE COUNT: `width_mismatch`, `tabled_magic` and `wide_magic`
            #     are appended DURING lowering, so every statement inside a `for` was counted twice
            #     in the header this file writes.  Those figures now halve on any looping listing.
            inner = b.sub()
            lower_block(st.body, inner, ctx)
            inner.finalize()
            period = max(1, inner.t)
            trips = max(0, ev(hi, ctx["env"]) - ev(lo, ctx["env"]))
            # ⚠ THE BODY'S TIMES CARRY THE TRIP OFFSET.  `QParamSpecSys.windows` visits a loop body
            #   at `(trips - 1) * period` and then reads each op's own `startAt`, so a body written
            #   at trip-relative times reports the LAST trip at the FIRST trip's clock.  That arm was
            #   wrong for exactly this reason once already and under-reported a looping schedule's
            #   makespan BY ITS TRIP COUNT.  `_Loop.render` folds `v*period` into the body's base.
            b.loop("for %s ≤ %s < %s every %d ns:" % (fmt(lo), st.v, fmt(hi), period),
                   inner, st.v, period, trips)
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
                inner = b.sub()
                lower_block(body, inner, ctx)
                inner.finalize()
                period = max(1, inner.t)
                # ⚠ ONE TRIP, NOT `ev(guard)`.  The guard is an Iverson bracket and its VALUE at
                #   the witness is 0 or 1, but the arm's text exists either way; charging one period
                #   is what the serial clock did and it is the conservative direction for a span.
                b.loop("for 0 ≤ %s < %s every %d ns:" % (nm, fmt(guard), period),
                       inner, nm, period, 1)
        else:
            lower_stmt(st, b, ctx)


# ═══════════════════════════════════════════════════════════════════════════════════════════════
# §5.  THE FILE.
# ═══════════════════════════════════════════════════════════════════════════════════════════════

HOLDS_LINE = ("# holds gate1q=%d gate2q=%d measure=%d transit=%d request_ancilla=%d "
              "request_magic=%d decode_syndrome=%d pauli_frame_update=%d"
              % (HOLD_1Q, HOLD_2Q, HOLD_MEAS, HOLD_TRANSIT, HOLD_REQ_ANC,
                 HOLD_MAGIC, HOLD_DECODE, HOLD_FRAME))


def program_patch_count(program, env):
    """How many LOGICAL PATCHES the program declares — the prefix sum of its register widths.

    ★ NEEDED BEFORE ANYTHING IS LOWERED, because it is the DECODER BACKGROUND (`idle_extract
    patches=N`) and `Schedule.lean` §4 charges that background in EVERY region, gadget bodies
    included.  A gadget scheduled against the machine's full `decoders` and then called under the
    program's background would exceed the cap; effective capacity is `cap − background`, uniformly.
    """
    if program is None:
        return 0
    base = 0
    for p in split_top(program.regs, ","):
        m = re.match(r"^\S+\[(.*)\]\s+([A-Za-z_][A-Za-z0-9_]*)$", p.strip())
        if m:
            base += ev(parse_idx(m.group(1)), env)
    return base


def schedule_header(over_cap):
    """The `# schedule …` block of a listing's header — WHAT THE CLOCK IS, IN THE FILE'S OWN TEXT.

    ⚠ A reader who cannot tell a serial listing from a scheduled one by reading it has to take the
    emitter's word for it, and this whole layer exists so that nobody has to.
    """
    if SERIAL_REASON:
        return [
            "# \u26a0\u26a0\u26a0 **THIS LISTING IS STILL SERIAL, AND THE REASON IS A PROPERTY OF",
            "#   THE ARTIFACT, NOT OF THE COMPILER**: %s." % SERIAL_REASON,
            "#   No instant of any schedule admits any instruction, so `fitsAt` is identically",
            "#   FALSE and a greedy pass would spend O(n\u00b2) testing every breakpoint for every",
            "#   task only to report the serial answer.  \u26a0 THE REPAIR IS A MACHINE THAT CAN RUN",
            "#   THIS PROGRAM, NOT A WIDER CEILING IN THE COMPILER — widening a preset until an",
            "#   infeasible listing fits is the vacuity this layer exists to refuse.",
            "# schedule caps gates=%d routes=%d decoders=%d factories=%d bandwidth=%d" % CAP,
            "# schedule background decoders=%d  \u21d2 INFEASIBLE, SERIAL"
            % BG[RES.index("decoders")],
        ]
    out = [
        "# \u2605\u2605\u2605 AND THE SCHEDULE IS A **GREEDY LIST SCHEDULE**, NOT A SERIAL CLOCK.",
        "#   Every instruction starts at the earliest instant at or after the release time of its",
        "#   dependences at which it FITS — against the five axes below, whole-window, with the",
        "#   instruction excluded from its own load.  \u26a0 THREE DEPENDENCE RULES AND NO OPCODE",
        "#   SPECIAL CASE: a shared site `(register, EVALUATED index)`; an overlapping record band",
        "#   in either direction; and an `adaptive` instruction after a decode.  The model is",
        "#   `FormalRV/QParamSpecSys/Schedule.lean`, which is also the CHECKER for this text.",
        "#   \u26a0 A `call` is ONE node holding the callee's whole footprint for the callee's",
        "#     whole declared span — the callee is NOT inlined, and that is conservative.",
        "#   \u26a0 `idle_extract` is BACKGROUND: excluded from the task list and from site",
        "#     exclusion, but %d decoder lanes of constant load subtracted from the ceiling."
        % BG[RES.index("decoders")],
        "# schedule caps gates=%d routes=%d decoders=%d factories=%d bandwidth=%d" % CAP,
        "#",
        "# \u26a0\u26a0\u26a0 **TWO DEPENDENCES THIS LISTING DOES NOT DECLARE, AND THE SCHEDULER",
        "#   THEREFORE DOES NOT HONOUR.**  A serial clock supplied them by accident; a greedy one",
        "#   does not, so they are visible for the first time — as REORDERINGS in the text below.",
        "#   1. `decode_syndrome` \u2192 `pauli_frame_update`.  Closing a seam folds the decoder's",
        "#      VERDICT into the Pauli frame, but a `decode_syndrome` declares no verdict band and",
        "#      the frame update names only `q[…]` — so neither a site edge nor a record edge",
        "#      exists between them, and a frame update may now PRECEDE its own decode.",
        "#      \u2605 The grammar HAS the channel: `adaptive=1` plus rule (D3), which orders an",
        "#        adaptive instruction after every earlier decode by the reaction latency.  NO",
        "#        instruction in this corpus sets it, so (D3) is written, checked and DEAD.",
        "#   2. `route` (a merge) \u2192 the `extract` that measures its seam.  The route names",
        "#      `q[…]` patch indices; the extraction names `d[…]` data qubits and its own `a[…]`",
        "#      ancillas.  Disjoint sites \u21d2 no edge \u21d2 they may run concurrently.",
        "#   \u26a0 NEITHER IS A SCHEDULER BUG.  The dependence model is `Schedule.lean` \u00a73,",
        "#     which is the CHECKER; an opcode special case here would place instructions later",
        "#     than `tightAt` permits and the tightness obligation would then refuse this file.",
        "#     The repair is in the ARTIFACT — declare the dependence — not in the emitter.",
    ]
    if over_cap:
        out += [
            "#",
            "# \u26a0\u26a0 %d INSTRUCTION(S) EXCEED A CEILING ON THEIR OWN — no instant of any"
            % over_cap,
            "#   schedule admits them, so they were placed after everything else and COUNTED here",
            "#   rather than rounded away.  A demand larger than the supply is a finding.",
        ]
    return out


def compile_file(qec_path):
    """Compile one `.qec` TEXT into one `.sysprog` TEXT."""
    global ENV, BG, SERIAL_REASON
    src = io.open(qec_path, encoding="utf-8").read()
    params, witness, gadgets, program, dist = read_qec(qec_path)
    # ★★★ THE PARAMETER POINT AND THE BACKGROUND COME FIRST, BEFORE THE CODE POINT.
    #     `configure_distance` SCHEDULES the Clifford prelude, so a prelude built at the wrong `ENV`
    #     keys its sites on the wrong integers, and one built at the wrong `BG` prices the decoder
    #     axis against capacity the program has already spent.
    ENV = dict(witness)
    # ⚠ `idle_extract` IS THE ONLY BACKGROUND THIS CORPUS HAS, and it loads exactly one axis.
    BG = tuple(program_patch_count(program, ENV) if r == "decoders" else 0 for r in RES)
    # ★ AND IF THE BACKGROUND ALONE BUSTS A CEILING, THIS FILE IS UNSCHEDULABLE AGAINST THIS
    #   MACHINE — say so, keep the serial clock, and do not pretend.  See `SERIAL_REASON`.
    SERIAL_REASON = None
    for i in range(NRES):
        if CAP[i] is not None and BG[i] > CAP[i]:
            SERIAL_REASON = ("its idle-extraction background needs %d %s and the machine has %d"
                             % (BG[i], RES[i], CAP[i]))
            break
    # ★★★ THE CODE POINT COMES FROM THE SOURCE — every `emit_*` below reads
    #     `D` / `CHECKS_PER_PATCH` / `PATCH_QUBITS` / `SURF_CHECKS` off the module.
    configure_distance(dist)
    over_cap = 0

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
        # ★ THE GADGET GOES INTO THE ONE TABLE `Block.call` READS.  A later gadget calling an
        #   earlier one prices it by its SCHEDULED span and its own footprint — and a call to a
        #   gadget declared LATER is now a refusal rather than a silent zero.
        gad = Gadget(g.name, formals, b)
        GADGETS[g.name] = gad
        ctx["gadget_span"][g.name] = gad.span
        over_cap += b.over_cap
        emitted.append((g.name, formals, gad.span, b.render()))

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
        pb.finalize()
        over_cap += pb.over_cap
        prog_lines, prog_span = pb.render(), pb.t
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
    # ★★ READ OUT OF THE **SAME TABLE THE CALLERS WERE PRICED AGAINST**, not rebuilt.  Rebuilding
    #    them here is how a text and a schedule come to describe two different gadgets: the caller
    #    would hold the span and footprint of one construction and the reader would parse another.
    pre_gads = ([GADGETS["surfaceRound"]]
                + [GADGETS["extractP%dR%d" % (pr[0], pr[1])] for pr in sorted(ctx["need"])])
    prelude = [(g.name, g.formals, g.span, g.block.render()) for g in pre_gads]
    over_cap += sum(g.block.over_cap for g in pre_gads)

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
    hdr.append("#")
    hdr.extend(schedule_header(over_cap))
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
        out = os.path.join(_outdir or SYSDIR, nm + ".sysprog")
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
        out = os.path.join(_outdir or SYSDIR, nm + ".sysprog")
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
