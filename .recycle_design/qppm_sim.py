#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""A `.qppm` INTERPRETER AND QISKIT CIRCUIT BUILDER — the artifact, executed.

★★ WHY THIS EXISTS.  Every other validator in this directory checks a HAND-WRITTEN model of a PPM
gadget (`validate_ppm_quarter_arm.py`, `validate_ppm_composite_gate.py`).  None of them reads a
`.qppm` file.  So "the gadgets are validated" has never meant "the shipped artifact does what its
spec says" — it meant "a Python transcription of what we believe the artifact contains does".
This module closes that gap by parsing `FormalRV/PPM/Examples/*.qppm` itself.

⚠⚠ THE LEAF DICTIONARY HERE MUST BE THE ONE `QParamPPM/ToCirc.lean` USES, OR THIS VALIDATES A
FICTION.  It is:

    measure P -> m[k]   basis-change (X↦H, Y↦S†;H) ; CNOT ladder onto a FRESH |0> ancilla ;
                        measure that ancilla ; undo the basis change
    prepare |Y+> -> a   H ; S   from |0>
    prepare |T>  -> a   H ; T   from |0>
    frame P             the Pauli product itself
    when m[k]: body     body, classically controlled on slot k

★ FRESH SLOTS, NOT `anc[0]`/`m[0]` AS WRITTEN.  The surface reuses `anc[0]` and `m[0]` at every
site; `toCircFresh` allocates a distinct wire/slot per site precisely because `Circ.toBaseCom`
writes a record as an XOR into a slot presumed |0>, so reuse would make the second `when m[0]` read
the XOR of two outcomes.  This module allocates fresh too — that is the semantics being validated.
"""
import re
import sys
from dataclasses import dataclass, field

import numpy as np

try:
    sys.stdout.reconfigure(encoding="utf-8")
except Exception:
    pass

# ─────────────────────────────────────────────────────────────────────────────
# §1  THE AST
# ─────────────────────────────────────────────────────────────────────────────

@dataclass
class Prepare:
    species: str          # 'Y+' | 'T'
    reg: str              # 'anc'
    idx: str              # index expression

@dataclass
class Factor:
    kind: str             # 'X' | 'Y' | 'Z'
    reg: str              # 'q' | 'anc'
    idx: str

@dataclass
class Measure:
    factors: list
    creg: str             # 'm' | 'c'
    cidx: str

@dataclass
class Frame:
    factors: list

@dataclass
class When:
    creg: str
    cidx: str
    body: list

@dataclass
class For:
    var: str
    lo: str
    hi: str
    body: list

@dataclass
class If:
    pred: str
    then: list
    els: list = field(default_factory=list)

@dataclass
class PpmRot:
    """★ THE SYMBOLIC-DEPTH ROTATION `ppmrot(pi/2^e) P with k magic states`.

    ⚠⚠ `toCircFresh` REFUSES THIS LEAF, AND SO MUST THIS SIMULATOR.  A rotation of symbolic depth
    has no exact Clifford+T form, so any circuit for it would be FABRICATED — and a validator that
    quietly substituted `RZ(pi/2**e)` would be checking a circuit the Lean model does not admit,
    while reporting a pass.  Carrying it as a node that the flattener raises on keeps the refusal
    set of the two models identical, which is the only way agreement between them means anything.
    """
    text: str

@dataclass
class Call:
    name: str
    args: list
    shift: str            # placement offset expression, '' for id()

@dataclass
class Gadget:
    name: str
    params: list
    body: list

@dataclass
class Spec:
    unit: str
    lines: list

@dataclass
class QppmFile:
    params: list = field(default_factory=list)
    amps: list = field(default_factory=list)
    defines: list = field(default_factory=list)
    qubits: str = "0"
    cwidth: str = "0"
    gadgets: dict = field(default_factory=dict)
    prog: list = field(default_factory=list)
    specs: dict = field(default_factory=dict)
    spec_order: list = field(default_factory=list)


# ─────────────────────────────────────────────────────────────────────────────
# §2  THE PARSER — indentation-based, mirroring `QParamPPM/File.lean`
# ─────────────────────────────────────────────────────────────────────────────

FACTOR_RE = re.compile(r"([XYZ])\s*(q|anc)\[([^\]]*)\]")


def parse_factors(s):
    out = []
    for m in FACTOR_RE.finditer(s):
        out.append(Factor(m.group(1), m.group(2), m.group(3).strip()))
    return out


def indent_of(line):
    return len(line) - len(line.lstrip(" "))


def parse_block(lines, i, base_indent):
    """Return (body, next_i) for every line strictly more indented than base_indent."""
    body = []
    while i < len(lines):
        raw = lines[i]
        if raw.strip() == "":
            i += 1
            continue
        ind = indent_of(raw)
        if ind <= base_indent:
            break
        t = raw.strip()
        if t.startswith("prepare "):
            m = re.match(r"prepare\s+\|([^>]+)>\s*->\s*(q|anc)\[([^\]]*)\]", t)
            if not m:
                raise ValueError(f"bad prepare: {t}")
            body.append(Prepare(m.group(1), m.group(2), m.group(3).strip()))
            i += 1
        elif t.startswith("measure "):
            m = re.match(r"measure\s+(.*?)->\s*(m|c)\[([^\]]*)\]", t)
            if not m:
                raise ValueError(f"bad measure: {t}")
            body.append(Measure(parse_factors(m.group(1)), m.group(2), m.group(3).strip()))
            i += 1
        elif t.startswith("frame "):
            body.append(Frame(parse_factors(t[6:])))
            i += 1
        elif t.startswith("when ") and t.endswith(":"):
            m = re.match(r"when\s+(m|c)\[([^\]]*)\]\s*:", t)
            if not m:
                raise ValueError(f"bad when: {t}")
            sub, i = parse_block(lines, i + 1, ind)
            body.append(When(m.group(1), m.group(2).strip(), sub))
        elif t.startswith("for ") and t.endswith(":"):
            m = re.match(r"for\s+(.*?)\s*<=\s*(\w+)\s*<\s*(.*?)\s*:", t)
            if not m:
                raise ValueError(f"bad for: {t}")
            sub, i = parse_block(lines, i + 1, ind)
            body.append(For(m.group(2), m.group(1).strip(), m.group(3).strip(), sub))
        elif t.startswith("if ") and t.endswith(":"):
            pred = t[3:-1].strip()
            sub, i = parse_block(lines, i + 1, ind)
            els = []
            if i < len(lines) and lines[i].strip() == "else:" and indent_of(lines[i]) == ind:
                els, i = parse_block(lines, i + 1, ind)
            body.append(If(pred, sub, els))
        elif t == "else:":
            break
        elif t == "nop":
            i += 1
        elif t.startswith("ppmrot"):
            body.append(PpmRot(t))
            i += 1
        elif "@" in t:
            m = re.match(r"([A-Za-z_!][\w!]*)\s*\((.*)\)\s*@\s*(\w+)\((.*)\)", t)
            if not m:
                raise ValueError(f"bad call: {t}")
            args = split_top(m.group(2))
            shift = m.group(4).strip() if m.group(3) == "shift" else ""
            body.append(Call(m.group(1), args, shift))
            i += 1
        else:
            raise ValueError(f"unrecognised instruction: {t!r}")
    return body, i


def split_top(s):
    """Split on commas not inside brackets."""
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def parse_qppm(path):
    text = open(path, encoding="utf-8").read().replace("\r", "")
    lines = text.split("\n")
    f = QppmFile()
    i = 0
    while i < len(lines):
        raw = lines[i]
        t = raw.strip()
        if t == "":
            i += 1
            continue
        if raw.startswith("params"):
            f.params = [x.strip() for x in raw[6:].split(",") if x.strip()]
            i += 1
        elif raw.startswith("amps"):
            f.amps = [x.strip() for x in raw[4:].split(",") if x.strip()]
            i += 1
        elif raw.startswith("define"):
            f.defines.append(raw)
            i += 1
            while i < len(lines) and lines[i].startswith(" ") and lines[i].strip():
                f.defines.append(lines[i])
                i += 1
        elif raw.startswith("program["):
            m = re.match(r"program\[q:\s*(.*?),\s*c:\s*(.*?)\]\s*:", t)
            f.qubits, f.cwidth = m.group(1).strip(), m.group(2).strip()
            f.prog, i = parse_block(lines, i + 1, 0)
        elif raw.startswith("gadget "):
            m = re.match(r"gadget\s+([A-Za-z_!][\w!]*)\s*\((.*)\)\s*:", t)
            name = m.group(1)
            params = [x.strip() for x in m.group(2).split(",") if x.strip()]
            b, i = parse_block(lines, i + 1, 0)
            f.gadgets[name] = Gadget(name, params, b)
        elif raw.startswith("spec ") and t.endswith(":"):
            unit = t[5:-1].strip()
            body = []
            i += 1
            while i < len(lines):
                if lines[i].strip() == "":
                    i += 1
                    continue
                if indent_of(lines[i]) == 0:
                    break
                body.append(lines[i])
                i += 1
            f.specs[unit] = body
            f.spec_order.append(unit)
        else:
            i += 1
    return f


# ─────────────────────────────────────────────────────────────────────────────
# §3  ARITHMETIC — the `GExpr` surface that appears inside `q[…]` and `for` bounds
# ─────────────────────────────────────────────────────────────────────────────

def ev(expr, env):
    """Evaluate a GExpr string. ⚠ `-` is MONUS on wire indices in this language."""
    e = expr.strip()
    if e == "":
        return 0
    py = e.replace("·", "*").replace("^", "**")
    try:
        v = eval(py, {"__builtins__": {}}, dict(env))
    except Exception as exc:
        raise ValueError(f"cannot evaluate {expr!r} in {env}: {exc}")
    return int(v)


# ─────────────────────────────────────────────────────────────────────────────
# §4  FLATTENING — the artifact, as a straight-line op list with FRESH slots
# ─────────────────────────────────────────────────────────────────────────────

@dataclass
class FlatPrep:
    species: str
    wire: int
    # ⚠⚠ A `prepare` CAN SIT INSIDE A `when`, AND TREATING IT AS UNCONDITIONAL IS WRONG.
    #   `30_MeasAdder.qppm`'s T-injection implements its S correction as a CONDITIONAL
    #   quarter-rotation gadget — `when m[0]: prepare |Y+> ; measure ; correct` — because a
    #   `frameC` would be deleted by the ground lowering (`3ee49872`: "a Clifford is a
    #   MEASUREMENT").  DJ and Grover put only `frame` inside a `when`, so a condition-free
    #   `FlatPrep` passed both and then silently mis-simulated MeasAdder: the sum lane came back
    #   at probability 0.53125 instead of 1, which reads exactly like a broken artifact.
    cond: list = field(default_factory=list)

@dataclass
class FlatMeas:
    factors: list        # list of (kind, wire)
    slot: int
    #: same reason as `FlatPrep.cond` — the inner gadget's two measurements are conditional too.
    cond: list = field(default_factory=list)

@dataclass
class FlatReset:
    """Return a finished ancilla wire to |0> so it can be reused.

    ⚠ THIS IS A CLAIM, AND THE WALK CHECKS IT.  `validate_ppm_quarter_arm.py` §E measured that a
    quarter-rotation site comes back UNENTANGLED, which is what makes one physical wire equivalent
    to the fresh wire `toCircFresh` allocates.  If that ever failed, resetting would silently
    corrupt the data band — so `exact_walk` verifies PURITY at every reset instead of trusting §E.
    """
    wire: int
    cond: list = field(default_factory=list)

@dataclass
class FlatFrame:
    factors: list
    cond: list           # list of slots this is conditional on (AND of them being 1)

MAX_OPS = 4_000_000


class Refused(Exception):
    """The artifact contains a leaf the semantic arrow refuses. NOT a simulator limitation —
    `ToCirc.lean` refuses the same leaf, and `ppmSpecSat` is FALSE for such a program."""


class Flattener:
    """★ FRESH ANCILLA WIRE AND FRESH RECORD SLOT PER SITE — `toCircFresh`'s semantics."""

    def __init__(self, f, nq):
        self.f = f
        self.nq = nq              # number of program qubits
        self.ops = []
        self.next_anc = nq        # ancillas live above the program's qubits
        self.anc_map = {}         # logical anc index -> physical wire (RECYCLED)
        self.slot_of = {}         # (reg, idx) -> most recent slot
        self.next_slot = 0
        self.n_anc_max = 0

    _cond = []

    def anc_wire(self, idx=0):
        """★ ONE PHYSICAL WIRE PER LOGICAL ANCILLA INDEX, RESET BETWEEN USES.

        `toCircFresh` allocates a fresh wire per site, which is right for a symbolic lowering and
        ruinous for simulation — DJ at n=1 would need 11 wires and 2^19 branches.  The surface
        itself reuses `anc[0]` at every site, and §E measured the site comes back unentangled, so
        one wire is equivalent.  The equivalence is CHECKED at each `FlatReset`, not assumed.
        """
        if idx in self.anc_map:
            w = self.anc_map[idx]
            self.ops.append(FlatReset(w, list(self._cond)))
            return w
        w = self.next_anc
        self.next_anc += 1
        self.anc_map[idx] = w
        self.n_anc_max = max(self.n_anc_max, self.next_anc)
        return w

    def wire(self, fac, env, shift):
        if fac.reg == "q":
            return ev(fac.idx, env) + shift
        # ⚠ `PReg.offset` DISCARDS the placement offset for `anc` — a resource site is not one of
        #   the program's own qubits.  Mirrored here.
        return self.cur_anc

    def run(self, body, env, shift, cond, depth=0):
        if depth > 60:
            raise RecursionError("gadget call depth > 60")
        for st in body:
            if len(self.ops) > MAX_OPS:
                raise MemoryError("op budget exhausted")
            if isinstance(st, Prepare):
                self._cond = list(cond)
                self.cur_anc = self.anc_wire(ev(st.idx, env))
                self.ops.append(FlatPrep(st.species, self.cur_anc, list(cond)))
            elif isinstance(st, Measure):
                facs = [(x.kind, self.wire(x, env, shift)) for x in st.factors]
                slot = self.next_slot
                self.next_slot += 1
                self.ops.append(FlatMeas(facs, slot, list(cond)))
                self.slot_of[(st.creg, ev(st.cidx, env))] = slot
            elif isinstance(st, Frame):
                facs = [(x.kind, self.wire(x, env, shift)) for x in st.factors]
                self.ops.append(FlatFrame(facs, list(cond)))
            elif isinstance(st, When):
                key = (st.creg, ev(st.cidx, env))
                if key not in self.slot_of:
                    raise ValueError(f"`when {st.creg}[{st.cidx}]` before any write to it")
                self.run(st.body, env, shift, cond + [self.slot_of[key]], depth)
            elif isinstance(st, For):
                lo, hi = ev(st.lo, env), ev(st.hi, env)
                for v in range(lo, hi):
                    e2 = dict(env)
                    e2[st.var] = v
                    self.run(st.body, e2, shift, cond, depth)
            elif isinstance(st, If):
                if ev_pred(st.pred, env):
                    self.run(st.then, env, shift, cond, depth)
                else:
                    self.run(st.els, env, shift, cond, depth)
            elif isinstance(st, PpmRot):
                raise Refused(f"ppmrot — an exact Clifford+T form does not exist: {st.text[:50]}")
            elif isinstance(st, Call):
                g = self.f.gadgets.get(st.name)
                if g is None:
                    raise ValueError(f"no gadget `{st.name}`")
                vals = [ev(a, env) for a in st.args]
                e2 = dict(zip(g.params, vals))
                sh = shift + (ev(st.shift, env) if st.shift else 0)
                saved = dict(self.slot_of)
                self.run(g.body, e2, sh, cond, depth + 1)
                self.slot_of = saved
            else:
                raise ValueError(f"unknown statement {st}")


def ev_pred(p, env):
    q = p.replace("·", "*").replace("^", "**").replace("=", "==").replace("!==", "!=")
    q = q.replace("<==", "<=").replace(">==", ">=").replace("====", "==")
    return bool(eval(q, {"__builtins__": {}}, dict(env)))


# ─────────────────────────────────────────────────────────────────────────────
# §5  TWO INDEPENDENT SIMULATORS — and they must agree
#
# ⚠⚠ ONE SIMULATOR CANNOT CATCH ITS OWN BUG.  `validate_ppm_composite_gate.py` compares a gadget
# against the gate it implements; here there is no independent oracle for a whole program, so the
# check is built from two DIFFERENT executions of the same artifact:
#
#   (A) a QISKIT circuit — real mid-circuit measurement, real conditional gates, run on Aer;
#   (B) an exact PROJECTOR walk over every measurement branch, in numpy.
#
# (A) is what the user asked for and is the realistic one; (B) is exact and enumerates ALL
# branches rather than sampling.  Agreement between them is evidence; either alone is not.
# ─────────────────────────────────────────────────────────────────────────────

I2 = np.eye(2, dtype=complex)
XM = np.array([[0, 1], [1, 0]], dtype=complex)
YM = np.array([[0, -1j], [1j, 0]], dtype=complex)
ZM = np.array([[1, 0], [0, -1]], dtype=complex)
PAULI = {"X": XM, "Y": YM, "Z": ZM}


def apply_1q(psi, U, w, n):
    """Apply a 1-qubit matrix on wire `w` of an n-qubit state (wire 0 = most significant)."""
    psi = psi.reshape([2] * n)
    psi = np.tensordot(U, psi, axes=([1], [w]))
    psi = np.moveaxis(psi, 0, w)
    return psi.reshape(-1)


def pauli_string_op(facs, n):
    """Dense operator for a Pauli product given as [(kind, wire)] on n wires."""
    ops = [I2] * n
    for k, w in facs:
        ops[w] = ops[w] @ PAULI[k]
    out = np.array([[1]], dtype=complex)
    for m in ops:
        out = np.kron(out, m)
    return out


def exact_branches(ops, n, psi0, tol=1e-12):
    """(B) Exhaustive projector walk. Returns [(amp_weight, psi, {slot: bit})]."""
    branches = [(1.0, psi0.astype(complex), {})]
    for op in ops:
        nxt = []
        if isinstance(op, FlatPrep):
            for p, psi, rec in branches:
                # |Y+> = H;S|0>   ;   |T> = H;T|0>.  The wire is fresh, hence |0>.
                psi = apply_1q(psi, np.array([[1, 1], [1, -1]]) / np.sqrt(2), op.wire, n)
                ph = 1j if op.species == "Y+" else np.exp(1j * np.pi / 4)
                psi = apply_1q(psi, np.array([[1, 0], [0, ph]], dtype=complex), op.wire, n)
                nxt.append((p, psi, rec))
        elif isinstance(op, FlatMeas):
            P = pauli_string_op(op.factors, n)
            eye = np.eye(2 ** n, dtype=complex)
            for p, psi, rec in branches:
                for bit in (0, 1):
                    proj = (eye + ((-1) ** bit) * P) / 2
                    out = proj @ psi
                    w = float(np.real(np.vdot(out, out)))
                    if w > tol:
                        r2 = dict(rec)
                        r2[op.slot] = bit
                        nxt.append((p * w, out / np.sqrt(w), r2))
        elif isinstance(op, FlatFrame):
            for p, psi, rec in branches:
                if all(rec.get(s, 0) == 1 for s in op.cond):
                    for k, w in op.factors:
                        psi = apply_1q(psi, PAULI[k], w, n)
                nxt.append((p, psi, rec))
        branches = nxt
    return branches


def build_qiskit(ops, n, nslots, init_bits=None, init_state=None):
    """(A) The artifact as a real Qiskit circuit: mid-circuit measurement + conditional Paulis.

    ⚠ THE PAULI MEASUREMENT IS THE LOWERING `ToCirc.lean` USES, not `QuantumCircuit.measure` of a
    Pauli observable: basis-change, CNOT ladder onto a FRESH |0> ancilla, measure the ancilla, undo.
    Validating anything else would validate a different circuit from the one Lean reasons about.
    """
    from qiskit import QuantumCircuit, QuantumRegister, ClassicalRegister

    # ★ ONE PARITY ANCILLA, RESET BEFORE EACH USE — not one per measurement.
    #   A fresh wire per site made DJ at n=1 a 22-qubit dynamic circuit, which Aer cannot simulate
    #   in reasonable time (400s+ for 256 shots).  The parity wire is MEASURED at the end of each
    #   gadget, so it is in a definite computational state and `reset` is exact — the same
    #   recycling argument the exact rail makes, and the exact rail has already verified purity at
    #   every one of these sites.
    qr = QuantumRegister(n + 1, "q")
    cr = ClassicalRegister(max(nslots, 1), "c")
    qc = QuantumCircuit(qr, cr)
    if init_state is not None:
        qc.initialize(init_state, list(range(n)))
    elif init_bits:
        for w, b in enumerate(init_bits):
            if b:
                qc.x(w)
    parity_wire = n  # the single recycled parity ancilla

    import contextlib

    @contextlib.contextmanager
    def guarded(cond):
        """Nest one `if_test` per condition slot — the `when` chain is an AND.

        ⚠ CONDITIONAL `prepare` AND `measure` ARE REAL AND MUST BE GUARDED HERE TOO.  MeasAdder's
        T-injection puts a whole quarter-rotation gadget inside `when m[0]:`; emitting it
        unconditionally is what made the exact rail report the sum lane at 0.53125.
        """
        if not cond:
            yield
            return
        with qc.if_test((cr[cond[0]], 1)):
            if len(cond) == 1:
                yield
            else:
                with qc.if_test((cr[cond[1]], 1)):
                    yield

    for op in ops:
        if isinstance(op, FlatReset):
            # ⚠⚠ DROPPING THIS SILENTLY REUSES A DIRTY ANCILLA.  The flattener recycles one wire
            #   per logical ancilla; the exact rail returns it to |0> (verifying PURITY first).
            #   The Qiskit rail must do the same or it runs a DIFFERENT circuit — and would still
            #   have produced plausible counts, which is the whole failure mode this pair of rails
            #   exists to catch.  `reset` is sound here precisely because the exact rail has
            #   already checked every one of these sites is unentangled.
            with guarded(op.cond):
                qc.reset(op.wire)
        elif isinstance(op, FlatPrep):
            with guarded(op.cond):
                qc.h(op.wire)
                if op.species == "Y+":
                    qc.s(op.wire)
                else:
                    qc.t(op.wire)
        elif isinstance(op, FlatMeas):
            a = parity_wire
            with guarded(op.cond):
                qc.reset(a)
                for k, w in op.factors:
                    if k == "X":
                        qc.h(w)
                    elif k == "Y":
                        qc.sdg(w)
                        qc.h(w)
                for _, w in op.factors:
                    qc.cx(w, a)
                qc.measure(a, op.slot)
                for k, w in op.factors:
                    if k == "X":
                        qc.h(w)
                    elif k == "Y":
                        qc.h(w)
                        qc.s(w)
        elif isinstance(op, FlatFrame):
            with guarded(op.cond):
                for k, w in op.factors:
                    getattr(qc, k.lower())(w)
    return qc




# ─────────────────────────────────────────────────────────────────────────────
# §6  THE EXACT WALK — every branch, merged where the corrections make them agree
#
# ⚠ NAIVE ENUMERATION IS HOPELESS, AND ITS FAILURE MODE IS THE POINT.  DJ at n=1 has 19
# measurements ⇒ 2^19 branches.  But THE ENTIRE PURPOSE OF THE `when m[k]: frame P` CORRECTIONS IS
# THAT THE BRANCHES AGREE — so once a gadget's corrections have run, its four branches carry the
# SAME state and merge into one.  **The peak branch count is therefore a MEASUREMENT of whether
# the corrections work**, not merely an efficiency number: if it stays O(1) they do; if it grows
# like 2^meas they do not.  That is why this algorithm is the right one here.
#
# Three exact reductions:
#   (1) MERGE branches carrying the same state (up to global phase) with the same LIVE record.
#   (2) PRUNE a record bit once no later `when` can read it.
#   (3) RESET a finished ancilla to |0> — with its purity VERIFIED, see `FlatReset`.
# ─────────────────────────────────────────────────────────────────────────────

def apply_pauli(psi, facs, n):
    for k, w in facs:
        psi = apply_1q(psi, PAULI[k], w, n)
    return psi


def _phase_canon(psi, tol=1e-12):
    for z in psi:
        if abs(z) > tol:
            return psi * (abs(z) / z)
    return psi


def _key(psi, rec, ndig=8):
    return (np.round(_phase_canon(psi), ndig).tobytes(), tuple(sorted(rec.items())))


def _reset_wire(psi, w, n, tol=1e-6):
    t = psi.reshape([2] * n)
    t = np.moveaxis(t, w, 0).reshape(2, -1)
    rho = t @ t.conj().T
    tr = float(np.real(np.trace(rho)))
    if tr < 1e-14:
        return psi
    rho = rho / tr
    purity = float(np.real(np.trace(rho @ rho)))
    if purity < 1 - tol:
        raise ValueError(f"ancilla wire {w} came back ENTANGLED (purity {purity:.8f}) — "
                         "reusing it would silently corrupt the data band")
    vals, vecs = np.linalg.eigh(rho)
    v = vecs[:, int(np.argmax(vals))]
    U = np.array([[v[0].conjugate(), v[1].conjugate()], [-v[1], v[0]]], dtype=complex)
    return apply_1q(psi, U, w, n)


HMAT = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)


def _holds(cond, rec):
    """A `when` chain fires only when every slot it names reads 1.  An UNWRITTEN slot reads 0."""
    return all(rec.get(s, 0) == 1 for s in cond)


def exact_walk(ops, n, psi0, max_branches=20000, keep_slots=()):
    """Returns (branches, peak) where branches = [(prob, psi, live_record)].

    `keep_slots` are record slots never pruned — the READOUT slots an `outcomes` clause reads.
    ⚠ Keeping them costs branches (the readout is what makes them distinct), which is why only the
    slots actually named by the clause under test should be kept."""
    # ⚠ EVERY conditional op keeps its slots live, not just `FlatFrame` — a `prepare`/`measure`
    #   inside a `when` reads the same record, and pruning it early would make the condition
    #   read 0 and silently skip the inner gadget.
    last_read = {}
    for i, op in enumerate(ops):
        for s in getattr(op, "cond", []):
            last_read[s] = i

    branches = [(1.0, psi0.astype(complex), {})]
    peak = 1
    for i, op in enumerate(ops):
        nxt = []
        if isinstance(op, FlatReset):
            for p, psi, rec in branches:
                if _holds(op.cond, rec):
                    psi = _reset_wire(psi, op.wire, n)
                nxt.append((p, psi, rec))
        elif isinstance(op, FlatPrep):
            ph = 1j if op.species == "Y+" else np.exp(1j * np.pi / 4)
            S = np.array([[1, 0], [0, ph]], dtype=complex)
            for p, psi, rec in branches:
                if _holds(op.cond, rec):
                    psi = apply_1q(psi, HMAT, op.wire, n)
                    psi = apply_1q(psi, S, op.wire, n)
                nxt.append((p, psi, rec))
        elif isinstance(op, FlatMeas):
            for p, psi, rec in branches:
                # ★ A MEASUREMENT INSIDE A `when` ONLY HAPPENS ON THE BRANCH THAT ENTERS IT.
                #   On the other branch the slot is never written, and `rec.get(s, 0)` reads it
                #   as 0 — which is the right reading: an unwritten record slot is |0>.
                if not _holds(op.cond, rec):
                    nxt.append((p, psi, rec))
                    continue
                Ppsi = apply_pauli(psi, op.factors, n)       # matrix-free: O(2^n), not O(4^n)
                for bit in (0, 1):
                    out = (psi + ((-1) ** bit) * Ppsi) / 2
                    w = float(np.real(np.vdot(out, out)))
                    if w > 1e-13:
                        r2 = dict(rec)
                        r2[op.slot] = bit
                        nxt.append((p * w, out / np.sqrt(w), r2))
        elif isinstance(op, FlatFrame):
            for p, psi, rec in branches:
                if _holds(op.cond, rec):
                    psi = apply_pauli(psi, op.factors, n)
                nxt.append((p, psi, rec))
        else:
            nxt = list(branches)

        merged = {}
        for p, psi, rec in nxt:
            rec = {s: b for s, b in rec.items()
                   if last_read.get(s, -1) > i or s in keep_slots}
            k = _key(psi, rec)
            if k in merged:
                merged[k] = (merged[k][0] + p, merged[k][1], merged[k][2])
            else:
                merged[k] = (p, psi, rec)
        branches = list(merged.values())
        peak = max(peak, len(branches))
        if len(branches) > max_branches:
            raise MemoryError(f"BRANCH EXPLOSION at op {i} ({len(branches)}) — the frame "
                              "corrections are NOT making the branches agree")
    return branches, peak
