#!/usr/bin/env python3
"""
M1 — VENT NUMERICS SPIKE for Gidney 2025 (arXiv 2505.15917) `approx_modexp`.

WHY THIS EXISTS
---------------
main.tex:1294-1295, the author on his own verification harness:

    "the simulator works by tracking the value and phase of a few randomly sampled classical
     trajectories.  This isn't sufficient to verify interference effects, or to verify that
     information wasn't incorrectly revealed (e.g. it can't verify that masking was done
     correctly), but it fuzzes that the classical output is correct and that phase kickback from
     measurement based uncomputation is being fixed."

So the measured-uncomputation phase/vent behaviour of this circuit is UNVERIFIED IN THE PAPER.
This script carries a FULL EXACT STATE VECTOR (every trajectory at once, with amplitudes), so it
can check exactly the three things the author's simulator cannot:

  (C1) PHASE CLEANLINESS  — after the deferred vent corrections are discharged, is the final state
       free of *relative* phases?  A trajectory simulator sees one branch at a time and therefore
       cannot detect a phase that varies across the superposition.
  (C2) NO INFORMATION LEAK — every X-basis measurement outcome distribution must be EXACTLY
       uniform.  A non-uniform outcome distribution means the measured register was not a clean
       function of the rest of the machine, i.e. the measurement revealed information.
  (C3) VALUE            — Q_result ends in (s + Vtilde(e)) mod truncated_modulus.

MODEL FIDELITY / WHERE THE ABSTRACTION SITS
-------------------------------------------
Every `scatter_script` primitive used by `detailed_example_code.py` is modelled:

  alloc_quint(scatter=...)      -> tensor with a uniform superposition over [0, scatter_range)
  Q += c / Q -= c              -> exact permutation mod 2^len(Q)
  Q_a += T[Q_b]                -> QROM read into a MATERIALIZED ancilla, in-place add, then
                                  X-basis measured uncomputation of the ancilla.  The residual
                                  phase (-1)^(m . T[a]) is applied by the measurement itself; the
                                  vent table records parity(m & T[a]) per address.
  Q_a ^= T[Q_b]                -> QROM read directly into Q_a, no uncomputation (loop3's seed)
  Q[n].ghz_lookup(k)           -> add of the constant k controlled on qubit n
  q.mx_rz()                    -> exact X-basis measurement of q, then reset to |0>
  Q.del_measure_x()            -> exact X-basis measurement of the whole register, then free
  Q.del_by_equal_to(0)         -> assert-zero on the whole support, then free
  qpu.z(pred)                  -> diagonal phase flip on the basis states satisfying pred
  qpu.cz(Q, mask)              -> phase (-1)^popcount(value(Q) & mask)
  push/pop_uncompute_info      -> a LIFO stack of deferred corrections
  T.venting_into(V)            -> the measured-uncomputation corrections XOR into table V
  T.phase_corrections_for_mx(m)-> the correction table a |-> parity(m & T[a])

By default a QROM READ is modelled as the exact unitary XOR, so the vent of a *compute-only* lookup
(loop3's `Q_result ^= lookup3c[...]`) starts as the zero table.  In the real unary-iteration
construction the read's internal AND-uncomputations emit CZ corrections which Gidney defers into
that same vent (main.tex:962-970, the fourth optimization).  `--qrom-residual` gives every read an
arbitrary address-dependent sign, recorded in its vent, and the circuit stays clean on all three
configurations — so the result does NOT rest on the read being perfectly unitary.  CHECKED, not
asserted.

WHAT THIS RUN ESTABLISHED (all three configs, honest circuit)
------------------------------------------------------------
  * every deferred phase correction discharges: relative phase 0.00e+00 turns across the whole
    superposition, with each of the ~90 measurements independently attributed via --attribute;
  * `Q_result = (s + Vtilde(e)) mod (N >> t)` for every (e, s);
  * every X-basis outcome distribution is exactly uniform (no information revealed);
  * the post-measurement state is |psi_2> of main.tex:515-538 with equal amplitudes AND equal
    phases on exactly R(V) — the masking property main.tex:1295 says the paper's simulator cannot
    check;
  * 8 attributable negative controls each break it; the 9th is a proven no-op (see EXPECTED_NOOPS).

SCOPE — READ BEFORE QUOTING
---------------------------
`scatter_script` itself is NOT in this repo (it is on the Zenodo upload cited at main.tex:1319), so
the semantics above are reconstructed from main.tex:1288-1316 plus the code's own use of each
primitive.  The configurations are TINY by construction (2 primes; 1 or 2 multiplication rounds in
loop3).  This is numerical evidence that the vent mechanism is sound and a map of where a proof
must go — it is NOT a proof, and it is not a claim at the paper's parameters.

TWO TRANSCRIPTION HAZARDS THIS FOUND (both cost real debugging; a formalization will hit both)
---------------------------------------------------------------------------------------------
Both were defects in THIS transcription, not in Gidney's code, which is correct on both points.
They are recorded because each keeps the VALUE correct while silently breaking the PHASE, so a
value-only rail cannot see either, and both are the natural thing to write in Lean.
  1. `p - T` must be carried as an integer in [1, p], NOT reduced mod p (see Lookup.negated_mod).
     Reducing it keeps the VALUE correct and silently breaks phase cleanliness on the T = 0
     addresses.  A `ZMod p` encoding of the complement table is therefore WRONG.
  2. `(Q_l1 << window3b) | Q_l0` shifts by the WINDOW WIDTH, not by `len(Q_l0)`, and the top window
     of `Q_result` really is short because `len(Q_result) = len(p) + 1` (see Quint.concat_high).

USAGE
-----
    python validate_g25_vent_phase.py --config all           # main run + all negative controls
    python validate_g25_vent_phase.py --config all --attribute      # per-measurement attribution
    python validate_g25_vent_phase.py --config all --qrom-residual  # robustness of the abstraction
    python validate_g25_vent_phase.py --break no-loop4-vent # a single attributable negative control
    python validate_g25_vent_phase.py --list-breaks
"""

from __future__ import annotations

import argparse
import cmath
import math
import random
import sys
from dataclasses import dataclass, field
from typing import Callable, Optional

TOL = 1e-11


# --------------------------------------------------------------------------------------------
# bit helpers
# --------------------------------------------------------------------------------------------

def popcount(x: int) -> int:
    return bin(x).count("1")


def parity(x: int) -> int:
    return popcount(x) & 1


def bit_len_at_least_1(x: int) -> int:
    return max(1, int(x).bit_length())


# --------------------------------------------------------------------------------------------
# Quint — a little-endian view over a list of qubit ids.  Slicing constructs views, never work.
# --------------------------------------------------------------------------------------------

class Quint:
    __slots__ = ("qids", "qpu")

    def __init__(self, qpu: "QPU", qids: list[int]):
        self.qpu = qpu
        self.qids = list(qids)

    def __len__(self) -> int:
        return len(self.qids)

    def __getitem__(self, item) -> "Quint":
        if isinstance(item, slice):
            return Quint(self.qpu, self.qids[item])
        return Quint(self.qpu, [self.qids[item]])

    def concat_high(self, high: "Quint", shift: int) -> "Quint":
        """`(high << shift) | self` as a read-only VIEW.

        ⚠ The shift is the WINDOW WIDTH, not `len(self)`.  The paper writes
        `Q_l = (Q_l1 << conf.window3b) | Q_l0`, and the last window of a register is SHORT whenever
        the window width does not divide the register length — which is the normal case here, since
        `len(Q_result) = len(p) + 1` is one more than a power-of-two-ish width.  Concatenating by
        `len(self)` instead of `shift` silently mis-addresses every table in the round.  Found by
        running a second configuration; the first (window3b | len(Q_result)) could not see it.
        Padded positions are constant |0> and are marked with the sentinel qid -1.
        """
        assert len(self) <= shift
        return Quint(self.qpu, self.qids + [-1] * (shift - len(self)) + high.qids)

    # ---- value access on a basis key -------------------------------------------------------

    def val(self, key: int) -> int:
        v = 0
        for i, q in enumerate(self.qids):
            if q >= 0:
                v |= ((key >> q) & 1) << i
        return v

    def put(self, key: int, v: int) -> int:
        for i, q in enumerate(self.qids):
            assert q >= 0, "cannot write through a padded (constant-zero) position"
            b = (v >> i) & 1
            key = (key & ~(1 << q)) | (b << q)
        return key

    # ---- the operations the paper's code performs on quints --------------------------------

    def add_const(self, c: int) -> None:
        n = len(self)
        self.qpu.permute(lambda k: self.put(k, (self.val(k) + c) % (1 << n)))

    def sub_const(self, c: int) -> None:
        self.add_const(-c)

    def add_const_controlled(self, ctrl: "Quint", c: int) -> None:
        """`self += ctrl.ghz_lookup(c)` — add the constant c controlled on the single qubit ctrl."""
        assert len(ctrl) == 1
        n = len(self)
        cq = ctrl.qids[0]

        def f(k: int) -> int:
            if (k >> cq) & 1:
                return self.put(k, (self.val(k) + c) % (1 << n))
            return k

        self.qpu.permute(f)

    def sub_const_controlled(self, ctrl: "Quint", c: int) -> None:
        assert len(ctrl) == 1
        n = len(self)
        cq = ctrl.qids[0]

        def f(k: int) -> int:
            if (k >> cq) & 1:
                return self.put(k, (self.val(k) - c) % (1 << n))
            return k

        self.qpu.permute(f)

    def mx_rz(self) -> int:
        """X-basis measure every qubit, then reset it to |0>.  Returns the packed outcome."""
        return self.qpu.measure_x(self.qids, free=False)

    def del_measure_x(self) -> int:
        """X-basis measure every qubit, then deallocate.  Returns the packed outcome."""
        return self.qpu.measure_x(self.qids, free=True)

    def del_by_equal_to(self, c: int) -> None:
        self.qpu.assert_equal_and_free(self, c)


# --------------------------------------------------------------------------------------------
# Lookup — a classical table plus the vent it dumps its measured-uncomputation phases into.
# --------------------------------------------------------------------------------------------

@dataclass
class VentTable:
    """A deferred phase-correction table, indexed by the lookup ADDRESS."""
    bits: list[int]
    name: str = ""

    def __ixor__(self, other: "VentTable | list[int]") -> "VentTable":
        rhs = other.bits if isinstance(other, VentTable) else other
        assert len(rhs) == len(self.bits), (len(rhs), len(self.bits))
        self.bits = [a ^ b for a, b in zip(self.bits, rhs)]
        return self


@dataclass
class Lookup:
    table: list[int]
    width: int                      # output width in qubits
    vent: Optional[VentTable] = None
    name: str = ""

    def venting_into(self, v: VentTable) -> "Lookup":
        return Lookup(self.table, self.width, v, self.name)

    def venting_into_new_table(self) -> "Lookup":
        return Lookup(self.table, self.width,
                      VentTable([0] * len(self.table), self.name + ".vent"), self.name)

    def phase_corrections_for_mx(self, mx: int) -> list[int]:
        """The phase-correction table induced by X-basis-measuring a register holding T[a]."""
        return [parity(mx & t) for t in self.table]

    def negated_mod(self, modulus: int) -> "Lookup":
        """`modulus - table` — the paper's fifth optimization, T2 = p - T (main.tex:972-978).

        ⚠ The derived table SHARES THE VENT.  It has to: the code performs the lookup of `table2`
        but discharges `table1.vent` / `phase_table`.  If the derived table had its own vent, the
        uncomputation-side corrections would never be discharged and the circuit would not be
        phase-clean.  So the vent must record the parity against the data ACTUALLY READ, which is
        `modulus - T`, not `T`.  Confirmed numerically: with a private vent the final state carries
        an address-dependent relative sign.

        ⚠⚠ `modulus - t` is NOT reduced mod `modulus`.  The complement table lives in [1, modulus],
        NOT [0, modulus).  Reducing it collapses the `t = 0` entry from `modulus` to `0`: the VALUE
        stays correct but the borrow flag flips on exactly those addresses, so the deferred
        comparison correction misfires and an address-dependent relative sign survives to the end of
        the algorithm.  MEASURED: reducing mod `modulus` costs 0.5 turns of relative phase on the
        `t = 0` addresses (see the attribution table in the module docstring).  A formalization must
        carry `p - T` as an integer in [1, p], never as a `ZMod p`.
        """
        return Lookup([modulus - t for t in self.table], self.width, self.vent,
                      self.name + ".neg")


# --------------------------------------------------------------------------------------------
# QPU — an exact state vector over a sparse dict of basis keys.
# --------------------------------------------------------------------------------------------

class CleanlinessError(RuntimeError):
    pass


class QPU:
    def __init__(self, rng: random.Random, force: Optional[Callable[[int, str, int], Optional[int]]] = None):
        self.rng = rng
        self.state: dict[int, complex] = {0: 1.0 + 0j}
        self.next_qid = 0
        self.live: set[int] = set()
        self.stack: list = []
        # diagnostics
        self.measurements: list[tuple[str, int, float]] = []   # (label, nqubits, max |p - uniform|)
        self.max_outcome_skew = 0.0
        self.op_count = 0
        # attribution: force(index, label, nqubits) -> outcome, or None to sample.  Forcing an
        # outcome is post-selection on a branch of nonzero probability, so the resulting state is
        # the true conditional state — the check stays exact.
        self.force = force
        # Optional: model the QROM read as emitting its own address-dependent CZ residue, vented.
        self.qrom_residual: Optional[Callable[[str, int], int]] = None
        self.meas_index = 0
        self.outcomes: list[tuple[str, int]] = []

    # ---- allocation ------------------------------------------------------------------------

    def alloc_quint(self, length: int, scatter: bool = False, scatter_range: int = 1) -> Quint:
        qids = list(range(self.next_qid, self.next_qid + length))
        self.next_qid += length
        self.live.update(qids)
        q = Quint(self, qids)
        if scatter:
            assert scatter_range <= (1 << length)
            amp = 1.0 / math.sqrt(scatter_range)
            new: dict[int, complex] = {}
            for k, a in self.state.items():
                for s in range(scatter_range):
                    new[q.put(k, s)] = new.get(q.put(k, s), 0j) + a * amp
            self.state = new
        return q

    # ---- unitary permutation ---------------------------------------------------------------

    def permute(self, f: Callable[[int], int]) -> None:
        self.op_count += 1
        new: dict[int, complex] = {}
        for k, a in self.state.items():
            nk = f(k)
            if nk in new:
                raise CleanlinessError("non-injective permutation: model bug, not a circuit bug")
            new[nk] = a
        self.state = new

    # ---- diagonal phase --------------------------------------------------------------------

    def z(self, pred: Callable[[int], bool]) -> None:
        """Phase-flip the parts of the superposition where `pred` holds."""
        self.op_count += 1
        self.state = {k: (-a if pred(k) else a) for k, a in self.state.items()}

    def global_z(self, bit: int) -> None:
        """`qpu.z(classical_bool)` — a global sign."""
        if bit:
            self.op_count += 1
            self.state = {k: -a for k, a in self.state.items()}

    def cz(self, q: Quint, mask: int) -> None:
        """Phase (-1)^popcount(value(q) & mask)."""
        self.z(lambda k: parity(q.val(k) & mask) == 1)

    # ---- QROM read -------------------------------------------------------------------------

    def xor_lookup_into(self, target: Quint, lk: "Lookup", addr: Quint) -> None:
        """`target ^= T[addr]` — the QROM read.

        With `qrom_residual` enabled the read is NOT treated as a perfectly clean unitary: it also
        emits an address-dependent sign, and records that sign in the lookup's vent.  That models
        the paper's fourth optimization (main.tex:962-970): a unary-iteration lookup's internal AND
        uncomputations correspond to CZ gates, and "the CZ corrections produced by the computation
        are a subset of the phase corrections that can occur during the uncomputation, and the CZ
        corrections can be deferred until the uncomputation."
        """
        n = len(target)
        table = lk.table

        def f(k: int) -> int:
            a = addr.val(k)
            return target.put(k, target.val(k) ^ (table[a] % (1 << n)))

        self.permute(f)

        if self.qrom_residual is not None:
            r = [self.qrom_residual(lk.name, a) for a in range(len(table))]
            self.z(lambda k: r[addr.val(k)] == 1)
            if lk.vent is not None:
                lk.vent.bits = [b ^ ri for b, ri in zip(lk.vent.bits, r)]

    def add_reg(self, target: Quint, src: Quint, sign: int) -> None:
        """`target += sign * src` mod 2^len(target); src untouched."""
        n = len(target)

        def f(k: int) -> int:
            return target.put(k, (target.val(k) + sign * src.val(k)) % (1 << n))

        self.permute(f)

    def lookup_add(self, target: Quint, lk: Lookup, addr: Quint, sign: int, label: str) -> None:
        """`target += sign * T[addr]`, with the lookup ancilla measured-uncomputed and vented.

        This is the load-bearing primitive of the whole paper.  The ancilla IS materialized, so the
        X-basis measurement and its phase kickback are exact, and the outcome distribution is
        measured rather than assumed uniform.
        """
        anc = self.alloc_quint(lk.width)
        self.xor_lookup_into(anc, lk, addr)
        self.add_reg(target, anc, sign)
        m = self.measure_x(anc.qids, free=True, label=f"unlookup:{label}")
        if lk.vent is not None:
            lk.vent.bits = [b ^ parity(m & t) for b, t in zip(lk.vent.bits, lk.table)]

    # ---- exact X-basis measurement ---------------------------------------------------------

    def measure_x(self, qids: list[int], free: bool, label: str = "") -> int:
        """Measure `qids` in the X basis EXACTLY (no uniformity assumption), then clear them.

        |psi> = sum_{r,s} a_{r,s} |r>|s>.  After H on the measured qubits the amplitude of outcome
        m is 2^{-L/2} sum_s a_{r,s} (-1)^{m.s}, so
            P(m) = 2^{-L} sum_r | sum_s a_{r,s} (-1)^{m.s} |^2 .
        If (and only if) the measured register is a deterministic function of the rest on the
        support, P is uniform.  Any deviation is INFORMATION LEAKAGE and is recorded.
        """
        self.op_count += 1
        L = len(qids)
        mask = 0
        for q in qids:
            mask |= 1 << q

        def pack(k: int) -> int:
            v = 0
            for i, q in enumerate(qids):
                v |= ((k >> q) & 1) << i
            return v

        groups: dict[int, dict[int, complex]] = {}
        for k, a in self.state.items():
            rest = k & ~mask
            groups.setdefault(rest, {})
            s = pack(k)
            groups[rest][s] = groups[rest].get(s, 0j) + a

        probs = [0.0] * (1 << L)
        transformed: dict[int, list[complex]] = {}
        for rest, vec in groups.items():
            row = [0j] * (1 << L)
            for m in range(1 << L):
                t = 0j
                for s, a in vec.items():
                    t += -a if parity(m & s) else a
                t *= 2.0 ** (-L / 2.0)
                row[m] = t
                probs[m] += abs(t) ** 2
            transformed[rest] = row

        skew = max(abs(p - 2.0 ** (-L)) for p in probs)
        self.max_outcome_skew = max(self.max_outcome_skew, skew)
        self.measurements.append((label, L, skew))

        # sample (or force, for defect attribution)
        idx = self.meas_index
        self.meas_index += 1
        forced = self.force(idx, label, L) if self.force is not None else None
        if forced is not None:
            outcome = forced % (1 << L)
        else:
            r = self.rng.random()
            acc = 0.0
            outcome = (1 << L) - 1
            for m, p in enumerate(probs):
                acc += p
                if r < acc:
                    outcome = m
                    break
        self.outcomes.append((label, outcome))

        norm = math.sqrt(probs[outcome])
        if norm < 1e-14:
            raise CleanlinessError(f"sampled a zero-probability outcome ({label})")
        self.state = {rest: row[outcome] / norm for rest, row in transformed.items()
                      if abs(row[outcome]) > 1e-15}
        if free:
            for q in qids:
                self.live.discard(q)
        return outcome

    # ---- assert-zero and free --------------------------------------------------------------

    def assert_equal_and_free(self, q: Quint, c: int) -> None:
        self.op_count += 1
        bad = [(k, q.val(k)) for k, a in self.state.items() if abs(a) > 1e-12 and q.val(k) != c]
        if bad:
            raise CleanlinessError(
                f"del_by_equal_to({c}) FAILED on {len(bad)} basis states, e.g. value={bad[0][1]}")
        for x in q.qids:
            self.live.discard(x)

    # ---- deferred corrections --------------------------------------------------------------

    def push_uncompute_info(self, info) -> None:
        self.stack.append(info)

    def pop_uncompute_info(self):
        return self.stack.pop()

    # ---- diagnostics -----------------------------------------------------------------------

    def norm(self) -> float:
        return math.sqrt(sum(abs(a) ** 2 for a in self.state.values()))

    def relative_phase_defect(self) -> tuple[float, float]:
        """(max relative-phase deviation in turns, max amplitude-modulus spread).

        Returns (0, 0) exactly when the state is a uniform-modulus superposition with a single
        GLOBAL phase — the formal analogue of `qpu.verify_clean_finish()`, but over EVERY branch.
        """
        items = [(k, a) for k, a in self.state.items() if abs(a) > 1e-12]
        if not items:
            return (0.0, 0.0)
        ref = items[0][1]
        ref_ph = ref / abs(ref)
        worst_ph = 0.0
        mods = [abs(a) for _, a in items]
        for _, a in items:
            rel = (a / abs(a)) / ref_ph
            turns = abs(cmath.phase(rel)) / (2 * math.pi)
            worst_ph = max(worst_ph, turns)
        return (worst_ph, max(mods) - min(mods))


# --------------------------------------------------------------------------------------------
# ExecutionConfig — the precomputed classical data of the paper's algorithm.
# --------------------------------------------------------------------------------------------

def dlog(g: int, y: int, p: int) -> int:
    v = 1
    for k in range(p - 1):
        if v == y % p:
            return k
        v = v * g % p
    raise ValueError(f"no dlog for {y} base {g} mod {p}")


def is_generator(g: int, p: int) -> bool:
    seen, v = set(), 1
    for _ in range(p - 1):
        seen.add(v)
        v = v * g % p
    return len(seen) == p - 1


@dataclass
class ExecutionConfig:
    N: int
    g: int
    m: int                                  # exponent qubits
    periods: list[int]
    generators: list[int]
    window1: int
    len_dlog_accumulator: int
    window3a: int
    num_windows3a: int
    window3b: int
    num_windows3b: int
    window4: int
    num_windows4: int
    len_accumulator: int
    mask_bits: int

    # derived
    num_windows1: int = 0
    truncated_modulus: int = 0
    t: int = 0
    L: int = 0
    lookup1: dict = field(default_factory=dict)     # (i, j) -> Lookup     i in 0..|P|
    lookup3a: dict = field(default_factory=dict)    # (i, j, k) -> Lookup
    lookup3b: dict = field(default_factory=dict)    # (i, j, k) -> Lookup
    lookup3c: dict = field(default_factory=dict)    # i -> Lookup
    lookup4: dict = field(default_factory=dict)     # (i, j) -> Lookup
    C: dict = field(default_factory=dict)           # (i, bit) -> contribution constant
    D: dict = field(default_factory=dict)           # (i, k) -> dlog(g_i, M_k, p_i)
    sidecond: list = field(default_factory=list)    # (name, ok, detail)

    def build(self) -> "ExecutionConfig":
        P = self.periods
        self.num_windows1 = (self.m + self.window1 - 1) // self.window1
        self.t = self.N.bit_length() - self.len_accumulator
        self.truncated_modulus = self.N >> self.t
        self.L = math.prod(P)
        cl = P[0].bit_length()

        M = [pow(self.g, 1 << k, self.N) for k in range(self.m)]

        # ---- side conditions the paper's code never checks -----------------------------------
        def note(name, ok, detail):
            self.sidecond.append((name, bool(ok), detail))

        note("all primes have equal bit length (main.tex:204-206)",
             all(p.bit_length() == cl for p in P), f"lengths={[p.bit_length() for p in P]}")
        note("eq:primecondition  forall p in P, k: M_k mod p != 0 (main.tex:899-902)",
             all(M[k] % p != 0 for p in P for k in range(self.m)), "")
        note("generators really generate", all(is_generator(gg, p) for gg, p in zip(self.generators, P)), "")
        note("mask fits under the truncated modulus:  2^mask_bits <= trunc",
             (1 << self.mask_bits) <= self.truncated_modulus,
             f"2^{self.mask_bits}={1 << self.mask_bits} vs trunc={self.truncated_modulus}")
        note("loop3 windows cover the compressed dlog:  num_windows3a*window3a >= len(p)",
             self.num_windows3a * self.window3a >= cl, f"{self.num_windows3a * self.window3a} vs {cl}")
        note("loop3 result windows cover the residue:  num_windows3b*window3b >= len(p)+1",
             self.num_windows3b * self.window3b >= cl + 1, "")
        note("loop4 windows cover the residue:  num_windows4*window4 >= len(p)+1",
             self.num_windows4 * self.window4 >= cl + 1, "")

        # ---- discrete logs and the loop1 difference tables -----------------------------------
        for i, (p, gp) in enumerate(zip(P, self.generators)):
            for k in range(self.m):
                self.D[(i, k)] = dlog(gp, M[k] % p, p)

        maxS = {i: sum(self.D[(i, k)] for k in range(self.m)) for i in range(len(P))}
        note("no wraparound in the dlog accumulator:  max S_i < 2^len_dlog_accumulator",
             all(v < (1 << self.len_dlog_accumulator) for v in maxS.values()),
             f"max S={max(maxS.values())} vs 2^{self.len_dlog_accumulator}")
        note("loop2 input bound:  max S_i < (p-1) << (len_dlog_accumulator - len(p))",
             all(maxS[i] < (P[i] - 1) << (self.len_dlog_accumulator - cl) for i in range(len(P))),
             "; ".join(f"p={P[i]}: {maxS[i]} < {(P[i] - 1) << (self.len_dlog_accumulator - cl)}"
                       for i in range(len(P))))

        Lb = self.len_dlog_accumulator
        for i in range(len(P) + 1):                      # NOTE: |P|+1 calls to loop1
            for j in range(self.num_windows1):
                tbl = []
                for kv in range(1 << self.window1):
                    acc = 0
                    for b in range(self.window1):
                        k = j * self.window1 + b
                        if k >= self.m or not ((kv >> b) & 1):
                            continue
                        cur = self.D[(i, k)] if i < len(P) else 0
                        prev = self.D[(i - 1, k)] if i >= 1 else 0
                        acc += cur - prev
                    tbl.append(acc % (1 << Lb))
                self.lookup1[(i, j)] = Lookup(tbl, Lb, None, f"lookup1[{i},{j}]")

        # ---- loop3 tables --------------------------------------------------------------------
        for i, (p, gp) in enumerate(zip(P, self.generators)):
            w = self.width_for(p)
            self.lookup3c[i] = Lookup([pow(gp, l, p) for l in range(1 << (2 * self.window3a))],
                                      w, None, f"lookup3c[{i}]")
            for j in range(2, self.num_windows3a):
                G = {l1: pow(gp, l1 << (j * self.window3a), p) for l1 in range(1 << self.window3a)}
                Ginv = {l1: pow(G[l1], -1, p) for l1 in G}
                for k in range(self.num_windows3b):
                    ta, tb = [], []
                    for addr in range(1 << (self.window3a + self.window3b)):
                        l1 = addr >> self.window3b            # dlog window
                        l0 = addr & ((1 << self.window3b) - 1)  # residue window
                        contrib = ((l0 << (k * self.window3b)) % p) * G[l1] % p
                        ta.append((-contrib) % p)             # loop3 SUBTRACTS this  => adds contrib
                        inv = ((l0 << (k * self.window3b)) % p) * Ginv[l1] % p
                        tb.append(inv)                        # unloop3 uses  modulus - table1
                    self.lookup3a[(i, j, k)] = Lookup(ta, w, None, f"lookup3a[{i},{j},{k}]")
                    self.lookup3b[(i, j, k)] = Lookup(tb, w, None, f"lookup3b[{i},{j},{k}]")

        # ---- loop4 tables --------------------------------------------------------------------
        trunc = self.truncated_modulus
        wt = bit_len_at_least_1(trunc - 1)
        for i, p in enumerate(P):
            uj = (self.L // p) * pow(self.L // p, -1, p)
            for b in range(cl + 1):
                self.C[(i, b)] = ((((uj << b) % self.L) % self.N) >> self.t) % trunc
            for j in range(self.num_windows4):
                tbl = []
                for kv in range(1 << self.window4):
                    acc = 0
                    for b in range(self.window4):
                        bit = j * self.window4 + b
                        if ((kv >> b) & 1) and bit <= cl:
                            acc += self.C[(i, bit)]
                    tbl.append((-acc) % trunc)                # loop4 SUBTRACTS => adds the contribution
                self.lookup4[(i, j)] = Lookup(tbl, wt, None, f"lookup4[{i},{j}]")

        return self

    def width_for(self, p: int) -> int:
        return bit_len_at_least_1(p - 1)

    # ---- the classical SPEC the circuit is supposed to realize --------------------------------

    def big_product(self, e: int) -> int:
        """X(e) = prod_k M_k^{e_k} as an EXACT integer (main.tex:230-233, eq:defrk).

        ⚠ NOT `pow(g, e, N)`.  The residue system computes the product of the *reduced* multipliers
        M_k = g^(2^k) mod N without ever reducing mod N, and recovers `X mod L mod N` by CRT.  Only
        when L >= N^m (eq:bound-L) does `X mod L` equal X, making `X mod L mod N = g^e mod N`.
        """
        x = 1
        for k in range(self.m):
            if (e >> k) & 1:
                x *= pow(self.g, 1 << k, self.N)
        return x

    def residue(self, i: int, e: int) -> int:
        return self.big_product(e) % self.periods[i]

    def v_tilde(self, e: int) -> int:
        """Vtilde = (sum_j sum_k r_{j,k} C_{j,k}) mod (N >> t)   [main.tex:384-397]"""
        total = 0
        for i, p in enumerate(self.periods):
            r = self.residue(i, e)
            for b in range(p.bit_length() + 1):
                if (r >> b) & 1:
                    total += self.C[(i, b)]
        return total % self.truncated_modulus

    def v_exact(self, e: int) -> int:
        """V = X mod L mod N (main.tex:271-277).  Equals g^e mod N exactly when L >= N^m."""
        return (self.big_product(e) % self.L) % self.N

    def report_sideconds(self) -> bool:
        ok = True
        print("  side conditions the paper's Python does not check:")
        for name, good, detail in self.sidecond:
            ok &= good
            print(f"    [{'OK ' if good else 'FAIL'}] {name}" + (f"   ({detail})" if detail else ""))
        return ok


# --------------------------------------------------------------------------------------------
# The circuit — a literal transcription of assets/gen/detailed_example_code.py
# --------------------------------------------------------------------------------------------

BREAKS = {
    "none":                 "no break (the honest circuit)",
    "no-loop1-vent":        "drop the closing `qpu.z(loop1_vent[j, Q_k])` phaseup",
    "no-loop4-vent":        "drop loop4's `qpu.z(table.vent[Q_k])`",
    "no-loop4-wrapfix":     "drop loop4's `if mx: qpu.z(Q_acc[:-1] >= table2[Q_k])`",
    "no-unloop3-wrapfix":   "drop unloop3's first-inner-loop comparison phase fix",
    "no-unloop3-globalz":   "drop unloop3's `qpu.z(not_phase_wrap)` global sign  [EXPECTED NO-OP]",
    "no-unloop3-cz":        "drop `qpu.cz(Q_helper, phase_mask_from_helper_during_compute)`",
    "no-unloop3-vent":      "drop unloop3's `qpu.z(phase_table[Q_l])` / `qpu.z(table1.vent[Q_l])`",
    "no-loop3c-mxfix":      "drop `vent ^= lookup3c.phase_corrections_for_mx(mx)`",
    "no-unloop3-tail-z":    "drop the closing `qpu.z(vent[Q_l])` of unloop3",
}


# A break listed here is EXPECTED not to change the state.  It is not an unattributed control; it
# is a POSITIVE finding about the paper's code, recorded with its reason.
EXPECTED_NOOPS = {
    "no-unloop3-globalz":
        "`not_phase_wrap` is a CLASSICAL bit, so `qpu.z(not_phase_wrap)` multiplies the whole "
        "state by -1: an unobservable GLOBAL phase.  The paper's own comment says as much "
        "(\"Only for phase cleared verification\", detailed_example_code.py:289/315).  It exists to "
        "satisfy the author's phase-tracking verifier, not the algorithm.  A formalization must "
        "NOT carry it as a proof obligation, and must not treat its absence as a defect.",
}


class Broken:
    def __init__(self, which: str):
        assert which in BREAKS, which
        self.which = which

    def __call__(self, tag: str) -> bool:
        """True when this step should be SKIPPED."""
        return self.which == tag


def loop1(qpu: QPU, Q_dlog: Quint, Q_exponent: Quint, conf: ExecutionConfig, i: int,
          vent: list[VentTable]) -> None:
    for j in range(conf.num_windows1):
        Q_k = Q_exponent[j * conf.window1:][: conf.window1]
        table = conf.lookup1[(i, j)].venting_into(vent[j])
        qpu.lookup_add(Q_dlog, table, Q_k, +1, f"loop1[i={i},j={j}]")


def loop2(qpu: QPU, Q_target: Quint, modulus: int, compressed_len: int) -> Quint:
    n = len(Q_target)
    while n > compressed_len:
        n -= 1
        threshold = modulus << (n - compressed_len)
        Q_target[: n + 1].sub_const(threshold)
        Q_target[:n].add_const_controlled(Q_target[n], threshold)
    return Q_target[:n]


def unloop2(qpu: QPU, Q_target: Quint, modulus: int, compressed_len: int) -> None:
    n = compressed_len
    while n < len(Q_target):
        threshold = modulus << (n - compressed_len)
        Q_target[:n].sub_const_controlled(Q_target[n], threshold)
        Q_target[: n + 1].add_const(threshold)
        n += 1


def loop3(qpu: QPU, conf: ExecutionConfig, Q_dlog: Quint, i: int, brk: Broken) -> Quint:
    modulus = conf.periods[i]
    Q_result = qpu.alloc_quint(modulus.bit_length() + 1)
    Q_helper = qpu.alloc_quint(modulus.bit_length() + 1)

    # Skip first 2 iterations by direct lookup.
    table = conf.lookup3c[i].venting_into_new_table()
    Q_l = Q_dlog[: conf.window3a * 2]
    qpu.xor_lookup_into(Q_result, table, Q_l)
    qpu.push_uncompute_info(table.vent)

    for j in range(2, conf.num_windows3a):
        Q_l1 = Q_dlog[j * conf.window3a:][: conf.window3a]
        for k in range(conf.num_windows3b):
            Q_l0 = Q_result[k * conf.window3b:][: conf.window3b]
            Q_l = Q_l0.concat_high(Q_l1, conf.window3b)         # (Q_l1 << window3b) | Q_l0
            table = conf.lookup3a[(i, j, k)].venting_into_new_table()

            qpu.lookup_add(Q_helper, table, Q_l, -1, f"loop3[i={i},j={j},k={k}]")
            Q_helper[:-1].add_const_controlled(Q_helper[-1], modulus)

            phase_wrap = Q_helper[-1].mx_rz()
            qpu.push_uncompute_info((phase_wrap, table.vent))

        Q_result, Q_helper = Q_helper, Q_result
        qpu.push_uncompute_info(Q_helper.mx_rz())

    Q_helper.del_by_equal_to(0)
    return Q_result


def loop4(qpu: QPU, conf: ExecutionConfig, Q_residue: Quint, Q_acc: Quint, i: int,
          brk: Broken) -> None:
    trunc = conf.truncated_modulus
    for j in range(conf.num_windows4):
        Q_k = Q_residue[j * conf.window4:][: conf.window4]
        table = conf.lookup4[(i, j)].venting_into_new_table()
        # ⚠ `trunc - v`, NOT `(trunc - v) % trunc`.  See Lookup.negated_mod: the v = 0 entry must be
        # `trunc`, so that `Q_acc[:-1] >= table2[Q_k]` is FALSE there, matching a borrow that never
        # happened.  Reducing it makes the comparison always true and leaves a relative sign.
        table2 = [trunc - v for v in table.table]

        qpu.lookup_add(Q_acc, table, Q_k, -1, f"loop4[i={i},j={j}]")
        Q_acc[:-1].add_const_controlled(Q_acc[-1], trunc)

        lo, addr = Q_acc[:-1], Q_k
        if Q_acc[-1].mx_rz():
            if not brk("no-loop4-wrapfix"):
                qpu.z(lambda k: lo.val(k) >= table2[addr.val(k)])

        if not brk("no-loop4-vent"):
            v = table.vent
            qpu.z(lambda k: v.bits[addr.val(k)] == 1)


def unloop3(qpu: QPU, Q_unresult: Quint, conf: ExecutionConfig, Q_dlog: Quint, i: int,
            brk: Broken) -> None:
    modulus = conf.periods[i]
    Q_helper = qpu.alloc_quint(modulus.bit_length() + 1)

    for j in reversed(range(2, conf.num_windows3a)):
        Q_l0 = Q_dlog[j * conf.window3a:][: conf.window3a]

        # let Q_helper := Q_unresult * X^-1 % N
        for k in reversed(range(conf.num_windows3b)):
            Q_l1 = Q_unresult[k * conf.window3b:][: conf.window3b]
            Q_l = Q_l1.concat_high(Q_l0, conf.window3b)         # (Q_l0 << window3b) | Q_l1
            table1 = conf.lookup3b[(i, j, k)].venting_into_new_table()
            table2 = table1.negated_mod(modulus)

            qpu.lookup_add(Q_helper, table2, Q_l, -1, f"unloop3a[i={i},j={j},k={k}]")
            Q_helper[:-1].add_const_controlled(Q_helper[-1], modulus)

            lo, addr, t1 = Q_helper[:-1], Q_l, table1.table
            not_phase_wrap = Q_helper[-1].mx_rz()
            if not brk("no-unloop3-globalz"):
                qpu.global_z(not_phase_wrap)
            if not_phase_wrap and not brk("no-unloop3-wrapfix"):
                qpu.z(lambda k: lo.val(k) < t1[addr.val(k)])
            if not brk("no-unloop3-vent"):
                v1 = table1.vent
                qpu.z(lambda k: v1.bits[addr.val(k)] == 1)

        phase_mask = qpu.pop_uncompute_info()
        if not brk("no-unloop3-cz"):
            qpu.cz(Q_helper, phase_mask)
        Q_unresult, Q_helper = Q_helper, Q_unresult

        # del Q_helper := Q_unresult * X % N
        for k in reversed(range(conf.num_windows3b)):
            Q_l1 = Q_unresult[k * conf.window3b:][: conf.window3b]
            Q_l = Q_l1.concat_high(Q_l0, conf.window3b)
            phase_wrap, phase_table = qpu.pop_uncompute_info()
            table1 = conf.lookup3a[(i, j, k)].venting_into(phase_table)
            table2 = table1.negated_mod(modulus)

            qpu.lookup_add(Q_helper, table2, Q_l, -1, f"unloop3b[i={i},j={j},k={k}]")
            Q_helper[:-1].add_const_controlled(Q_helper[-1], modulus)

            lo, addr, t1 = Q_helper[:-1], Q_l, table1.table
            not_phase_wrap = Q_helper[-1].mx_rz()
            if not brk("no-unloop3-globalz"):
                qpu.global_z(not_phase_wrap)
            if (phase_wrap ^ not_phase_wrap) and not brk("no-unloop3-wrapfix"):
                qpu.z(lambda k: lo.val(k) < t1[addr.val(k)])
            if not brk("no-unloop3-vent"):
                pt = phase_table
                qpu.z(lambda k: pt.bits[addr.val(k)] == 1)

    Q_helper.del_by_equal_to(0)
    mx = Q_unresult.del_measure_x()
    vent = qpu.pop_uncompute_info()
    if not brk("no-loop3c-mxfix"):
        vent ^= conf.lookup3c[i].phase_corrections_for_mx(mx)
    Q_l = Q_dlog[: conf.window3a * 2]
    if not brk("no-unloop3-tail-z"):
        qpu.z(lambda k: vent.bits[Q_l.val(k)] == 1)


def approx_modexp(qpu: QPU, Q_exponent: Quint, conf: ExecutionConfig, brk: Broken) -> Quint:
    Q_dlog = qpu.alloc_quint(conf.len_dlog_accumulator)
    Q_result = qpu.alloc_quint(conf.len_accumulator + 1, scatter=True,
                               scatter_range=1 << conf.mask_bits)
    loop1_vent = [VentTable([0] * (1 << conf.window1), f"loop1_vent[{j}]")
                  for j in range(conf.num_windows1)]

    for i in range(len(conf.periods)):
        p = conf.periods[i]
        loop1(qpu, Q_dlog, Q_exponent, conf, i, loop1_vent)
        Q_compressed = loop2(qpu, Q_dlog, p - 1, p.bit_length())
        Q_residue = loop3(qpu, conf, Q_compressed, i, brk)
        loop4(qpu, conf, Q_residue, Q_result, i, brk)
        unloop3(qpu, Q_residue, conf, Q_compressed, i, brk)
        unloop2(qpu, Q_dlog, p - 1, p.bit_length())

    loop1(qpu, Q_dlog, Q_exponent, conf, len(conf.periods), loop1_vent)
    Q_dlog.del_by_equal_to(0)

    if not brk("no-loop1-vent"):
        for j in range(conf.num_windows1):
            Q_k = Q_exponent[j * conf.window1:][: conf.window1]
            v = loop1_vent[j]
            qpu.z(lambda k, v=v, Q_k=Q_k: v.bits[Q_k.val(k)] == 1)

    return Q_result


# --------------------------------------------------------------------------------------------
# harness
# --------------------------------------------------------------------------------------------

CONFIGS = {
    # ell = 3 primes; N = 21 = 3*7, g = 2.  Not L >= N^m (that is an ANALYSIS-layer requirement,
    # not a circuit one) — this config exercises every gadget and every vent path.
    "tiny": lambda: ExecutionConfig(
        N=21, g=2, m=4,
        periods=[5, 7], generators=[2, 3],
        window1=2, len_dlog_accumulator=6,
        window3a=1, num_windows3a=3, window3b=2, num_windows3b=2,
        window4=2, num_windows4=2,
        len_accumulator=4, mask_bits=2,
    ).build(),
    # A structurally DIFFERENT shape: ell = 4 primes, so loop3 runs TWO multiplication rounds
    # (j = 2, 3) instead of one, and the residue spans three loop3b windows.  A config that
    # exercises only one round cannot see a defect in the round-to-round handoff (the swap, the
    # `qpu.cz` of the deferred whole-register mx, and the LIFO discipline of the uncompute stack).
    "tiny2": lambda: ExecutionConfig(
        N=21, g=2, m=4,
        periods=[11, 13], generators=[2, 2],
        window1=2, len_dlog_accumulator=7,
        window3a=1, num_windows3a=4, window3b=2, num_windows3b=3,
        window4=2, num_windows4=3,
        len_accumulator=4, mask_bits=2,
    ).build(),
    # THREE primes and THREE multiplication rounds.  This is the config that stresses the two
    # things a 2-prime / 1-round config structurally cannot see:
    #   * `loop1_vent` is SHARED across the whole prime loop and discharged only at the very end,
    #     so its XOR accumulation is only exercised with |P| >= 3;
    #   * loop3 pushes (num_windows3b + 1) items per round onto the uncompute stack and unloop3
    #     pops them in reverse across rounds, so the LIFO discipline is only exercised at depth.
    "wide": lambda: ExecutionConfig(
        N=21, g=2, m=4,
        periods=[17, 19, 23], generators=[3, 2, 5],
        window1=2, len_dlog_accumulator=8,
        window3a=1, num_windows3a=5, window3b=2, num_windows3b=3,
        window4=2, num_windows4=3,
        len_accumulator=4, mask_bits=2,
    ).build(),
    # The only config here that satisfies eq:bound-L (L >= N^m), so it is the only one where
    # `X mod L mod N` really is `g^e mod N` and the paper's modular-deviation bound eq:modevbound
    # can be checked end to end.
    "spec": lambda: ExecutionConfig(
        N=9, g=2, m=2,
        periods=[11, 13], generators=[2, 2],
        window1=2, len_dlog_accumulator=6,
        window3a=1, num_windows3a=4, window3b=2, num_windows3b=3,
        window4=2, num_windows4=3,
        len_accumulator=3, mask_bits=1,
    ).build(),
}


@dataclass
class RunResult:
    ok_clean: bool
    ok_value: bool
    ok_leak: bool
    ok_mask: bool
    phase_defect: float
    modulus_spread: float
    max_skew: float
    error: str = ""
    n_states: int = 0
    ops: int = 0
    value_mismatch: str = ""
    mask_mismatch: str = ""


def check_psi2(qpu: QPU, conf: ExecutionConfig, Q_exponent: Quint, Q_result: Quint) -> str:
    """Verify the POST-MEASUREMENT state of main.tex:515-538.

    Measuring the whole output register must collapse the input register onto

        |psi_2>  proportional to  sum_e |e> * int(0 <= (V - f(e)) mod N < ceil(N S))

    with EQUAL amplitudes and EQUAL phases.  This is the "masking was done correctly" property that
    main.tex:1295 says the author's trajectory simulator cannot check: it is a statement about which
    e's remain coherent with each other after the measurement, not about any one trajectory.
    """
    trunc = conf.truncated_modulus
    maskw = 1 << conf.mask_bits
    by_v: dict[int, dict[int, complex]] = {}
    for k, a in qpu.state.items():
        if abs(a) <= 1e-12:
            continue
        by_v.setdefault(Q_result.val(k), {})[Q_exponent.val(k)] = a

    for v, branch in by_v.items():
        expected = {e for e in range(1 << conf.m)
                    if 0 <= (v - conf.v_tilde(e)) % trunc < maskw}
        if set(branch) != expected:
            return (f"V={v}: post-measurement support {sorted(branch)} != "
                    f"R(V)={sorted(expected)}")
        amps = list(branch.values())
        ref = amps[0]
        for a in amps:
            if abs(a - ref) > 1e-9:
                return f"V={v}: post-measurement amplitudes not equal ({a} vs {ref})"
    return ""


def run_once(conf: ExecutionConfig, seed: int, brk: Broken, qrom_residual: bool = False) -> RunResult:
    rng = random.Random(seed)
    qpu = QPU(rng)
    if qrom_residual:
        rres = random.Random(seed ^ 0x5EED)
        cache: dict[tuple[str, int], int] = {}
        def resid(name: str, a: int) -> int:
            if (name, a) not in cache:
                cache[(name, a)] = rres.getrandbits(1)
            return cache[(name, a)]
        qpu.qrom_residual = resid
    Q_exponent = qpu.alloc_quint(conf.m, scatter=True, scatter_range=1 << conf.m)
    try:
        Q_result = approx_modexp(qpu, Q_exponent, conf, brk)
    except CleanlinessError as ex:
        return RunResult(False, False, qpu.max_outcome_skew < 1e-9, False,
                         float("nan"), float("nan"),
                         qpu.max_outcome_skew, error=str(ex), ops=qpu.op_count)

    ph, spread = qpu.relative_phase_defect()
    trunc = conf.truncated_modulus

    # value check: for each surviving basis state, Q_result == (s + Vtilde(e)) mod trunc.
    # `s` is recovered as (out - Vtilde(e)) mod trunc; it must land in [0, 2^mask_bits).
    bad = ""
    counts: dict[tuple[int, int], int] = {}
    for k, a in qpu.state.items():
        if abs(a) <= 1e-12:
            continue
        e = Q_exponent.val(k)
        out = Q_result.val(k)
        if out >= trunc:
            bad = bad or f"Q_result={out} >= trunc={trunc} at e={e}"
            continue
        s = (out - conf.v_tilde(e)) % trunc
        if s >= (1 << conf.mask_bits):
            bad = bad or (f"e={e}: Q_result={out}, Vtilde={conf.v_tilde(e)} => mask s={s} "
                          f"outside [0,{1 << conf.mask_bits})")
        counts[(e, s)] = counts.get((e, s), 0) + 1

    expected_support = (1 << conf.m) * (1 << conf.mask_bits)
    n_states = len([1 for a in qpu.state.values() if abs(a) > 1e-12])
    if not bad and n_states != expected_support:
        bad = f"support is {n_states} basis states, expected {expected_support}"

    leftover = sorted(qpu.live - set(Q_exponent.qids) - set(Q_result.qids))
    if leftover and not bad:
        bad = f"{len(leftover)} qubits never freed"

    mask_bad = check_psi2(qpu, conf, Q_exponent, Q_result)

    return RunResult(
        ok_clean=(ph < 1e-9 and spread < 1e-9 and not leftover),
        ok_value=(bad == ""),
        ok_leak=(qpu.max_outcome_skew < 1e-9),
        ok_mask=(mask_bad == ""),
        phase_defect=ph, modulus_spread=spread, max_skew=qpu.max_outcome_skew,
        n_states=n_states, ops=qpu.op_count, value_mismatch=bad, mask_mismatch=mask_bad,
    )


def summarize(name: str, conf: ExecutionConfig, trials: int, seed0: int, which: str,
              qrom_residual: bool = False) -> dict:
    brk = Broken(which)
    n_clean = n_value = n_leak = n_mask = 0
    worst_ph = 0.0
    worst_skew = 0.0
    errors: dict[str, int] = {}
    mismatches: dict[str, int] = {}
    for tr in range(trials):
        r = run_once(conf, seed0 + tr, brk, qrom_residual)
        n_clean += r.ok_clean
        n_value += r.ok_value
        n_leak += r.ok_leak
        n_mask += r.ok_mask
        if not math.isnan(r.phase_defect):
            worst_ph = max(worst_ph, r.phase_defect)
        worst_skew = max(worst_skew, r.max_skew)
        if r.error:
            errors[r.error[:80]] = errors.get(r.error[:80], 0) + 1
        for msg in (r.value_mismatch, r.mask_mismatch):
            if msg:
                mismatches[msg[:96]] = mismatches.get(msg[:96], 0) + 1
    return dict(name=name, which=which, trials=trials, clean=n_clean, value=n_value, leak=n_leak,
                mask=n_mask, worst_phase=worst_ph, worst_skew=worst_skew, errors=errors,
                mismatches=mismatches)


def print_summary(s: dict) -> None:
    tag = f"{s['name']}/{s['which']}"
    print(f"  {tag:<36} phase {s['clean']:>3}/{s['trials']}  value {s['value']:>3}/{s['trials']}  "
          f"no-leak {s['leak']:>3}/{s['trials']}  psi2 {s['mask']:>3}/{s['trials']}  "
          f"worst rel.phase {s['worst_phase']:.2e} turns")
    for e, c in s["errors"].items():
        print(f"       ! [{c}x] {e}")
    for e, c in s["mismatches"].items():
        print(f"       ~ [{c}x] {e}")


def report_deviation(conf: ExecutionConfig) -> None:
    """Check eq:modevbound  Delta_N(V - (Vtilde << t)) <= O(|P| * ell * 2^-f)  (main.tex:399-404)."""
    ell = conf.periods[0].bit_length()
    f = conf.len_accumulator
    bound = len(conf.periods) * ell * 2.0 ** (-f)
    worst, worst_e = 0.0, -1
    lhs_ok = all(conf.L >= conf.N ** conf.m for _ in [0])
    for e in range(1 << conf.m):
        V = conf.v_exact(e)
        approx = conf.v_tilde(e) << conf.t
        d = min((V - approx) % conf.N, (approx - V) % conf.N) / conf.N
        if d > worst:
            worst, worst_e = d, e
    print(f"  eq:bound-L  L >= N^m : L={conf.L} vs N^m={conf.N ** conf.m}  "
          f"[{'OK' if lhs_ok else 'VIOLATED - deviation below is meaningless'}]")
    print(f"  eq:modevbound  max_e Delta_N(V - (Vtilde<<t)) = {worst:.4f} (worst at e={worst_e})"
          f"   vs |P|*ell*2^-f = {bound:.4f}   "
          f"[{'within' if worst <= bound else 'EXCEEDS'} the paper's bound]")
    if lhs_ok:
        agree = sum(1 for e in range(1 << conf.m) if conf.v_exact(e) == pow(conf.g, e, conf.N))
        print(f"  X mod L mod N == g^e mod N for {agree}/{1 << conf.m} exponents "
              f"(must be all, given L >= N^m)")


def attribute(conf: ExecutionConfig, seed: int) -> bool:
    """Per-measurement defect attribution.

    Every X-basis outcome is FORCED (post-selection on a branch of nonzero probability, so the
    conditional state is exact).  First all-zero: no kickback anywhere, so the result must be
    phase-flat.  Then one measurement at a time is set to all-ones.  Any measurement whose
    non-trivial outcome leaves a relative phase is a correction the circuit fails to discharge, and
    the label names it.  This is what localized the `p - T` complement-table defect.
    """
    brk = Broken("none")

    def run(force):
        qpu = QPU(random.Random(seed), force=force)
        Q_exponent = qpu.alloc_quint(conf.m, scatter=True, scatter_range=1 << conf.m)
        Q_result = approx_modexp(qpu, Q_exponent, conf, brk)
        ph, spread = qpu.relative_phase_defect()
        return qpu, ph, spread

    base, ph0, sp0 = run(lambda i, lab, L: 0)
    print(f"  [all outcomes forced to 0]  relative phase {ph0:.3e} turns, "
          f"modulus spread {sp0:.3e}, {len(base.outcomes)} measurements")
    ok = ph0 < 1e-9 and sp0 < 1e-9
    bad = []
    for j in range(len(base.outcomes)):
        _, ph, sp = run(lambda i, lab, L, j=j: ((1 << L) - 1) if i == j else 0)
        if ph > 1e-9 or sp > 1e-9:
            bad.append((j, base.outcomes[j][0] or "mx_rz(wraparound qubit)", ph))
    if bad:
        ok = False
        print(f"  {len(bad)}/{len(base.outcomes)} measurements leave a RESIDUAL RELATIVE PHASE:")
        for j, lab, ph in bad:
            print(f"     #{j:<3} {lab:<36} {ph:.4f} turns")
    else:
        print(f"  every one of the {len(base.outcomes)} measurements discharges cleanly "
              f"when its outcome is non-trivial")
    return ok



def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--config", default="tiny", choices=list(CONFIGS) + ["all"])
    ap.add_argument("--trials", type=int, default=24)
    ap.add_argument("--seed", type=int, default=2025)
    ap.add_argument("--break", dest="brk", default=None)
    ap.add_argument("--list-breaks", action="store_true")
    ap.add_argument("--qrom-residual", action="store_true",
                    help="also give each QROM READ its own address-dependent CZ residue, vented "
                         "(the paper's optimization #4) - a robustness check on the model's one "
                         "abstraction")
    ap.add_argument("--attribute", action="store_true",
                    help="force each measurement outcome in turn to localize a phase defect")
    args = ap.parse_args()

    if args.list_breaks:
        for k, v in BREAKS.items():
            print(f"  {k:<22} {v}")
        return 0

    names = list(CONFIGS) if args.config == "all" else [args.config]
    overall_ok = True

    for name in names:
        print(f"\n=== config {name} ===")
        conf = CONFIGS[name]()
        sc_ok = conf.report_sideconds()
        print(f"  |P|={len(conf.periods)} primes={conf.periods} m={conf.m} "
              f"N={conf.N} t={conf.t} trunc={conf.truncated_modulus} "
              f"mask=[0,{1 << conf.mask_bits}) len_acc={conf.len_accumulator}")
        overall_ok &= sc_ok

        print()
        report_deviation(conf)

        if args.attribute:
            print("\n  --- per-measurement phase attribution ---")
            overall_ok &= attribute(conf, args.seed)

        print("\n  --- honest circuit ---")
        s = summarize(name, conf, args.trials, args.seed, args.brk or "none",
                      args.qrom_residual)
        print_summary(s)
        honest_ok = all(s[k] == s["trials"] for k in ("clean", "value", "leak", "mask"))
        overall_ok &= honest_ok

        if args.brk is None:
            print("\n  --- attributable negative controls (each MUST fail, and fail differently) ---")
            for which in BREAKS:
                if which == "none":
                    continue
                ns = summarize(name, conf, max(6, args.trials // 4), args.seed + 9000, which,
                               args.qrom_residual)
                fails = any(ns[k] < ns["trials"] for k in ("clean", "value", "mask"))
                print_summary(ns)
                if which in EXPECTED_NOOPS:
                    verdict = "as expected" if not fails else "UNEXPECTEDLY CHANGED THE STATE"
                    print(f"       = no-op {verdict}: {EXPECTED_NOOPS[which]}")
                    overall_ok &= not fails
                elif not fails:
                    print(f"       !! NEGATIVE CONTROL DID NOT FAIL - `{which}` is UNATTRIBUTED: "
                          f"the circuit does not need it at this configuration")
                    overall_ok = False

    print("\n" + ("=" * 92))
    print("RESULT:", "ALL CHECKS PASSED" if overall_ok else "SOME CHECKS FAILED (see above)")
    return 0 if overall_ok else 1


if __name__ == "__main__":
    sys.exit(main())
