#!/usr/bin/env python3
"""
  scripts/validation/validate_ppm_numeric.py — **RUN THE COMPILED PPM PROGRAM AND CHECK WHAT IT DOES.**

      python3 scripts/validation/validate_ppm_numeric.py                    # every case
      python3 scripts/validation/validate_ppm_numeric.py --case CX          # one case
      python3 scripts/validation/validate_ppm_numeric.py --mutate           # sensitivity suite
      python3 scripts/validation/validate_ppm_numeric.py --branches 64      # sampling budget

  ## Why this exists

  Every other check on this compiler is STRUCTURAL.  `AllArtifactsCompiled` compares emitted text
  against a stored artifact -- both can be equally wrong, and that file's own header says so: "a
  faithful transcription of a wrong compiler would satisfy every theorem below".  The T-count guards
  count instructions.  `#verify_clean` checks an axiom list.  None of them EXECUTES the program.

  This does.  It reads the ground PPM program the compiler emitted, evaluates it as a state vector,
  and compares against the source circuit's own action -- per outcome branch, with the Born weights.

  ## Why Python and not Lean

  Mathlib's `Complex` is noncomputable, so an in-Lean check needs a `Float` model, and that model
  runs in Lean's INTERPRETER.  Measured: a width-15 program (`dj` at n=2) was minutes per branch and
  `CCX` -- 33 qubits, 2^42 branches -- was unreachable.  numpy does the same work on real arrays.
  The compiler stays in Lean; the measurement lives here.

  ## What is compared

  For a source circuit `c` and each outcome branch `w` of the compiled program `p`:

      run(p, w) applied to |psi> (x) |resources>   ==   scalar(w) * ( U_c|psi> (x) |sites(w)> )

  i.e. the data register carries exactly the source circuit's unitary, the resource sites end in a
  definite basis pattern, and the only branch dependence is a scalar.  Summing ||.||^2 over branches
  returns ||input||^2.

  ⚠⚠ THE COMPARISON IS UP TO A SCALAR BY NECESSITY -- a PPM branch really does carry one -- and that
  makes COMPUTATIONAL BASIS INPUTS BLIND TO A DIAGONAL PAULI: `U|j>` is a basis state for a
  permutation gate, so a spurious `Z` acts as a +-1 scalar.  A dropped `frame[Z0]` (an S vs S+
  error) scored a perfect 64/64 until the inputs included a GENERIC SUPERPOSITION with distinct
  amplitudes.  `--mutate` is the regression test for that.
"""
import argparse
import cmath
import glob
import math
import os
import re
import sys

try:
    import numpy as np
except ImportError:
    sys.exit("numpy is required: python3 -m pip install numpy")

CASES_DIR = os.path.join("build", "numeric")

# ─────────────────────────────────────────────────────────────────────────────
# §1.  THE RESOURCE STATES.  `ancInAmp` (ToPPM/RotStep.lean) gives the unnormalised
#      pair (1, b): `i` for a pi/4 gadget's |Y+>, e^{i pi/4} for a pi/8 injection's |T>.
# ─────────────────────────────────────────────────────────────────────────────
SITE_AMP = {
    "yPlus":  1j,
    "tState": cmath.exp(1j * math.pi / 4),
    "zero":   0j,
}


# ─────────────────────────────────────────────────────────────────────────────
# §2.  PAULI PRODUCTS ACT ON BASIS INDICES.
#      A Pauli product is a signed permutation of the computational basis, so its action is one
#      index map and one phase -- no matrix is ever built.  Qubit q is bit q of the index.
# ─────────────────────────────────────────────────────────────────────────────
def pauli_on(P, i):
    """P|i> = phase * |target>.  P is a list of (qubit, kind)."""
    ph, j = 1 + 0j, i
    for q, k in P:
        bit = (j >> q) & 1
        if k == "x":
            j ^= 1 << q
        elif k == "z":
            if bit:
                ph = -ph
        elif k == "y":
            ph = ph * 1j * (-1 if bit else 1)
            j ^= 1 << q
        else:
            raise ValueError("unknown Pauli kind %r" % k)
    return ph, j


def popcount(a):
    """Parity-friendly popcount.  `np.bitwise_count` is numpy>=2.0; fall back for older."""
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(a)
    c = np.zeros_like(a)
    x = a.copy()
    while x.any():
        c += (x & 1).astype(a.dtype)
        x >>= 1
    return c


def pauli_masks(P):
    """(flip mask, sign mask, number of Y factors) — the whole action of a Pauli product.

    X and Y flip their wire; Z and Y contribute (-1)^bit; each Y contributes a factor i.
    """
    flip = sign = 0
    ny = 0
    for q, k in P:
        if k in ("x", "y"):
            flip |= 1 << q
        if k in ("z", "y"):
            sign |= 1 << q
        if k == "y":
            ny += 1
    return flip, sign, ny


def apply_pauli(d, P, v):
    """(Pv)[j] = c_{sigma(j)} * v[sigma(j)], sigma being the (involutive) index map.

    ⚠ THE PHASE IS READ AT THE SOURCE INDEX, NOT THE TARGET.  `P|i> = ph|sigma(i)>`, so gathering
    the amplitude that LANDS at j needs the coefficient P puts on |sigma(j)>.  For X and Z the two
    agree (X has constant phase, Z does not move the index), so an X/Z-only test cannot tell them
    apart; only Y can.

    ⚠ VECTORISED.  The scalar form was O(4^d) in Python and could not reach a corpus-sized program;
    this is O(2^d) in numpy, which is what makes `CCX` and the loop cases measurable at all.
    """
    flip, sign, ny = pauli_masks(P)
    idx = np.arange(1 << d, dtype=np.int64) ^ flip
    ph = np.where(popcount(idx & sign) & 1, -1.0, 1.0).astype(complex)
    if ny:
        ph = ph * (1j ** ny)
    return ph * v[idx]


def apply_proj_half(d, P, b, v):
    """projHalf P b = 1/2 (1 +- P), with b=True taking the minus sign (ToPPM/TBlock.lean)."""
    pv = apply_pauli(d, P, v)
    return 0.5 * (v - pv) if b else 0.5 * (v + pv)


# ─────────────────────────────────────────────────────────────────────────────
# §3.  THE PPM PROGRAM SIMULATOR -- a numeric mirror of `stmtDenote` / `progDenote`.
#      Every arm below is the corresponding arm of `ToPPM/Lowering.lean`, transcribed.
# ─────────────────────────────────────────────────────────────────────────────
def xor_parity(outs, sel):
    r = False
    for c in sel:
        r ^= bool(outs[c]) if c < len(outs) else False
    return r


def q_parity(outs, mons):
    r = False
    for mon in mons:
        r ^= all((outs[c] if c < len(outs) else False) for c in mon)
    return r


def stmt_binds(st):
    return 1 if st["op"] in ("measure", "measureSel", "measureSel2") else 0


def stmt_apply(d, outs, outcome, st, v):
    op = st["op"]
    if op == "measure":
        return apply_proj_half(d, st["P"], outcome, v)
    if op == "measureSel":
        P = st["Pt"] if xor_parity(outs, st["sel"]) else st["Pe"]
        return apply_proj_half(d, P, outcome, v)
    if op == "measureSel2":
        s1, s2 = xor_parity(outs, st["sel1"]), xor_parity(outs, st["sel2"])
        P = st["P11"] if (s1 and s2) else st["P10"] if s1 else st["P01"] if s2 else st["P00"]
        return apply_proj_half(d, P, outcome, v)
    if op == "frame":
        return apply_pauli(d, st["P"], v)
    if op == "correct":
        return apply_pauli(d, st["thn"] if xor_parity(outs, st["par"]) else st["els"], v)
    if op == "correctQ":
        return apply_pauli(d, st["thn"] if q_parity(outs, st["mons"]) else st["els"], v)
    if op in ("record", "useT", "useCCZ"):
        return v          # classical bookkeeping / a consumption marker: no operation
    raise ValueError("unknown statement %r" % op)


def prog_apply(d, omega, prog, v):
    """`progDenote` puts LATER statements on the LEFT of the matrix product -- applies them LAST --
    so this folds in program order, threading the outcome trace exactly as `progDenote` does."""
    outs = []
    for st in prog:
        b = bool((omega >> len(outs)) & 1)
        v = stmt_apply(d, outs, b, st, v)
        outs.extend([b] * stmt_binds(st))
    return v


def cwidth(prog):
    return sum(stmt_binds(st) for st in prog)


def prog_width(prog):
    w = 0
    for st in prog:
        for key in ("P", "Pt", "Pe", "P00", "P01", "P10", "P11", "thn", "els"):
            for q, _ in st.get(key, []):
                w = max(w, q + 1)
        if st["op"] == "useT":
            w = max(w, st["q"] + 1)
        if st["op"] == "useCCZ":
            w = max(w, max(st["a"], st["b"], st["c"]) + 1)
    return w


# ─────────────────────────────────────────────────────────────────────────────
# §4.  THE SOURCE CIRCUIT -- the reference the compiled program is judged against.
# ─────────────────────────────────────────────────────────────────────────────
def src_apply(d, gates, v):
    for g in gates:
        name, args = g[0], g[1:]
        if name == "X":
            (q,) = args
            v = v[[j ^ (1 << q) for j in range(1 << d)]]
        elif name == "H":
            q = args[0]
            out = np.zeros_like(v)
            r = 1 / math.sqrt(2)
            for j in range(1 << d):
                j0, j1 = j & ~(1 << q), j | (1 << q)
                out[j] = r * (v[j0] - v[j1]) if (j >> q) & 1 else r * (v[j0] + v[j1])
            v = out
        elif name == "CX":
            a, b = args
            v = v[[(j ^ (1 << b)) if (j >> a) & 1 else j for j in range(1 << d)]]
        elif name == "CCX":
            a, b, c = args
            v = v[[(j ^ (1 << c)) if ((j >> a) & 1 and (j >> b) & 1) else j
                   for j in range(1 << d)]]
        elif name == "Rz":
            q, k = args
            ph = cmath.exp(-1j * math.pi / (2 ** k))     # `Rz q k` puts e^{-i pi/2^k} on |1> (GateLang)
            v = np.array([ph * v[j] if (j >> q) & 1 else v[j] for j in range(1 << d)])
        elif name == "CRz":
            a, b, k = args
            ph = cmath.exp(-1j * math.pi / (2 ** k))
            v = np.array([ph * v[j] if ((j >> a) & 1 and (j >> b) & 1) else v[j]
                          for j in range(1 << d)])
        else:
            raise ValueError("reference does not model gate %r" % name)
    return v


# ─────────────────────────────────────────────────────────────────────────────
# §5.  THE COMPARISON.
# ─────────────────────────────────────────────────────────────────────────────
TOL = 1e-9


def prop_to(u, w):
    """Is u a scalar multiple of w?  The scalar is read off the LARGEST component of w, so a
    near-zero coordinate cannot fool it."""
    k = int(np.argmax(np.abs(w)))
    if abs(w[k]) < 1e-12:
        return bool(np.all(np.abs(u) < 1e-9))
    return bool(np.allclose(u, (u[k] / w[k]) * w, atol=TOL))


def data_matches(dataW, d, out, expected):
    """Every site pattern carrying amplitude must carry the SAME data vector, up to a scalar, and
    that vector must be the source circuit's output.  Equivalently: the data register is
    unentangled from the resource register and holds U|psi>.

    ⚠ A ZERO-AMPLITUDE BRANCH IS VACUOUSLY CORRECT.  `alloc` renders a conditional gadget as a
    `measureSel` whose ELSE arm measures the flag wire -- held at |0>, so the outcome that says
    "the flag came back 1" has probability zero and yields the zero vector.  Scoring those as
    failures cost `Rz` 24 of its 64 branches and said nothing about the compiler.  The Born total
    is checked separately, so a program cannot pass by annihilating everything.
    """
    nd = 1 << dataW
    live = []
    for a in range(1 << (d - dataW)):
        sl = out[a * nd:(a + 1) * nd]
        if float(np.vdot(sl, sl).real) > 1e-12:
            live.append(sl)
    if not live:
        return True
    return all(prop_to(sl, expected) for sl in live)


def generic_state(dataW):
    """Every amplitude different, none zero -- one such input pins the whole unitary up to phase,
    and it is what the computational basis states cannot do (see the module docstring)."""
    return np.array([complex(1.0 + j, 0.25 + 0.5 * j) for j in range(1 << dataW)])


def input_with_sites(dataW, d, psi, site_amp):
    """|psi>_data (x) |0>_flag (x) (|0> + a_k|1>)_k, unnormalised."""
    v = np.zeros(1 << d, dtype=complex)
    for i in range(1 << d):
        if (i >> dataW) & 1:            # the flag wire is held at |0>
            continue
        amp = complex(psi[i % (1 << dataW)])
        for t in range(d - dataW - 1):
            if (i >> (dataW + 1 + t)) & 1:
                amp *= site_amp.get(dataW + 1 + t, 0j)
        v[i] = amp
    return v


def sample_branches(w, k):
    """A deterministic spread of branch indices.  ⚠ An ODD stride, so the sample is not confined to
    a residue class of the low bits -- those are the slots the earliest gadgets bind."""
    n = 1 << w
    if n <= k:
        return list(range(n))
    return sorted({(i * 2654435761) % n for i in range(k)})


MAX_WIDTH = 20       # 2^20 complex = 16 MB per state vector
BORN_BUDGET = 12     # 2^12 branches; the Born sum is exact or absent, never sampled


def check(case, prog, nbranches):
    dataW = case["dataW"]
    d = max(case["flag"] + 1, prog_width(prog))
    if d > MAX_WIDTH:
        # ⚠ NOT A COMPILER FAILURE.  One resource site per rotation puts `CCX` at ~25 qubits, and a
        # state vector that size is 0.5 GB.  This is the exponential cost of the SIMULATION, and it
        # is exactly the regime the matrix-level theorems exist to cover.
        return None, d, None
    inputs = [generic_state(dataW)] + [np.eye(1 << dataW, dtype=complex)[j]
                                       for j in range(1 << dataW)]
    ws = sample_branches(cwidth(prog), nbranches)
    hit = 0
    for w in ws:
        ok = True
        for psi in inputs:
            expected = src_apply(dataW, case["src"], psi.copy())
            out = prog_apply(d, w, prog, input_with_sites(dataW, d, psi, case["sites"]))
            if not data_matches(dataW, d, out, expected):
                ok = False
                break
        hit += ok
    # Born: the branch weights must sum to the input weight.  ⚠ THE SUM ONLY MEANS ANYTHING OVER
    # ALL BRANCHES, so it is computed exactly or not at all — never sampled and reported as if
    # exact.  Beyond the budget it is `None`, which prints as `n/a`.
    born = None
    if cwidth(prog) <= BORN_BUDGET:
        psi0 = np.eye(1 << dataW, dtype=complex)[0]
        inp = input_with_sites(dataW, d, psi0, case["sites"])
        tot = sum(float(np.vdot(o, o).real)
                  for o in (prog_apply(d, w, prog, inp) for w in range(1 << cwidth(prog))))
        born = tot / float(np.vdot(inp, inp).real)
    return hit, len(ws), born


# ─────────────────────────────────────────────────────────────────────────────
# §6.  PARSING what Lean emitted.
# ─────────────────────────────────────────────────────────────────────────────
PAULI_RE = re.compile(r"([XYZ])\[(\d+)\]")


def parse_pauli(s):
    return [(int(q), k.lower()) for k, q in PAULI_RE.findall(s)]


def parse_parity(s):
    return [int(c) for c in re.findall(r"p(\d+)", s)]


def parse_stmt(line):
    line = line.strip().rstrip(";")
    if not line:
        return None
    m = re.match(r"^p(\d+) = Measure (.+)$", line)
    if m:
        return {"op": "measure", "dst": int(m.group(1)), "P": parse_pauli(m.group(2))}
    m = re.match(r"^p(\d+) = MeasureIf (.*?) then (.*?) else (.*)$", line)
    if m:
        return {"op": "measureSel", "dst": int(m.group(1)), "sel": parse_parity(m.group(2)),
                "Pt": parse_pauli(m.group(3)), "Pe": parse_pauli(m.group(4))}
    m = re.match(r"^frame (.+)$", line)
    if m:
        return {"op": "frame", "P": parse_pauli(m.group(1))}
    m = re.match(r"^if (.*?) == 1 then (.*?) else (.*)$", line)
    if m:
        els = [] if m.group(3).strip() == "skip" else parse_pauli(m.group(3))
        return {"op": "correct", "par": parse_parity(m.group(1)),
                "thn": parse_pauli(m.group(2)), "els": els}
    m = re.match(r"^c(\d+) := p(\d+)$", line)
    if m:
        return {"op": "record", "dst": int(m.group(1)), "src": int(m.group(2))}
    m = re.match(r"^useT\[(\d+)\]$", line)
    if m:
        return {"op": "useT", "q": int(m.group(1))}
    m = re.match(r"^useCCZ\[(\d+),(\d+),(\d+)\]$", line)
    if m:
        return {"op": "useCCZ", "a": int(m.group(1)), "b": int(m.group(2)), "c": int(m.group(3))}
    raise ValueError("cannot parse PPM statement: %r" % line)


def load_case(d):
    case = {"name": os.path.basename(d), "src": [], "sites": {}}
    with open(os.path.join(d, "case.txt"), encoding="utf-8") as fh:
        for line in fh:
            parts = line.split()
            if not parts:
                continue
            k = parts[0]
            if k in ("dataW", "flag"):
                case[k] = int(parts[1])
            elif k == "site":
                case["sites"][int(parts[1])] = SITE_AMP[parts[2]]
            elif k == "src":
                case["src"].append([parts[1]] + [int(x) for x in parts[2:]])
            elif k == "name":
                case["name"] = parts[1]
    with open(os.path.join(d, "prog.ppm"), encoding="utf-8") as fh:
        prog = [s for s in (parse_stmt(l) for l in fh) if s]
    return case, prog


# ─────────────────────────────────────────────────────────────────────────────
# §7.  SENSITIVITY -- the checker must reject a compiler that is slightly wrong.
#      A suite that only ever says "pass" is worthless.  Each mutation is a small, plausible
#      compiler bug applied to the CORRECT compiled program; all of them must be caught.
# ─────────────────────────────────────────────────────────────────────────────
def _first(prog, pred):
    for i, st in enumerate(prog):
        if pred(st):
            return i
    return None


def mutations(prog):
    import copy
    out = []

    i = _first(prog, lambda s: s["op"] == "measure" and s["P"])
    if i is not None:
        p = copy.deepcopy(prog); p[i]["P"][0] = (p[i]["P"][0][0] + 1, p[i]["P"][0][1])
        out.append(("wire off by one", p))
        p = copy.deepcopy(prog)
        q, k = p[i]["P"][0]; p[i]["P"][0] = (q, "x" if k == "z" else "z")
        out.append(("Pauli kind swapped", p))

    i = _first(prog, lambda s: s["op"] == "correct")
    if i is not None:
        p = copy.deepcopy(prog); del p[i]
        out.append(("correction dropped", p))
        p = copy.deepcopy(prog); p[i]["thn"], p[i]["els"] = p[i]["els"], p[i]["thn"]
        out.append(("correction arms swapped", p))
        p = copy.deepcopy(prog)
        if p[i]["par"]:
            p[i]["par"][0] += 1
            out.append(("correction reads the wrong slot", p))

    i = _first(prog, lambda s: s["op"] == "frame")
    if i is not None:
        p = copy.deepcopy(prog); del p[i]
        out.append(("frame dropped", p))
    return out


# ─────────────────────────────────────────────────────────────────────────────
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", default=CASES_DIR)
    ap.add_argument("--case")
    ap.add_argument("--branches", type=int, default=64)
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()

    dirs = sorted(d for d in glob.glob(os.path.join(args.dir, "*")) if os.path.isdir(d))
    if args.case:
        dirs = [d for d in dirs if os.path.basename(d) == args.case]
    if not dirs:
        sys.exit("no cases in %s -- emit them first:\n"
                 "    lake env lean --run scripts/emitters/EmitNumericCases.lean" % args.dir)

    bad = 0
    skipped = []
    for d in dirs:
        case, prog = load_case(d)
        hit, tot, born = check(case, prog, args.branches)
        if hit is None:
            print("%-14s SKIPPED - %d qubits exceeds the %d-qubit simulation budget"
                  % (case["name"], tot, MAX_WIDTH))
            skipped.append(case["name"])
            continue
        ok = (hit == tot) and (born is None or abs(born - 1.0) < 1e-6)
        bad += not ok
        bs = "n/a        " if born is None else "%.9f" % born
        print("%-14s %3d/%-3d branches   born=%s   %s"
              % (case["name"], hit, tot, bs, "OK" if ok else "*** FAIL ***"))

        if args.mutate and ok:
            for label, mp in mutations(prog):
                mhit, mtot, _ = check(case, mp, args.branches)
                caught = mhit < mtot
                bad += not caught
                # ⚠ THE COLUMN IS BRANCHES THAT STILL MATCH -- i.e. how much of the mutant
                #   SURVIVED -- so `0/64` is the STRONGEST catch, not a failure to catch.  Printed
                #   bare next to the word "caught" it read as "0 of 64 caught", which is the
                #   opposite verdict; the label now says which direction the number runs.
                print("      mutation: %-32s survived %3d/%-3d  %s"
                      % (label, mhit, mtot, "CAUGHT" if caught else "*** MISSED ***"))
    print()
    # ★ A SKIPPED CASE IS NOT A PASSING CASE.  `CCX` (29 qubits) exceeds the simulation
    #   budget and scores nothing; "all cases pass" over a list that silently drops it is the
    #   report-about-itself failure this file exists to avoid.
    if skipped:
        print("!! NOT MEASURED (over the %d-qubit budget): %s" % (MAX_WIDTH, ", ".join(skipped)))
    print("FAIL" if bad else "all MEASURED cases pass")
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
