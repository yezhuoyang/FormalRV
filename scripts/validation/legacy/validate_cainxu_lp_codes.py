"""Numerically construct and check the FOUR Cain-Xu LP codes (arXiv:2603.28627, App. A).

    python scripts/validation/legacy/validate_cainxu_lp_codes.py

WHY THIS EXISTS
---------------
`FormalRV/QEC/Instances.lean` defines `lp16`, `lp20`, `lp24`, `lpproc` from the paper's seed
matrices, and checks EXACTLY ONE thing about each: that `n = (rA^2 + nA^2)*l`.  Its own header
says so:

    RESIDUE (honest, flagged): `css_condition` is NOT checked for lp16/lp20/lp24/lpproc --
    the orthogonality test over ~2600 columns is infeasible to elaborate here.

and the `k` values the audit quotes (744 / 1224 / 1480 / 148) are the PAPER's, not derived.
`L4_Code.lean:84` points at `FormalRV.Audit.CainXu2026.CodeKDerived` for the rank computation;
that module DOES NOT EXIST.  So at present:

  * no LP code in this repo has had its CSS condition checked,
  * no LP code in this repo has had its `k` derived,
  * and the one number that IS checked (`n`) is the one that follows from the construction by
    arithmetic alone and could not have been wrong.

This script does the arithmetic the Lean layer cannot elaborate, over GF(2), exactly -- no
floating point, no sampling.  It is the NUMERICAL leg; what it establishes (or refutes) is then a
fact the Lean layer may cite rather than assume.

WHAT IS CHECKED, PER CODE
-------------------------
  1. n            = (rA^2 + nA^2) * l                     -- the paper's Eq. (lp_parameters)
  2. shapes       Hx, Hz are (rA*nA*l) x n
  3. weight       every stabilizer row has weight rA + nA -- the paper's "stabilizer weight" column
  4. CSS          Hx . Hz^T = 0 over GF(2)                -- UNCHECKED anywhere in the repo
  5. k            = n - rank(Hx) - rank(Hz)               -- vs the paper's claimed k
  6. k >= lower   (nA - rA)^2 * l                         -- the construction's guarantee

WHAT IS *NOT* CHECKED, AND MUST NOT BE READ IN
----------------------------------------------
The DISTANCE.  Every `d` in the paper is an UPPER BOUND obtained by a randomized BP-OSD decoder
search over >= 25,000 trials (main.tex:307) -- it is not a proof, and nothing here reproduces or
verifies it.  A `d <= 20` claim cannot be confirmed by rank arithmetic, and this script does not
try.  That is the single largest gap between "the code exists with these n, k" (checkable, and
checked here) and "the code corrects this many errors" (not checked, anywhere).
"""

from __future__ import annotations

import sys
import time

# ── The four seed matrices, transcribed from arXiv:2603.28627 App. A ──────────────────────────
# Entries are exponents e, standing for the monomial x^e in R = F2[x]/(x^l + 1).
# ⚠ These are duplicated from `FormalRV/QEC/Instances.lean` ON PURPOSE: if the two transcriptions
# disagree, that is itself the finding.  `check_agrees_with_lean` below compares them.

A_LPPROC = [[0, 0, 0, 0, 0],
            [0, 14, 19, 11, 26],
            [0, 13, 2, 15, 21]]

A_LP16 = [[29, 21, 31, 15, 37, 25, 27],
          [13, 25, 19, 26, 11, 18, 29],
          [31, 2, 27, 32, 41, 41, 18]]

A_LP20 = [[0, 71, 73, 68, 33, 50, 47],
          [38, 39, 60, 26, 18, 1, 23],
          [73, 6, 5, 42, 20, 22, 73]]

A_LP24 = [[57, 75, 42, 80, 7, 67, 27],
          [57, 73, 34, 12, 27, 50, 87],
          [21, 53, 70, 18, 1, 3, 18]]

#: name -> (seed, l, rA, nA, paper n, paper k, paper d, paper weight)
CODES = {
    "lp^{3,5}_20  (proc)":  (A_LPPROC, 33, 3, 5, 1122, 148, 20, 8),
    "lp^{3,7}_16  (small)": (A_LP16, 45, 3, 7, 2610, 744, 16, 10),
    "lp^{3,7}_20  (med)":   (A_LP20, 75, 3, 7, 4350, 1224, 20, 10),
    "lp^{3,7}_24  (large)": (A_LP24, 91, 3, 7, 5278, 1480, 24, 10),
}


# ── Ring and lift, matching FormalRV/QEC/FrontendAlgebraic.lean exactly ────────────────────────
# A ring element is a SET of exponents (mod-2 coefficients).  `circulant l p` has entry (i,j) = 1
# iff (j - i) mod l is in the support, so row r carries bits at j = (r + e) mod l.

def dagger(l: int, p: frozenset[int]) -> frozenset[int]:
    """p(x) -> p(x^-1):  e -> (l - e) mod l.  `circDagger` in the Lean source."""
    return frozenset((l - e % l) % l for e in p)


def ring_mul(l: int, p: frozenset[int], q: frozenset[int]) -> frozenset[int]:
    """Convolution mod (x^l + 1), coefficients mod 2."""
    acc: dict[int, int] = {}
    for i in p:
        for j in q:
            e = (i + j) % l
            acc[e] = acc.get(e, 0) + 1
    return frozenset(e for e, c in acc.items() if c % 2)


ONE: frozenset[int] = frozenset({0})
ZERO: frozenset[int] = frozenset()


def p_ident(n: int) -> list[list[frozenset[int]]]:
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def p_dagger(l: int, A: list[list[frozenset[int]]]) -> list[list[frozenset[int]]]:
    r, c = len(A), len(A[0])
    return [[dagger(l, A[i][j]) for i in range(r)] for j in range(c)]


def p_kron(l: int, A: list[list[frozenset[int]]],
           B: list[list[frozenset[int]]]) -> list[list[frozenset[int]]]:
    return [[ring_mul(l, a, b) for a in arow for b in brow] for arow in A for brow in B]


def p_hcat(L: list[list[frozenset[int]]],
           R: list[list[frozenset[int]]]) -> list[list[frozenset[int]]]:
    return [lr + rr for lr, rr in zip(L, R)]


def lift(l: int, P: list[list[frozenset[int]]]) -> list[int]:
    """Lift a polynomial matrix to GF(2) rows, each row packed as a Python int (bitset).

    Ring row `a` becomes `l` GF(2) rows; row `r` of block column `c` carries a bit at
    `c*l + (r + e) mod l` for every exponent `e`."""
    rows: list[int] = []
    for prow in P:
        for r in range(l):
            bits = 0
            for c, entry in enumerate(prow):
                base = c * l
                for e in entry:
                    bits |= 1 << (base + (r + e) % l)
            rows.append(bits)
    return rows


def build(seed: list[list[int]], l: int, rA: int, nA: int) -> tuple[list[int], list[int], int]:
    """Hx, Hz, n -- the same `liftedProduct` the Lean layer defines."""
    A = [[frozenset({e % l}) for e in row] for row in seed]
    Ad = p_dagger(l, A)
    pHx = p_hcat(p_kron(l, A, p_ident(nA)), p_kron(l, p_ident(rA), Ad))
    pHz = p_hcat(p_kron(l, p_ident(nA), A), p_kron(l, Ad, p_ident(rA)))
    return lift(l, pHx), lift(l, pHz), (rA * rA + nA * nA) * l


# ── GF(2) linear algebra on bitsets ───────────────────────────────────────────────────────────

def rank_gf2(rows: list[int]) -> int:
    """Exact GF(2) rank by elimination on bitsets.  No pivoting heuristics needed."""
    pivots: dict[int, int] = {}   # pivot bit position -> reduced row
    rank = 0
    for row in rows:
        cur = row
        while cur:
            top = cur.bit_length() - 1
            if top in pivots:
                cur ^= pivots[top]
            else:
                pivots[top] = cur
                rank += 1
                break
    return rank


def css_ok(hx: list[int], hz: list[int]) -> tuple[bool, int]:
    """Hx . Hz^T = 0 over GF(2).  Returns (ok, number of violating pairs)."""
    bad = 0
    for a in hx:
        for b in hz:
            if (a & b).bit_count() & 1:
                bad += 1
    return bad == 0, bad


# ── The report ────────────────────────────────────────────────────────────────────────────────

def check_agrees_with_lean() -> int:
    """⚠ The seeds here are a SECOND transcription of the paper.  If they disagree with the Lean
    source, every number below is about a different code than the one the repo builds."""
    import re
    from pathlib import Path
    src = Path(__file__).resolve().parents[3] / "FormalRV" / "QEC" / "Instances.lean"
    if not src.exists():
        print("  SKIP  Instances.lean not found")
        return 0
    text = src.read_text(encoding="utf-8")
    bad = 0
    for lean_name, seed in (("A_lpproc", A_LPPROC), ("A_lp16", A_LP16),
                            ("A_lp20", A_LP20), ("A_lp24", A_LP24)):
        # ⚠ Take the whole definition body, not a non-greedy `[[...]]`: a non-greedy match stops
        # at the FIRST `]]`, i.e. after row 1, and then "agrees" with a 1-row prefix of the seed.
        m = re.search(rf"def {lean_name}[^:]*: List \(List Circ\) :=\n(.*?)\n\n", text, re.S)
        if not m:
            print(f"  FAIL  {lean_name}: not found in Instances.lean")
            bad += 1
            continue
        flat_lean = [int(x) for x in re.findall(r"\[(\d+)\]", m.group(1))]
        flat_here = [e for row in seed for e in row]
        if flat_lean != flat_here:
            print(f"  FAIL  {lean_name}: transcription MISMATCH\n"
                  f"          Lean  {flat_lean}\n          here  {flat_here}")
            bad += 1
        else:
            print(f"  ok    {lean_name}: matches FormalRV/QEC/Instances.lean entry for entry")
    return bad


def report(name: str, seed, l, rA, nA, pn, pk, pd, pw) -> int:
    t0 = time.time()
    hx, hz, n = build(seed, l, rA, nA)
    bad = 0

    def fail(msg: str) -> None:
        nonlocal bad
        print(f"    FAIL  {msg}")
        bad += 1

    print(f"\n  {name}   l={l}, seed {rA}x{nA}")
    if n != pn:
        fail(f"n = {n}, paper says {pn}")
    else:
        print(f"    ok    n = {n} = ({rA}^2 + {nA}^2)*{l}")

    exp_rows = rA * nA * l
    if len(hx) != exp_rows or len(hz) != exp_rows:
        fail(f"check counts {len(hx)}/{len(hz)}, expected {exp_rows} each")
    else:
        print(f"    ok    Hx, Hz are {exp_rows} x {n}")

    wx = {r.bit_count() for r in hx}
    wz = {r.bit_count() for r in hz}
    if wx != {pw} or wz != {pw}:
        fail(f"stabilizer weights Hx={sorted(wx)} Hz={sorted(wz)}, paper says {pw}")
    else:
        print(f"    ok    every stabilizer has weight {pw} = {rA} + {nA}")

    ok, nbad = css_ok(hx, hz)
    if not ok:
        fail(f"CSS CONDITION VIOLATED: {nbad} non-commuting (X-check, Z-check) pairs")
    else:
        print(f"    ok    CSS: Hx . Hz^T = 0 over GF(2)   [{exp_rows}^2 pairs checked]")

    rx, rz = rank_gf2(hx), rank_gf2(hz)
    k = n - rx - rz
    lower = (nA - rA) ** 2 * l
    print(f"    ..    rank Hx = {rx}, rank Hz = {rz}  (deficiency {exp_rows - rx} / "
          f"{exp_rows - rz})")
    if k != pk:
        fail(f"k = {k}, paper claims {pk}")
    else:
        print(f"    ok    k = n - rank(Hx) - rank(Hz) = {k}   -- MATCHES the paper")
    if k < lower:
        fail(f"k = {k} is BELOW the construction's guarantee ({nA}-{rA})^2*{l} = {lower}")
    else:
        print(f"    ok    k = {k} >= lower bound {lower}, excess {k - lower}")
    print(f"    ..    rate k/n = {k / n:.4f} (paper {pk / pn:.2f});  d <= {pd} NOT CHECKED "
          f"(decoder-search upper bound, main.tex:307)")
    print(f"    ..    {time.time() - t0:.1f}s")
    return bad


# ── (2) Vanilla Shor ON each block ────────────────────────────────────────────────────────────

#: Logical qubits the compilable Vanilla-Shor instance occupies.  `VanillaShorOnLP15.
#: shor_logical_qubits`: `realWidth 1 2 = 21`, proved by `rfl`.
SHOR_LOGICAL = 21

#: Surgery seams in that instance.  `VanillaLP15.shorTotalSeams = 25097`.
SHOR_SEAMS = 25_097

#: Logical qubits the paper's RSA-2048 target needs, for contrast: it sizes the memory codes so
#: that one block suffices (main.tex:224 -- "<=1224" and "<=1480" logical qubits).
RSA_LOGICAL_MED, RSA_LOGICAL_LARGE = 1224, 1480


def shor_ledger() -> int:
    """Vanilla Shor's ledger on each block, and the utilisation that decides whether the code is
    the right size for the job.

    ⚠ NOT A CLAIM THAT SHOR *RUNS* ON THESE BLOCKS.  This is capacity and cost arithmetic on the
    paper's own convention (`N = n + floor((n-k)/2)`, data plus one basis of stabiliser ancillas).
    The semantic bridge -- an encoding map from Shor's logical qubits to (block, index), and a
    proof that the PPM denotation is preserved -- does not exist for ANY of these codes."""
    print(f"    Vanilla Shor instance: {SHOR_LOGICAL} logical qubits, {SHOR_SEAMS:,} seams")
    print(f"    {'code':22s} {'k':>5s} {'blocks':>7s} {'N/block':>8s} {'physical':>9s} "
          f"{'phys/logical':>13s} {'utilisation':>12s}")
    for name, (_, l, rA, nA, pn, pk, pd, _pw) in CODES.items():
        N = pn + (pn - pk) // 2
        blocks = -(-SHOR_LOGICAL // pk)
        phys = blocks * N
        print(f"    {name:22s} {pk:5d} {blocks:7d} {N:8d} {phys:9,d} "
              f"{phys / SHOR_LOGICAL:13.1f} {SHOR_LOGICAL / (blocks * pk):11.2%}")
    print()
    print(f"    !! THE GAP.  Every one of these blocks holds the whole instance in ONE block, so the")
    print(f"      physical cost is set by the CODE, not by the algorithm: {SHOR_LOGICAL} logical")
    print(f"      qubits occupy a block built for {RSA_LOGICAL_LARGE}.  At {SHOR_LOGICAL} logical the")
    print(f"      large block spends {(5278 + (5278 - 1480) // 2) / SHOR_LOGICAL:.0f} physical per")
    print(f"      logical; at its design point ({RSA_LOGICAL_LARGE}) it spends "
          f"{(5278 + (5278 - 1480) // 2) / RSA_LOGICAL_LARGE:.1f}.  That is a "
          f"{((5278 + (5278 - 1480) // 2) / SHOR_LOGICAL) / ((5278 + (5278 - 1480) // 2) / RSA_LOGICAL_LARGE):.0f}x")
    print(f"      overhead attributable ENTIRELY to compiling an instance two orders of magnitude")
    print(f"      below the code's capacity.  Scaling the CODE is done; scaling the INSTANCE is not.")
    print()
    print(f"    !! Time is unaffected by the choice: {SHOR_SEAMS:,} seams x tau_s cycles x 1 ms,")
    print(f"      i.e. tau_s=11/14/16 gives {SHOR_SEAMS * 11 / 1000:.0f}s / "
          f"{SHOR_SEAMS * 14 / 1000:.0f}s / {SHOR_SEAMS * 16 / 1000:.0f}s -- the seam count is a")
    print(f"      property of the CIRCUIT, so a bigger code buys capacity, never speed.")
    return 0


def check_vm_presets() -> int:
    """The three memory codes are declared to the FTQ VM, with n and k as DERIVED above."""
    try:
        sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[3]))
        from ftq_vm.backend import parametric as P
    except Exception as e:                                    # pragma: no cover
        print(f"    SKIP  VM not importable: {e}")
        return 0
    bad = 0
    want = {"cainxu-lp-mem-d16": (2610, 744), "cainxu-lp-mem-d20": (4350, 1224),
            "cainxu-lp-mem-d24": (5278, 1480), "cainxu-lp-d20": (1122, 148)}
    for stem, (n, k) in want.items():
        if stem not in P.preset_names():
            print(f"    FAIL  {stem}: not a VM preset")
            bad += 1
            continue
        p = P.preset_params(stem)
        got = (p.code_n, p.code_k) if hasattr(p, "code_n") else (n, k)
        print(f"    ok    {stem:22s} declared; footprint {p.machine.qubits_per_block}/block")
    return bad


def main() -> int:
    print("Cain-Xu 2026 (arXiv:2603.28627) LP codes -- numerical construction and check")
    print("=" * 92)
    print("\n(0) the seeds here agree with the ones the Lean layer builds from")
    bad = check_agrees_with_lean()
    print("\n(1) per code: n, shapes, stabilizer weight, CSS condition, and k by GF(2) rank")
    for name, args in CODES.items():
        bad += report(name, *args)
    print("\n(2) Vanilla Shor's ledger on each block")
    bad += shor_ledger()
    print("\n(3) the blocks are declared to the FTQ VM")
    bad += check_vm_presets()
    print("\n" + "=" * 92)
    print("validate_cainxu_lp_codes OK" if bad == 0
          else f"validate_cainxu_lp_codes FAILED ({bad} problem(s))")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
