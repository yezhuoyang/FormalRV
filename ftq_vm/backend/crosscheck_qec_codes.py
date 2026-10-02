"""Crosscheck: the VM's syndrome numbers against the ACTUAL codes it claims to run.

WHY THIS EXISTS
---------------
⚠ THIS FILE WAS `crosscheck_qec_codes.py` AND SKIPPED EVERY qLDPC PRESET
(`if p.logical_per_block != 1: continue`), which is exactly the half where the numbers were wrong.
It now builds BOTH families.

`checks_per_block` was a DECLARED machine parameter.  Its provenance was one Lean theorem at one
distance (`SyndromeLoad.patchChecks_rotated27 = 728`), and every other distance was the formula
`d*d - 1` typed into `system_params.surface()`.  Nothing connected that formula to a code object, so
the chain "the decoder is fed the syndrome of a distance-`d` surface code" had a hole exactly where
it mattered: at any distance other than 27 the VM was pricing a number, not a code.

This module closes it from the Python side by BUILDING the code and counting it.  The construction
is transcribed from `FormalRV/QEC/Codes/Surface/RotatedSurface.lean` (`faceSupp`, `faceActive`,
`colourFaces`) so that the two sides are independent implementations of the same definition rather
than one implementation quoted twice.  Lean proves the count parametrically
(`Codes.Surface.rotatedSyndromeQubits_eq : |hx d| + |hz d| = d*d - 1`, every `d`, no
`native_decide`); this enumerates it.  If they ever disagree, believe neither and read both.

WHAT IS CHECKED
---------------
  1. COUNT        `|hx| + |hz| == d*d - 1`                    — agrees with the Lean theorem
  2. VALIDITY     every X check meets every Z check evenly    — it is a CSS code, not a list of rows
  3. COVERAGE     every data qubit sits in >= 1 X and >= 1 Z  — no qubit is left unmonitored, which
                  is what "the extraction is COMPLETE for the code" has to mean operationally
  4. PRESETS      every surface preset's `checks_per_block` equals the enumerated count at its own
                  distance — the VM prices the code it claims to run
  5. PAYLOAD      `rounds x patches x checks` matches `Circuit.DecodePayload.decodePayload` at
                  the two distances that module pins (39,312 at d=27; 265,200 at d=51)

WHAT IS NOT CHECKED HERE
------------------------
This module builds the code's CHECK MATRICES and counts them.  The extraction CIRCUIT is a separate
object and it does exist: `FormalRV/QEC/Circuit/SyndromeExtraction.lean` builds one `CheckBlock` per
generator with its own ancilla and CX schedule, `ExtractionCount.lean` proves its CX count,
measurement count and width, and `Circuit.DecodePayload.extraction_emits_one_parity_per_check`
proves that circuit emits exactly one parity per generator — which is what ties the count below to
the decoder's real input.  None of that is re-checked here.

Still unmodelled anywhere: the CX ORDERING within a block (hence no hook-error analysis), no
measurement-error repetition argument, and no proof that the schedule achieves distance `d`.  A
reader asking "are the right parities measured?" is answered; "is this extraction fault-tolerant?"
is not.  Recorded in `docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` A1.
"""

from __future__ import annotations

import sys

from .system_params import PRESETS


# ── the construction, transcribed from RotatedSurface.lean ───────────────────────────────────────

def face_supp(d: int, a: int, b: int) -> list:
    """`faceSupp` — the in-grid data qubits of dual face `(a, b)`, corners clipped to the grid."""
    s = []
    if 1 <= a and 1 <= b:
        s.append((a - 1) * d + (b - 1))
    if 1 <= a and b < d:
        s.append((a - 1) * d + b)
    if a < d and 1 <= b:
        s.append(a * d + (b - 1))
    if a < d and b < d:
        s.append(a * d + b)
    return s


def face_active(d: int, a: int, b: int) -> bool:
    """`faceActive` — nonempty support, not a corner face, and the boundary parity trim."""
    on_tb = (a == 0 or a == d)
    on_lr = (b == 0 or b == d)
    return (len(face_supp(d, a, b)) > 0
            and not (on_tb and on_lr)
            and (not on_tb or (a + b) % 2 == 0)
            and (not on_lr or (a + b) % 2 == 1))


def colour_faces(d: int, x_colour: bool) -> list:
    """`colourFaces` — active faces of one checkerboard colour."""
    return [(a, b)
            for a in range(d + 1)
            for b in range(d + 1)
            if face_active(d, a, b) and (((a + b) % 2 == 0) == x_colour)]


def checks(d: int) -> tuple:
    """`(hx, hz)` as lists of support SETS — the code's stabilizer generators."""
    hx = [frozenset(face_supp(d, a, b)) for (a, b) in colour_faces(d, True)]
    hz = [frozenset(face_supp(d, a, b)) for (a, b) in colour_faces(d, False)]
    return hx, hz


# ── lifted-product codes, transcribed from FrontendAlgebraic.lean / Instances.lean ────────────────
#
# ⚠ AND THIS IS THE HALF THAT WAS WRONG.  The qLDPC presets declared `checks_per_block = n - k`,
# the RANK.  A lifted product has REDUNDANT rows, and a redundant check is still measured, still
# shipped over the readout link and still consumed by the decoder — so the decoder's input is the
# ROW COUNT.  `LPCheckCount.patchChecks_liftedProduct` proves the rows of any lifted product number
# `2*rA*nA*l`; this rebuilds the matrices and confirms it, AND independently recovers `k` by GF(2)
# elimination so the rank/rows gap is measured rather than asserted.

A_LPPROC = [[[0], [0],  [0],  [0],  [0]],
            [[0], [14], [19], [11], [26]],
            [[0], [13], [2],  [15], [21]]]
A_LP16 = [[[29], [21], [31], [15], [37], [25], [27]],
          [[13], [25], [19], [26], [11], [18], [29]],
          [[31], [2],  [27], [32], [41], [41], [18]]]
A_LP20 = [[[0],  [71], [73], [68], [33], [50], [47]],
          [[38], [39], [60], [26], [18], [1],  [23]],
          [[73], [6],  [5],  [42], [20], [22], [73]]]
A_LP24 = [[[57], [75], [42], [80], [7],  [67], [27]],
          [[57], [73], [34], [12], [27], [50], [87]],
          [[21], [53], [70], [18], [1],  [3],  [18]]]

#: preset name -> (ring size l, seed, rA, nA, the Lean theorem that pins its row count)
LP_CODES = {
    "cainxu-lp-d20":     (33, A_LPPROC, 3, 5, "LPCheckCount.patchChecks_lpproc"),
    "cainxu-lp-mem-d16": (45, A_LP16,   3, 7, "LPCheckCount.patchChecks_lp16"),
    "cainxu-lp-mem-d20": (75, A_LP20,   3, 7, "LPCheckCount.patchChecks_lp20"),
    "cainxu-lp-mem-d24": (91, A_LP24,   3, 7, "LPCheckCount.patchChecks_lp24"),
}


def circ_mul(l, p, q):
    """`circMul` — convolution mod x^l+1, keeping odd multiplicity."""
    out = {}
    for a in p:
        for b in q:
            e = (a + b) % l
            out[e] = out.get(e, 0) ^ 1
    return sorted(e for e, v in out.items() if v)


def circ_dagger(l, p):
    return [(l - e % l) % l for e in p]


def p_ident(n):
    return [[[0] if i == j else [] for j in range(n)] for i in range(n)]


def p_dagger(l, A):
    r, c = len(A), len(A[0]) if A else 0
    return [[circ_dagger(l, A[i][j]) for i in range(r)] for j in range(c)]


def p_kron(l, A, B):
    return [[circ_mul(l, a, b) for a in arow for b in brow] for arow in A for brow in B]


def p_hcat(L, R):
    return [a + b for a, b in zip(L, R)]


def lift_mat(l, A):
    """`liftMat` — each polynomial row becomes `l` GF(2) rows; entries become circulants.

    A row is returned as a Python int bitmask so the GF(2) elimination below is cheap."""
    rows = []
    width = len(A[0]) if A else 0
    for polyrow in A:
        for r in range(l):
            bits = 0
            for c, e in enumerate(polyrow):
                # circulant l e : entry (r, j) is `e.contains((j + l - r % l) % l)`
                for j in range(l):
                    if ((j + l - r % l) % l) in e:
                        bits |= 1 << (c * l + j)
            rows.append(bits)
    return rows, width * l


def lifted_product(l, A, rA, nA):
    """`(hx_rows, hz_rows, n)` with rows as bitmasks."""
    Adag = p_dagger(l, A)
    pHx = p_hcat(p_kron(l, A, p_ident(nA)), p_kron(l, p_ident(rA), Adag))
    pHz = p_hcat(p_kron(l, p_ident(nA), A), p_kron(l, Adag, p_ident(rA)))
    hx, _ = lift_mat(l, pHx)
    hz, _ = lift_mat(l, pHz)
    return hx, hz, (rA * rA + nA * nA) * l


def gf2_rank(rows):
    """Rank over GF(2) by elimination on bitmasks."""
    basis = []
    for r in rows:
        for b in basis:
            r = min(r, r ^ b)
        if r:
            basis.append(r)
            basis.sort(reverse=True)
    return len(basis)


def check_lp(name, l, A, rA, nA):
    """Failures (empty = the code is what the preset claims)."""
    bad = []
    hx, hz, n = lifted_product(l, A, rA, nA)
    rows = len(hx) + len(hz)
    want_rows = 2 * rA * nA * l
    if rows != want_rows:
        bad.append(f"{name}: enumerated {rows} rows, LPCheckCount says {want_rows}")
    # CSS orthogonality over GF(2): every X row meets every Z row evenly.
    for rx in hx:
        for rz in hz:
            if bin(rx & rz).count("1") % 2:
                bad.append(f"{name}: an X row and a Z row overlap oddly - not a CSS code")
                return bad, rows, n, 0
    k = n - gf2_rank(hx) - gf2_rank(hz)
    return bad, rows, n, k


# ── the checks ───────────────────────────────────────────────────────────────────────────────────

#: Distances at which the FULL O(|hx|.|hz|) orthogonality sweep is run.  Beyond this the pair count
#: grows as d^4 and the sweep stops being worth its runtime in CI; counts and coverage still run.
ORTHOGONALITY_UP_TO = 27


def check_code(d: int) -> list:
    """Returns a list of failure strings (empty = the code is what it claims to be)."""
    bad = []
    hx, hz = checks(d)
    total = len(hx) + len(hz)

    if total != d * d - 1:
        bad.append(f"d={d}: enumerated {total} checks, formula says {d * d - 1}")

    # COVERAGE — a data qubit in no X check has its phase errors unmonitored, and vice versa.
    n = d * d
    in_x = set().union(*hx) if hx else set()
    in_z = set().union(*hz) if hz else set()
    missing_x = [q for q in range(n) if q not in in_x]
    missing_z = [q for q in range(n) if q not in in_z]
    if missing_x:
        bad.append(f"d={d}: {len(missing_x)} data qubits in no X check (e.g. {missing_x[:4]})")
    if missing_z:
        bad.append(f"d={d}: {len(missing_z)} data qubits in no Z check (e.g. {missing_z[:4]})")

    # VALIDITY — CSS orthogonality: every X generator meets every Z generator in an even number of
    # qubits, or the "stabilizers" do not commute and the object is not a code.
    if d <= ORTHOGONALITY_UP_TO:
        for rx in hx:
            for rz in hz:
                if len(rx & rz) % 2:
                    bad.append(f"d={d}: X{sorted(rx)} and Z{sorted(rz)} overlap oddly")
                    return bad          # one is enough; do not print 10^5 of them
    return bad


def main() -> int:
    bad = 0

    print("ROTATED SURFACE CODE - enumerated, not declared")
    print("  (construction transcribed from RotatedSurface.lean; Lean proves the count for ALL d)")
    print()
    print(f"  {'d':>4} {'|hx|':>7} {'|hz|':>7} {'total':>8} {'d^2-1':>8}  {'ortho':>6} {'cover':>6}")
    for d in (3, 5, 7, 9, 11, 15, 27, 51, 101):
        hx, hz = checks(d)
        fails = check_code(d)
        ortho = "n/a" if d > ORTHOGONALITY_UP_TO else ("OK" if not fails else "FAIL")
        cover = "OK" if not any("no X check" in f or "no Z check" in f for f in fails) else "FAIL"
        print(f"  {d:>4} {len(hx):>7,} {len(hz):>7,} {len(hx) + len(hz):>8,} {d * d - 1:>8,}"
              f"  {ortho:>6} {cover:>6}")
        for f in fails:
            print(f"        (!) {f}")
        bad += len(fails)

    # ── the presets price the code they claim to run ─────────────────────────────────────────────
    # ── the LIFTED-PRODUCT half, which this file used to skip entirely ───────────────────────────
    print()
    print("LIFTED-PRODUCT CODES - rows measured, rank recovered, both compared to the preset")
    print(f"  {'preset':22s} {'rows':>7} {'2rAnAl':>7} {'n':>6} {'k':>6} {'rank':>7} {'redun':>6}"
          f"  {'ortho':>6}  priced")
    for name, (l, A, rA, nA, thm) in LP_CODES.items():
        fails, rows, n, k = check_lp(name, l, A, rA, nA)
        p = PRESETS[name]
        rank = n - k
        redundant = rows - rank
        ok_rows = p.checks_per_block == rows
        ok_k = p.logical_per_block == k
        bad += len(fails) + (0 if ok_rows else 1) + (0 if ok_k else 1)
        print(f"  {name:22s} {rows:>7,} {2 * rA * nA * l:>7,} {n:>6,} {k:>6,} {rank:>7,} "
              f"{redundant:>6,}  {'FAIL' if fails else 'OK':>6}  "
              f"{p.checks_per_block:>6,} {'MATCH' if ok_rows else 'MISMATCH'}")
        for fl in fails:
            print(f"        (!) {fl}")
        if not ok_k:
            print(f"        (!) preset declares k={p.logical_per_block}, elimination gives k={k}")
    print("  (redun = rows - rank: REDUNDANT checks. They are measured, shipped and decoded, so")
    print("   the decoder's input is `rows`. Pricing `n - k` under-charged every qLDPC preset.)")

    print()
    print("SURFACE PRESETS - does the priced check count equal the code's?")
    for name, p in PRESETS.items():
        if p.logical_per_block != 1:
            continue                     # lifted product: handled above, by its own construction
        hx, hz = checks(p.distance)
        got, want = p.checks_per_block, len(hx) + len(hz)
        ok = got == want
        bad += 0 if ok else 1
        print(f"  {name:24s} d={p.distance:<4} priced {got:>7,}   code {want:>7,}   "
              f"{'MATCH' if ok else 'MISMATCH'}")

    # ── the payload the decoder is handed ────────────────────────────────────────────────────────
    print()
    print("DECODE PAYLOAD - rounds x patches x checks, vs Circuit.DecodePayload")
    for d, rounds, patches, lean in ((27, 27, 2, 39_312), (51, 51, 2, 265_200)):
        hx, hz = checks(d)
        got = rounds * patches * (len(hx) + len(hz))
        ok = got == lean
        bad += 0 if ok else 1
        print(f"  d={d:<4} {rounds} rounds x {patches} patches x {len(hx) + len(hz):,} checks"
              f" = {got:>9,}   Lean {lean:>9,}   {'MATCH' if ok else 'MISMATCH'}")

    print()
    if bad:
        print(f"  (!) {bad} MISMATCH(es)")
    else:
        print("  all agree")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
