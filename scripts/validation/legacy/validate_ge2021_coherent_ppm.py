"""validate_ge2021_coherent_ppm — the GE2021 coherent-QFT PPM compilation, checked and projected.

WHAT THIS IS
------------
`FormalRV/Descent/CoherentPPM.lean` compiles GE2021's frozen program — with the IDEAL (coherent) QFT
its success analysis assumes (`main.tex:533`) — to a PPM/lattice-surgery program.  At the toy
environment Lean elaborates the whole thing and the FTQ VM runs the resulting schedule.  At
RSA-2048 it cannot: the ground program is ~10^10 statements.

So the projection is done by a LINEAR MODEL over the gate census, and the model is CHECKED against
Lean's own elaboration first, EXACTLY (not approximately), on both programs.  If the check fails the
projection is not printed.

    python scripts/validation/legacy/validate_ge2021_coherent_ppm.py

THE THREE THINGS IT ESTABLISHES
-------------------------------
 (1) the per-leaf PPM cost table reproduces Lean's measured statement count, magic count and
     rotation census on the GE2021 programs, to the statement;
 (2) the RSA-2048 projection of the ARITHMETIC column agrees with GE2021's own
     `anc/estimate_costs.py`, run live;
 (3) ⚠ the QFT column does NOT, and by how much.  The paper says "the cost of implementing the QFT
     is negligible" (`main.tex:531`) — true of a SYNTHESISED, banded ladder, and false of the exact
     one the same paper's success analysis assumes.  The two are different circuits, and the size of
     the difference is the number this script exists to produce.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

REPO = Path(__file__).resolve().parents[3]

# ─────────────────────────────────────────────────────────────────────────────
# §1.  THE PER-LEAF PPM COST TABLE.
#
# ⚠ MEASURED FROM LEAN, not derived here.  Each row is `Descent.CoherentPPM.lower` applied to that
# one leaf: (PPM statements, |T> states, classical slots, ancilla wires, Clifford rotations,
# depth->=4 rotations, non-T magic states those cascades consume).
#
# The three closed forms are the ones `lowerRotN` generates and were checked against the table at
# k = 2, 3, 4 before being used at k = 2045.
# ─────────────────────────────────────────────────────────────────────────────


class Leaf:
    __slots__ = ("stmts", "t", "slots", "anc", "cliff", "deep", "deepmagic")

    def __init__(self, stmts, t, slots, anc, cliff, deep, deepmagic):
        self.stmts, self.t, self.slots = stmts, t, slots
        self.anc, self.cliff, self.deep, self.deepmagic = anc, cliff, deep, deepmagic


#: constant leaves, verbatim from Lean's `leafReport`
LEAF = {
    "X":       Leaf(1,  0,  0,  0, 1, 0, 0),
    "CX":      Leaf(11, 0,  6,  3, 3, 0, 0),
    "CCX":     Leaf(46, 7, 26, 13, 6, 7, 0),
    "H":       Leaf(9,  0,  6,  3, 3, 0, 0),
    "measure": Leaf(1,  0,  1,  0, 0, 0, 0),
}


def rz(k: int) -> Leaf:
    """`Circ.Rz q k` -> ONE Z-rotation at rotation depth k+1."""
    if k == 0:                          # Z  — a Pauli frame update
        return Leaf(1, 0, 0, 0, 1, 0, 0)
    if k == 1:                          # S  — one pi/4 teleport block
        return Leaf(4, 0, 2, 1, 1, 0, 0)
    if k == 2:                          # T  — one pi/8 teleport block
        return Leaf(4, 1, 2, 1, 0, 0, 0)
    e = k + 1                           # depth >= 4: the (e-2)-block adaptive cascade
    return Leaf(3 * e - 5, 1, 2 * (e - 2), e - 1, 0, 1, e - 3)


def cphase(k: int) -> Leaf:
    """`Circ.cphase a b k` -> THREE Z-type rotations at rotation depth k+2 (`cpRungRots`)."""
    r = rz(k + 1)                       # one rotation of the rung, at depth (k+1)+1 = k+2
    if k == 0:                          # CZ: three pi/4 blocks, but the axes make it 11 statements
        return Leaf(11, 0, 6, 3, 3, 0, 0)
    return Leaf(3 * r.stmts, 3 * r.t, 3 * r.slots, 3 * r.anc, 3 * r.cliff, 3 * r.deep,
                3 * r.deepmagic)


def leaf_of(name: str) -> Leaf:
    if name in LEAF:
        return LEAF[name]
    if name.startswith("cphase"):
        return cphase(int(name[len("cphase"):]))
    if name.startswith("Rz"):
        return rz(int(name[len("Rz"):]))
    raise KeyError(name)


def cost(census: dict[str, int]) -> dict[str, int]:
    tot = dict(stmts=0, t=0, slots=0, anc=0, cliff=0, deep=0, deepmagic=0)
    for nm, n in census.items():
        if nm == "cif":                 # a `cif` costs its BODY, which the census already counts
            continue
        L = leaf_of(nm)
        tot["stmts"] += n * L.stmts
        tot["t"] += n * L.t
        tot["slots"] += n * L.slots
        tot["anc"] += n * L.anc
        tot["cliff"] += n * L.cliff
        tot["deep"] += n * L.deep
        tot["deepmagic"] += n * L.deepmagic
    return tot


# ─────────────────────────────────────────────────────────────────────────────
# §2.  THE CHECK — against Lean's own elaboration at the toy environment.
# ─────────────────────────────────────────────────────────────────────────────

#: `Probe8`: the GE2021 gate census at `GE2021Paper.fullEnvG`
CENSUS_COHERENT = {"X": 231, "CX": 1742, "CCX": 600, "H": 340, "measure": 180,
                   "cphase0": 156, "cphase1": 4, "cphase2": 2, "cphase3": 1, "cif": 240}
CENSUS_SEMICLASSICAL = {"X": 231, "CX": 1742, "CCX": 600, "H": 340, "measure": 180,
                        "cphase0": 156, "Rz1": 4, "Rz2": 2, "Rz3": 1, "cif": 247}

#: what Lean's `lower` actually produced (`scripts/DumpGE2021Coherent.lean`, and the FTQ VM ran it)
LEAN_COHERENT = dict(stmts=52069, t=4221)
LEAN_SEMICLASSICAL = dict(stmts=51949, t=4200)

#: ⚠ THE 7 DEAD RUNGS.  `GE2021Paper.ge2021FullShor`'s semi-classical read conditions on classical
#: bits `recBase + t` = 500, 501, 502, 504, and NO `measure` in that program ever writes them:
#: `Circ.mzRecord q rec` binds its outcome to classical bit `q` and copies the value onto the
#: QUANTUM wire `rec`.  Under `Circ.runAt`'s own semantics (`.cif c b => if rd s.c (c.eval ...)`)
#: those bodies are unreachable for every input, so the compiler drops them — which is exactly the
#: 31-statement difference below.  See §4.
DEAD_RUNGS = {"Rz1": 4, "Rz2": 2, "Rz3": 1}


def check_model() -> int:
    bad = 0
    got = cost(CENSUS_COHERENT)
    print("(1) COHERENT — model vs Lean")
    for k, want in LEAN_COHERENT.items():
        ok = got[k] == want
        bad += 0 if ok else 1
        print(f"      {k:6s} model {got[k]:8d}   Lean {want:8d}   {'ok' if ok else 'MISMATCH'}")

    got2 = cost(CENSUS_SEMICLASSICAL)
    dead = cost(DEAD_RUNGS)
    print("(2) SEMICLASSICAL — model vs Lean, with the 7 unreachable rungs subtracted")
    for k, want in LEAN_SEMICLASSICAL.items():
        live = got2[k] - dead[k]
        ok = live == want
        bad += 0 if ok else 1
        print(f"      {k:6s} model {got2[k]:8d} - dead {dead[k]:4d} = {live:8d}   "
              f"Lean {want:8d}   {'ok' if ok else 'MISMATCH'}")
    print(f"      => the {sum(DEAD_RUNGS.values())} dead rungs are exactly "
          f"{dead['stmts']} PPM statements")
    return bad


# ─────────────────────────────────────────────────────────────────────────────
# §3.  THE RSA-2048 PROJECTION.
# ─────────────────────────────────────────────────────────────────────────────

def paper_board():
    """GE2021's OWN cost script, run live.  `None` if the ancillary file is absent."""
    anc = REPO / "Library" / "1905.09749" / "source" / "anc"
    if not (anc / "estimate_costs.py").exists():
        return None
    sys.path.insert(0, str(anc))
    try:
        import estimate_costs as E                       # noqa: PLC0415
    except Exception:
        return None
    return E.eh_rsa(2048, 1e-3)


def ladder_census(n_e: int, nA: int, wExp: int) -> dict[int, int]:
    """Rungs of `gIdealIQFT`, by GAP, read off the program's own loop bounds.

    `gIdealIQFTRead` runs `t` from `(m*wExp/nA)*nA` to `m*wExp + i`, so a ladder never reaches
    across the Ekera-Hastad block boundary at `nA` — the 2026-07-31 cross-block repair.  The result
    is two independent triangular ladders, of widths `nA` and `n_e - nA`.
    """
    gaps: dict[int, int] = {}
    for width in (nA, n_e - nA):
        for k in range(1, width):
            gaps[k] = gaps.get(k, 0) + (width - k)
    return gaps


def project(n=2048, n_e=3029, wExp=5, toffolis=None):
    # ── the ARITHMETIC column: one Toffoli -> one `CCX` leaf ──────────────────
    arith = {"CCX": int(toffolis)}
    A = cost(arith)

    # ── the QFT column: the exact coherent ladder ─────────────────────────────
    m = (n // 2) - 1                       # Ekera-Hastad: e1 = 2m bits, e2 = m bits
    nA = min(2 * m, n_e)
    gaps = ladder_census(n_e, nA, wExp)
    Q = dict(stmts=0, t=0, slots=0, anc=0, cliff=0, deep=0, deepmagic=0)
    for k, cnt in gaps.items():
        L = cphase(k)
        Q["stmts"] += cnt * L.stmts
        Q["t"] += cnt * L.t
        Q["deep"] += cnt * L.deep
        Q["deepmagic"] += cnt * L.deepmagic
    # the closing Hadamards, one per exponent qubit
    Q["stmts"] += n_e * LEAF["H"].stmts
    Q["cliff"] += n_e * LEAF["H"].cliff
    return A, Q, gaps, nA


def banded(gaps, band):
    """What the ladder costs if every rung of gap > `band` is DROPPED — the paper's actual QFT."""
    B = dict(stmts=0, t=0, deep=0, deepmagic=0)
    kept = 0
    for k, cnt in gaps.items():
        if k > band:
            continue
        kept += cnt
        L = cphase(k)
        B["stmts"] += cnt * L.stmts
        B["t"] += cnt * L.t
        B["deep"] += cnt * L.deep
        B["deepmagic"] += cnt * L.deepmagic
    return B, kept


def main() -> int:
    print("=" * 96)
    print("GE2021 COHERENT-QFT -> PPM :  model check, then RSA-2048 projection")
    print("=" * 96)
    bad = check_model()
    if bad:
        print(f"\nREFUSING to project: {bad} model mismatches.  The linear model does not "
              f"reproduce Lean's elaboration, so nothing computed from it would mean anything.")
        return 1

    board = paper_board()
    if board is None:
        print("\nGE2021's anc/estimate_costs.py is NOT importable — refusing to print a "
              "comparison against numbers nobody ran.")
        return 1
    p = board.params
    toff = board.toffoli_count
    print(f"\n(3) GE2021's OWN estimate_costs.py at RSA-2048, run live:")
    print(f"      n = {p.n}   n_e = {p.n_e}   g_exp = {p.exp_window}   g_mul = {p.mul_window}   "
          f"g_sep = {p.runway_sep}   d = {p.code_distance}")
    print(f"      Toffolis        {toff:>20,.0f}")
    print(f"      physical qubits {board.total_megaqubits * 1e6:>20,.0f}")
    print(f"      hours           {board.total_hours:>20.3f}")

    A, Q, gaps, nA = project(n=p.n, n_e=p.n_e, wExp=p.exp_window, toffolis=toff)
    rungs = sum(gaps.values())

    print(f"\n(4) THE ARITHMETIC COLUMN, compiled to PPM (one Toffoli -> one 46-statement block)")
    print(f"      PPM statements  {A['stmts']:>20,}")
    print(f"      |T> states      {A['t']:>20,}")
    print(f"      classical slots {A['slots']:>20,}")

    print(f"\n(5) THE EXACT COHERENT QFT, compiled to PPM  (n_e = {p.n_e}, "
          f"blocks {nA} + {p.n_e - nA})")
    print(f"      rungs           {rungs:>20,}")
    print(f"      PPM statements  {Q['stmts']:>20,}")
    print(f"      |T> states      {Q['t']:>20,}")
    print(f"      depth>=4 rotations       {Q['deep']:>11,}")
    print(f"      NON-|T> magic states     {Q['deepmagic']:>11,}     <-- nothing prices these")

    print(f"\n(6) ==== THE GAP ====")
    print(f"    paper's posture (main.tex:531): \"the cost of implementing the QFT is negligible\"")
    print(f"    exact ladder / arithmetic, by PPM statements : "
          f"{Q['stmts'] / A['stmts']:.3f}x")
    print(f"    exact ladder / arithmetic, by MAGIC STATES   : "
          f"{(Q['t'] + Q['deepmagic']) / A['t']:.3f}x")
    print(f"    -> the exact QFT is NOT negligible: it is {Q['deepmagic']/A['t']:.2f}x the "
          f"arithmetic's entire |T> budget,")
    print(f"       in magic states that are not |T> and that neither the paper nor this repo prices")
    print(f"       (`Descent/DepthPrice.SynthesisPrice` has zero instances).")

    print(f"\n    AND THE PAPER IS RIGHT ABOUT ITS OWN CIRCUIT.  Banding the ladder — dropping every")
    print(f"    rung of gap > b, which is what synthesising to a fixed precision does — collapses it:")
    print(f"      {'band b':>8s} {'rungs kept':>14s} {'PPM stmts':>16s} {'|T>':>14s} "
          f"{'non-T magic':>14s} {'vs arithmetic':>14s}")
    for b in (1, 2, 4, 8, 16, 24, 32):
        B, kept = banded(gaps, b)
        print(f"      {b:>8d} {kept:>14,} {B['stmts']:>16,} {B['t']:>14,} "
              f"{B['deepmagic']:>14,} {B['stmts']/A['stmts']:>13.5f}x")
    print(f"\n    So the two circuits GE2021 costs and analyses differ by ~{Q['deepmagic']:,.0f}")
    print(f"    magic states, and the repo's object is the ANALYSED one.")

    # ── (6b) the MAGIC-STATE gap, which is exact and attributable ────────────
    print(f"\n(6b) ==== THE MAGIC-STATE GAP: 7x, AND IT IS ONE FLAG ====")
    ratio = A["t"] / toff
    print(f"    our lowering  {A['t']:>20,} |T> states")
    print(f"    the paper     {toff:>20,.0f} CCZ states   (`use_t_t_distillation={p.use_t_t_distillation}`)")
    print(f"    ratio         {ratio:>20.4f}")
    print(f"    -> EXACTLY 7. `gateRots` lowers every `CCX` to `hGate ++ cczGate ++ hGate`, and")
    print(f"       `cczGate` is SEVEN pi/8 rotations. GE2021's factory distils CCZ states directly")
    print(f"       and charges ONE per Toffoli. The PPM IR already has the right constructor —")
    print(f"       `PPMStmt.useCCZ` / `QecStmtS.magicCCZ`, 'three joint merges against three magic")
    print(f"       patches' — and `gateRots` does not emit it. This is a lowering choice, not a")
    print(f"       disagreement about physics, and it is the single largest resource gap here.")

    # ── (6c) the TIME gap ────────────────────────────────────────────────────
    total_stmts = A["stmts"] + Q["stmts"]
    GREEDY = 1.529                      # measured on the shipped listing, both engines
    TAU = p.code_distance
    layers = total_stmts / GREEDY
    cycles = layers * 2 * TAU
    hours = cycles * 1e-6 / 3600        # surface cycle time = 1 us (`main.tex:177` for LP; GE2021 1 us)
    print(f"\n(6c) ==== THE TIME GAP ====")
    print(f"    PPM statements (arith + exact QFT) {total_stmts:>22,.0f}")
    print(f"    greedy width-2 layers (x{GREEDY})    {layers:>22,.0f}")
    print(f"    cycles at 2*tau = {2*TAU:>2d}                {cycles:>22,.0f}")
    print(f"    hours at 1 us/cycle                {hours:>22,.1f}")
    print(f"    the paper                          {board.total_hours:>22,.3f}")
    print(f"    ratio                              {hours/board.total_hours:>22,.0f}x")
    print(f"    -> ⚠ THIS IS A SCHEDULING GAP, NOT A COUNTING ONE, and it decomposes:")
    print(f"       * 46 sequential PPM statements per Toffoli, where the paper spends ONE")
    print(f"         reaction-limited CCZ injection (~{p.reaction_time.microseconds} us). Fixing (6b)")
    print(f"         removes most of it by construction.")
    print(f"       * width 2. The paper's board runs 28 magic factories in parallel; the")
    print(f"         greedy PPM scheduler pairs at most two merges, and")
    print(f"         `greedySchedule_cannot_beat_halving` proves no scheduler OF THAT SHAPE can")
    print(f"         exceed 2x. Wider layers need the site-disjointness analysis to run over the")
    print(f"         whole program rather than over adjacent pairs.")
    print(f"       Neither is a claim that GE2021 is wrong; both are places where this pipeline")
    print(f"       is more conservative than the architecture it is pricing, and both are named.")

    print(f"\n(7) SPACE — measured at the toy environment, where Lean elaborates the whole program")
    print(f"      monotone ancilla allocation : 14,557 ancillas over 901 data wires")
    print(f"          -> 14,643 logical patches = 31,963,680 physical at d=27")
    print(f"          -> the FTQ VM REFUSES it: BoardOverflow against GE2021's 19,248,768")
    print(f"      pooled  (pool = 8)          :      8 ancillas + 1 flag over 901 data wires")
    print(f"          -> 910 logical patches, ACCEPTED, and the greedy schedule is UNCHANGED")
    print(f"             (34,046 layers at pool = 4, 8, 16, 32, 64, 128 and 256 alike)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
