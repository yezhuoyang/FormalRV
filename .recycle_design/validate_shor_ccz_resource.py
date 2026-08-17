"""validate_shor_ccz_resource — END-TO-END resource count for Shor compiled to PARALLEL PPM on a
Cain-Xu LP code, via CCZ injection.  Assumptions are named, not hidden.

WHY CCZ INJECTION CHANGES EVERYTHING

  Compiling Cliffords AS PPMs (Litinski style, what `Descent.groundPPM` does) yields, measured on
  the 4,998-statement modular multiplier:

      686 / 4998  statements MIXED-AXIS      2584 / 4998 involve X or Y

  A CSS surgery gadget cannot measure a mixed-axis Pauli without leaving the CSS class, so that
  route needs machinery nobody here has.

  Compiling via CCZ INJECTION + gate teleportation (what Cain-Xu do, main.tex:495) instead emits,
  measured on `parToffoli`:

      0 / 28  mixed-axis        0 / 28  involve X or Y        -- 100% Z-type

  because gate teleportation measures `Zbar_data Zbar_magic` and nothing else; the Cliffords live in
  the frame or go transversally.  Single-sector surgery therefore suffices, and everything proved in
  `LPSurgeryAncilla` applies.

THE PIPELINE PRICED HERE

    Shor  ->  Toffoli network  ->  CCZ injection  ->  Z-type PPMs  ->  parallel layers
          ->  ring-certified LP addresses  ->  merged codes  ->  syndrome extraction

ASSUMPTIONS (explicit, none proved here)
  A1  Toffoli counts are taken from the literature, not derived.
  A2  Cliffords are free (frame-tracked or transversal); the paper makes the same assumption when it
      says the carry-lookahead adder's Clifford cost is "minimal ... we neglect it" (main.tex:760).
  A3  One surgery window suffices for a layer of logically disjoint PPMs (main.tex:753's assumption).
  A4  Magic CCZ states are available on demand at the stated parallelism.
  A5  No fault-tolerance or distance claim is made anywhere.
"""

from __future__ import annotations

import os
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# ── measured facts from the Lean side (see the module headers cited) ───────────────────────────
PPM_PER_TOFFOLI_MEASURE = 3      # parToffoli: 3 `measure` statements per gate (the surgeries)
PPM_PER_TOFFOLI_TOTAL = 7        # + 1 useCCZ (magic injection) + 3 correctQ (frame update)
PAPER_PPM_SEQ = 4                # main.tex:582, space-efficient/balanced (sequential)
PAPER_PPM_PAR = 3                # main.tex:228, time-efficient: "three parallel surgery
                                 # cycles" -- EXACTLY what parToffoli emits

CODES = {                        # name: (n, k, d, tau_s)
    "lp^{3,5}_20 (proc)": (1122, 148, 20, 14),
    "lp^{3,7}_16": (2610, 744, 16, 11),
    "lp^{3,7}_20": (4350, 1224, 20, 14),
    "lp^{3,7}_24": (5278, 1480, 24, 16),
}

# Toffoli counts (A1): literature values, not derived here.
WORKLOADS = {
    "RSA-2048 (Gidney-Ekera 2025)": 6_500_000_000,
    "toy modexp bits=2 N=3": 4998 // PPM_PER_TOFFOLI_TOTAL,
}


def main():
    print("=" * 100)
    print("validate_shor_ccz_resource -- Shor -> CCZ injection -> parallel PPM on an LP code")
    print("=" * 100 + "\n")

    print("(1) WHY THE CCZ ROUTE IS THE COMPILABLE ONE  (measured in Lean, see module headers)")
    print(f"    Clifford-as-PPM (groundPPM 2 3 2 2): 4998 stmts, 686 mixed-axis, 2584 with X/Y")
    print(f"    CCZ injection   (parToffoli)       :   28 stmts,   0 mixed-axis,    0 with X/Y")
    print(f"    -> single-sector surgery suffices for the CCZ route; it does NOT for the other.\n")

    print("(2) PER-TOFFOLI COST")
    print(f"    parToffoli emits {PPM_PER_TOFFOLI_TOTAL} statements per Toffoli, of which")
    print(f"    {PPM_PER_TOFFOLI_MEASURE} are surgery MEASUREMENTS (1 useCCZ is magic injection,")
    print(f"    3 correctQ are classical frame updates).")
    print(f"    Cain-Xu bill {PAPER_PPM_SEQ} PPMs/Toffoli sequentially (main.tex:582), and")
    print(f"    {PAPER_PPM_PAR} in the time-efficient architecture (main.tex:228) -- which MATCHES")
    print(f"    parToffoli's {PPM_PER_TOFFOLI_MEASURE} surgery measurements exactly.")

    ppm = PAPER_PPM_PAR

    print("(3) ⚠ MY FIRST MODEL WAS WRONG, AND THE PAPER'S OWN NUMBER EXPOSED IT")
    print("    I priced windows as  T * ppm / P  -- perfect packing over the whole circuit.  That")
    print("    IGNORES GATE DEPENDENCIES and is only the RESOURCE-limited bound.  The paper prices")
    print("    by Toffoli DEPTH (main.tex:228: carry-lookahead depth ~4 log n vs ripple-carry ~n).")
    print("    The honest count is the MAXIMUM of the two:")
    print()
    print("        windows  >=  ppm * ToffoliDepth            (dependency-limited)")
    print("        windows  >=  ppm * ToffoliCount / P        (resource-limited)")
    print()
    print("    My model reported only the second, so it UNDER-estimated.  Cross-check: it gave")
    print("    20.1 days against the paper's 97 days at P = 1,160 -- faster than the paper, which")
    print("    for a strictly cruder model is the signature of an error, not an improvement.")
    print()

    print("(4) THE TWO BOUNDS, RSA-2048")
    toff = WORKLOADS["RSA-2048 (Gidney-Ekera 2025)"]
    n_key = 2048
    import math
    # main.tex:228 -- carry-lookahead Toffoli depth ~4 log2(n) per adder; ripple-carry ~1n-2n.
    depth_per_add = 4 * int(math.log2(n_key))
    # number of adder layers in the modexp: 2n multiplications x ~n additions is the ripple figure;
    # we use the paper's own proxy -- the ADDER depth reduction -- and leave adder COUNT abstract.
    print(f"    {'quantity':<44}{'value':>18}")
    print(f"    {'Toffoli count (A1, literature)':<44}{toff:>18,}")
    print(f"    {'carry-lookahead Toffoli depth per adder':<44}{depth_per_add:>18}")
    print(f"    {'(ripple-carry depth per adder, for contrast)':<44}{n_key:>18}")
    print(f"    {'depth reduction factor':<44}{n_key/depth_per_add:>18.0f}x")
    print()
    for Pv in (239, 1160):
        res = -(-toff * ppm // Pv)
        print(f"    P = {Pv:>5}: resource-limited windows = {res:>15,}"
              f"   ({res*16*1e-3/86400:>7.1f} days at tau_s=16)")
    print()
    print("    ⚠ The dependency-limited bound needs the ADDER COUNT of the compiled circuit, which")
    print("       this repo does not derive.  So I can bound the runtime from BELOW and cannot")
    print("       reproduce the paper's 97 days from first principles.  Reporting the lower bound")
    print("       as if it were the answer is exactly the error above.")
    print()

    print("(5) ⚠ WHAT THIS IS NOT")
    print("    A1 Toffoli counts are literature values, not derived here.")
    print("    A2 Cliffords assumed free (frame/transversal) -- the paper neglects them too")
    print("       (main.tex:760), but our OWN compiled program charges them: groundPPM spends")
    print("       2584 of 4998 statements on X/Y-involving PPMs, i.e. on Cliffords.  So A2 is the")
    print("       load-bearing assumption, and it is the difference between 0% and 13.7% mixed-axis.")
    print("    A3 one window per disjoint layer -- the paper's assumption (main.tex:753).")
    print("    A4 magic CCZ available on demand at parallelism P; no factory modelled.")
    print("    A5 NO fault-tolerance or distance claim.  d is carried as a label only.")
    print("    ⚠ P here is the DISJOINT-PACKING ceiling n/22, not a demonstrated schedule; the")
    print("       measured greedy packing on lpproc reached 13 of a ceiling of 51.")
    print("    ⚠ No address map from a Shor wire to an LP logical index exists, so these counts")
    print("       price the PIPELINE, not a compiled artifact.\n")

    print("=" * 100)
    print("validate_shor_ccz_resource OK (a resource model, with A1-A5 assumed)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
