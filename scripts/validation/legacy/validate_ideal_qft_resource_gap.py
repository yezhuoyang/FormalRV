#!/usr/bin/env python3
"""
validate_ideal_qft_resource_gap.py
==================================
THE RESOURCE CONSEQUENCE OF GE2021'S OWN IDEAL-QFT ASSUMPTION.

THE ARGUMENT (all inputs quoted from Library/1905.09749/source/main.tex)
-----------------------------------------------------------------------
  main.tex:533   "when we analyze the success probabilities ... we assume the use of an IDEAL QFT
                  even though the implemented QFT is technically an approximation."
  main.tex:528   the implemented QFT "can be implemented semi-classically ... and interleaved with
                  the controlled modular multiplications"
  main.tex:529   "it suffices to have control qubits for the window of controlled modular
                  multiplications currently being processed, as these control qubits may be RECYCLED"
  main.tex:78    "our construction uses 3n + 0.002 n lg n LOGICAL QUBITS"
  main.tex:603   "In terms of space, we are using 3n + O(lg n) logical qubits."
  main.tex:482   "The total exponent length is hence n_e = 3m = 1.5n + O(1) qubits"
  main.tex:806   "the computation covers a 113w x 63 grid of logical qubits where w = n/g_sep"
  main.tex:911   "When factoring an n=2048 bit RSA integer we are using a board of 226*63 logical qubits."

  The reported 3n EXCLUDES the exponent register, because the control qubits are recycled: only the
  window currently being processed is held.  That is sound for the SEMICLASSICAL QFT.

  But an IDEAL (coherent) QFT cannot be applied to qubits that have already been measured and
  reused.  It requires all n_e exponent qubits held coherently until the transform.

  ==> The circuit whose success probability GE2021 actually analyses needs  3n + n_e  logical
      qubits, not 3n.  The paper costs one circuit and analyses another.

WHAT THIS SCRIPT DOES
---------------------
Recomputes both resource counts from the paper's own formulas and reports the delta.  This is
arithmetic on quoted formulas, not a simulation; there is nothing to "validate the validator"
against except the paper's own n=2048 board figure, which block 0 checks exactly.

numpy-free.
"""

import math


def n_e_table(n):
    """main.tex:1145 table: n_e = 3(n/2 - 1) - 40 for the RSA rows (the refined figure)."""
    return 3 * (n // 2 - 1) - 40


def n_e_asymptotic(n):
    """main.tex:482: n_e = 1.5 n + O(1)."""
    return 1.5 * n


def paper_logical_data_qubits(n):
    """main.tex:78: 3n + 0.002 n lg n."""
    return 3 * n + 0.002 * n * math.log2(n)


def board_logical_qubits(n, g_sep=1024):
    """main.tex:806: 113w x 63 with w = n / g_sep."""
    w = n / g_sep
    return 113 * w * 63


def exact_qft_rotations(n_e):
    """A coherent QFT on n_e qubits: n_e(n_e-1)/2 controlled phase rotations."""
    return n_e * (n_e - 1) // 2


def t_per_rotation(eps):
    """~3 log2(1/eps) T gates per synthesised z-rotation."""
    return 3 * math.log2(1 / eps)


# ---------------------------------------------------------------------------
# BLOCK 0 -- check the formulas against the paper's own stated n=2048 figures
# ---------------------------------------------------------------------------
print("=" * 92)
print("BLOCK 0 -- CHECK THE QUOTED FORMULAS AGAINST THE PAPER'S OWN NUMBERS")
print("=" * 92)
b = board_logical_qubits(2048)
print("  main.tex:806 formula at n=2048, g_sep=1024 : %.0f logical qubits" % b)
print("  main.tex:911 stated board  226 * 63        : %d" % (226 * 63))
assert abs(b - 226 * 63) < 1e-6, (b, 226 * 63)
print("  -> match                                                        OK")
ne = n_e_table(2048)
print("  main.tex:1145 n_e = 3(n/2-1)-40 at n=2048  : %d" % ne)
print("  main.tex:482  n_e = 1.5n + O(1)            : %.0f  (consistent)" % n_e_asymptotic(2048))
assert abs(ne - n_e_asymptotic(2048)) / ne < 0.02
print("  -> the two statements of n_e agree to <2%                       OK")
print()

# ---------------------------------------------------------------------------
# BLOCK 1 -- the qubit gap
# ---------------------------------------------------------------------------
print("=" * 92)
print("BLOCK 1 -- LOGICAL QUBITS: COSTED (recycled) vs ANALYSED (ideal QFT)")
print("=" * 92)
print("%-8s %-14s %-9s %-16s %-10s %-14s %-10s" % (
    "n", "paper 3n+..", "n_e", "ideal 3n+n_e", "data +%", "board(paper)", "board +%"))
print("-" * 92)
rows = []
for n in (1024, 2048, 3072, 4096, 8192):
    dp = paper_logical_data_qubits(n)
    ne = n_e_table(n)
    di = dp + ne
    bd = board_logical_qubits(n)
    rows.append((n, dp, ne, di, bd))
    print("%-8d %-14.0f %-9d %-16.0f %-10.1f %-14.0f %-10.1f"
          % (n, dp, ne, di, 100 * (di - dp) / dp, bd, 100 * ne / bd))
print()

# ---------------------------------------------------------------------------
# BLOCK 2 -- the headline case, spelled out
# ---------------------------------------------------------------------------
print("=" * 92)
print("BLOCK 2 -- RSA-2048, THE HEADLINE CASE")
print("=" * 92)
n = 2048
dp = paper_logical_data_qubits(n)
ne = n_e_table(n)
bd = board_logical_qubits(n)
phys_reported = 20e6           # main.tex:1147 table, "megaqubits per run" = 20

print("  paper's logical DATA qubits (3n + 0.002 n lg n, main.tex:78)  : %.0f" % dp)
print("  exponent register n_e (main.tex:1145)                          : %d" % ne)
print("  logical data qubits for the ANALYSED (ideal-QFT) circuit       : %.0f" % (dp + ne))
print("  => increase in data qubits                                     : +%.1f%%" % (100 * ne / dp))
print()
print("  paper's full board incl. factories+routing (main.tex:911)      : %.0f" % bd)
print("  board with the exponent register added                         : %.0f" % (bd + ne))
print("  => increase in board                                           : +%.1f%%" % (100 * ne / bd))
print()
print("  reported physical qubits (main.tex:1147)                       : %.0f  (20 megaqubits)" % phys_reported)
print("  scaled by the board increase                                   : %.2f megaqubits"
      % (phys_reported * (bd + ne) / bd / 1e6))
print()

# ---------------------------------------------------------------------------
# BLOCK 3 -- the gate cost of an EXACT coherent QFT
# ---------------------------------------------------------------------------
print("=" * 92)
print("BLOCK 3 -- GATE COST OF THE IDEAL QFT (which the paper calls 'negligible' for the")
print("           SEMICLASSICAL version at main.tex:531)")
print("=" * 92)
rot = exact_qft_rotations(ne)
eps = 1.6e-6                    # from validate_ge2021_qft_gap.py
tpr = t_per_rotation(eps)
t_qft = rot * tpr
# modexp T count, reproduced in validate_ge2021_qft_gap.py for n=2048
t_modexp = 1.29e10
print("  exact QFT controlled rotations  n_e(n_e-1)/2                   : %d" % rot)
print("  T per synthesised rotation at eps=%.1e                        : %.0f" % (eps, tpr))
print("  total T for the exact coherent QFT                             : %.3g" % t_qft)
print("  modular exponentiation T (see validate_ge2021_qft_gap.py)      : %.3g" % t_modexp)
print("  => QFT gate overhead                                           : +%.2f%%" % (100 * t_qft / t_modexp))
print()
print("  (An approximate/truncated QFT keeping rotations down to eps needs only")
print("   ~n_e*log2(n_e/eps) of them, which IS negligible -- but a truncated QFT is")
print("   NOT the ideal QFT the success analysis assumes.  That is the same substitution")
print("   the paper makes at main.tex:533, one level down.)")
print()

print("=" * 92)
print("CONCLUSION")
print("=" * 92)
print("""  GE2021 reports 3n + O(lg n) logical qubits (main.tex:78, :603) for a construction that
  RECYCLES its control qubits (main.tex:529).  Its success analysis assumes an IDEAL QFT
  (main.tex:533).  An ideal QFT cannot act on recycled controls: it needs all n_e exponent
  qubits held coherently.

  The circuit that is COSTED and the circuit that is ANALYSED are therefore different objects,
  and the analysed one needs ~%.0f%% more data qubits (+%.0f%% of the reported board) at n=2048,
  plus ~%.1f%% more T gates for the transform itself.

  This is not a claim that the paper's construction fails.  It is: the reported resource figures
  belong to a circuit whose success probability the paper does not analyse.""" % (
    100 * ne / dp, 100 * ne / bd, 100 * t_qft / t_modexp))
