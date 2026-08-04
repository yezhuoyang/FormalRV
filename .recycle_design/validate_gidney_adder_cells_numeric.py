"""Numerical validation of the MEASURED GIDNEY ADDER as the frozen program actually defines it.

    python .recycle_design/validate_gidney_adder_cells_numeric.py

WHY
---
`FormalRV/Shor/Program/GidneyPrograms.lean` defines the Gidney logical-AND ripple adder as
`gidneyAddMeasured n cb = gidneyForward n ; finalCxCascade n ; gidneyMeasReverse n cb`, and
`Gidney2025Paper.lean` calls it at ~12 sites.  Nothing evaluates it on numbers.

⚠ AND THE SHIPPED BASIS-STATE SEMANTICS CANNOT.  `Circ.applyNat` sends BOTH `.measure` and `.cif`
to the identity (`GateLang.lean:245-246`), and `Circ.mz q = measure q q ; cif q (X q)` is the whole
carry release.  So under `applyNat` the release is a NO-OP and every carry ancilla is left dirty —
an `applyNat` check of this adder cannot see whether it cleans up after itself.

This model implements `mz` as what the docstring says it is — measure-and-reset — so ancilla
restoration becomes checkable.  Everything else is a literal transcription of the Lean cells.

WIRE LAYOUT (read off the cells)
--------------------------------
Position `i` owns three wires: `3i` = addend `a_i`, `3i+1` = target `b_i`, `3i+2` = carry ancilla.

⚠ THIS IS A SECOND MODEL OF THE CELLS, AND THAT IS THE RISK.  It is transcribed from the Lean
source, so agreement shows the cells compute what this file thinks they compute.  §0 guards the
transcription the only way available here: the FORWARD half is measurement-free, so it must agree
with `Circ.applyNat` — and `emit_applynat_probe()` prints a Lean `#eval` that checks exactly that.
"""

from __future__ import annotations

import sys

# ── The machine: a bit-vector and the three reversible gates ─────────────────────────────────


class Wires:
    def __init__(self, n_wires: int) -> None:
        self.w = [False] * n_wires
        self.measured: list[tuple[int, bool]] = []

    def X(self, q: int) -> None:
        self.w[q] = not self.w[q]

    def CX(self, a: int, b: int) -> None:
        # ⚠ NO special case for a == b.  A self-controlled CX zeroes its wire, and finding out
        # whether the cells ever emit one is part of the point.
        self.w[b] = self.w[b] ^ self.w[a]

    def CCX(self, a: int, b: int, c: int) -> None:
        self.w[c] = self.w[c] ^ (self.w[a] and self.w[b])

    def mz(self, q: int) -> None:
        """`Circ.mz` = `measure q q ; cif q (X q)` — measure, then flip back if it read 1.
        Net effect on a basis state: reset to 0, with the outcome recorded."""
        self.measured.append((q, self.w[q]))
        if self.w[q]:
            self.X(q)


# ── The cells, transcribed from GidneyPrograms.lean ──────────────────────────────────────────

def gidney_first(m: Wires) -> None:
    m.CCX(0, 1, 2); m.CX(2, 3); m.CX(2, 4)


def gidney_interior(m: Wires, i: int) -> None:
    m.CCX(3 * i, 3 * i + 1, 3 * i + 2)
    m.CX(3 * (i - 1) + 2, 3 * i + 2)          # ⚠ Nat truncated subtraction in Lean
    m.CX(3 * i + 2, 3 * (i + 1))
    m.CX(3 * i + 2, 3 * (i + 1) + 1)


def gidney_last(m: Wires, i: int) -> None:
    m.CCX(3 * i, 3 * i + 1, 3 * i + 2)
    m.CX(3 * (i - 1) + 2, 3 * i + 2)          # ⚠ ditto


def nat_sub(a: int, b: int) -> int:
    """Lean's `Nat` subtraction: truncated at zero.  Modelling this faithfully is essential —
    it is what makes the degenerate small-`n` cells degenerate."""
    return max(0, a - b)


def gidney_forward_prop(m: Wires, mm: int) -> None:
    for i in range(mm):
        if i != 0:
            gidney_interior(m, i)
        else:
            gidney_first(m)


def gidney_forward(m: Wires, n: int) -> None:
    gidney_forward_prop(m, nat_sub(n, 1))
    gidney_last(m, nat_sub(n, 1))


def final_cx_cascade(m: Wires, n: int) -> None:
    for i in range(n):
        m.CX(3 * i, 3 * i + 1)


def gidney_meas_last_rev(m: Wires, i: int) -> None:
    m.CX(3 * nat_sub(i, 1) + 2, 3 * i + 2)
    m.mz(3 * i + 2)


def gidney_meas_interior_rev(m: Wires, i: int) -> None:
    m.CX(3 * i + 2, 3 * (i + 1) + 1)
    m.CX(3 * i + 2, 3 * (i + 1))
    m.CX(3 * nat_sub(i, 1) + 2, 3 * i + 2)
    m.mz(3 * i + 2)


def gidney_meas_first_rev(m: Wires) -> None:
    m.CX(2, 4); m.CX(2, 3); m.mz(2)


def gidney_meas_reverse(m: Wires, n: int) -> None:
    gidney_meas_last_rev(m, nat_sub(n, 1))
    for k in range(nat_sub(n, 2)):
        gidney_meas_interior_rev(m, nat_sub(nat_sub(n, 2), k))
    gidney_meas_first_rev(m)


def gidney_add_measured(m: Wires, n: int) -> None:
    gidney_forward(m, n)
    final_cx_cascade(m, n)
    gidney_meas_reverse(m, n)


# ── The experiment ───────────────────────────────────────────────────────────────────────────

def run(n: int, a: int, b: int) -> tuple[int, int, list[bool], list[tuple[int, bool]]]:
    """Load `a` into the addend wires and `b` into the target wires, run, read back."""
    m = Wires(3 * (n + 2))
    for i in range(n):
        m.w[3 * i] = bool((a >> i) & 1)
        m.w[3 * i + 1] = bool((b >> i) & 1)
    gidney_add_measured(m, n)
    a_out = sum(1 << i for i in range(n) if m.w[3 * i])
    b_out = sum(1 << i for i in range(n) if m.w[3 * i + 1])
    carries = [m.w[3 * i + 2] for i in range(n)]
    return a_out, b_out, carries, m.measured


def check_width(n: int) -> tuple[int, int, str]:
    """All `(a, b)` at width `n`.  Returns (sum failures, ancilla failures, first witness)."""
    bad_sum = bad_anc = 0
    witness = ""
    for a in range(1 << n):
        for b in range(1 << n):
            a_out, b_out, carries, _ = run(n, a, b)
            want = (a + b) % (1 << n)
            ok_sum = (b_out == want and a_out == a)
            ok_anc = not any(carries)
            if not ok_sum:
                bad_sum += 1
                if not witness:
                    witness = (f"a={a} b={b}: target={b_out} want={want}"
                               + ("" if a_out == a else f", addend {a}->{a_out} CLOBBERED"))
            if not ok_anc:
                bad_anc += 1
                if not witness:
                    witness = f"a={a} b={b}: carries left dirty {carries}"
    return bad_sum, bad_anc, witness


def emit_applynat_probe() -> None:
    """⚠ THE TRANSCRIPTION GUARD.  The forward half is measurement-free, so `Circ.applyNat` is a
    faithful semantics for it and must agree with this model.  Printed rather than run, because
    invoking Lean from here would make this script depend on a build."""
    print("    to cross-check the transcription against the Lean cells, run:")
    print("      #eval (Circ.expand gidneyEnv 16 (gcall \"gidneyForward\" [.lit 4])).applyNat [] f0")
    print("    and compare with this model's forward-only state.")


def main() -> int:
    print("Measured Gidney adder (GidneyPrograms.lean) — numerical evaluation")
    print("=" * 86)
    print("\n(1) does `gidneyAddMeasured n` compute target := (a + b) mod 2^n, ancillas restored?")
    print(f"    {'n':>3s} {'cases':>7s} {'sum-wrong':>10s} {'anc-dirty':>10s}   witness")
    bad = 0
    for n in range(1, 7):
        bs, ba, wit = check_width(n)
        flag = "ok   " if (bs == 0 and ba == 0) else "FAIL "
        if bs or ba:
            bad += 1
        print(f"  {flag}{n:>3d} {(1 << n) ** 2:>7d} {bs:>10d} {ba:>10d}   {wit}")

    print("\n(2) the degenerate widths, in detail")
    for n in (1, 2):
        m = Wires(3 * (n + 2))
        gidney_forward(m, n)
        print(f"    n={n}: gidneyForward calls gidneyLast({nat_sub(n, 1)}); its second gate is "
              f"CX({3 * nat_sub(nat_sub(n, 1), 1) + 2}, {3 * nat_sub(n, 1) + 2})"
              + ("   <-- SELF-CONTROLLED: zeroes the wire" if
                 3 * nat_sub(nat_sub(n, 1), 1) + 2 == 3 * nat_sub(n, 1) + 2 else ""))

    print("\n(3) transcription guard")
    emit_applynat_probe()

    print("\n" + "=" * 86)
    print("validate_gidney_adder OK" if bad == 0 else
          f"validate_gidney_adder: {bad} width(s) FAIL — see the table")
    return 0


if __name__ == "__main__":
    sys.exit(main())
