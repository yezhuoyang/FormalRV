#!/usr/bin/env python3
"""
GE2021 (arXiv 1905.09749) — INDEPENDENT NUMERICAL CHECK OF THE CONTIGUOUS REGISTER LAYOUT.

Purpose.  The Lean repair moves `gRunwayAdd` from an INTERLEAVED wire map to the paper's
CONTIGUOUS one.  This script re-derives the paper's map from `anc/estimate_costs.py`'s own
formulas, simulates a real ripple-carry add on each layout, and asks the question the Lean
column cannot ask cheaply:

    do the register's PRODUCER (the coset prep), its ADDER, and its CONSUMER (the windowed
    reader) actually agree about where the register's value bits live?

★ EVERY CHECK SHIPS WITH A CONTROL THAT MUST FIRE.  A check that cannot fail is not evidence.
  (This repo has shipped an entire evidence column that reproduced perfectly against a
  misaimed object; wire-index errors are invisible to cost, footprint and lowerability.)

Paper anchors, quoted:
  main.tex:541  "...gpad is the number of additional padding qubits placed at the end of the
                 register after the high order bits."
  main.tex:653  "we use gpad for both the runway length of oblivious carry runways and the
                 padding length of the coset representation."
  main.tex:696  "...controlled by the n main register qubits, the O(lg n) coset padding
                 qubits, and the n/gsep reduced runway qubits."
  anc/estimate_costs.py:164-166
                 piece_count = ceil(n / runway_sep)
                 piece_len   = runway_sep + deviation_padding
                 reg_len     = n + deviation_padding * piece_count
"""

import math
from typing import Callable, Dict, List, Tuple

FAILURES: List[str] = []
CONTROLS_FIRED: List[str] = []


def check(name: str, ok: bool, detail: str = "") -> bool:
    tag = "PASS" if ok else "**FAIL**"
    print(f"  [{tag}] {name}" + (f"  --  {detail}" if detail else ""))
    if not ok:
        FAILURES.append(name)
    return ok


def control(name: str, fired: bool, detail: str = "") -> None:
    """A control is a deliberate defect that MUST be caught.  `fired=True` means caught."""
    tag = "FIRED" if fired else "**CONTROL DID NOT FIRE**"
    print(f"  [{tag}] control: {name}" + (f"  --  {detail}" if detail else ""))
    if fired:
        CONTROLS_FIRED.append(name)
    else:
        FAILURES.append(f"control-silent:{name}")


# ─────────────────────────────────────────────────────────────────────────────
# §1.  The paper's own geometry, from estimate_costs.py:164-166
# ─────────────────────────────────────────────────────────────────────────────

class Geom:
    def __init__(self, n: int, gsep: int, gpad: int):
        self.n = n
        self.gsep = gsep
        self.gpad = gpad
        self.piece_count = int(math.ceil(n / gsep))
        self.piece_len = gsep + gpad
        self.reg_len = n + gpad * self.piece_count

    def __repr__(self) -> str:
        return (f"n={self.n} gsep={self.gsep} gpad={self.gpad} "
                f"PC={self.piece_count} L={self.piece_len} reg_len={self.reg_len}")

    # ── the CONTIGUOUS map: piece p occupies [q+p*L, q+(p+1)*L); within a piece the low
    #    `gsep` slots are value bits and the top `gpad` slots are the runway pad.
    def contiguous_value_wire(self, q: int, j: int) -> int:
        """Value bit j of the n-bit register -> absolute wire."""
        return q + (j // self.gsep) * self.piece_len + (j % self.gsep)

    def contiguous_runway_wires(self, q: int) -> List[int]:
        out = []
        for p in range(self.piece_count):
            for r in range(self.gsep, self.piece_len):
                out.append(q + p * self.piece_len + r)
        return out

    # ── the INTERLEAVED map actually shipped in gRunwayAdd (stride 2L+1; carry at the
    #    piece base, augend at +2i+1, addend at +2i+2)
    def interleaved_piece_base(self, q: int, p: int) -> int:
        return q + p * (2 * self.piece_len + 1)

    def interleaved_augend_wire(self, q: int, p: int, i: int) -> int:
        return self.interleaved_piece_base(q, p) + 2 * i + 1

    def interleaved_addend_wire(self, q: int, p: int, i: int) -> int:
        return self.interleaved_piece_base(q, p) + 2 * i + 2

    # ── the REPAIR's two-band map: acc band contiguous, addend+carry band above it
    def reloc_acc_wire(self, q: int, p: int, i: int) -> int:
        return q + p * self.piece_len + i

    def reloc_add_base(self, q: int, p: int) -> int:
        return q + self.piece_count * self.piece_len + p * (self.piece_len + 1)

    def reloc_addend_wire(self, q: int, p: int, i: int) -> int:
        return self.reloc_add_base(q, p) + i

    def reloc_carry_wire(self, q: int, p: int) -> int:
        return self.reloc_add_base(q, p) + self.piece_len


# The five parameter points the Lean audit used, plus the toy shape the #guards use.
# ⚠ EVERY ONE OF THESE HAS gsep | n.  That is NOT representative -- see RAGGED below.
POINTS = [
    Geom(2048, 1024, 36),
    Geom(2048, 1024, 43),
    Geom(2048, 512, 36),
    Geom(1024, 512, 20),
    Geom(6, 3, 1),          # the shipped toy: PC=2, L=4, reg_len=8
]

# ⚠★ RAGGED POINTS -- gsep does NOT divide n.  These refute the "PC*L == reg_len is an
# identity" claim, which an earlier version of THIS SCRIPT asserted after checking only
# divisible points.  gsep = 768 and 1536 are in the paper's own sweep (main.tex:1083 /
# estimate_costs.py:53); they are excluded at n=2048 only by the divisibility filter at
# estimate_costs.py:63 -- i.e. the paper's own harness never explores them either.
RAGGED = [
    Geom(2048, 768, 38),    # PC*L = 2418 vs reg_len 2162, surplus 256
    Geom(2048, 1536, 36),   # PC*L = 3144 vs reg_len 2120
    Geom(7, 3, 1),          # PC*L = 12   vs reg_len 10
]


# ─────────────────────────────────────────────────────────────────────────────
# §2.  reg_len identity, and the negative control that refutes the shipped layout
# ─────────────────────────────────────────────────────────────────────────────

def section_reg_len() -> None:
    print("\n§2  reg_len vs piece_count * piece_len   (estimate_costs.py:164-166)")
    print("    ⚠ CORRECTED: this is NOT an identity.  PC*L == reg_len  <=>  gsep | n.")
    for g in POINTS:
        assert g.n % g.gsep == 0, "POINTS must be the divisible family"
        ok = (g.piece_count * g.piece_len == g.reg_len)
        check(f"gsep|n => PC*L == reg_len  [{g}]", ok,
              f"{g.piece_count}*{g.piece_len} = {g.piece_count*g.piece_len} vs {g.reg_len}")

    print("\n  -- ★ the RAGGED family: gsep does NOT divide n, and the identity FAILS --")
    for g in RAGGED:
        surplus = g.piece_count * g.piece_len - g.reg_len
        control(f"ragged: PC*L != reg_len  [n={g.n} gsep={g.gsep} gpad={g.gpad}]",
                surplus != 0,
                f"PC*L {g.piece_count*g.piece_len} vs reg_len {g.reg_len}, SURPLUS {surplus} wires")
    print("    => the top piece is RAGGED: it holds n-(PC-1)*gsep value bits, not gsep.")
    print("       `gRunwayAdd` allocates PC*L wires regardless, so at ragged points it claims")
    print("       `surplus` wires beyond reg_len.  The paper gives no reading for this case")
    print("       (estimate_costs.py:63 skips it), so it is UNDETERMINED, not merely unproved.")

    print("\n  -- control: the SHIPPED interleaved block width must NOT equal reg_len --")
    for g in POINTS:
        interleaved_width = g.piece_count * (2 * g.piece_len + 1)
        control(f"interleaved width != reg_len  [n={g.n} gsep={g.gsep}]",
                interleaved_width != g.reg_len,
                f"interleaved {interleaved_width} vs reg_len {g.reg_len}")


# ─────────────────────────────────────────────────────────────────────────────
# §3.  ★ THE QUESTION THAT MATTERS: do prep, adder and reader agree?
#
#   producer  `cosetPrepFromZero` writes the register FLAT   : value bit j -> q + j
#   consumer  `copyWindowTo`      reads the register FLAT    : value bit j -> q + j
#   adder     under the repair    uses the CONTIGUOUS map    : value bit j -> paper map
# ─────────────────────────────────────────────────────────────────────────────

def flat_value_wire(q: int, j: int) -> int:
    return q + j


def section_agreement() -> None:
    print("\n§3  ★ PRODUCER / ADDER / CONSUMER AGREEMENT on the value-bit map")
    for g in POINTS:
        q = 0
        disagree = [j for j in range(g.n)
                    if flat_value_wire(q, j) != g.contiguous_value_wire(q, j)]
        agree = not disagree
        first = disagree[0] if disagree else None
        detail = (f"gpad={g.gpad}: "
                  + ("flat == contiguous on all value bits"
                     if agree else
                     f"{len(disagree)}/{g.n} bits differ, first at j={first} "
                     f"(flat {flat_value_wire(q, first)} vs contiguous "
                     f"{g.contiguous_value_wire(q, first)})"))
        # We do NOT assert agreement here -- we REPORT it.  The finding is the point.
        print(f"  [{'AGREE' if agree else 'DIVERGE'}] n={g.n} gsep={g.gsep} gpad={g.gpad}  --  {detail}")

    print("\n  Interpretation:")
    print("   * gpad == 0  =>  piece_len == gsep, so the contiguous map collapses to the flat")
    print("     map and producer/adder/consumer agree trivially.")
    print("   * gpad >  0  =>  the runway pads displace every value bit above the first piece.")
    print("     A FLAT producer and a CONTIGUOUS adder then disagree, and the repair alone")
    print("     does NOT close the gap -- the prep and the windowed reader must become")
    print("     runway-aware too, or the register must be flat and the runways elsewhere.")


# ─────────────────────────────────────────────────────────────────────────────
# §4.  Carry confinement -- the property runways exist to provide
# ─────────────────────────────────────────────────────────────────────────────

def section_disjointness() -> None:
    print("\n§4  per-piece supports are DISJOINT (carries confined -- the point of runways)")
    for g in POINTS[-1:]:
        q = 0
        supports: Dict[int, set] = {}
        for p in range(g.piece_count):
            s = set()
            for i in range(g.piece_len):
                s.add(g.reloc_acc_wire(q, p, i))
                s.add(g.reloc_addend_wire(q, p, i))
            s.add(g.reloc_carry_wire(q, p))
            supports[p] = s
        for p in range(g.piece_count):
            print(f"      piece {p} support: {sorted(supports[p])}")
        pairwise_ok = all(not (supports[a] & supports[b])
                          for a in supports for b in supports if a < b)
        check(f"repaired piece supports pairwise disjoint [{g}]", pairwise_ok)

        # control: a mis-strided addend band must COLLIDE
        bad: Dict[int, set] = {}
        for p in range(g.piece_count):
            s = set()
            base = q + g.piece_count * g.piece_len + p * g.piece_len  # WRONG: no +1 for carry
            for i in range(g.piece_len):
                s.add(g.reloc_acc_wire(q, p, i))
                s.add(base + i)
            s.add(base + g.piece_len)
            bad[p] = s
        collides = any((bad[a] & bad[b]) for a in bad for b in bad if a < b)
        control("mis-strided addend band collides", collides,
                "dropping the per-piece carry slot must overlap the next piece")


# ─────────────────────────────────────────────────────────────────────────────
# §5.  A real ripple-carry add on each layout -- value correctness, both maps
# ─────────────────────────────────────────────────────────────────────────────

def ripple_add_on_wires(state: Dict[int, int],
                        acc: Callable[[int], int],
                        add: Callable[[int], int],
                        carry: int,
                        width: int) -> None:
    """Textbook CDKM ripple add, addressed through the caller's wire map.
    Computes acc += add (mod 2^width), leaving `add` preserved and `carry` clean."""
    c = state[carry]
    for i in range(width):
        a = state[acc(i)]
        b = state[add(i)]
        s = a ^ b ^ c
        c = (a & b) | (c & (a ^ b))
        state[acc(i)] = s
    state[carry] = 0  # carry-out absorbed by the runway/pad


def read_int(state: Dict[int, int], wire: Callable[[int], int], width: int) -> int:
    return sum((state[wire(i)] & 1) << i for i in range(width))


def section_value() -> None:
    print("\n§5  VALUE CORRECTNESS of a ripple add, exhaustively, on the repaired map")
    g = POINTS[-1]           # n=6 gsep=3 gpad=1 -> PC=2 L=4
    q = 0
    width = g.piece_len
    bad_cases = 0
    for p in range(g.piece_count):
        for x in range(2 ** width):
            for y in range(2 ** width):
                state: Dict[int, int] = {}
                for i in range(width):
                    state[g.reloc_acc_wire(q, p, i)] = (x >> i) & 1
                    state[g.reloc_addend_wire(q, p, i)] = (y >> i) & 1
                state[g.reloc_carry_wire(q, p)] = 0
                ripple_add_on_wires(state,
                                    lambda i, p=p: g.reloc_acc_wire(q, p, i),
                                    lambda i, p=p: g.reloc_addend_wire(q, p, i),
                                    g.reloc_carry_wire(q, p), width)
                got = read_int(state, lambda i, p=p: g.reloc_acc_wire(q, p, i), width)
                keep = read_int(state, lambda i, p=p: g.reloc_addend_wire(q, p, i), width)
                if got != (x + y) % 2 ** width or keep != y or state[g.reloc_carry_wire(q, p)] != 0:
                    bad_cases += 1
    check(f"exhaustive add on repaired map, all pieces, {2**width}x{2**width} operands",
          bad_cases == 0, f"{bad_cases} bad cases")

    # control: read the result through the OLD interleaved map -> must be wrong
    state = {}
    for i in range(width):
        state[g.reloc_acc_wire(q, 0, i)] = (5 >> i) & 1
        state[g.reloc_addend_wire(q, 0, i)] = (3 >> i) & 1
    state[g.reloc_carry_wire(q, 0)] = 0
    ripple_add_on_wires(state,
                        lambda i: g.reloc_acc_wire(q, 0, i),
                        lambda i: g.reloc_addend_wire(q, 0, i),
                        g.reloc_carry_wire(q, 0), width)
    correct = read_int(state, lambda i: g.reloc_acc_wire(q, 0, i), width)
    stale = sum((state.get(g.interleaved_augend_wire(q, 0, i), 0) & 1) << i for i in range(width))
    control("interleaved reader on a contiguous result is WRONG",
            stale != correct, f"contiguous read {correct} (= (5+3) mod 16) vs interleaved read {stale}")


# ─────────────────────────────────────────────────────────────────────────────

def main() -> int:
    print("=" * 78)
    print("GE2021 CONTIGUOUS REGISTER LAYOUT -- independent numerical validation")
    print("=" * 78)
    section_reg_len()
    section_agreement()
    section_disjointness()
    section_value()

    print("\n" + "=" * 78)
    print(f"controls fired : {len(CONTROLS_FIRED)}")
    print(f"failures       : {len(FAILURES)}")
    for f in FAILURES:
        print(f"   - {f}")
    print("=" * 78)
    return 1 if FAILURES else 0


if __name__ == "__main__":
    raise SystemExit(main())
