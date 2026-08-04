#!/usr/bin/env python3
"""
FIX THE SPEC FIRST — numerical validation of the three Gidney ripple-carry cells.

Targets (frozen bodies, GidneyPrograms.lean):

  gidneyFirst    params []      CCX 0 1 2 ; CX 2 3 ; CX 2 4
  gidneyInterior params ["i"]   CCX 3i (3i+1) (3i+2)
                                ; CX (3(i-1)+2) (3i+2)
                                ; CX (3i+2) (3(i+1))
                                ; CX (3i+2) (3(i+1)+1)
  gidneyLast     params ["i"]   CCX 3i (3i+1) (3i+2) ; CX (3(i-1)+2) (3i+2)

These have NO closed-form spec in the repo.  `gidneyFirst_computes` ties the channel to
`Gate.applyNat gidneyFirstG`, which is the gate's own action, not an arithmetic statement;
`gidneyFirst_action_is_the_carry` checks ONE input.  So the spec must be fixed here, and
validated, BEFORE anything is proved in Lean.

⚠ THE THING TO CHECK FIRST: `3*(i-1)+2` is evaluated in `Nat`, where subtraction TRUNCATES.
At i = 0 that is `3*0+2 = 2 = 3i+2` — the CX's control would equal its target.  Lean's
`Gate.applyNat` for `CX a b` writes `xor (f b) (f a)`, so a self-CX CLEARS the wire.  If that
is what the frozen body does at i = 0, the spec must say so (or the gadget must be restricted
to i >= 1) — and we find out by running it, not by assuming.
"""

from itertools import product

# ---------------------------------------------------------------- semantics


def apply_ccx(f, a, b, c):
    g = dict(f)
    g[c] = f.get(c, False) ^ (f.get(a, False) and f.get(b, False))
    return g


def apply_cx(f, a, b):
    # Gate.applyNat CX a b : wire b <- xor (f b) (f a).  If a == b this yields False.
    g = dict(f)
    g[b] = f.get(b, False) ^ f.get(a, False)
    return g


def nat_sub(a, b):
    """Lean `Nat` subtraction truncates at zero."""
    return a - b if a >= b else 0


# ------------------------------------------------------- the frozen bodies


def run_first(f):
    f = apply_ccx(f, 0, 1, 2)
    f = apply_cx(f, 2, 3)
    f = apply_cx(f, 2, 4)
    return f


def run_interior(f, i):
    f = apply_ccx(f, 3 * i, 3 * i + 1, 3 * i + 2)
    f = apply_cx(f, 3 * nat_sub(i, 1) + 2, 3 * i + 2)
    f = apply_cx(f, 3 * i + 2, 3 * (i + 1))
    f = apply_cx(f, 3 * i + 2, 3 * (i + 1) + 1)
    return f


def run_last(f, i):
    f = apply_ccx(f, 3 * i, 3 * i + 1, 3 * i + 2)
    f = apply_cx(f, 3 * nat_sub(i, 1) + 2, 3 * i + 2)
    return f


# --------------------------------------------------- the PROPOSED specs


def spec_first(f):
    """Closed form for gidneyFirst."""
    c = f.get(2, False) ^ (f.get(0, False) and f.get(1, False))
    g = dict(f)
    g[2] = c
    g[3] = f.get(3, False) ^ c
    g[4] = f.get(4, False) ^ c
    return g


def spec_interior(f, i):
    """Closed form for gidneyInterior, for i >= 1 (see the i = 0 check below)."""
    c = (f.get(3 * i + 2, False)
         ^ (f.get(3 * i, False) and f.get(3 * i + 1, False))
         ^ f.get(3 * (i - 1) + 2, False))
    g = dict(f)
    g[3 * i + 2] = c
    g[3 * i + 3] = f.get(3 * i + 3, False) ^ c
    g[3 * i + 4] = f.get(3 * i + 4, False) ^ c
    return g


def spec_last(f, i):
    """Closed form for gidneyLast, for i >= 1."""
    c = (f.get(3 * i + 2, False)
         ^ (f.get(3 * i, False) and f.get(3 * i + 1, False))
         ^ f.get(3 * (i - 1) + 2, False))
    g = dict(f)
    g[3 * i + 2] = c
    return g


# ---------------------------------------------------------------- harness


def all_states(wires):
    for bits in product([False, True], repeat=len(wires)):
        yield dict(zip(wires, bits))


def diff(name, run, spec, wires):
    bad = 0
    total = 0
    first_cex = None
    for f in all_states(wires):
        total += 1
        a, b = run(dict(f)), spec(dict(f))
        keys = set(a) | set(b)
        if any(a.get(k, False) != b.get(k, False) for k in keys):
            bad += 1
            if first_cex is None:
                first_cex = (dict(f), a, b)
    tag = "OK  " if bad == 0 else "FAIL"
    print(f"  [{tag}] {name}: {total - bad}/{total} states agree")
    if first_cex:
        f, a, b = first_cex
        keys = sorted(set(a) | set(b))
        print(f"         first counterexample  in={{{_fmt(f)}}}")
        print(f"           run ={{{_fmt({k: a.get(k, False) for k in keys})}}}")
        print(f"           spec={{{_fmt({k: b.get(k, False) for k in keys})}}}")
    return bad == 0


def _fmt(d):
    return ", ".join(f"{k}:{int(v)}" for k, v in sorted(d.items()))


def main():
    ok = True
    print("=" * 78)
    print("1. gidneyFirst  — closed-form spec vs frozen body (wires 0..4, all 32 states)")
    print("=" * 78)
    ok &= diff("gidneyFirst", run_first, spec_first, [0, 1, 2, 3, 4])

    print()
    print("=" * 78)
    print("2. gidneyInterior / gidneyLast at i >= 1")
    print("=" * 78)
    for i in (1, 2):
        wires = sorted({3 * (i - 1) + 2, 3 * i, 3 * i + 1, 3 * i + 2,
                        3 * i + 3, 3 * i + 4})
        ok &= diff(f"gidneyInterior i={i}",
                   lambda f, i=i: run_interior(f, i),
                   lambda f, i=i: spec_interior(f, i), wires)
        ok &= diff(f"gidneyLast     i={i}",
                   lambda f, i=i: run_last(f, i),
                   lambda f, i=i: spec_last(f, i), wires)

    print()
    print("=" * 78)
    print("3. ⚠ THE i = 0 CASE — does Nat truncation collide the CX control with its target?")
    print("=" * 78)
    ctrl = 3 * nat_sub(0, 1) + 2
    tgt = 3 * 0 + 2
    print(f"  gidneyInterior i=0:  CX control = 3*(0-1)+2 = {ctrl}   target = 3*0+2 = {tgt}")
    print(f"  control == target ?  {ctrl == tgt}")
    if ctrl == tgt:
        print("  ⇒ the second CX is a SELF-CX, which CLEARS the wire.  Checking the effect:")
        cleared = 0
        tested = 0
        for f in all_states([0, 1, 2, 3, 4]):
            tested += 1
            out = run_interior(dict(f), 0)
            if out.get(2, False):
                cleared += 1
        print(f"     wire 2 is 0 after the cell on {tested - cleared}/{tested} inputs "
              f"(nonzero on {cleared})")
        print("     ⇒ at i = 0 the carry wire is UNCONDITIONALLY CLEARED, so the")
        print("       interior/last spec CANNOT hold there.  The spec must carry `1 <= i`.")
        # and confirm the i>=1 spec really fails at i=0
        agree = diff("gidneyInterior i=0 vs the i>=1 spec (EXPECTED TO FAIL)",
                     lambda f: run_interior(f, 0),
                     lambda f: spec_interior(f, 0), [0, 1, 2, 3, 4])
        if agree:
            print("  ⚠⚠ UNEXPECTED: the i>=1 spec also holds at i=0 — re-derive before proving.")
            ok = False

    print()
    print("=" * 78)
    print("4. NEGATIVE CONTROL — a deliberately wrong spec must FAIL")
    print("=" * 78)

    def spec_first_wrong(f):
        g = spec_first(f)
        g[3] = f.get(3, False)      # forget to propagate the carry into wire 3
        return g

    bad_ok = diff("gidneyFirst vs WRONG spec (EXPECTED TO FAIL)",
                  run_first, spec_first_wrong, [0, 1, 2, 3, 4])
    if bad_ok:
        print("  ⚠⚠ the wrong spec PASSED — the harness is not discriminating. Fix it.")
        ok = False
    else:
        print("  ⇒ harness discriminates.")

    print()
    print("=" * 78)
    print("RESULT:", "ALL SPECS VALIDATED" if ok else "SPEC DEFECT — DO NOT PROVE YET")
    print("=" * 78)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())


def check_gidneyLast_at_zero():
    """⚠ `gidneyForward n = gidneyForwardProp (n-1) ; gidneyLast (n-1)` is NOT guarded,
    so at n <= 1 it fires `gidneyLast 0`, where the incoming-carry CX self-collides.
    A 1-bit adder's carry-out should be a AND b.  What does the frozen cell give?"""
    print()
    print("=" * 78)
    print("5. gidneyLast 0 — the UNGUARDED degenerate cell (n <= 1 in gidneyForward)")
    print("=" * 78)
    wrong = 0
    for a, b, c in [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]:
        f = {0: bool(a), 1: bool(b), 2: bool(c)}
        out = run_last(dict(f), 0)
        want = bool(a) and bool(b)          # 1-bit adder carry-out, starting from c=0
        got = out.get(2, False)
        flag = ""
        if c == 0 and got != want:
            wrong += 1
            flag = "   <-- WRONG (carry destroyed)"
        print(f"  a={a} b={b} c_in={c} -> wire2={int(got)}   (a AND b = {int(want)}){flag}")
    print(f"  ⇒ {wrong} of the 4 clean-ancilla inputs give the WRONG carry-out.")
    print("     `gidneyLast 0` CLEARS the carry the CCX just computed, so `gidneyForward`")
    print("     is only correct for n >= 2.  The spec must record `1 <= i` AND the")
    print("     call site's missing guard is a genuine boundary defect.")
    return wrong == 0


if __name__ != "__main__":
    pass
