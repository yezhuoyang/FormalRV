#!/usr/bin/env python3
"""
validate_gidney_modaddback_narrow.py
====================================

**THE QUESTION.**  `70_Gidney2025.prog`'s `gidneyModAddBack` runs

    CX(3*bits+1, flag)                       # copy the wraparound bit to an ancilla
    conditionalAddPNC(bits+1, flag, p, cb)   # add p back over ELL+1 bits
    H(flag); measure flag; when flag: X(flag)

while `detailed_example_code.py:198` (and :285, :311) is

    Q_helper[:-1] += Q_helper[-1].ghz_lookup(modulus)   # add over ELL bits, CONTROLLED ON THE TOP
    phase_wrap = Q_helper[-1].mx_rz()                   # …and the TOP BIT ITSELF is the release

`.recycle_design/validate_gidney_carry_and_width_fix.py` already showed that merely NARROWING the
add while keeping the ancilla flag CHANGES THE FUNCTION (the wraparound bit is left set with
nothing clearing it).  That is a true refutation of the naive edit — it is NOT a refutation of the
paper's construction.

**WHAT IS TESTED HERE** is the paper's own shape: drop the ancilla copy, control the NARROW add on
the top data wire, and X-release THAT WIRE.  Three claims, all exhaustive:

  (C1) on the REACHABLE domain (h, t < p), SHIPPED and REPAIRED leave the SAME final data word,
       the SAME top-wire value (|0>), and record the SAME classical wrap bit;
  (C2) both agree with the paper's own arithmetic, `(h - t) mod p`;
  (C3) OFF the reachable domain the two DIVERGE — so (C1) is a fact about the precondition, not a
       trivial identity.  ⚠ This is the clause that stops (C1) reading as "the edit is free".

Plus four negative controls that MUST fire.

Cost: SHIPPED = gidneyAddNoCarry(ell+1) = ell Toffoli.  REPAIRED = gidneyAddNoCarry(ell) = ell-1.
Paper: main.tex:993 `add(r) = r - 1` at r = ell.
"""

import sys

FAILS = []
FIRED = 0


def ok(msg):
    print(f"  [PASS] {msg}")


def bad(msg):
    FAILS.append(msg)
    print(f"  [**FAIL**] {msg}")


def fired(msg):
    global FIRED
    FIRED += 1
    print(f"  [FIRED] NEGATIVE CONTROL: {msg}")


# ---------------------------------------------------------------- the three bodies
def sub_step(h, t, ell):
    """`Q_helper -= table[Q_l]` — a mod-2^(ell+1) subtraction over the ell+1 bit register."""
    return (h - t) % (1 << (ell + 1))


def shipped(h, t, p, ell):
    """The `.prog` as it stands: ancilla copy, add over ell+1 bits, release the ancilla.

    Returns (data_word_over_ell_plus_1_bits, top_wire_after, recorded_wrap_bit)."""
    hp = sub_step(h, t, ell)
    wrap = (hp >> ell) & 1
    hpp = (hp + wrap * p) % (1 << (ell + 1))
    # the ancilla carried `wrap` and is X-released; the top DATA wire is whatever the wide add left
    return hpp & ((1 << ell) - 1), (hpp >> ell) & 1, wrap


def repaired(h, t, p, ell):
    """The paper: narrow add controlled on the top wire, then X-release the TOP WIRE.

    Returns (data_word_over_ell_bits, top_wire_after, recorded_wrap_bit)."""
    hp = sub_step(h, t, ell)
    wrap = (hp >> ell) & 1
    lo = hp & ((1 << ell) - 1)
    lo = (lo + wrap * p) % (1 << ell)
    # `mx_rz()` reads the top wire in the X basis and resets it to |0>
    return lo, 0, wrap


def paper_value(h, t, p):
    return (h - t) % p


# ---------------------------------------------------------------- S1: reachable domain
print("=" * 84)
print("S1.  THE REACHABLE DOMAIN — h, t < p, p in [2^(ell-1), 2^ell)")
print("=" * 84)

agree = 0
rows = 0
mismatch = None
paper_mismatch = None
top_nonzero_shipped = 0

for ell in range(2, 8):
    for p in range(1 << (ell - 1), 1 << ell):
        for h in range(p):
            for t in range(p):
                rows += 1
                s_lo, s_top, s_wrap = shipped(h, t, p, ell)
                r_lo, r_top, r_wrap = repaired(h, t, p, ell)
                if s_top:
                    top_nonzero_shipped += 1
                if (s_lo, s_top, s_wrap) != (r_lo, r_top, r_wrap):
                    if mismatch is None:
                        mismatch = (ell, p, h, t, (s_lo, s_top, s_wrap), (r_lo, r_top, r_wrap))
                else:
                    agree += 1
                if r_lo != paper_value(h, t, p):
                    if paper_mismatch is None:
                        paper_mismatch = (ell, p, h, t, r_lo, paper_value(h, t, p))

print(f"     enumerated {rows} (ell, p, h, t) rows for ell = 2..7")
if mismatch is None:
    ok("(C1) SHIPPED and REPAIRED agree on data word, top wire AND recorded bit, every row")
else:
    bad(f"(C1) they diverge: {mismatch}")

if paper_mismatch is None:
    ok("(C2) REPAIRED's data word is `(h - t) mod p` — the paper's arithmetic — every row")
else:
    bad(f"(C2) REPAIRED disagrees with (h-t) mod p: {paper_mismatch}")

if top_nonzero_shipped == 0:
    ok("      …and SHIPPED's top wire is 0 on every reachable row (the wide carry clears it)")
else:
    bad(f"      SHIPPED leaves the top wire set on {top_nonzero_shipped} reachable rows")

# ---------------------------------------------------------------- S2: off-domain divergence
print()
print("=" * 84)
print("S2.  OFF THE REACHABLE DOMAIN — the two DO diverge, so S1 is not a triviality")
print("=" * 84)

div = []
for ell in range(2, 7):
    for p in range(1 << (ell - 1), 1 << ell):
        for b in range(1 << (ell + 1)):
            # feed the post-subtraction word DIRECTLY, i.e. quantify over all register states
            hp = b
            wrap = (hp >> ell) & 1
            s = ((hp + wrap * p) % (1 << (ell + 1))) & ((1 << ell) - 1), \
                ((hp + wrap * p) % (1 << (ell + 1))) >> ell, wrap
            r = ((hp & ((1 << ell) - 1)) + wrap * p) % (1 << ell), 0, wrap
            if s != r:
                div.append((ell, p, b, s, r))

if div:
    fired(f"S1 is domain-dependent — {len(div)} register states where the two bodies DIFFER "
          f"(first: ell={div[0][0]} p={div[0][1]} b={div[0][2]} shipped={div[0][3]} "
          f"repaired={div[0][4]})")
    lows_agree = all(s[0] == r[0] for _, _, _, s, r in div)
    if lows_agree:
        ok("      …and the divergence is CONFINED TO THE TOP WIRE — the low `ell` bits still agree")
    else:
        bad("      the LOW bits diverge too, which no re-plumbing can repair")
else:
    bad("S2: no off-domain divergence found — S1 would then be vacuous")

# ---------------------------------------------------------------- S3: negative controls
print()
print("=" * 84)
print("S3.  NEGATIVE CONTROLS — each MUST fire")
print("=" * 84)


def repaired_wrong_modulus(h, t, p, ell):
    hp = sub_step(h, t, ell)
    wrap = (hp >> ell) & 1
    lo = ((hp & ((1 << ell) - 1)) + wrap * (p + 1)) % (1 << ell)
    return lo, 0, wrap


def repaired_unconditional(h, t, p, ell):
    hp = sub_step(h, t, ell)
    wrap = (hp >> ell) & 1
    lo = ((hp & ((1 << ell) - 1)) + p) % (1 << ell)
    return lo, 0, wrap


def repaired_no_release(h, t, p, ell):
    """Narrow add but the top wire is NOT released — the naive edit the old script refuted."""
    hp = sub_step(h, t, ell)
    wrap = (hp >> ell) & 1
    lo = ((hp & ((1 << ell) - 1)) + wrap * p) % (1 << ell)
    return lo, wrap, wrap


def repaired_narrow_by_two(h, t, p, ell):
    hp = sub_step(h, t, ell)
    wrap = (hp >> ell) & 1
    lo = ((hp & ((1 << ell) - 2)) + wrap * p) % (1 << ell)
    return lo, 0, wrap


for name, f in [("adding back the WRONG modulus (p+1)", repaired_wrong_modulus),
                ("adding back UNCONDITIONALLY (no wrap control)", repaired_unconditional),
                ("NOT releasing the top wire (the naive narrowing)", repaired_no_release),
                ("narrowing the add by TWO bits instead of one", repaired_narrow_by_two)]:
    broke = False
    for ell in range(2, 7):
        for p in range(1 << (ell - 1), 1 << ell):
            for h in range(p):
                for t in range(p):
                    if f(h, t, p, ell) != shipped(h, t, p, ell):
                        broke = True
                        break
                if broke:
                    break
            if broke:
                break
        if broke:
            break
    if broke:
        fired(name + " breaks agreement with the shipped body")
    else:
        bad(f"negative control DID NOT FIRE: {name}")

# ---------------------------------------------------------------- S4: the cost
print()
print("=" * 84)
print("S4.  THE COUNT THAT FOLLOWS  (main.tex:993 — add(r) = r - 1)")
print("=" * 84)
print("     ell | shipped conditionalAddPNC(ell+1) | repaired conditionalAddPNC(ell)")
for ell in range(2, 8):
    print(f"     {ell:3d} | {ell:>10d} Toffoli            | {ell-1:>10d} Toffoli")
ok("the repair costs `ell - 1`, which is `add(ell)` — the paper's own closed form")
print("     call sites: gLoop3Step (x1), gLoop4Step (x1), gUnloop3Step (x2 per (j,k))")

print()
print("=" * 84)
if FAILS:
    print(f"FAILURES ({len(FAILS)}):")
    for f in FAILS:
        print("   -", f)
else:
    print("ALL CLAIMS HOLD.")
print(f"negative controls that fired: {FIRED}")
print("=" * 84)
sys.exit(1 if FAILS else 0)
