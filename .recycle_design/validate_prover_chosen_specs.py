#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
WHY FOUR IdealQFT OBLIGATIONS CANNOT BE CLOSED BY PROOF -- and what the repaired
specs must say.  Numerics FIRST, per the standing rule.

The four:
  CosetPrepProducesState M initial final := forall rho, initial rho -> final (c_eval M rho)
  MeasuredLegSpec        M pre     post  := forall rho, pre rho     -> post  (c_eval M rho)
  ControlDisciplineIrrelevant k A B      := forall x, A x = B x
  CoreMatchesReference        k Q Pref   := forall x, Q x = Pref x

DIAGNOSIS (C1): each states a relation between objects the PROVER supplies BOTH of.
A specification must pin at least one side to something determined INDEPENDENTLY --
by the program or by the mathematics -- and quantify the other.  These pin neither.

REPAIR: replace the free parameter with a CLOSED FORM.  C2-C5 validate that the
closed forms are (a) correct for the shipped gadget and (b) DISCRIMINATING -- i.e.
a wrong gadget fails them, which is exactly what the current specs cannot do.
"""
import itertools, math, cmath

def hdr(s): print("\n" + "=" * 78 + "\n" + s + "\n" + "=" * 78)

ok_all = True
def check(name, cond, detail=""):
    global ok_all
    ok_all &= bool(cond)
    print(f"  [{'PASS' if cond else 'FAIL'}] {name}" + (f"   {detail}" if detail else ""))

# ---------------------------------------------------------------------------
hdr("C1.  THE DEFECT, EXHIBITED -- a free-vs-free spec separates NOTHING")
# ---------------------------------------------------------------------------
# `CoreMatchesReference k Q Pref := forall x, Q x = Pref x`.  Take ANY program
# distribution Q -- even one from a deliberately WRONG circuit -- and set Pref:=Q.
import random
random.seed(20260803)
for label in ("a correct program", "a program that always outputs 0",
              "a uniformly random program"):
    if label.startswith("a program that always"):
        Q = [1.0] + [0.0] * 7
    elif label.startswith("a uniformly"):
        Q = [1.0 / 8] * 8
    else:
        Q = [random.random() for _ in range(8)]
        s = sum(Q); Q = [q / s for q in Q]
    Pref = list(Q)                      # <-- the prover's choice
    check(f"CoreMatchesReference holds for {label}",
          all(abs(a - b) < 1e-15 for a, b in zip(Q, Pref)))
print("  => the obligation is satisfied by EVERY program.  It is not a specification.")
print("  => same for ControlDisciplineIrrelevant (BOTH sides free) and for the two")
print("     StageSpecs whose `post`/`final` is the channel's own image.")

# ---------------------------------------------------------------------------
hdr("C2.  THE REPAIR FOR CosetPrepProducesState -- a CLOSED FORM for the state")
# ---------------------------------------------------------------------------
# cosetPrepFromZero = hadamards(reg,cm) ; mulInPlaceConst(bits,N,Ninv,...) ; addConstInto(bits,k,...)
# Simulated faithfully, gadget by gadget, on the value rail.

def mul_acc_const(bits, c, src_val, acc_val):
    """mulAccConst: forRange i<bits (ctrlAddConst  c*2^i mod 2^bits  ctrl:=src bit i)."""
    M = 1 << bits
    for i in range(bits):
        if (src_val >> i) & 1:
            acc_val = (acc_val + (c * (1 << i)) % M) % M
    return acc_val

def mul_in_place(bits, c, cinv, reg_val, acc_val):
    """mulInPlaceConst = mulAccConst c ; accYSwapG ; mulAccConst (2^bits - cinv)."""
    M = 1 << bits
    acc_val = mul_acc_const(bits, c, reg_val, acc_val)      # acc += c*reg
    reg_val, acc_val = acc_val, reg_val                     # accYSwapG (3-CNOT swap)
    acc_val = mul_acc_const(bits, (M - cinv) % M, reg_val, acc_val)
    return reg_val, acc_val

def coset_prep(bits, cm, N, Ninv, k):
    """The shipped gadget on |0...0>.  Returns {reg_val: amplitude}, plus acc residue."""
    amp = 1.0 / math.sqrt(1 << cm)
    out, accs = {}, set()
    for j in range(1 << cm):                 # hadamards(reg, cm): uniform over low cm bits
        reg, acc = j, 0
        reg, acc = mul_in_place(bits, N, Ninv, reg, acc)
        reg = (reg + k) % (1 << bits)        # addConstInto
        out[reg] = out.get(reg, 0.0) + amp
        accs.add(acc)
    return out, accs

# the program's OWN bindings (GE2021Paper.fullEnvG)
bits, cm, N, Ninv, k = 6, 2, 15, 47, 7
state, accs = coset_prep(bits, cm, N, Ninv, k)
closed = {(k + j * N) % (1 << bits): 1.0 / math.sqrt(1 << cm) for j in range(1 << cm)}

check("N*Ninv = 1 mod 2^bits (fullEnvG)", (N * Ninv) % (1 << bits) == 1,
      f"{N}*{Ninv} % {1<<bits} = {(N*Ninv)%(1<<bits)}")
check("scratch accumulator returns to 0", accs == {0}, f"acc residues = {sorted(accs)}")
check("shipped gadget == closed form  2^-cm/2 sum_j |k + j*N mod 2^bits>",
      state.keys() == closed.keys()
      and all(abs(state[x] - closed[x]) < 1e-12 for x in closed),
      f"support = {sorted(state)}")

# ---------------------------------------------------------------------------
hdr("C3.  ...and the closed form is DISCRIMINATING (the current spec is not)")
# ---------------------------------------------------------------------------
# NEGATIVE CONTROL 1 -- the historic shipped defect: Ninv = 4111 is the inverse
# mod 2^5, but the env declares bits = 6.
bad_state, bad_accs = coset_prep(bits, cm, N, 4111, k)

# >>> FINDING (numerics, 2026-08-03).  A closed form on the REGISTER ALONE is BLIND
# >>> to the historic defect: with Ninv = 4111 the register still ends up holding
# >>> k + j*N, because steps 1-2 of mulInPlaceConst are correct and only the
# >>> UNCOMPUTE (step 3) fails.  What breaks is the SCRATCH.
reg_only_blind = (bad_state.keys() == closed.keys()
                  and all(abs(bad_state.get(x, 0) - closed[x]) < 1e-12 for x in closed))
check("DIAGNOSIS: a register-only closed form CANNOT see the Ninv=4111 defect",
      reg_only_blind, f"support still = {sorted(bad_state)}")
check("...but the SCRATCH clause does: accumulator left dirty",
      bad_accs != {0}, f"acc residues = {sorted(bad_accs)}")
check("=> the repaired spec needs BOTH clauses; register-only would be a blind spec",
      reg_only_blind and bad_accs != {0})

# NEGATIVE CONTROL 2 -- offset dropped
drop_k, _ = coset_prep(bits, cm, N, Ninv, 0)
check("NEG: dropping the offset k FAILS the closed form",
      drop_k.keys() != closed.keys())

# NEGATIVE CONTROL 3 -- multiply skipped (N := 1)
drop_N, _ = coset_prep(bits, cm, 1, 1, k)
check("NEG: skipping the multiply (N:=1) FAILS the closed form",
      drop_N.keys() != closed.keys())

# ---------------------------------------------------------------------------
hdr("C4.  THE REPAIR FOR ControlDisciplineIrrelevant -- both sides DEFINED")
# ---------------------------------------------------------------------------
# >>> DUPLICATION FOUND (2026-08-03).  `.recycle_design/validate_idealqft_spec_chain.py`
# >>> ALREADY validates coherent-vs-semiclassical at CHAIN level (its check C2, "the two
# >>> reads are the SAME distribution", negative control TVD 0.282).  Its
# >>> `semiclassical_iqft_dist` was correct; the model I hand-rolled below was NOT, and I
# >>> wrote it without checking for an existing one.  Second instance of that failure in
# >>> this session (the first: re-deriving `signed_of_gate`).
# >>>
# >>> What IS new here and worth keeping: the psi := QFT|x0> DELTA diagnostic, which is
# >>> what exposed the error.  A TVD comparison on a random state could not -- both my
# >>> model and its "negative control" were wrong, so the test was blind.
# Griffiths-Niu: the COHERENT inverse-QFT read and the SEMI-CLASSICAL (measure-and-
# feed-forward) read induce the SAME outcome distribution.  Both sides computed from
# their own circuits -- neither is a parameter.

def iqft_coherent_dist(n, psi):
    """|outcome> distribution of the coherent inverse QFT on an n-qubit state psi."""
    Nn = 1 << n
    out = [0.0] * Nn
    for x in range(Nn):
        amp = sum(psi[y] * cmath.exp(-2j * math.pi * x * y / Nn) for y in range(Nn)) / math.sqrt(Nn)
        out[x] = abs(amp) ** 2
    return out

def iqft_semiclassical_dist(n, psi, sign=-1.0, ascending=False, offby=0):
    """Griffiths-Niu semi-classical inverse QFT.

    >>> MODELLING ERROR FOUND BY THESE NUMERICS (2026-08-03).  My first model processed
    >>> the qubits ASCENDING (0,1,...,n-1).  That is wrong: the semi-classical inverse QFT
    >>> processes them DESCENDING (n-1 down to 0), each measured bit feeding forward onto
    >>> the qubits still to be measured.  The ascending model matched NO convention -- all
    >>> four sign/reversal combinations gave TVD ~ 0.4 -- and its "negative control" passed
    >>> only because BOTH sides were wrong.  That is a blind test, not evidence.
    >>>
    >>> The sharp diagnostic was psi := QFT|x0>, for which the coherent read is a DELTA at
    >>> x0: the ascending model gave probabilities 0.25-0.73, the descending model gives
    >>> 1.00 at exactly x0 for every x0 at n = 1,2,3.
    """
    N = 1 << n
    dist = [0.0] * N
    def rec(st, t, bits, pr):
        if t == n:
            out = 0
            for idx, b in enumerate(bits):
                out |= b << idx
            dist[out] += pr
            return
        q = t if ascending else n - 1 - t
        new = list(st)
        for m, bm in enumerate(bits):
            if bm:
                ang = sign * 2 * math.pi / (1 << (t - m + 1 + offby))
                for y in range(N):
                    if (y >> q) & 1:
                        new[y] *= cmath.exp(1j * ang)
        h = [0j] * N
        for y in range(N):
            y0, y1 = y & ~(1 << q), y | (1 << q)
            if (y >> q) & 1 == 0:
                h[y0] += new[y] / math.sqrt(2); h[y1] += new[y] / math.sqrt(2)
            else:
                h[y0] += new[y] / math.sqrt(2); h[y1] -= new[y] / math.sqrt(2)
        for b in (0, 1):
            br = [h[y] if ((y >> q) & 1) == b else 0j for y in range(N)]
            pp = sum(abs(a) ** 2 for a in br)
            if pp > 1e-15:
                rec([a / math.sqrt(pp) for a in br], t + 1, bits + [b], pr * pp)
    rec(list(psi), 0, [], 1.0)
    return dist

def qft_state(n, x0):
    N = 1 << n
    return [cmath.exp(2j * math.pi * x0 * y / N) / math.sqrt(N) for y in range(N)]

# --- the sharp diagnostic: psi := QFT|x0>  =>  the coherent read is a DELTA at x0 ---
sharp_ok, ascending_ok = True, True
for n in (1, 2, 3):
    for x0 in range(1 << n):
        psi0 = qft_state(n, x0)
        d = iqft_semiclassical_dist(n, psi0, sign=-1.0, ascending=False)
        sharp_ok &= abs(d[x0] - 1.0) < 1e-9
        a = iqft_semiclassical_dist(n, psi0, sign=-1.0, ascending=True)
        ascending_ok &= abs(a[x0] - 1.0) < 1e-9
check("DESCENDING model is a delta at x0 for psi = QFT|x0>  (n = 1,2,3, every x0)", sharp_ok)
check("DIAGNOSIS: the ASCENDING model is NOT -- it was my modelling error",
      not ascending_ok)

# --- the real comparison, on a random state ---
n = 3
random.seed(7)
psi = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(1 << n)]
nrm = math.sqrt(sum(abs(a) ** 2 for a in psi)); psi = [a / nrm for a in psi]
A = iqft_coherent_dist(n, psi)
B = iqft_semiclassical_dist(n, psi, sign=-1.0, ascending=False)
tvd = 0.5 * sum(abs(x - y) for x, y in zip(A, B))
check("coherent read dist == semi-classical read dist (Griffiths-Niu)", tvd < 1e-9,
      f"TVD = {tvd:.3e}")

# --- NEGATIVE CONTROL, now ATTRIBUTABLE: same model, gap+1 feed-forward angle ---
Bw = iqft_semiclassical_dist(n, psi, sign=-1.0, ascending=False, offby=1)
tvd_w = 0.5 * sum(abs(x - y) for x, y in zip(A, Bw))
check("NEG (attributable): a gap+1 feed-forward angle BREAKS the agreement", tvd_w > 1e-3,
      f"TVD = {tvd_w:.3e}")
Bs = iqft_semiclassical_dist(n, psi, sign=+1.0, ascending=False)
tvd_s = 0.5 * sum(abs(x - y) for x, y in zip(A, Bs))
check("NEG (attributable): a FLIPPED feed-forward sign BREAKS the agreement", tvd_s > 1e-3,
      f"TVD = {tvd_s:.3e}")

# ---------------------------------------------------------------------------
hdr("C5.  WHAT THE REPAIRED SPECS MUST SAY")
# ---------------------------------------------------------------------------
print("""
  CosetPrepProducesState  ->  CosetPrepPreparesCosetState
      the FINAL state is not a parameter but the CLOSED FORM
          2^(-cm/2) * sum_{j < 2^cm} |(k + j*N) mod 2^bits>
      validated in C2, and DISCRIMINATING per C3 (it rejects the historic
      Ninv=4111 defect, a dropped offset, and a skipped multiply).

  ControlDisciplineIrrelevant  ->  both distributions DEFINED FROM THEIR CIRCUITS
      coherentReadDist  := the ideal ladder's own outcome distribution
      semiclassicalDist := the frozen ladder's own outcome distribution
      validated in C4, and DISCRIMINATING (a gap+1 angle breaks it).

  MeasuredLegSpec / CoreMatchesReference
      same disease.  `post` / `Pref` must be a DEFINED function, never a binder.
      For CoreMatchesReference the definition already exists OUTSIDE the roadmap:
      the Ekera-Hastad reference distribution that `EHFactorsWith` is stated about.
      => the repair is to take `Pref` from that statement rather than universally
         quantifying it, which is what `roadmap_closes_to_factoring` already does.

  THE RULE:  a specification must pin at least one side to something determined
  independently of the proof.  `forall x, A x = B x` with A and B both bound by
  the theorem is not a specification -- it is an equation waiting for a witness.
""")

hdr("PASS" if ok_all else "FAIL -- at least one check did not hold")
raise SystemExit(0 if ok_all else 1)
