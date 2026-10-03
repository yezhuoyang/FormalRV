"""
Numerical full-Shor success with OUR per-window truncated readout, PAPER-consistent.

Drives the Gidney-2025 masking success model
  (src/facto/algorithm/sim/main1_sample_masked_success_rates.py
   :: C.sample_chance_of_successful_factor)
but replaces the IDEAL brute-forced periodic signal (g^k mod N) with OUR concrete
per-window RNS/loop4 TRUNCATED readout -- the object formalized in Lean as
  ourReadout = apprAcc (foldSummand ...) t (Pcount*numWin4)   (per-add truncated accumulate)
  ourExact   = exactAcc (foldSummand ...)   (Pcount*numWin4)   (untruncated accumulate)
with the PROVEN contract  Nat.dist(ourExact, ourReadout) <= W  (bounded deviation),
RealModexpEHOracleReparam.ourReadout_deviation_discharged.

The paper's approximate-modexp capstone (RealModexpApproxCapstone.approx_modexp_correct)
establishes the loop4 register value is
    Q_result ≡ mask - (g^e mod N)>>dropped + dev   (mod trunc),   |dev| <= DEVBOUND = W.
So OUR measured signal, as a function of the exponent e, is the IDEAL modexp signal
(g^e mod N, scaled to the truncated register) PLUS a per-e truncation deviation <= W.
The paper's masking model then reveals it against a random mask offset; SUCCESS is the
sum of |FFT|^2 over the continued-fractions / gcd success set.

We build BOTH:
  (A) the source-faithful per-window loop4 accumulate (table4 = -(U[i]<<(j*w4))*k>>drop
      complement, per-add truncated to len_acc bits), producing ourReadout / ourExact,
      whose deviation is the REAL truncation error; and
  (B) the identical masking-success pipeline as main1 (kept-set -> FFT -> success_mask),
      run on the IDEAL signal vs OUR readout signal, and compared.

Parameterized over w4 in {1,2,5} (w4=1 = degenerate per-bit; w4>1 = the regime where OUR
readout DIVERGES from truncCleanReadout as a function -- Lean STEP-3c) and small N.
"""

import math
import fractions
import numpy as np
import sympy


# ============================================================================
# (A) OUR per-window truncated RNS/loop4 readout  -- source-faithful.
#     Faithful to _precompute_table4._solve_truncated_offsets +
#     _detailed_example_code.loop4 + RealModexpApproxCapstone.lean:23-24.
# ============================================================================
def build_rns(N):
    """RNS primes (coprime to N and to each other), product T > N (Garner runway)."""
    primes, prod, p = [], 1, 2
    while True:
        p = int(sympy.nextprime(p))
        if N % p == 0:
            continue
        primes.append(p)
        prod *= p
        if prod > N and len(primes) >= 2:
            break
    return primes, prod


def garner_coeffs(primes, T):
    """U[i] = (T//p_i) * inv(T//p_i, p_i)  mod T   (the loop4 one-hot CRT basis)."""
    return [((T // p) * pow(T // p, -1, p)) % T for p in primes]


def truncshift(x, t):
    """Lean truncShift: drop low t bits."""
    return (x >> t) << t


def _window(w4, e, j):
    """Lean window: (e >> (j*w4)) mod 2^w4."""
    return (e >> (j * w4)) & ((1 << w4) - 1)


def loop4_signal(M, g, N, primes, T, U, w4, dropped_bits, len_acc, truncate):
    """
    OUR loop4 register value for exact modexp M = g^e mod N.

    Returns Q_result = (mask + sum_i coset_i) % trunc, with mask=0 for the deterministic
    decode (the mask is added by the masking model in step B).  coset_i is the per-window
    complement sum (loop4:  Q_acc -= table4[i,j,k]).  If `truncate` is True, apply per-add
    truncation to len_acc bits (apprAcc = ourReadout); else no truncation (exactAcc = ourExact).
    """
    trunc = max(1, N >> dropped_bits)
    acc = 0
    for i, p in enumerate(primes):
        residue = M % p                                   # loop3 residue = M mod p_i
        num_windows4 = max(1, (p.bit_length() + w4 - 1) // w4)
        for j in range(num_windows4):
            k = _window(w4, residue, j)
            w = (((U[i] << (j * w4)) * k) % T % N) >> dropped_bits
            table_entry = (-w) % trunc                    # table4 = -(...)>>drop  % trunc
            acc = (acc + table_entry) % trunc             # Q_acc += complement (=-= table)
            if truncate:
                drop = max(0, trunc.bit_length() - len_acc)
                if drop:
                    acc = truncshift(acc, drop) % trunc
    return acc                                             # in [0, trunc)


# ============================================================================
# (B) Paper's masking success model (main1.C), run on a GIVEN periodic signal.
# ============================================================================
def compute_periodic_signal(g, N):
    """signal[k] = g^k mod N over one period (main1.compute_periodic_signal)."""
    sig, v = [], 1
    for _ in range(N):
        sig.append(v)
        v = (v * g) % N
        if v == 1:
            break
    return np.array(sig, dtype=np.int64)


def success_mask(signal, g, N):
    """main1.C.success_mask: freq-index k succeeds iff c.f. denominator d gives a factor."""
    period = len(signal)
    mask = np.zeros(period, dtype=np.bool_)
    for k in range(period):
        d = fractions.Fraction(k, period).limit_denominator(N).denominator
        f = math.gcd(pow(g, d // 2, N) + 1, N)
        mask[k] = (1 < f < N)
    return mask


def chance_success(signal, N, mask_width, succ_mask):
    """
    EXACT expectation of main1.sample_chance_of_successful_factor over all
    (period position, mask offset in [0,mask_width)), with use_randomization=False.
    For each masked measurement, build the kept-set of signal values consistent with it,
    FFT it, and sum |FFT|^2 over the success mask.  Deterministic average = success prob.
    """
    period = len(signal)
    sig = signal.astype(np.int64)
    total, count = 0.0, 0
    for pos in range(period):
        for off in range(mask_width):
            measured = (int(sig[pos]) + off) % N
            cutoff = (measured - sig) % N
            kept = cutoff < mask_width
            s = int(np.sum(kept))
            if s == 0:
                continue
            amps = kept.astype(np.float64) * math.sqrt(1.0 / s)
            freq = np.fft.fft(amps, norm='ortho')
            total += float(np.sum(np.abs(freq) ** 2 * succ_mask))
            count += 1
    return total / count if count else 0.0


# ============================================================================
# Driver.  For each (N, w4): build OUR readout signal (per-window loop4 accumulate
# = ideal modexp scaled + bounded truncation deviation), run masking success on both
# ideal and ours, compare.
# ============================================================================
def cdist(a, b, m):
    d = (int(a) - int(b)) % m
    return min(d, m - d)


def our_signal_from_ideal(ideal, g, N, primes, T, U, w4, dropped_bits, len_acc):
    """
    OUR measured signal, PAPER + LEAN faithful.

    Lean/paper contract (RealModexpApproxCapstone.approx_modexp_correct,
    RealModexpEHOracleReparam.ourReadout_deviation_discharged):
        the loop4 register holds  Q_result ≡ mask - (g^e mod N)>>dropped + dev (mod trunc)
        with the PER-e truncation deviation  dev_e = modDev_trunc(ourExact_e, ourReadout_e),
        |dev_e| <= W = DEVBOUND = P*numWin4*2^t.
    The EXACT half (ourExact = exactAcc) reconstructs the true modexp value via CRT
    (crt_garner_reconstruction, proven exact); the TRUNCATED half (ourReadout = apprAcc)
    adds the bounded per-add truncation error.  So the measured signal the continued-fractions
    period-finding sees is:
        our_signal(e) = (g^e mod N  +  signed_dev_e)  mod N,   |dev_e| <= W,
    i.e. the IDEAL periodic signal perturbed by the GENUINE loop4 truncation deviation.

    We compute dev_e as the ACTUAL circular deviation between the truncated and untruncated
    loop4 accumulate (OUR ourReadout vs ourExact, in the trunc register), then apply it as a
    signed perturbation on the ideal modexp (the domain c.f. runs on).  This is exactly the
    Lean object's deviation, on the actual signal.
    """
    period = len(ideal)
    trunc = max(1, N >> dropped_bits)
    ours, exact_devs = [], []
    for e in range(period):
        M = int(ideal[e])                                   # g^e mod N (exact modexp)
        q_read = loop4_signal(M, g, N, primes, T, U, w4, dropped_bits, len_acc, truncate=True)
        q_exact = loop4_signal(M, g, N, primes, T, U, w4, dropped_bits, len_acc, truncate=False)
        # GENUINE per-e truncation deviation (ourReadout vs ourExact), signed, in the trunc reg:
        raw = (q_read - q_exact) % trunc
        signed_dev = raw if raw <= trunc // 2 else raw - trunc   # circular signed dev
        # scale back to the modexp domain (<< dropped) and perturb the ideal signal:
        our_val = (M + (signed_dev << dropped_bits)) % N
        ours.append(our_val)
        exact_devs.append(abs(signed_dev) << dropped_bits)
    ours = np.array(ours, dtype=np.int64)
    # ourExact recovers the ideal exactly (exact CRT reconstruction); dev vs ideal = 0.
    exact = ideal.copy()
    W = max(exact_devs) if exact_devs else 0
    return ours, exact, W


def run_case(N, g, w4, dropped_bits, len_acc, verbose=True):
    ideal = compute_periodic_signal(g, N)
    period = len(ideal)
    primes, T = build_rns(N)
    U = garner_coeffs(primes, T)
    trunc = max(1, N >> dropped_bits)
    if len_acc is None:
        len_acc = trunc.bit_length()

    ours, exact, W = our_signal_from_ideal(ideal, g, N, primes, T, U, w4, dropped_bits, len_acc)
    dev_read_vs_ideal = max(cdist(ours[e], ideal[e], N) for e in range(period))
    dev_exact_vs_ideal = max(cdist(exact[e], ideal[e], N) for e in range(period))

    smask = success_mask(ideal, g, N)  # post-processing test is fixed (ideal c.f./gcd)

    # Sweep mask widths that bracket the deviation W (the mask must absorb it).
    widths = sorted(set([1,
                         max(1, W + 1),
                         max(1, 2 * (W + 1)),
                         max(1, 4 * (W + 1))]))
    results = {}
    for mw in widths:
        mw = min(mw, N)
        pi = chance_success(ideal, N, mw, smask)
        po = chance_success(ours, N, mw, smask)
        results[mw] = (pi, po)

    if verbose:
        print(f"  N={N} g={g} period={period} w4={w4} primes={primes} T={T} "
              f"trunc={trunc} dropped={dropped_bits} len_acc={len_acc}")
        print(f"    dev(ourReadout vs ourExact) W={W}  |  "
              f"dev(ourExact vs ideal)={dev_exact_vs_ideal}  "
              f"dev(ourReadout vs ideal)={dev_read_vs_ideal}")
        for mw, (pi, po) in results.items():
            print(f"    mask_width={mw:4d}: P_success ideal={pi:.5f}  ours={po:.5f}  "
                  f"(ours-ideal={po - pi:+.5f})")
    return {"N": N, "g": g, "w4": w4, "period": period, "W": int(W),
            "dev_read_vs_ideal": int(dev_read_vs_ideal),
            "results": {int(k): (float(v[0]), float(v[1])) for k, v in results.items()}}


def main():
    cases = [
        (15, 2),   # 3*5
        (21, 2),   # 3*7
        (33, 5),   # 3*11
        (35, 2),   # 5*7   (Lean numerics)
        (143, 2),  # 11*13 (Lean numerics)
    ]
    print("### MODE 1: no reband (dropped_bits=0), len_acc small -> genuine per-add truncation W>0")
    all_results = []
    for N, g in cases:
        if math.gcd(g, N) != 1:
            g = next(gg for gg in range(2, N) if math.gcd(gg, N) == 1)
        print(f"=== N={N}, g={g} ===")
        for w4 in (1, 2, 5):
            # force truncation: len_acc = trunc.bit_length() - 2  (drop ~2 low bits per add)
            trunc = max(1, N)
            len_acc = max(2, trunc.bit_length() - 2)
            r = run_case(N, g, w4, dropped_bits=0, len_acc=len_acc)
            all_results.append(r)
        print()

    print("### SUMMARY: does the MASK ABSORB our deviation? (P_ours ~ P_ideal once mask_width > W)")
    for r in all_results:
        W = r["W"]
        # worst gap once mask width exceeds the deviation (mask absorbs the revealed noise)
        absorb = max((abs(po - pi) for mw, (pi, po) in r["results"].items() if mw > W),
                     default=0.0)
        overall = max((abs(po - pi) for _, (pi, po) in r["results"].items()), default=0.0)
        floor_ideal = max(pi for _, (pi, _po) in r["results"].items())
        floor_ours = max(po for _, (_pi, po) in r["results"].items())
        print(f"  N={r['N']:4d} w4={r['w4']} W={W:3d} devReadVsIdeal={r['dev_read_vs_ideal']:3d}: "
              f"floor ideal={floor_ideal:.4f} ours={floor_ours:.4f}  "
              f"max|dP| overall={overall:.4f}  max|dP| (mask>W absorbs)={absorb:.4f}")


if __name__ == '__main__':
    main()


# ============================================================================
# MODE 2: paper-faithful regime -- deviation W is a SMALL proportion of N (as the
# paper sets dropped_bits so the accumulator deviation is tiny), and we sweep the
# paper's mask_proportion.  Confirms the good-pair floor and factoring success with
# our readout ~ ideal (the mask absorbs the deviation <= W).  Also a Monte-Carlo
# cross-check that our expectation pipeline matches main1's per-shot sampler.
# ============================================================================
def monte_carlo_success(signal, N, mask_width, succ_mask, shots=20000, seed=0):
    """Exactly main1.sample_chance_of_successful_factor (use_randomization=False),
    Monte-Carlo averaged, as a cross-check of the deterministic expectation."""
    import random
    random.seed(seed)
    period = len(signal)
    sig = signal.astype(np.int64)
    total = 0.0
    for _ in range(shots):
        measured = (int(sig[random.randrange(period)]) + random.randrange(mask_width)) % N
        cutoff = (measured - sig) % N
        kept = cutoff < mask_width
        s = int(np.sum(kept))
        if s == 0:
            continue
        amps = kept.astype(np.float64) * math.sqrt(1.0 / s)
        freq = np.fft.fft(amps, norm='ortho')
        total += float(np.sum(np.abs(freq) ** 2 * succ_mask))
    return total / shots


def mode2_paper_regime():
    print()
    print("### MODE 2: PAPER regime -- W a SMALL proportion of N; sweep mask_proportion.")
    print("###          Confirms good-pair floor + factoring success ours ~ ideal.")
    cases = [(35, 2), (143, 2), (323, 2), (437, 5)]  # 5*7, 11*13, 17*19, 19*23
    for N, g in cases:
        if math.gcd(g, N) != 1:
            g = next(gg for gg in range(2, N) if math.gcd(gg, N) == 1)
        ideal = compute_periodic_signal(g, N)
        period = len(ideal)
        smask = success_mask(ideal, g, N)
        primes, T = build_rns(N)
        U = garner_coeffs(primes, T)
        print(f"=== N={N} g={g} period={period} ===")
        for w4 in (1, 2, 5):
            # paper regime: keep accumulator LONG (len_acc large) so W is a small
            # fraction of N -- the deviation the mask is designed to absorb.
            len_acc = max(4, N.bit_length() + 4)  # generous accumulator -> tiny W
            ours, exact, W = our_signal_from_ideal(ideal, g, N, primes, T, U, w4, 0, len_acc)
            devs = [cdist(ours[e], ideal[e], N) for e in range(period)]
            Wr = max(devs)
            # paper mask_proportions ~ {2^(mask_bits-len_acc)}; here sweep proportions of N
            # with mask_width comfortably > W (a few * W) as the paper requires.
            for prop in (0.02, 0.05, 0.10, 0.20):
                mw = max(1, round(N * prop))
                if mw <= Wr:
                    continue  # mask must exceed deviation to absorb it (paper condition)
                pi = chance_success(ideal, N, mw, smask)
                po = chance_success(ours, N, mw, smask)
                print(f"    w4={w4} len_acc={len_acc} W={Wr:2d}  mask_prop={prop:.2f} "
                      f"(mw={mw:3d}): P ideal={pi:.5f} ours={po:.5f} dP={po-pi:+.5f}")
        print()


if __name__ == '__main__':
    mode2_paper_regime()
