#!/usr/bin/env python3
"""
TRACK C numeric validator.

QUESTION (Track C item 1): is a modexp circuit WITHOUT oblivious carry runways
"paper-unfaithful", or is it a point in the PAPER'S OWN parameter space?

We answer using the paper's OWN cost script, Library/1905.09749/source/anc/estimate_costs.py,
which is the authority (memory: ge2021-constants-provenance -- CITE estimate_costs.py, NOT prose).

CHECKS
  C1  gsep = n is ADMITTED by the paper's own sweep (runway_seps + the n % runway_sep filter).
  C2  at gsep = n, piece_count == 1  =>  ZERO INTERIOR RUNWAYS.
  C3  at gsep = n, deviation_error is STILL NONZERO  =>  "no runways" != "exact"
      (the coset representation contributes deviation on its own).
  C4  the runway-free point is ADMITTED but NOT OPTIMAL -- i.e. runways are an
      OPTIMISATION the sweep chooses, not a wellformedness condition.

Each check has an ATTRIBUTABLE NEGATIVE CONTROL that must FIRE.
"""
import importlib.util
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
EC = os.path.join(REPO, "Library", "1905.09749", "source", "anc", "estimate_costs.py")

# estimate_costs.py imports matplotlib at module scope; stub it so we can import headless.
if "matplotlib" not in sys.modules:
    import types
    mpl = types.ModuleType("matplotlib")
    pp = types.ModuleType("matplotlib.pyplot")
    mpl.pyplot = pp
    sys.modules["matplotlib"] = mpl
    sys.modules["matplotlib.pyplot"] = pp

spec = importlib.util.spec_from_file_location("estimate_costs", EC)
ec = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ec)
print("loaded paper script:", EC)

FAILS = []
FIRED = []


def check(tag, cond, msg):
    print(("  PASS " if cond else "  FAIL ") + tag + ": " + msg)
    if not cond:
        FAILS.append(tag)
    return cond


def control(tag, fired, msg):
    print(("  FIRED " if fired else "  DID-NOT-FIRE ") + tag + ": " + msg)
    if fired:
        FIRED.append(tag)
    else:
        FAILS.append(tag + " (negative control did not fire -> RUN INVALID)")
    return fired


# RSA-2048, the paper's headline instance. n_e = 1.5n is the paper's EH setting
# (main.tex: "with \lenexp set to 1.5n").
n = 2048
n_e = 3 * n // 2
print("\ninstance: n=%d, n_e=%d" % (n, n_e))

# ---------------------------------------------------------------- C1
print("\n[C1] is gsep = n admitted by the paper's OWN sweep?")
seps = sorted({p.runway_sep for p in ec.parameters_to_attempt(n, n_e, 1e-3)})
print("   admitted runway_seps at n=%d: %s" % (n, seps))
check("C1", n in seps,
      "gsep = n = %d IS in the paper's admitted sweep -> the runway-free point is a PAPER PARAMETER POINT" % n)

# negative control: a separation the paper does not admit must be ABSENT.
control("C1-neg", 1000 not in seps,
        "gsep=1000 (not in runway_seps, and n %% 1000 != 0) is ABSENT -> the membership test discriminates")

# ---------------------------------------------------------------- C2
print("\n[C2] piece_count at gsep = n")


def dev_at(sep, dev_off=2):
    p = ec.Parameters(
        gate_err=1e-3,
        reaction_time=ec.datetime.timedelta(microseconds=10),
        cycle_time=ec.datetime.timedelta(microseconds=1),
        exp_window=5, mul_window=5,
        runway_sep=sep,
        l1_distance=15, code_distance=27,
        max_total_err=0.8, n=n, n_e=n_e,
        use_t_t_distillation=False,
        deviation_padding=int(math.ceil(math.log2(n * n * n_e)) + dev_off))
    return p, ec.compute_deviation_properties(p)


p_full, d_full = dev_at(n)
p_1024, d_1024 = dev_at(1024)
print("   gsep=%4d -> piece_count=%d  reg_len=%d  deviation_error=%.3e"
      % (n, d_full.piece_count, d_full.reg_len, d_full.deviation_error))
print("   gsep=%4d -> piece_count=%d  reg_len=%d  deviation_error=%.3e"
      % (1024, d_1024.piece_count, d_1024.reg_len, d_1024.deviation_error))
check("C2", d_full.piece_count == 1,
      "piece_count == 1 at gsep=n -> the register is ONE piece -> ZERO INTERIOR RUNWAYS")

# negative control: at gsep = n/2 the count must be 2 (runways present), so C2 is attributable.
control("C2-neg", d_1024.piece_count == 2,
        "gsep=n/2 gives piece_count=2 (an interior runway EXISTS) -> C2 is measuring runway presence, not a constant")

# ---------------------------------------------------------------- C3
print("\n[C3] does removing runways make the circuit EXACT?")
check("C3", d_full.deviation_error > 0,
      "deviation_error = %.3e > 0 even at piece_count=1 -> the COSET representation deviates on its own"
      % d_full.deviation_error)
check("C3b", d_full.reg_len == n + p_full.deviation_padding,
      "reg_len = n + gpad = %d at piece_count=1 -> the gpad band that survives is the COSET padding" % d_full.reg_len)

# negative control: forcing gpad -> huge must drive deviation to ~0; if it does not, C3 is not
# actually reading the padding-controlled deviation channel.
p_big = p_full._replace(deviation_padding=400)
d_big = ec.compute_deviation_properties(p_big)
control("C3-neg", d_big.deviation_error < d_full.deviation_error * 1e-6,
        "gpad=400 collapses deviation %.3e -> %.3e; C3 reads the real 2^-gpad channel"
        % (d_full.deviation_error, d_big.deviation_error))

# ---------------------------------------------------------------- C4
print("\n[C4] is the runway-free point OPTIMAL, or merely admitted?")
best = ec.estimate_best_problem_cost(n, n_e, 1e-3)
print("   optimizer picked: gsep=%d, gexp=%d, gmul=%d, d1=%d, d2=%d"
      % (best.params.runway_sep, best.params.exp_window,
         best.params.mul_window, best.params.l1_distance, best.params.code_distance))
d_best = ec.compute_deviation_properties(best.params)
print("   -> piece_count=%d" % d_best.piece_count)
check("C4", d_best.piece_count > 1,
      "the optimizer CHOOSES runways (piece_count=%d>1) although the runway-free point was available"
      " -> runways are an OPTIMISATION, not a wellformedness requirement" % d_best.piece_count)

# negative control: the runway-free point must still be COSTABLE (not rejected/erroring), else
# C4's "available" claim is empty.
cost_free = ec.estimate_algorithm_cost(p_full)
control("C4-neg", cost_free is not None and cost_free.toffoli_count > 0,
        "the runway-free parameter point COSTS FINE (toffoli=%s) -> it was genuinely available to the optimizer"
        % (cost_free.toffoli_count if cost_free else None))

# ---------------------------------------------------------------- summary
print("\n================ SUMMARY ================")
print("negative controls that FIRED: %d -> %s" % (len(FIRED), FIRED))
if not FIRED:
    print("RUN INVALID: no negative control fired.")
    sys.exit(2)
if FAILS:
    print("FAILURES: %s" % FAILS)
    sys.exit(1)
print("ALL CHECKS PASSED, ALL NEGATIVE CONTROLS FIRED.")
