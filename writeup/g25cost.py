"""Port of FormalRV/Shor/Program/Gidney2025PaperCost.lean to Python.

Independent re-implementation used ONLY to regenerate the seven-row ratio plot.
It must reproduce the Lean file's own `#guard`ed values exactly:
    W1=214 W3=7 W4=5 |P|=20806 len m=11    and   perShot(n=2048) = 709,068,218
"""
import math


def ceil_div(a, b):
    return -(-a // b)


def lookup_cost(a):      # main.tex:996
    return 2 ** a - a - 1


def add_cost(r):         # main.tex:993
    return r - 1


def phaseup_cost(a):     # main.tex:998
    return math.isqrt(2 ** a)


TABLE = [
    dict(n=1024, ell=18, w1=6, w3=3, w4=6, f=28, m=640,  shots10=94, paper=1_100_000_000),
    dict(n=1536, ell=21, w1=6, w3=3, w4=5, f=31, m=960,  shots10=93, paper=3_100_000_000),
    dict(n=2048, ell=21, w1=6, w3=3, w4=5, f=33, m=1280, shots10=92, paper=6_500_000_000),
    dict(n=3072, ell=21, w1=6, w3=3, w4=5, f=35, m=1920, shots10=92, paper=19_000_000_000),
    dict(n=4096, ell=24, w1=6, w3=3, w4=5, f=36, m=2560, shots10=92, paper=40_000_000_000),
    dict(n=6144, ell=24, w1=6, w3=3, w4=5, f=39, m=3840, shots10=91, paper=120_000_000_000),
    dict(n=8192, ell=24, w1=6, w3=3, w4=5, f=40, m=5120, shots10=91, paper=270_000_000_000),
]


def lenm(r):
    return int(r["m"]).bit_length() - 1 + 1      # Nat.log2 m + 1


def W1(r): return ceil_div(r["m"], r["w1"])
def W3(r): return ceil_div(r["ell"], r["w3"])
def W4(r): return ceil_div(r["ell"], r["w4"])
def PP(r): return ceil_div(r["n"] * r["m"], r["ell"] * r["w1"])


def loop2_per_prime(r):
    R = r["ell"] + lenm(r)
    return sum(add_cost(R - t) + add_cost(R - t - 1) for t in range(lenm(r)))


def per_shot(r, body_addr_factor=2):
    """`body_addr_factor = 2` is the CODE's merged 2*w3 address; 1 is the table's w3."""
    R = r["ell"] + lenm(r)
    ba = body_addr_factor * r["w3"]
    rows = [
        ((PP(r) + 1) * W1(r),            2 * (add_cost(R) + lookup_cost(r["w1"]))),
        (PP(r),                          2 * loop2_per_prime(r)),
        (PP(r),                          2 * lookup_cost(2 * r["w3"])),
        (PP(r) * (W3(r) - 2) * W3(r),    2 * (2 * add_cost(r["ell"]) + lookup_cost(ba))),
        (PP(r) * W4(r),                  5 * add_cost(r["f"]) + 3 * lookup_cost(r["w4"])
                                         + 2 * phaseup_cost(r["w4"])),
        (PP(r) * (W3(r) - 2) * 2 * W3(r), 5 * add_cost(r["ell"]) + 3 * lookup_cost(ba)
                                          + 2 * phaseup_cost(ba)),
        (PP(r),                          2 * phaseup_cost(2 * r["w3"])),
        (PP(r),                          2 * loop2_per_prime(r)),
        (W1(r),                          2 * phaseup_cost(r["w1"])),
    ]
    return sum(i * c for i, c in rows) // 2


def expected_total(r, f=2):
    return per_shot(r, f) * r["shots10"] // 10


if __name__ == "__main__":
    r = TABLE[2]
    print("n=2048 derived:", "W1", W1(r), "W3", W3(r), "W4", W4(r), "|P|", PP(r), "lenm", lenm(r))
    print("perShot(2048) =", per_shot(r), "  (Lean #guard: 709068218)")
    print()
    print(f"{'n':>6} {'paper Toffoli':>16} {'model 2w3':>16} {'ratio':>7} {'model w3':>16} {'ratio':>7}")
    for r in TABLE:
        t2, t1 = expected_total(r, 2), expected_total(r, 1)
        print(f"{r['n']:>6} {r['paper']:>16,} {t2:>16,} {t2/r['paper']:>7.3f} "
              f"{t1:>16,} {t1/r['paper']:>7.3f}")
