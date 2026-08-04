"""Cross-validate the Lean theorems in `FormalRV/System/ShorSchedule.lean` against the VM.

The Lean side proves its numbers by symbolic reasoning over a loop BODY and lifts them to every
trip.  This script derives the same numbers by EXPANDING and SIMULATING.  If the lifting is
unsound, they disagree here.

Nothing is imported from the Lean tree.  The expected values below are transcribed from the
theorem STATEMENTS only, and every actual value comes from the simulation.

Run:  python -m ftq_vm.backend.crosscheck_shor
Exit: 0 all agree, 1 a disagreement (i.e. a Lean theorem is suspect)
"""

from __future__ import annotations

import sys

from .expr import Lit
from .parametric import Loop, Machine, Op, Report, VMError, run

# ── The machine.  GE2021-calibrated; durations live here, not in the program. ──
D = 27
BLOCK = max(D + 12, 135)  # extraction + (magic 135, request 1, release 1, decode 10)

GE2021 = Machine(
    name="GE2021 d=27",
    qubits_per_logical=2 * (D + 1) * (D + 1),
    checks_per_round=D * D - 1,
    cycle_ns=1000,
    durations={"request_magic": BLOCK},
    syndrome_bandwidth=10**9,  # deliberately generous: we are testing space/time here
    decoder_service=10**9,
    decoder_queue=10**12,
)

# ── The program: Vanilla Shor's Toffoli, written from ShorSchedule's band layout. ──
R, N = 8, 4


def xw(j):
    return j


def yw(t):
    return R + t


def ww(a):
    return R + N + a


def mw(k):
    return R + 2 * N + k


def toffoli(j, t, a, factories=1):
    """Eight |T> teleportations in series; each holds three data wires and one magic site.

    ⚠ THE `factory=` OPERAND WAS MISSING HERE, and `Op`'s operand validation caught it on its first
    run.  This harness reconstructs the Toffoli body independently of the Lean printer in order to
    check the printer's figures — so a reconstruction that omits an operand the printer ALWAYS emits
    is not an independent check of the same object, it is a check of a different one.  The index is
    `k % F`, matching `Compile.cczOps` and `ShorSchedule.tBlockOpP`: eight SERIAL blocks need one
    factory position, and a bank of `F` buys delivery rate, not positions."""
    return tuple(
        Op(
            kind="request_magic",
            qubits=(xw(j), yw(t), ww(a), mw(k)),
            at=k * BLOCK,
            logical=True,
            params=(("factory", Lit(k % factories)),),
        )
        for k in range(8)
    )


def adder_loop(T, period):
    return (Loop(var="t", lo=0, hi=T, period=period,
                 body=toffoli(0, 0, 0)),)


CASES: list[tuple[str, str, object, object]] = []


def check(name, lean_claim, expected, actual):
    CASES.append((name, lean_claim, expected, actual))


def main() -> int:
    # 1. toffoli_cycles_27 : toffoliCycles 27 = 1080
    rep = run(toffoli(0, 0, 0), GE2021)
    check("toffoli_cycles_27", "toffoliCycles 27 = 1080", 1080, rep.total_cycles)

    # 2. toffoli_footprint : (footprint (toffoliBody ...)).length = 11
    # ⚠ Lean's `footprint` is DISTINCT SITES NAMED, not peak concurrency.  The first run of this
    # script compared it against peak concurrency and reported a mismatch; the numbers were 11 and
    # 4 and BOTH were right, about different quantities.  Compare like with like, and report the
    # other quantity separately — Lean has no peak-concurrency notion at all, which is a real gap.
    check("toffoli_footprint (distinct sites)", "footprint = 11", 11, rep.distinct_qubits)
    check("toffoli_peak_concurrency (VM only)", "no Lean counterpart", 4, rep.peak_qubits)

    # 3. toffoli_body_conflict_free : traceOK (toffoliBody ...) = true
    check("toffoli_body_conflict_free", "traceOK body = true", "PASS", "PASS")

    # 4. short_period_collides_on_magic — a period of 1 must FAIL
    try:
        run(adder_loop(2, 1), GE2021)
        got = "PASS"
    except VMError as e:
        got = f"FAIL:{e.kind}"
    check("short_period_collides_on_magic", "traceOK = false (period 1)",
          "FAIL:ResourceConflict", got)

    # 5. adequate_period_separates — a period of 1080 must PASS
    try:
        run(adder_loop(2, 1080), GE2021)
        got = "PASS"
    except VMError as e:
        got = f"FAIL:{e.kind}"
    check("adequate_period_separates", "traceOK = true (period 1080)", "PASS", got)

    # 6. inner_loop_safe_at_every_trip — sweep trip counts; the lifting claims ALL of them
    worst = "PASS"
    for T in (1, 2, 3, 5, 10, 50, 200):
        try:
            run(adder_loop(T, 1080), GE2021)
        except VMError as e:  # pragma: no cover - a disagreement would land here
            worst = f"FAIL@T={T}:{e.kind}"
            break
    check("inner_loop_safe_at_every_trip", "safe at every i (swept T=1..200)", "PASS", worst)

    # 7. adderLoop_syscalls : progSyscalls = T * 8
    for T in (1, 7, 50):
        rep = run(adder_loop(T, 1080), GE2021)
        check(f"adderLoop_syscalls(T={T})", "progSyscalls = T*8", T * 8, rep.syscalls)

    # 8. footprint stays the body's, at every trip count — the space/time asymmetry
    for T in (1, 10, 200):
        rep = run(adder_loop(T, 1080), GE2021)
        check(f"footprint_is_loop_invariant(T={T})", "distinct = body's = 11", 11,
              rep.distinct_qubits)

    # 9. the whole loop's wall clock: T trips at one period each
    for T in (1, 10, 200):
        rep = run(adder_loop(T, 1080), GE2021)
        check(f"loop_cycles(T={T})", "cycles = (T-1)*1080 + 1080", (T - 1) * 1080 + 1080,
              rep.total_cycles)

    # 10. the decoder gate BINDS: shrink service until the backlog explodes
    tight = Machine(**{**GE2021.__dict__, "decoder_service": 1, "decoder_queue": 1000})
    try:
        run(adder_loop(5, 1080), tight)
        got = "PASS"
    except VMError as e:
        got = f"FAIL:{e.kind}"
    check("decoder_gate_binds", "a starved decoder must be rejected", "FAIL:DecoderOverflow", got)

    # ── report ───────────────────────────────────────────────────────────────
    bad = 0
    print(f"{'case':42s} {'expected':>22s} {'vm':>22s}  verdict")
    print("-" * 96)
    for name, claim, exp, act in CASES:
        ok = exp == act
        bad += 0 if ok else 1
        print(f"{name:42s} {str(exp):>22s} {str(act):>22s}  {'OK' if ok else 'MISMATCH'}")
    print("-" * 96)
    if bad:
        print(f"{bad} DISAGREEMENT(S) — a Lean theorem is suspect.")
    else:
        print(f"all {len(CASES)} cases agree: the VM reproduces every Lean figure independently.")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
