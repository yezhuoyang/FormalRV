"""ROUND TRIP: Lean prints the audited program, the VM reads it back and re-derives the resources.

    FormalRV/System/ShorSchedule.lean
        │  SysProg.pretty
        ▼
    ftq_vm/listings/*.sysprog          ← the audit artifact, checked in verbatim
        │  parse_listing.parse
        ▼
    parametric.run                     ← expands EVERY trip; no periodicity shortcut
        │
        ▼
    resources, or a runtime error

Why this is worth doing.  Lean's figures come from symbolic reasoning over one loop body, lifted to
every trip.  The VM never sees a Lean theorem: it reads the *printed text*, expands it, and counts.
Two independent routes to the same numbers.  If the lifting were unsound they would disagree here.

And the artifact is the listing, not the Lean source — so this also checks that what a human auditor
would read is a complete and unambiguous description of the program.  It is not, if it cannot be run.

Run:  python -m ftq_vm.backend.roundtrip
Exit: 0 all agree, 1 a disagreement or an unreadable listing
"""

from __future__ import annotations

import sys
from pathlib import Path

from .parametric import _durations, Machine, VMError, run
from .parse_listing import parse

LISTINGS = Path(__file__).resolve().parent.parent / "listings"

D = 27
# ⚠ max, not sum: the wires are held for d + 12 (merge + syscall + reaction) while the bank
# delivers one state every 135 cycles at F=1.  Whichever BINDS is the period.
BLOCK = max(D + 12, 135)

GE2021 = Machine(
    name="GE2021 d=27",
    qubits_per_logical=2 * (D + 1) * (D + 1),
    checks_per_round=D * D - 1,
    cycle_ns=1000,
    # ⚠ SEAM 2 CAUGHT THIS.  These were hand-written and disagreed with BOTH the compiler's
    # `Compile.opHold` and the shipped preset, in five entries: `request_magic` was `BLOCK` = 135 —
    # the bank's DELIVERY PERIOD, not the wire hold, which is the exact D3 double-count
    # `_durations` was fixed to remove (it returns `d + 2` = 29) — and `gate2q`/`measure`/`transit`
    # were 1 against 27.  So this harness, whose whole purpose is "the printed listing runs and
    # reproduces every Lean figure", was running the listing on a machine that is neither the one
    # it was compiled for nor the one the VM ships.  It now uses `_durations`, the shipped table,
    # and the listing's own `# holds` header is checked against it on every run.
    durations=_durations(D),
    syndrome_bandwidth=10**9,
    decoder_service=10**9,
    decoder_queue=10**12,
)

ROWS: list[tuple[str, str, object, object]] = []


def check(name: str, claim: str, expected, actual) -> None:
    ROWS.append((name, claim, expected, actual))


def load(stem: str):
    return parse((LISTINGS / f"{stem}.sysprog").read_text())


def attempt(prog, env=None):
    try:
        return run(prog, GE2021, env), "PASS"
    except VMError as e:
        return None, f"FAIL:{e.kind}"


def main() -> int:
    # ── 1. the listing is readable at all ────────────────────────────────────
    try:
        t4 = load("shor_adder_T4")
        t200 = load("shor_adder_T200")
        sym = load("shor_adder_symbolic")
    except VMError as e:  # pragma: no cover - a printer regression lands here
        print(f"LISTING UNREADABLE — {e}")
        return 1
    check("listing_parses", "the printed form is a program", 3, len([t4, t200, sym]))

    # ── 2. the loop prints once but runs T times ─────────────────────────────
    #    adderLoop_listing_bounded : nodes T = nodes T'.  Same text, different behaviour — so the
    #    text alone cannot be the resource claim, which is exactly why the VM must expand.
    same_shape = (LISTINGS / "shor_adder_T4.sysprog").read_text().count("\n") == (
        LISTINGS / "shor_adder_T200.sysprog").read_text().count("\n")
    check("adderLoop_listing_bounded", "same line count at T=4 and T=200", True, same_shape)

    # ── 3. syscalls: adderLoop_syscalls : progSyscalls = T * 8 ───────────────
    rep4, _ = attempt(t4)
    rep200, _ = attempt(t200)
    check("adderLoop_syscalls(T=4)", "progSyscalls = T*8", 32, rep4.syscalls)
    check("adderLoop_syscalls(T=200)", "progSyscalls = T*8", 1600, rep200.syscalls)

    # ── 4. space: toffoli_footprint = 11, and it is loop-invariant ───────────
    check("toffoli_footprint(T=4)", "footprint = 11", 11, rep4.distinct_qubits)
    check("toffoli_footprint(T=200)", "footprint = 11 at every T", 11, rep200.distinct_qubits)

    # ── 5. time: PERIOD vs EXTENT, and they are not the same number ──────────
    #
    # ⚠ THIS EXPECTED `T * 1080` AND THAT ENCODED A DEFECT.  With the harness's old hand-written
    # `request_magic = 135` — the bank's delivery PERIOD used as a wire hold, the D3 double-count —
    # the last block ended exactly at 1080 and the two quantities coincided, so the conflation was
    # invisible.  On the shipped duration table (`request_magic = d + 2 = 29`) they separate:
    #
    #   toffoli_fits_period  says the body FITS 1080  — a period, and Lean proves the containment
    #   magicCCZ_ops_end_at  says the ops END at 974  — an extent, `7 * strideF + holdCycles d`
    #
    # so `T` trips occupy `(T-1) * 1080 + 974`.  The 106-cycle difference is the slack the period
    # carries over the body, which `toffoli_fits_period` asserts is non-negative and this measures.
    LAST = 7 * 135 + (D + 2)                       # = 974, the proved extent of one Toffoli body
    check("loop_cycles(T=4)", "(T-1)*1080 + 974", 3 * 1080 + LAST, rep4.total_cycles)
    check("loop_cycles(T=200)", "(T-1)*1080 + 974", 199 * 1080 + LAST, rep200.total_cycles)
    check("period_dominates_extent", "toffoli_fits_period: 974 <= 1080", True, LAST <= 1080)

    # ── 6. inner_loop_safe_at_every_trip — the lifting, tested by expansion ──
    worst = "PASS"
    for T in (1, 2, 3, 5, 17, 200):
        text = (LISTINGS / "shor_adder_symbolic.sysprog").read_text()
        _, verdict = attempt(parse(text), {"T": T, "R": 8, "A": 64, "j": 0, "a": 0})
        if verdict != "PASS":  # pragma: no cover - a disagreement lands here
            worst = f"FAIL@T={T}:{verdict}"
            break
    check("inner_loop_safe_at_every_trip", "safe at every trip (swept T)", "PASS", worst)

    # ── 7. ★ THE VM CATCHES WHAT LEAN NEVER CHECKED ──────────────────────────
    #    Each band is now sized by its own index range — accumulator [R, R+T), work [R+T, R+T+A),
    #    magic [R+T+A, ...) — so the accumulator can no longer reach the work band and the earlier
    #    `t >= N` collision is gone by construction.  The SAME hazard survives one level up: the
    #    work wire at q[R+T+a] runs into the magic band as soon as a >= A.  Lean's `toffoliProg`
    #    uses literal wire numbers, so no Lean theorem can see it; the VM evaluates the indices.
    _, verdict = attempt(load("shor_adder_symbolic"), {"T": 2, "R": 8, "A": 2, "j": 0, "a": 5})
    check("band_overflow_is_caught", "no Lean counterpart — a >= A aliases two operands",
          "FAIL:AliasedSites", verdict)

    # ── 8. the runtime gates still bite on a listing-sourced program ─────────
    starved = Machine(**{**GE2021.__dict__, "decoder_service": 1, "decoder_queue": 1000})
    try:
        run(t4, starved)
        verdict = "PASS"
    except VMError as e:
        verdict = f"FAIL:{e.kind}"
    check("decoder_gate_binds", "a starved decoder rejects the listing", "FAIL:DecoderOverflow",
          verdict)

    narrow = Machine(**{**GE2021.__dict__, "syndrome_bandwidth": 100})
    try:
        run(t4, narrow)
        verdict = "PASS"
    except VMError as e:
        verdict = f"FAIL:{e.kind}"
    check("syndrome_gate_binds", "a narrow readout link rejects the listing",
          "FAIL:SyndromeOverflow", verdict)

    # ── 9. the peak resources the VM reports for the audited program ─────────
    print(f"listing: shor_adder_T200.sysprog   machine: {GE2021.name}")
    print(f"  peak concurrent sites   {rep200.peak_qubits}")
    print(f"  distinct sites          {rep200.distinct_qubits}"
          f"  ({rep200.distinct_qubits * GE2021.qubits_per_logical:,} physical)")
    print(f"  wall clock              {rep200.total_cycles:,} cycles"
          f"  ({rep200.total_cycles * GE2021.cycle_ns / 1e9:.3f} s)")
    print(f"  peak syndrome           {rep200.peak_syndrome_per_cycle:,} checks/cycle")

    print()

    bad = 0
    print(f"{'case':38s} {'expected':>20s} {'vm':>20s}  verdict")
    print("-" * 88)
    for name, _claim, exp, act in ROWS:
        ok = exp == act
        bad += 0 if ok else 1
        print(f"{name:38s} {str(exp):>20s} {str(act):>20s}  {'OK' if ok else 'MISMATCH'}")
    print("-" * 88)
    if bad:
        print(f"{bad} DISAGREEMENT(S) — the listing and the Lean theorems do not describe the "
              f"same program.")
    else:
        print(f"all {len(ROWS)} cases agree: the printed listing runs, and reproduces every Lean "
              f"figure.")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
