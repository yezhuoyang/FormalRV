"""Two engines on the SAME audited listing, at every scale where both can run.

    parse_listing  ──▶  run()        expands every event      — obviously correct, hopeless at scale
                   └─▶  summarize()  walks the program        — the one we must trust at RSA-2048

At RSA-2048 nothing can check `summarize`: the expander would need `2.7e11` events.  So it is
checked HERE, on the same listing, across a parameter sweep where the expander still finishes.  The
sweep deliberately includes the shapes that break things — `A > N` (the band overflow), `T > N`,
empty loops, single trips.

⚠ WHAT THIS DOES AND DOES NOT ESTABLISH.  Agreement at small parameters does not PROVE agreement at
large ones; the summarizer's reasoning is parameter-independent but its implementation could still
have a bound that only bites late.  What the sweep does buy is that every code path the RSA run
takes is also taken here, and that the two independent derivations of each quantity coincide
wherever they can both be computed.  Said plainly rather than dressed up as a proof.

Run:  python -m ftq_vm.backend.crosscheck_scale
Exit: 0 both engines agree everywhere, 1 a disagreement
"""

from __future__ import annotations

import itertools
import sys
import time
from dataclasses import fields
from pathlib import Path

from .parametric import Machine, VMError, preset, run
from .parse_listing import parse
from .summary import Unsupported, summarize

LISTINGS = Path(__file__).resolve().parent.parent / "listings"


def _verdict(fn, prog, M, env):
    try:
        return ("ok", fn(prog, M, env))
    except Unsupported as e:
        return ("refused", e.detail)
    except VMError as e:
        return ("fault", e.kind)


def main() -> int:
    modexp = parse((LISTINGS / "shor_modexp.sysprog").read_text())
    adder = parse((LISTINGS / "shor_adder_symbolic.sysprog").read_text())
    # ⚠ Resource REPORTING uses a machine with no declared device, because the point here is to
    # produce numbers.  Whether they fit is a separate question, answered explicitly below.
    M = preset("ge2021-d27-1factory")

    rows, bad, refused = [], 0, 0

    # A sweep chosen to hit the interesting shapes, not just the comfortable ones.
    grid = list(itertools.product([0, 1, 2, 4], [0, 1, 3, 5], [1, 2, 3], [2, 4]))
    for R, A, T, N in grid:
        env = {"R": R, "A": A, "T": T, "N": N}
        rk, rv = _verdict(run, modexp, M, env)
        sk, sv = _verdict(summarize, modexp, M, env)
        if sk == "refused":
            refused += 1
            continue
        ok = rk == sk and (rk != "fault" or rv == sv)
        if ok and rk == "ok":
            for f in fields(rv):
                if getattr(rv, f.name) != getattr(sv, f.name):
                    ok = False
                    rows.append((env, f"{f.name}: expander={getattr(rv, f.name)} "
                                      f"summary={getattr(sv, f.name)}"))
                    break
        elif not ok:
            rows.append((env, f"expander={rk}:{rv if rk == 'fault' else ''} "
                              f"summary={sk}:{sv if sk == 'fault' else ''}"))
        bad += 0 if ok else 1

    for T, N in itertools.product([1, 2, 3, 5], [1, 2, 4, 8]):
        env = {"T": T, "N": N, "R": 4, "A": 2, "j": 0, "a": 0}
        rk, rv = _verdict(run, adder, M, env)
        sk, sv = _verdict(summarize, adder, M, env)
        if sk == "refused":
            refused += 1
            continue
        ok = rk == sk and (rk != "fault" or rv == sv)
        if ok and rk == "ok":
            ok = all(getattr(rv, f.name) == getattr(sv, f.name) for f in fields(rv))
        if not ok:
            rows.append((env, f"adder: expander={rk} summary={sk}"))
            bad += 1

    tested = len(grid) + 16 - refused
    print(f"swept {tested} bindings on the two checked-in listings")

    # ── the whole algorithm, both phases, at every binding the expander survives ──
    full = parse((LISTINGS / "shor_full.sysprog").read_text())
    for R, A, T, N in [(2, 1, 1, 2), (3, 2, 1, 2), (4, 2, 2, 4), (5, 3, 2, 4), (6, 4, 3, 4),
                       (8, 5, 3, 8), (3, 3, 3, 4), (7, 2, 4, 8), (9, 6, 2, 8), (11, 3, 5, 8)]:
        env = {"R": R, "A": A, "T": T, "N": N}
        rk, rv = _verdict(run, full, M, env)
        sk, sv = _verdict(summarize, full, M, env)
        if sk == "refused":
            refused += 1
            continue
        ok = rk == sk and (rv == sv if rk == "fault"
                           else all(getattr(rv, f.name) == getattr(sv, f.name) for f in fields(rv)))
        if not ok:
            rows.append((env, f"full: expander={rk} summary={sk}"))
            bad += 1

    # ── ★ THE COMPILED LISTING — the one `Compile.sched` emits from `shorI` ──
    #
    # ⚠ IT WAS NOT UNDER REGRESSION.  Every check here ran the HAND-WRITTEN listings; the compiled
    # artifact, the whole point of the compiler, was only ever run by hand.  A check that no
    # harness runs is a claim, which is the same trap as a gate no preset enables.
    comp = parse((LISTINGS / "shor_compiled.sysprog").read_text())
    # ⚠ A4 — THIS BLOCK PREVIOUSLY COMPARED NOTHING.  Every binding was refused by the summarizer
    # and `if sk == "refused": continue` swallowed it, so the block added because "the compiled
    # artifact was only ever run by hand" still ran it never.  Three changes: a refusal here is a
    # FAILURE (the compiled listing is the artifact — it must be priceable, not skipped); the
    # bindings now include A > N, which is exactly where the band defect lived and where all five
    # old bindings were chosen so it could not appear; and the compiled listing is run against the
    # machine it was compiled for.
    comp_bad = 0
    for R, A, T, N in [(2, 1, 1, 16), (3, 2, 2, 16), (4, 3, 2, 32), (6, 3, 3, 32),
                       (5, 4, 3, 64),
                       (4, 6, 2, 2), (6, 9, 3, 3), (5, 8, 2, 4), (7, 12, 3, 4)]:
        env = {"R": R, "A": A, "T": T, "N": N}
        rk, rv = _verdict(run, comp, M, env)
        sk, sv = _verdict(summarize, comp, M, env)
        if sk == "refused":
            rows.append((env, f"compiled listing REFUSED by the summarizer: {sv}"))
            comp_bad += 1
            continue
        ok = rk == sk and (rv == sv if rk == "fault"
                           else all(getattr(rv, f.name) == getattr(sv, f.name) for f in fields(rv)))
        if not ok:
            rows.append((env, f"compiled: expander={rk}:{rv} summary={sk}:{sv}"))
            comp_bad += 1
    print(f"  compiled listing: 9 bindings (4 with A > N), {comp_bad} problem(s)")
    bad += comp_bad

    # ── ★ AND AGAINST LEAN, BY A COMPLETELY DIFFERENT ROUTE ──────────────────
    #
    # `FormalRV/Audit/CainXu2026/ShorCompiledHeadline.lean:182` proves
    #
    #     rsa_magic (L : Layout) (d : IdxExpr) :
    #       progMagic rsaEnv (compileK L d shorI) = 297700515840
    #
    # for EVERY layout and EVERY distance, by a recursive walk over the COMPILED lattice-surgery
    # program.  The VM reaches the same number from the printed `SysProg` listing by symbolic
    # summation — Faulhaber over a triangular nest for the IQFT, a product for the modexp.
    # Different object, different derivation, no shared code.  Agreement is evidence; it would also
    # be the first place a wrong rotation weight showed up, since the totals only match if both
    # halves do.
    LEAN_RSA_MAGIC = 297_700_515_840
    rsa = {"R": 4096, "A": 4095, "T": 2048, "N": 2048}
    got = summarize(full, M, rsa).syscalls
    if got != LEAN_RSA_MAGIC:
        rows.append((rsa, f"vs Lean rsa_magic: lean={LEAN_RSA_MAGIC:,} vm={got:,}"))
        bad += 1
    else:
        print(f"  vs Lean `rsa_magic` (all layouts, all distances): {got:,}  AGREE")

    # ── and the numbers no expander could ever produce ───────────────────────
    t0 = time.perf_counter()
    r = summarize(modexp, M, rsa)
    dt = time.perf_counter() - t0
    print(f"\nRSA-2048 modular exponentiation, GE2021 surface d=27   [{dt * 1000:.0f} ms]")
    print(f"  Toffoli system calls   {r.syscalls:,}")
    print(f"  logical qubits         {r.distinct_qubits:,}"
          f"   ({r.distinct_qubits * M.qubits_per_logical:,} physical)")
    print(f"  peak concurrent sites  {r.peak_qubits:,}")
    print(f"  wall clock             {r.total_cycles:,} cycles"
          f"   ({r.total_cycles * M.cycle_ns / 3.6e12:,.0f} hours)")
    print(f"  peak syndrome          {r.peak_syndrome_per_cycle:,} checks/cycle")
    print(f"  decoder service        {M.decoder_service if M.decoder_service is not None else 'NOT DECLARED'}")
    print(f"\n  the expander would have to enumerate {r.events:,} events to say this.")

    iq = summarize(parse((LISTINGS / "shor_iqft.sysprog").read_text()), M, rsa)
    fu = summarize(full, M, rsa)
    print(f"\n  inverse QFT rotations   {iq.syscalls:,}   [(R^3-3R^2+2R)/3, a TRIANGULAR nest]")
    print(f"  whole algorithm         {fu.syscalls:,} magic states,"
          f" {fu.total_cycles * M.cycle_ns / 3.6e12:,.0f} hours")
    packed = iq.syscalls * 135
    print(f"  (!) the IQFT takes {(fu.total_cycles - r.total_cycles) * M.cycle_ns / 3.6e12:,.0f} "
          f"of those hours for {iq.syscalls / fu.syscalls:.1%} of the magic states.")
    print(f"      Its rotations occupy only {packed * M.cycle_ns / 3.6e12:,.0f} hours back to back,"
          f" so the schedule is ~{(fu.total_cycles - r.total_cycles) / packed:.1f}x padded:")
    print(f"      every triangular trip gets the WORST-CASE period. Tightening it needs a period "
          f"that varies with\n      the loop variable, and `period` is a FIELD of the loop, so it "
          f"cannot. A real limit of the IR,\n      not of the engine -- and one only a priced IQFT "
          f"could expose.")

    # ⚠ printed HERE, after every loop that can refuse — it used to be printed before the full and
    # compiled sweeps, so the harness reported "refused 0" while refusals happened afterwards.
    for env, why in rows[:12]:
        print(f"  MISMATCH {env}: {why}")
    print(f"  refused {refused}")

    report_fit()
    bad += check_factory_geometry()
    bad += check_ge2021_board()
    if bad:
        print(f"\n{bad} DISAGREEMENT(S) — the summarizer is not exact.")
        return 1
    print(f"\nboth engines agree on all {tested} compared bindings.")
    return 0




def report_fit() -> None:
    """Does vanilla Shor fit GE2021's device?  Answered with the paper's own board arithmetic."""
    from .parametric import (GE2021_PHYSICAL_EXACT, GE2021_TILES_REGISTER, allocated_patches,
                             bank_tiles, preset)
    from .summary import summarize
    M = preset("ge2021-d27-1factory")
    r = summarize(parse((LISTINGS / "shor_full.sysprog").read_text()), M,
                  {"R": 4096, "A": 4095, "T": 2048, "N": 2048})
    dev = preset("ge2021-d27")
    ours = allocated_patches(dev, r.distinct_qubits)
    print("")
    print("Does vanilla Shor fit GE2021's device?")
    print(f"  their register (windowed)   {GE2021_TILES_REGISTER:>7,} tiles")
    print(f"  OUR register (vanilla)      {r.distinct_qubits:>7,} tiles"
          f"   <- {r.distinct_qubits / GE2021_TILES_REGISTER:.2f}x theirs, the algorithmic gap")
    print(f"  + factory bank              {bank_tiles(dev):>7,}")
    print(f"  + routing / fixup           {dev.routing_tiles:>7,}")
    print(f"  = {ours:,} tiles x {dev.qubits_per_logical:,} = {ours * dev.qubits_per_logical:,} physical")
    print(f"  device (their exact figure)             {GE2021_PHYSICAL_EXACT:,}")
    over = ours * dev.qubits_per_logical - GE2021_PHYSICAL_EXACT
    print(f"  -> {'OVERFLOWS by ' + format(over, ',') if over > 0 else 'FITS'}"
          f"  ({over / GE2021_PHYSICAL_EXACT:+.0%})")


#: Where the paper's own cost script lives, if the Library tree is checked out beside us.
_GE2021_ANC = Path(__file__).resolve().parents[2] / "Library" / "1905.09749" / "source" / "anc"


def _run_ge2021_script() -> dict | None:
    """RUN `anc/estimate_costs.py` and return its board, or `None` if it is not importable.

    ⚠ THIS USED TO COMPARE HAND-ENTERED CONSTANTS AND ONE ROW WAS `X == X`.  The old check built
    the machine record with `routing_tiles=GE2021_TILES_ROUTING` and then asserted
    `M.routing_tiles == GE2021_TILES_ROUTING`, which cannot fail under any change to the model; the
    other rows were transcribed from a run of the script that nobody re-ran.  Calling it "reproduces
    the paper's cost script exactly" was the guard-restates-its-input pattern.

    Now the script's OWN search picks the parameters (`eh_rsa(2048, 1e-3)`) and its OWN functions
    lay out the board, so every figure below is derived, not typed in.  It takes about half a
    second.  The four terms come from `board_logical_dimensions`:

        register      total_width x reg_height x 3 x pieces   (the `reg_height * 3` term)
        distillation  the function's third return value
        routing       whatever is left of the board
    """
    if not (_GE2021_ANC / "estimate_costs.py").exists():
        return None
    sys.path.insert(0, str(_GE2021_ANC))
    try:
        import estimate_costs as E                      # noqa: PLC0415
    except Exception:                                   # matplotlib &c. may be absent
        return None
    finally:
        sys.path.pop(0)
    best = E.eh_rsa(2048, 1e-3)
    if best is None:
        return None
    p = best.params
    dev = E.compute_deviation_properties(p)
    width, height, distill = E.board_logical_dimensions(p, dev.piece_len)
    reg_height = -(-dev.piece_len // (width - 2))       # the `reg_height` of that function
    register = width * reg_height * 3 * dev.piece_count
    total = width * height * dev.piece_count
    bank = distill * dev.piece_count
    fw, fh, _ = E.logical_factory_dimensions(p)
    per_logical = E.physical_qubits_per_logical_qubit(p.code_distance)
    return {"d": p.code_distance, "d1": p.l1_distance, "hours": best.total_hours,
            "factory_tiles_each": fw * fh, "factory_count": bank // (fw * fh),
            "register": register, "factory": bank, "routing": total - register - bank,
            "total": total, "physical": total * per_logical, "per_logical": per_logical}


def check_factory_geometry() -> int:
    """★ THE FACTORY GEOMETRY AGAINST GE2021's OWN `logical_factory_dimensions`, AT MANY DISTANCES.

    ⚠ `check_ge2021_board` pins the board at d = 27 only, and that is exactly how two d = 27 values
    (`135` cycles of latency, `91` tiles of area) came to be applied at EVERY distance — a d = 27
    check cannot see a d-dependence bug.  `factory_geometry` transcribes the paper's own function so
    a distance sweep is theirs rather than ours; transcription is the weak link, so it is compared
    against the live script across a range.  If they disagree, believe the script."""
    from .factory_geometry import GE2021_L1_DISTANCE, ccz_latency_cycles, ccz_tiles
    from .factory_geometry import logical_factory_dimensions as ours
    if not (_GE2021_ANC / "estimate_costs.py").exists():
        print()
        print("factory geometry: estimate_costs.py absent — transcription UNCHECKED at every d")
        return 0
    sys.path.insert(0, str(_GE2021_ANC))
    try:
        import estimate_costs as E                       # noqa: PLC0415
    except Exception:
        return 0
    finally:
        sys.path.pop(0)
    best = E.eh_rsa(2048, 1e-3)
    if best is None:
        return 0
    bad = 0
    print()
    print("CCZ factory geometry, ours vs a LIVE run of logical_factory_dimensions")
    print("  (!) the shipped constants 135 cycles / 91 tiles are the d=27 row ONLY")
    for d in (11, 15, 19, 27, 35, 39, 51, 75, 101, 151):
        theirs = E.logical_factory_dimensions(
            best.params._replace(code_distance=d, l1_distance=GE2021_L1_DISTANCE))
        mine = ours(GE2021_L1_DISTANCE, d)
        ok = mine == theirs
        bad += 0 if ok else 1
        mark = "  <- the shipped hardcodes" if d == 27 else ""
        print(f"  d={d:4d}  {ccz_latency_cycles(d):5d} cy  {ccz_tiles(d):5d} tiles   "
              f"{'MATCH' if ok else 'MISMATCH ' + str(mine) + ' vs ' + str(theirs)}{mark}")
    if ccz_latency_cycles(27) != 135 or ccz_tiles(27) != 91:
        print("  (!) d=27 no longer reproduces the documented 135 / 91")
        bad += 1
    return bad


def check_ge2021_board() -> int:
    """★ THE VM'S MACHINE MODEL AGAINST THE PAPER'S OWN COST SCRIPT, ACTUALLY RUN.

    This is the only check here that does not rest on my own arithmetic — and it is what caught the
    91-vs-120 factory-size confusion, in the direction that mattered: I had "corrected" a right
    number to a wrong one."""
    from .parametric import (GE2021_PHYSICAL_EXACT, GE2021_TILES_FACTORY, GE2021_TILES_REGISTER,
                             GE2021_TILES_ROUTING, GE2021_TILES_TOTAL, allocated_patches,
                             bank_tiles, preset)
    M = preset("ge2021-d27")     # THE headline machine: 28 factories, routing, exact device
    paper = _run_ge2021_script()
    if paper is None:
        # ⚠ NOT A PASS — AND IN CI IT MUST NOT BE A SILENT ONE.  `Library/` is gitignored and
        # untracked, so a CI checkout has no `estimate_costs.py` and this branch is exactly what a
        # hosted run takes.  Returning 0 quietly would let a workflow report green for a check that
        # never executed — the same shape as a gate no preset enables.  Set
        # `FTQVM_REQUIRE_GE2021_SCRIPT=1` to make absence a hard failure where the Library IS
        # present and a missing script therefore means something is wrong.
        import os
        strict = os.environ.get("FTQVM_REQUIRE_GE2021_SCRIPT") == "1"
        print()
        print("!" * 78)
        print("GE2021 headline board: anc/estimate_costs.py is NOT IMPORTABLE -- board")
        print("reproduction SKIPPED.  The VM's constants are then unverified TRANSCRIPTIONS.")
        print("Do not quote \"reproduces estimate_costs.py\" from a run that printed this.")
        print("!" * 78)
        return 1 if strict else 0

    print(f"\nGE2021 headline board, VM vs a LIVE RUN of anc/estimate_costs.py")
    print(f"  the script's own search chose d2={paper['d']}, d1={paper['d1']}, "
          f"{paper['hours']:.2f} h — the paper's headline")
    rows = [("register", GE2021_TILES_REGISTER, paper["register"]),
            ("factory bank", bank_tiles(M), paper["factory"]),
            ("factory tiles each", M.factory_tiles_each, paper["factory_tiles_each"]),
            ("factory count", M.factory_count, paper["factory_count"]),
            ("routing/fixup", M.routing_tiles, paper["routing"]),
            ("physical per tile", M.qubits_per_logical, paper["per_logical"]),
            ("total tiles", allocated_patches(M, GE2021_TILES_REGISTER), paper["total"]),
            ("physical", allocated_patches(M, GE2021_TILES_REGISTER) * M.qubits_per_logical,
             paper["physical"])]
    bad = 0
    for name, got, want in rows:
        ok = got == want
        bad += 0 if ok else 1
        print(f"  {name:20s} {got:>12,}  script {want:>12,}   {'MATCH' if ok else 'MISMATCH'}")
    # ⚠ NOT UNDER THE "script" COLUMN.  728 is `SyndromeLoad.patchChecks_rotated27`, proved off the
    # rotated-surface CSSCode in THIS repo.  Neither paper has a syndrome model at all, so there is
    # nothing on the other side to compare it to; printing it beside paper figures implied there was.
    print(f"\n  checks/round d=27    {M.checks_per_round:>12,}  <- ours, not the paper's: "
          f"neither paper has a syndrome model")
    if GE2021_TILES_TOTAL != paper["total"] or GE2021_PHYSICAL_EXACT != paper["physical"]:
        print("  (!) the module constants no longer match the script — update parametric.py")
        bad += 1
    return bad


if __name__ == "__main__":
    sys.exit(main())
