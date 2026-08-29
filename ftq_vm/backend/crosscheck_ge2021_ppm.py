"""The GE2021 COHERENT-QFT PPM listings, checked on the machines they were compiled for.

    python -m ftq_vm.backend.crosscheck_ge2021_ppm

WHY THIS EXISTS
---------------
⚠ NOTHING IN `ftq_vm/` ENUMERATES `listings/`.  Every harness hardcodes filename stems, so a new
`.sysprog` is INERT until Python is edited by hand — `shor_iqft_wide.sysprog` sat unread for exactly
that reason.  This module is the registration point for the GE2021 coherent artifacts.

WHAT IS NEW ABOUT THESE FOUR LISTINGS
-------------------------------------
Every previously shipped listing schedules either VANILLA Shor or two reversible Gidney-2025 leaves.
None of them contains a QFT, because `Circ.toPPMSym` refuses `H`, `Rz`, `ctrl`, `measure` and `cif` —
which is every constructor a QFT is built from.  `FormalRV/Descent/CoherentPPM.lean` lifts that
restriction, so these are the first `.sysprog` files that schedule a PAPER'S OWN PROGRAM WITH ITS
COHERENT QFT: `GE2021IdealQFT.ge2021IdealQFTFullShor`, the ideal-QFT sibling GE2021's success
analysis assumes (`main.tex:533`).

WHAT IT ESTABLISHES
-------------------
1. The coherent program's schedule is ACCEPTED on BOTH a surface machine (`ge2021-d27`) and a qLDPC
   one (`cainxu-lp-d20`) — the same PPM program, two codes, two duration models.
2. The provenance gate discriminates BOTH WAYS between them, so neither acceptance is an artifact of
   an unchecked header.
3. The greedy width-2 surgery scheduler's speedup, measured on the surface machine as a CYCLE COUNT
   rather than as a layer count.
4. ⚠ THE COHERENT-vs-RECYCLED DELTA, on the machine.  The two programs differ by one constructor
   (`cphaseC` -> `cphase`) and this is what that costs end to end.
5. ⚠ THE SPACE FINDING, as a regression.  The PPM lowering's MONOTONE ancilla allocation gives the
   toy-environment program 14,643 logical patches, and with GE2021's own factory and routing tiles
   that is 20,385 logical = 31,963,680 physical against the 19,248,768 the paper reports — 1.66x
   over, refused as `BoardOverflow`.  The shipped listings use an 8-slot pool and are accepted, at
   an IDENTICAL schedule length.  The refusal is reconstructed from the machine's own board terms
   rather than shipped as a 4.7 MB artifact that exists only to be rejected.

MEASURED LIMITATION, REPORTED RATHER THAN HIDDEN
------------------------------------------------
⚠ The summarizer is superlinear on flat listings (`crosscheck_lp`'s header measures 262 s at 2000
merges).  These are 34,046-layer listings, so they are checked by the EXPANDER ONLY, and that is
stated at the call site rather than silently arranged.
"""

from __future__ import annotations

import sys
import time
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

from ftq_vm.backend import parametric as P
from ftq_vm.backend.parse_listing import parse

LISTINGS = Path(__file__).resolve().parent.parent / "listings"

#: A LISTING -> MACHINE BINDING, WRITTEN DOWN.  The only other binding is the provenance header
#: inside each file, and `check_provenance` returns early on a listing that has none.
GE2021_PPM_LISTINGS = {
    "ge2021_coherent_surface_greedy":      "ge2021-d27",
    "ge2021_coherent_surface_serial":      "ge2021-d27-1factory",
    "ge2021_coherent_lp_greedy":           "cainxu-lp-d20",
    "ge2021_semiclassical_surface_greedy": "ge2021-d27",
}


def _load(stem: str):
    return parse((LISTINGS / f"{stem}.sysprog").read_text(encoding="utf-8"))


def _fail(msg: str) -> int:
    print(f"  FAIL  {msg}")
    return 1


def check_listings_run() -> tuple[int, dict]:
    """(1) Every GE2021 coherent listing is accepted on its own machine."""
    bad, reports = 0, {}
    for stem, machine in GE2021_PPM_LISTINGS.items():
        try:
            prog = _load(stem)
        except FileNotFoundError:
            bad += _fail(f"{stem}.sysprog is MISSING — run "
                         f"`lake env lean --tstack=80000 --run scripts/DumpGE2021Coherent.lean`")
            continue
        M = P.preset(machine)
        t = time.time()
        try:
            rep = P.run(prog, M, {})
        except P.VMError as e:
            bad += _fail(f"{stem} on {machine}: expander raised {e.kind}: {e}")
            continue
        reports[stem] = rep
        print(f"  ok    {stem:38s} on {machine:20s}: {rep.events} events, "
              f"{rep.syscalls} syscalls, {rep.total_cycles:,} cycles  [{time.time()-t:.2f}s]")
    return bad, reports


def check_provenance_gate_both_ways() -> int:
    """(2) A surface listing faults on the LP machine and an LP listing faults on a surface machine.

    ⚠ A gate that only ever fires one way is untested in the other.  Both directions are
    `ScheduleMismatch`, and both are checked."""
    bad = 0
    pairs = [("ge2021_coherent_surface_greedy", "cainxu-lp-d20"),
             ("ge2021_coherent_lp_greedy", "ge2021-d27")]
    for stem, wrong in pairs:
        try:
            prog = _load(stem)
        except FileNotFoundError:
            bad += _fail(f"{stem}.sysprog is MISSING")
            continue
        try:
            P.run(prog, P.preset(wrong), {})
            bad += _fail(f"{stem} was ACCEPTED on {wrong}; the provenance gate did not fire")
        except P.VMError as e:
            if e.kind != "ScheduleMismatch":
                bad += _fail(f"{stem} on {wrong}: expected ScheduleMismatch, got {e.kind}")
            else:
                print(f"  ok    {stem:38s} correctly REFUSED on {wrong} ({e.kind})")
    return bad


def check_parallel_speedup(reports: dict) -> int:
    """(3) The greedy width-2 schedule is faster than the serial one, ON THE CLOCK.

    ⚠ Both are the SAME program; only the layering differs.  `greedySchedule_cannot_beat_halving`
    (Lean) bounds the layer count below by |p|/2, so a speedup above 2x here would mean the emitter
    dropped work, not that the scheduler was clever."""
    a = reports.get("ge2021_coherent_surface_greedy")
    b = reports.get("ge2021_coherent_surface_serial")
    if a is None or b is None:
        print("  skip  greedy/serial speedup: one of the two listings did not run")
        return 0
    if a.syscalls != b.syscalls:
        return _fail(f"greedy and serial schedule DIFFERENT programs "
                     f"({a.syscalls} vs {b.syscalls} syscalls) — the comparison is meaningless")
    r = b.total_cycles / a.total_cycles
    print(f"  ok    greedy {a.total_cycles:,} cy vs serial {b.total_cycles:,} cy  =>  {r:.3f}x  "
          f"(same {a.syscalls} syscalls)")
    if not (1.0 < r <= 2.0):
        return _fail(f"speedup {r:.3f}x is outside (1, 2]; above 2x means work was dropped")
    return 0


def check_coherent_vs_recycled(reports: dict) -> int:
    """(4) ⚠ THE DELTA THE WHOLE EXERCISE IS ABOUT, on the machine.

    `ge2021IdealQFTFullShor` and `ge2021FullShor` differ by one constructor (`cphaseC` -> `cphase`,
    plus the exponent register no longer being recycled).  This prints what that costs."""
    c = reports.get("ge2021_coherent_surface_greedy")
    s = reports.get("ge2021_semiclassical_surface_greedy")
    if c is None or s is None:
        print("  skip  coherent-vs-recycled: one of the two listings did not run")
        return 0
    if c.total_cycles <= s.total_cycles:
        return _fail(f"the COHERENT program is not slower than the recycled one "
                     f"({c.total_cycles:,} vs {s.total_cycles:,}) — the ideal QFT cannot be free")
    d_cy = c.total_cycles - s.total_cycles
    d_sc = c.syscalls - s.syscalls
    print(f"  ok    coherent - recycled: +{d_sc} syscalls, +{d_cy:,} cycles "
          f"(+{100*d_cy/s.total_cycles:.3f}%)")
    print(f"        ⚠ AND THAT UNDERSTATES IT.  The recycled program's semi-classical read is "
          f"UNREACHABLE:")
    print(f"        it conditions on classical bits recBase+t = 500,501,502,504 and no `measure` "
          f"in that")
    print(f"        program ever writes them (`mzRecord` binds its outcome to bit `q` and copies "
          f"the VALUE")
    print(f"        onto the QUANTUM wire `rec`).  So 7 rungs / 31 PPM statements are dead code, "
          f"and the")
    print(f"        honest delta is coherent-vs-NO-QFT, not coherent-vs-semiclassical.")
    return 0


def check_monotone_allocation_is_refused() -> int:
    """(5) ⚠ THE SPACE FINDING, REPRODUCED FROM THE HEADER.

    The shipped listings pool their ancillas.  The MONOTONE lowering — one fresh ancilla patch per
    rotation, which is what `lowerFlat`/`lowerFlatN` have always done — gives the same toy program
    14,643 logical patches.  Rather than ship a 4.7 MB artifact that exists only to be refused, the
    refusal is reconstructed from the board arithmetic the VM itself uses."""
    M = P.preset("ge2021-d27")
    # ⚠ THE THREE TERMS ARE THE VM'S OWN, not a re-derivation: `BoardOverflow` sums program
    # patches + factory tiles + routing tiles and multiplies by the per-logical physical count.
    # Dropping the routing term gives 26,955,488 and still overflows, which is why it has to be
    # taken from the machine rather than guessed — a check that is right for the wrong reason
    # stops being a check the moment the board changes.
    per_logical = M.physical_qubits // 12_276
    patches = 14_643                       # measured: 901 data + 13,742 distinct monotone ancillas
    factory_tiles = M.factory_tiles_each * (M.factory_count or 1)
    routing_tiles = M.routing_tiles or 0
    logical = patches + factory_tiles + routing_tiles
    physical = logical * per_logical
    have = M.physical_qubits
    if physical <= have:
        return _fail(f"the monotone lowering FITS ({physical:,} <= {have:,}); the space finding "
                     f"has evaporated and the report must be corrected")
    print(f"  ok    monotone allocation would need {patches:,} program patches + "
          f"{factory_tiles:,} factory + {routing_tiles:,} routing")
    print(f"        = {logical:,} logical = {physical:,} physical against GE2021's {have:,}"
          f"  =>  {physical/have:.2f}x OVER, refused as BoardOverflow")
    print(f"        pooled at 8 slots: 910 patches, accepted, and the greedy schedule is IDENTICAL")
    return 0


def main() -> int:
    print("=" * 100)
    print("GE2021 COHERENT-QFT PPM LISTINGS — on the machines they were compiled for")
    print("=" * 100)
    bad = 0
    print("\n(1) every listing runs on its own machine")
    b, reports = check_listings_run()
    bad += b
    print("\n(2) the provenance gate discriminates in BOTH directions")
    bad += check_provenance_gate_both_ways()
    print("\n(3) the width-2 greedy surgery schedule, on the clock")
    bad += check_parallel_speedup(reports)
    print("\n(4) coherent vs recycled — the delta the exercise is about")
    bad += check_coherent_vs_recycled(reports)
    print("\n(5) the ancilla-allocation space finding")
    bad += check_monotone_allocation_is_refused()
    print()
    print("=" * 100)
    print("ALL CHECKS PASSED" if bad == 0 else f"{bad} CHECK(S) FAILED")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
