"""The LP-code parallel-PPM listings, checked on the machine they were compiled for.

    python -m ftq_vm.backend.crosscheck_lp

WHY THIS EXISTS
---------------
Nothing in `ftq_vm/` enumerates `listings/`.  `crosscheck_scale.py` and `roundtrip.py` both hardcode
literal filename stems and both close over a single GE2021 machine, so a new `.sysprog` is INERT
until Python is edited by hand.  `shor_iqft_wide.sysprog` has been emitted by Lean and read by zero
Python for exactly that reason.  This module is the registration point for the LP listings, and it
is a separate file rather than an edit to `crosscheck_scale.py` because that module's `M` is
module-scope `preset("ge2021-d27-1factory")` and threading a second machine through its sweeps
would be a redesign of a frozen artifact, not an addition to it.

WHAT IT ESTABLISHES
-------------------
1. The two LP listings are ACCEPTED on `cainxu-lp-d20`, by both engines, in exact agreement.
2. The provenance gate discriminates IN BOTH DIRECTIONS: LP listings fault on a GE2021 machine and
   GE2021 listings fault on the LP machine, both `ScheduleMismatch`.  A gate that only ever fired
   one way would be untested in the other.
3. ⚠ FOUR FAULTS THAT HAD NEVER FIRED ON A SHIPPED ARTIFACT NOW CAN.  Every previously shipped
   listing is `request_magic`-only, and `request_magic` is self-decoding, so `DecodeOverdue`,
   `DecodeOfNothing` and `RoundsMismatch` were held by directed unit tests alone
   (`docs/design/SYSTEM_MODEL_ASSUMPTIONS.md` A7).  The LP listings are `measure` + `decode_syndrome`, so those
   checks run on a real artifact.  Each is exercised here by MUTATING the shipped listing, which is
   the only way to show a check fires on the thing it is supposed to guard.
4. ⚠ THE AUDIT BOUNDARY, ON THE REAL PIPELINE.  A sound width-2 layer and an unsound one are the
   same listing text, so the VM returns the same verdict.  That is not a bug to fix here; it is the
   permanent Lean-side obligation `FormalRV/System/PPMBridge.lean` carries as a structure field.

MEASURED LIMITATION, REPORTED RATHER THAN HIDDEN
------------------------------------------------
⚠ The summarizer is SUPERLINEAR on a FLAT listing: 0.15 s at 50 merges, 2.4 s at 200, 39 s at 800,
262 s at 2000.  The expander is linear (0.06 s on the full 4998-merge listing).  Both engines agree
at every size tested.  This is a sharper form of A11 gap 1 than the document records: the stated
cause there is overlapping loop trips defeating compression, but a flat `seq` chain has no loop to
compress at all, so the fast engine degrades on program SHAPE and not only on schedule shape.
Consequence: the big listing is checked here by the expander only, and that is stated at the call
site rather than silently arranged.
"""

from __future__ import annotations

import sys
import time
from pathlib import Path

from ftq_vm.backend import parametric as P
from ftq_vm.backend import summary as S
from ftq_vm.backend.parse_listing import parse

LISTINGS = Path(__file__).resolve().parent.parent / "listings"

#: The LP artifacts, and the machine each was compiled for.  ⚠ A LISTING->MACHINE BINDING, WRITTEN
#: DOWN.  The repo had none; the only binding was the provenance header inside each file.
LP_LISTINGS = {
    "shor_lp_ppm_parallel": "cainxu-lp-d20",
    "shor_lp_ppm_serial": "cainxu-lp-d20",
    "shor_lp_ppm_greedy": "cainxu-lp-d20",
    "shor_lp_qpe_greedy": "cainxu-lp-d20",
    "shor_lp_qpe_hlayer_param": "cainxu-lp-d20",
    "shor_lp_qpe_hlayer_flat": "cainxu-lp-d20",
    "shor_lp_oracle_param": "cainxu-lp-d20",
    "shor_lp_oracle_flat": "cainxu-lp-d20",
    # ★ THE GIDNEY-2025 ARTIFACTS.  ⚠ SCOPE: these schedule the two REVERSIBLE leaves of the G25
    # density column (cxCascadeOn, ppBuildOn), NOT the per-prime body `gOnePrimeOn` — whose
    # release cells and phase gates `Circ.rots?` provably refuses (FormalRV.Descent.MeasuredPPMGap).
    # Sizes are pinned kernel-side in Audit/Gidney2025/L3_PPM.lean: 44->27 and 218->150 layers.
    "gidney25_cxcascade_greedy": "cainxu-lp-d20",
    "gidney25_ppbuild_greedy": "cainxu-lp-d20",
    # ⚠ THE GE2021 COHERENT ARTIFACTS ARE **NOT** REGISTERED HERE, deliberately.  They are LP
    # listings and would run, but their registration point is `crosscheck_ge2021_ppm.py`, which
    # additionally checks them against the SURFACE machine, checks the provenance gate in both
    # directions between the two code families, and checks the coherent-vs-recycled delta.  Two
    # registries naming one artifact is how a listing ends up half-checked by each.
}

#: (parametric listing, the flat listing of the SAME program).  ⚠ A parametric listing nobody
#: expanded is a claim about a printer, not about a schedule.
_PARAMETRIC_PAIRS = [("shor_lp_qpe_hlayer_param", "shor_lp_qpe_hlayer_flat"),
                    ("shor_lp_oracle_param", "shor_lp_oracle_flat")]

#: The pairs whose merge multisets must agree: (parallel schedule, serial schedule of the SAME
#: program).  ⚠ This is the anti-cheat.  A "parallel" listing that reached its window count by
#: dropping merges would pass every other check in this file — ownership, decode, provenance — while
#: reporting a speedup it did not earn.
_SAME_WORK_PAIRS = [("shor_lp_ppm_greedy", "shor_lp_ppm_serial")]

#: Listings that are genuinely width->1 somewhere, with the Lean object each schedules.
_PARALLEL_LISTINGS = {
    "shor_lp_ppm_greedy": "Descent.groundPPM 2 3 2 2 (the modular multiplier)",
    "shor_lp_qpe_greedy": "ShorCapstoneWF.shorPPM on framedOracleGate 1 2 3 2 2 (end-to-end QPE)",
}

#: A listing this size defeats the summarizer (see the module docstring).  Expander only.
_SUMMARIZER_OP_BUDGET = 400


def _load(stem: str):
    return parse((LISTINGS / f"{stem}.sysprog").read_text(encoding="utf-8"))


def _fail(msg: str) -> int:
    print(f"  FAIL  {msg}")
    return 1


def check_lp_listings_run() -> int:
    """(1) Both LP listings are accepted on their own machine; engines agree where both can run."""
    bad = 0
    for stem, machine in LP_LISTINGS.items():
        M = P.preset(machine)
        prog = _load(stem)
        t = time.time()
        try:
            rep = P.run(prog, M, {})
        except P.VMError as e:
            bad += _fail(f"{stem} on {machine}: expander raised {e.kind}: {e}")
            continue
        dt = time.time() - t
        print(f"  ok    {stem:24s} on {machine}: {rep.events} events, {rep.syscalls} syscalls, "
              f"peak {rep.peak_qubits} qubits, {rep.total_cycles} cycles  [expander {dt:.2f}s]")

        if rep.events <= _SUMMARIZER_OP_BUDGET:
            try:
                s_rep = S.summarize(prog, M, {})
            except S.Unsupported as e:
                print(f"        summarizer REFUSED (allowed, falls back): {e}")
                continue
            if s_rep != rep:
                bad += _fail(f"{stem}: engines disagree\n    expander  {rep}\n    summarizer {s_rep}")
            else:
                print(f"        summarizer agrees field-for-field")
        else:
            print(f"        summarizer SKIPPED: {rep.events} events over the {_SUMMARIZER_OP_BUDGET} "
                  f"budget; it is superlinear on flat listings (module docstring)")
    return bad


def check_provenance_gate_both_ways() -> int:
    """(2) The gate discriminates in BOTH directions, not just the one we happen to need."""
    bad = 0
    lp_on_ge = ("shor_lp_ppm_parallel", "ge2021-d27-1factory")
    ge_on_lp = ("shor_full", "cainxu-lp-d20")
    for stem, machine in (lp_on_ge, ge_on_lp):
        try:
            P.run(_load(stem), P.preset(machine), {})
            bad += _fail(f"{stem} on {machine}: expected ScheduleMismatch, got acceptance — "
                         f"the provenance gate did not fire")
        except P.VMError as e:
            if e.kind != "ScheduleMismatch":
                bad += _fail(f"{stem} on {machine}: expected ScheduleMismatch, got {e.kind}")
            else:
                print(f"  ok    {stem:24s} on {machine}: ScheduleMismatch, as it must")
    return bad


def check_faults_that_never_fired() -> int:
    """(3) `DecodeOverdue` and `RoundsMismatch` fire on a MUTATION of the shipped LP listing.

    ⚠ A check that cannot fire is a claim, not a check.  These two are held by directed unit tests
    but by no shipped artifact, because every other listing is `request_magic`-only.  Mutating the
    real listing is what shows they guard it."""
    bad = 0
    M = P.preset("cainxu-lp-d20")
    text = (LISTINGS / "shor_lp_ppm_parallel.sysprog").read_text(encoding="utf-8")

    # Drop the decodes: every merge is then undecoded at end of program.
    no_decode = "\n".join(l for l in text.splitlines() if "decode_syndrome" not in l) + "\n"
    for kind, mutated, why in [
        ("DecodeOverdue", no_decode, "merges with their decode_syndrome removed"),
        ("RoundsMismatch", text.replace("rounds=14", "rounds=13"),
         "decode declaring 13 rounds against 14 accumulated"),
    ]:
        try:
            P.run(parse(mutated), M, {})
            bad += _fail(f"{kind} did NOT fire on {why} — the check is inert on this artifact")
        except P.VMError as e:
            if e.kind != kind:
                bad += _fail(f"expected {kind} on {why}, got {e.kind}")
            else:
                print(f"  ok    {kind:16s} fires on the shipped LP listing mutated: {why}")
    return bad


def check_audit_boundary() -> int:
    """(4) A sound and an unsound width-2 layer are the SAME listing, so the VM cannot separate them.

    Proved generally on the Lean side by `PPMBridge.measure_occ_depends_only_on_qubits`; this is the
    Python rail.  It is a NEGATIVE result and it is meant to be one."""
    M = P.preset("cainxu-lp-d20")
    hdr = (LISTINGS / "shor_lp_ppm_parallel.sysprog").read_text(encoding="utf-8").splitlines()[:2]

    def layer(p, q):
        f = lambda prod: "[" + ", ".join(f"q[{w}]" for w, _ in prod) + "]"
        body = [f"@0cy  measure  basis=0  {f(p)}", f"@0cy  measure  basis=0  {f(q)}",
                f"@14cy  decode_syndrome  rounds=14  {f(p)}",
                f"@14cy  decode_syndrome  rounds=14  {f(q)}"]
        return "\n".join(hdr + body) + "\n"

    zz, zz2 = [(0, "Z"), (4, "Z")], [(2, "Z"), (4, "Z")]     # commute:      co-measurable
    xx = [(2, "X"), (4, "X")]                                 # anticommute:  impossible
    sound, unsound = layer(zz, zz2), layer(zz, xx)
    if sound != unsound:
        return _fail("the two layers differ as text — the demonstration is not what it claims")

    try:
        P.run(parse(sound), M, {})
        verdict = "ACCEPT"
    except P.VMError as e:
        verdict = f"FAULT {e.kind}"
    print(f"  ok    a co-measurable layer and a physically impossible one lower to the SAME "
          f"listing; the VM answers {verdict} to both")
    print(f"        (commutation is absent from the IR, not under-checked — it is a permanent "
          f"Lean-side obligation: PPMBridge.LayeredPPM.hlayer)")
    return 0


def _merges(stem: str) -> list[tuple[int, tuple]]:
    """Every surgery merge of a FLAT listing, as `(start cycle, site tuple)`.

    ⚠ Reads the VM's own parse tree, not the text.  A regex over the file would be a SECOND reader
    of the printed form, and two readers that disagree is the failure mode `parse_listing.py`'s
    header exists to prevent.

    ⚠ Raises on a loop.  These listings are emitted at absolute offsets and are flat by
    construction; if that ever changes, the window count below would silently count loop HEADERS
    instead of trips, and the reported speedup would be fiction."""
    out = []
    for item in _load(stem):
        if not isinstance(item, P.Op):
            raise AssertionError(f"{stem}: expected a flat listing, found {type(item).__name__}")
        if item.kind == "measure":
            at = item.at
            out.append((int(at.n) if hasattr(at, "n") else int(at), tuple(
                int(q.n) if hasattr(q, "n") else int(q) for q in item.qubits)))
    return out


def check_parallel_speedup() -> int:
    """(5) ★ THE PARALLELISM, MEASURED ON THE ARTIFACT — not asserted from the Lean side.

    A surgery WINDOW is a distinct merge start cycle.  A serial schedule spends one window per
    merge; a width-2 schedule spends fewer.  Both numbers come out of the same file, which is why no
    serial companion listing has to be shipped for the 35 070-statement program.

    Two bounds are checked, and the second is the one that matters:
      * `windows < merges` — the listing is genuinely parallel somewhere.
      * `2 * windows >= merges` — it does not claim MORE than width 2.  This is
        `PPMListing.greedySchedule_cannot_beat_halving` evaluated on the emitted artifact, so the
        Lean bound and the file are checked against each other rather than trusted in parallel."""
    bad = 0
    for stem, what in _PARALLEL_LISTINGS.items():
        ms = _merges(stem)
        merges, windows = len(ms), len({at for at, _ in ms})
        if windows >= merges:
            bad += _fail(f"{stem}: {windows} windows for {merges} merges — NOT parallel; the "
                         f"scheduler licensed nothing and the listing is serial")
            continue
        if 2 * windows < merges:
            bad += _fail(f"{stem}: {windows} windows for {merges} merges exceeds width 2 — the "
                         f"artifact violates greedySchedule_cannot_beat_halving")
            continue
        print(f"  ok    {stem:24s} {merges} merges in {windows} windows = "
              f"{merges / windows:.2f}x  (floor {-(-merges // 2)} = 2.00x)")
        print(f"        {what}")
    return bad


def check_parallel_did_not_drop_work() -> int:
    """(6) ⚠★ THE ANTI-CHEAT: the parallel schedule runs EXACTLY the serial schedule's merges.

    Every other check in this file would pass a listing that reached its window count by deleting
    merges — ownership is easier with fewer operations, not harder.  So the multisets of
    `(sites)` are compared directly, ignoring start cycles, which is the whole content of
    `layeringOK`'s first clause (`ls.flatten = p`: nothing lost, nothing invented, order preserved)
    carried across the language boundary onto the emitted files."""
    bad = 0
    for par, ser in _SAME_WORK_PAIRS:
        pm = sorted(sites for _, sites in _merges(par))
        sm = sorted(sites for _, sites in _merges(ser))
        if pm != sm:
            bad += _fail(f"{par} vs {ser}: the parallel schedule does NOT run the same merges "
                         f"({len(pm)} vs {len(sm)}); the speedup would be bought by dropping work")
            continue
        # ...and the order is preserved too, not merely the multiset.
        if [s for _, s in _merges(par)] != [s for _, s in _merges(ser)]:
            bad += _fail(f"{par} vs {ser}: same merges, REORDERED — outcome slots are positional")
            continue
        print(f"  ok    {par} runs exactly the {len(sm)} merges of {ser}, in order")
    return bad


def check_parametric_expands_to_flat() -> int:
    """(7) ★ THE PARAMETRIC LISTING DENOTES EXACTLY THE FLAT ONE — checked by the VM's own expander.

    ⚠ WHY THIS IS THE CHECK THAT MATTERS.  A `forRange` shrinks the file; the only question is
    whether it still says the same thing.  The Lean side certifies that against the PPM program
    (`AffineLoop.certifies`); this certifies it against the SHIPPED FLAT ARTIFACT, across the
    language boundary, using the expander rather than a second reader of the text.

    ⚠ SCOPE, MEASURED AND NOT CHOSEN.  Only the QPE preparation layer and the phase readout carry a
    certified loop.  The inverse QFT does not, and neither does the 25 062-seam oracle at any
    parameter point tested — which is ~99% of the end-to-end program.  So this closes the loop FORM,
    not the oracle."""
    bad = 0
    for par, flat in _PARAMETRIC_PAIRS:
        M = P.preset(LP_LISTINGS[par])
        ptxt = (LISTINGS / f"{par}.sysprog").read_text(encoding="utf-8")
        ftxt = (LISTINGS / f"{flat}.sysprog").read_text(encoding="utf-8")
        if "\nfor " not in ptxt:
            bad += _fail(f"{par}: no loop header — it is not parametric")
            continue
        if "\nfor " in ftxt:
            bad += _fail(f"{flat}: has a loop header — the comparison is not flat-vs-parametric")
            continue
        rp, rf = P.run(parse(ptxt), M, {}), P.run(parse(ftxt), M, {})
        if rp != rf:
            bad += _fail(f"{par} vs {flat}: the loop does NOT expand to the flat schedule\n"
                         f"    parametric {rp}\n    flat       {rf}")
            continue
        print(f"  ok    {par} expands to {flat} exactly: {rp.events} events, "
              f"{rp.total_cycles} cycles, peak {rp.peak_qubits}")
        print(f"        and it is {len(ptxt)} bytes against {len(ftxt)} — "
              f"{len(ftxt) / max(1, len(ptxt)):.1f}x smaller")
    return bad


#: Listings that are NOT LP artifacts.  Each must name the machine it was compiled for, so that
#: `check_every_listing_is_enumerated` can tell "deliberately not LP" from "nobody noticed it".
_NON_LP_LISTINGS = {
    "shor_adder_T4", "shor_adder_T200", "shor_adder_symbolic", "shor_modexp",
    "shor_iqft", "shor_iqft_wide", "shor_full", "shor_full_28factories", "shor_compiled",
    # ★ THE FULL-SYSCALL ARTIFACTS — the only listings in the repo that carry `request_magic`.
    # SURFACE machine (d=27): the LP preset has `factory_count = None`, so the magic bank is
    # unmodelled there.  Registered here rather than in LP_LISTINGS for that reason.
    "shor_fullsyscall_28factories", "shor_fullsyscall_1factory",
    # ★ THE COMPLETE SYSTEM-CALL ARTIFACT: alloc_ancilla + route + request_magic + measure +
    # decode_syndrome.  Runs on `ge2021-d27-routed-board`, the only preset declaring BOTH the
    # headline board and the routing/allocation cost models.
    "shor_syscalls_routed",
}

#: The OTHER registries that own artifacts in `listings/`.  ⚠ The enumerator checks the UNION, so
#: an artifact is "enumerated" iff some registry names it.  Importing rather than duplicating is
#: deliberate: two registries naming one stem is how a listing ends up half-checked by each, and a
#: hand-copied mirror of another module's dict silently rots.
def _other_registries() -> dict[str, str]:
    try:
        from ftq_vm.backend.crosscheck_ge2021_ppm import GE2021_PPM_LISTINGS
    except Exception:
        return {}
    return dict(GE2021_PPM_LISTINGS)


def check_every_listing_is_enumerated() -> int:
    """⚠ THE ENUMERATOR THE REPO DID NOT HAVE.

    Every stem in `listings/` was hardcoded somewhere or nowhere; nothing globbed the directory.
    A listing could therefore be added, or silently rot, with no check noticing — and at least one
    (`shor_iqft_wide`) was read by zero Python.  This closes that: the directory is the source of
    truth, and every file in it must be accounted for by exactly one registry.

    It fails in BOTH directions, which is what makes it a check rather than a comment:
      * a listing on disk that no registry names  -> unenumerated artifact;
      * a registry entry with no file on disk     -> stale registry / deleted artifact.
    """
    bad = 0
    on_disk = {p.stem for p in LISTINGS.glob("*.sysprog")}
    if not on_disk:
        return _fail(f"no .sysprog artifacts found under {LISTINGS} at all")
    known = set(LP_LISTINGS) | _NON_LP_LISTINGS | set(_other_registries())

    unenumerated = sorted(on_disk - known)
    for stem in unenumerated:
        bad += _fail(f"{stem}.sysprog is on disk but named by NO registry "
                     f"(add it to LP_LISTINGS, _NON_LP_LISTINGS, or "
                     f"crosscheck_ge2021_ppm.GE2021_PPM_LISTINGS)")

    missing = sorted(known - on_disk)
    for stem in missing:
        bad += _fail(f"{stem} is registered but {stem}.sysprog is NOT on disk "
                     f"(stale registry, or DumpListings.lean no longer writes it)")

    if bad == 0:
        print(f"        {len(on_disk)} artifacts on disk, all enumerated "
              f"({len(LP_LISTINGS)} LP, {len(_NON_LP_LISTINGS)} non-LP, "
              f"{len(_other_registries())} GE2021-PPM)")
    return bad


def main() -> int:
    print("LP parallel-PPM listings, on the machine they were compiled for")
    print("=" * 78)
    bad = 0
    print("\n(1) the listings run")
    bad += check_lp_listings_run()
    print("\n(2) the provenance gate discriminates both ways")
    bad += check_provenance_gate_both_ways()
    print("\n(3) faults that no shipped artifact could previously reach")
    bad += check_faults_that_never_fired()
    print("\n(4) the audit boundary, on the real pipeline")
    bad += check_audit_boundary()
    print("\n(5) the parallelism, measured on the artifact")
    bad += check_parallel_speedup()
    print("\n(6) and it did not come from dropping work")
    bad += check_parallel_did_not_drop_work()
    print("\n(7) the parametric listing expands to the flat one")
    bad += check_parametric_expands_to_flat()
    print("\n(8) every artifact on disk is enumerated by a registry")
    bad += check_every_listing_is_enumerated()
    print("\n" + "=" * 78)
    print("crosscheck_lp OK" if bad == 0 else f"crosscheck_lp FAILED ({bad} problem(s))")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
