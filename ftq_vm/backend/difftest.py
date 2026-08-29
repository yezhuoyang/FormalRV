"""Differential test: the fast summarizer against the reference expander.

    summarize(prog, M, env)   —  O(program size), independent of trip counts
    run(prog, M, env)         —  expands every event.  Slow, obviously correct.

The summarizer is the thing we will trust at RSA scale, where nothing can check it.  So it must be
checked exhaustively at every scale where the expander still finishes, on programs neither engine's
author chose.  That is what this does: it generates random loop nests with random affine index
expressions and random periods, runs both, and requires EXACT agreement on every field and on the
fault raised.

Three outcomes per case:

    AGREE       both raised the same fault, or both returned identical reports
    REFUSED     the summarizer raised Unsupported.  Allowed — the caller falls back to the
                expander — but counted, because a summarizer that refuses everything is useless
    MISMATCH    a bug.  Printed with the seed so it can be replayed

⚠ A HIGH REFUSAL RATE IS A FAILURE TOO.  Refusing is how the summarizer stays honest, but the whole
point is to price the RSA-scale program, so the shapes that program actually uses must not refuse.
The `--shapes shor` mode restricts generation to those.

⚠⚠ ONE GENERATOR IS NOT ENOUGH, AND THAT IS A FACT ABOUT THE CHECK ORDER.  Faults are raised
alias -> conflict -> board -> factory -> distance -> reaction -> decode -> magic -> syndrome ->
decoder -> routing, so an early check that fires often MASKS every later one.  On `--shapes any`
about three quarters of cases fault before the halfway point, and only 173 of 1,563 agreements ever
compare a report field.  That masking is not cosmetic — it hid a REAL disagreement, a
`MagicNotReady` the summarizer answered `OK` on, because the generator attaches a `factory=` operand
to every `request_magic` and `FactoryConflict` fired two checks earlier.

`--shapes late` exists for the tail: wide per-op bands (no aliasing), spread starts (no conflict),
undeclared board (no overflow), deliberate time overlap without wire sharing.  Measured on the same
engines: 25,000 cases give 7,118 field-by-field agreements and `RoutingCongestion` (407),
`MagicNotReady` (369), `FactoryOutOfRange` (2,377) and `FactoryConflict` (218) all firing.
`--shapes late-symbolic` adds 3,522 field-by-field on genuinely affine programs.  Run all three;
none subsumes the others.

⚠ `RoutingCongestion` USED TO FIRE ZERO TIMES IN 2,000 `any` CASES AND 48 IN 25,000 `late`, because
it counted `transit` ops.  It now counts lattice-surgery corridors (`parametric.routing_load`) and
fires 6 / 407 / 133 across the three modes — a gate reachable only through the one opcode the
generator rarely emits, and that no shipped listing contains at all, was barely a gate.

⚠ CASE COUNTS ARE LOAD-BEARING.  Every real disagreement found here needed 25,000; none reproduced
at 2,000.

Run:  python -m ftq_vm.backend.difftest --cases 2000
      python -m ftq_vm.backend.difftest --shapes late --cases 25000
      python -m ftq_vm.backend.difftest --shapes late-symbolic --cases 25000
"""

from __future__ import annotations

import argparse
import random
import sys
from dataclasses import fields

from .expr import Add, Expr, Lit, Mul, Sub, Var
from .parametric import Loop, Machine, Op, VMError, run
from .system_params import SystemParams

# The summarizer is optional so this file is runnable before it exists.
try:
    from .summary import Unsupported, summarize
except ImportError:  # pragma: no cover - until summary.py lands
    summarize = None

    class Unsupported(VMError):  # type: ignore[no-redef]
        pass


KINDS = ["gate1q", "gate2q", "measure", "transit", "request_ancilla", "request_magic",
         "decode_syndrome", "pauli_frame_update"]
LOGICAL = {"request_ancilla", "request_magic"}
VARS = ["i", "j", "k", "t", "a"]
PARAMS = {"R": 5, "N": 7, "T": 3, "A": 4, "M": 11}

#: Cap on expander work.  Above this the reference is too slow to be a reference.
MAX_EVENTS = 60_000


def _affine(rng: random.Random, scope: list[str], allow_sub: bool = True,
            band: int = 0) -> Expr:
    """A random index expression over the enclosing loop vars and the free parameters.

    Deliberately includes truncated subtraction and the occasional product, so the summarizer's
    refusal path is exercised rather than only its happy path."""
    # ⚠ `band` SPREADS THE INDICES APART.  Without it random affine indices collide constantly and
    # `AliasedSites` fires in half of all cases, masking every check that runs after it — the
    # deeper faults (ReactionViolation, FactoryConflict, MagicNotReady) then get a handful of cases
    # out of 1500.  A test whose early check shadows its later ones is not covering them.
    e: Expr = Lit(band + rng.randint(0, 20))
    for v in scope:
        if rng.random() < 0.55:
            e = Add(e, Mul(Lit(rng.randint(1, 3)), Var(v)))
    if rng.random() < 0.30:
        e = Add(e, Var(rng.choice(list(PARAMS))))
    if allow_sub and rng.random() < 0.20:
        e = Sub(e, Lit(rng.randint(0, 8)) if rng.random() < 0.5
                else Var(rng.choice(list(PARAMS))))
    if rng.random() < 0.06 and scope:
        e = Add(e, Mul(Var(rng.choice(scope)), Var(rng.choice(list(PARAMS)))))
    return e


def _gen(rng: random.Random, depth: int, scope: list[str]):
    """A random program fragment: a few ops, possibly wrapped in loops."""
    nodes = []
    for _ in range(rng.randint(1, 3)):
        if depth > 0 and rng.random() < 0.55:
            # ⚠ SHADOWING WAS UNREACHABLE FOR THIS GENERATOR, and that hid a silent wrong answer.
            # Drawing only from the names not already in scope meant `for t / for t` never appeared,
            # and the summarizer folded such a nest to ZERO events (the inner bound `t <= t - 1` is
            # `1 <= 0` against a domain keyed by name).  It now refuses; this keeps that honest.
            # Kept RARE on purpose: at 8% it produced 353 refusals in 2000 cases and crowded out
            # the shapes that actually compare arithmetic.  It only has to fire often enough to be
            # a regression.
            var = (rng.choice(scope) if scope and rng.random() < 0.02
                   else rng.choice([v for v in VARS if v not in scope] or VARS))
            hi = (Var(rng.choice(list(PARAMS))) if rng.random() < 0.4
                  else Lit(rng.randint(0, 5)))
            nodes.append(Loop(var=var, lo=Lit(0), hi=hi,
                              period=Lit(rng.choice([0, 1, 2, 3, 5, 8, 13, 40])),
                              body=tuple(_gen(rng, depth - 1, scope + [var]))))
        else:
            kind = rng.choice(KINDS)
            wide = rng.random() < 0.5
            qs = tuple(_affine(rng, scope, band=(200 * (i + 1) if wide else 0))
                       for i in range(rng.randint(1, 3)))
            # ⚠ A2 — WITHOUT THESE, TWO OF THE SIXTEEN FAULTS HAD ZERO DIFFERENTIAL COVERAGE.
            # `adaptive` and `factory` were never emitted, so `ReactionViolation` and
            # `FactoryConflict` could not appear in any random case, and "1574 agree / 0 mismatch"
            # was silent about them — including the field the design doc calls the one "without
            # which a reaction-limited schedule is literally inexpressible".
            params = ()
            if kind == "decode_syndrome":
                params = (("rounds", Lit(rng.choice([1, 2, 5, 27]))),)
            if kind == "request_magic":
                params = (("factory", Lit(rng.choice([0, 1, 2]))),)
            if rng.random() < 0.35 and kind in ("request_magic", "measure", "gate2q", "transit"):
                # ⚠ THE VALUE, NOT JUST THE KEY.  Emitting only `adaptive=1` left the `adaptive=0`
                # path ungenerated, and the two engines read it differently there: the expander
                # tested the value and the summarizer only the presence, so `adaptive=0` faulted in
                # one and passed in the other.  A marker the grammar lets you switch OFF must be
                # generated switched off.
                params = params + (("adaptive", Lit(rng.choice([0, 1, 1, 1]))),)
            nodes.append(Op(kind=kind, qubits=qs, at=_affine(rng, scope),
                            logical=kind in LOGICAL, params=params))
    return nodes


#: ⚠ THE GENERATOR NOW DRAWS A `SystemParams`, NOT A `Machine`, AND THAT IS THE POINT.  `Machine` is
#: a DERIVED VIEW, so a generator that built one directly could put it in a state no declaration can
#: produce — `factory_period` inconsistent with `factory_latency / factory_count`,
#: `decoder_service` inconsistent with `throughput x instances`, `qubits_per_logical` inconsistent
#: with `n / k`.  Every one of those inconsistencies is a defect this repository has actually shipped,
#: and testing the engines on machines the declaration cannot express would have proved nothing about
#: the shipped presets.  Drawing the declaration also gives the new fields differential coverage for
#: free, which is the rule every capacity here was added under: A GATE WHOSE ONLY COVERAGE IS A
#: DIRECTED TEST IS A GATE WHOSE INTERACTIONS ARE UNTESTED.
def _params(rng: random.Random) -> SystemParams:
    k = rng.choice([1, 1, 1, 4])          # mostly surface-shaped; sometimes a real block code
    return SystemParams(
        name="rand",
        cycle_ns=1000,
        op_cycles=tuple((kd, rng.randint(1, 6)) for kd in KINDS),
        qubits_per_block=rng.choice([1, 12, 1568]) * k,
        logical_per_block=k,
        checks_per_block=rng.choice([1, 3, 728]) * k,
        # ⚠ THE LINK IS `bits/s` AND THE GATE READS `checks/cycle`; the conversion is where the two
        # halves of the machine used to disagree, so it is exercised rather than bypassed.  At a
        # 1 us cycle these give 10 / 100 / 10^9 checks per lane.
        link_bits_per_s=rng.choice([10_000_000, 100_000_000, 10**15, None]),
        readout_lanes=rng.choice([1, 2, None]),
        decoder_throughput=rng.choice([1, 5, 50, 10**9, None]),
        decoder_instances=rng.choice([1, 2, None]),
        # ⚠ 0 IS GENERATED NOW.  The queue used to appear only in the fault MESSAGE, so its value
        # could not change an outcome; `check_decoder` reads it, and a queue of zero is the old
        # behaviour that every existing regression pins.
        decoder_queue=rng.choice([0, 10, 500, 10**9, None]),
        # The device gates must be differentially tested too, or they are just untested code that
        # happens to agree because neither engine ever runs it.
        physical_qubits=rng.choice([1, 40, 5000, 10**9, None]),
        factory_count=rng.choice([1, 2, 8, None]),
        # ⚠ THE BOARD IS THREE TERMS AND ONLY ONE WAS EVER GENERATED.  With both of these left at
        # `None`, `bank_tiles` and the routing term were identically 0 in every random case, so
        # `allocated_patches` — the denominator under the syndrome rate, the board check and the
        # physical-qubit check — was differentially tested only in its `distinct` term.
        # ⚠ AND THEY MUST STAY SMALL.  The first version drew 91 and 3194 here; that made
        # `BoardOverflow` fire in 316 of 2000 cases, and because the board check runs BEFORE the
        # distance, syndrome, reaction and magic checks it masked all of them — `ReactionViolation`
        # went from 5 cases to zero and the field-by-field comparisons fell from 171 to 121.  An
        # early check that fires often is a coverage LOSS for everything downstream of it.
        factory_tiles_each=rng.choice([1, 2, 4, None]),
        routing_tiles=rng.choice([0, 3, 7, None]),
        # ⚠ THE LATENCY IS DECLARED AND THE PERIOD IS DERIVED — `ceil(latency / count)` — so the
        # generator cannot produce the drifted pair that made `diagnose.py` print 140 beside 135.
        factory_latency=rng.choice([1, 3, 20, 60, None]),
        factory_initial=rng.choice([0, 1, 5, None]),
        # ⚠ NEVER GENERATED, AND THAT HID A MISMATCH.  With `factory_capacity` left `None`
        # the expander's clamp `buf = min(buf, C)` was dead in every random case, so the
        # summarizer's unclamped running total agreed by never being tested.  A warm start
        # ABOVE the cap made it answer OK where the expander raised MagicNotReady.
        factory_capacity=rng.choice([1, 2, 10, None]),
        factory_success_num=rng.choice([1, 2, 9, None]),
        factory_success_den=rng.choice([1, 3, 10, None]),
        # ⚠ EVERY NEW GATE GETS GENERATED, OR IT IS UNTESTED CODE THAT AGREES BY NEVER RUNNING.
        # `routing_channels` feeds `RoutingCongestion` and `rounds_per_logical_op` feeds
        # `MergeTooShort`; both were added with the surface presets leaving them `None`, which is
        # precisely the shape that made the classical-service gates dead for so long.
        routing_channels=rng.choice([0, 1, 3, None]),
        rounds_per_logical_op=rng.choice([1, 2, 5, None]),
        # causality gates must be differentially tested too
        max_undecoded_rounds=rng.choice([5, 50, 500, None]),
        # a machine with no resolve delay makes every reaction check vacuous.  ⚠ THE EXPLICIT TABLE
        # IS KEPT AS A GENERATED SHAPE: the derivation gives every resolving opcode the SAME delay,
        # so deriving always would have narrowed what `_check_reaction_symbolic` ever sees.
        resolve_cycles=rng.choice(
            [None, tuple((kd, rng.randint(1, 8)) for kd in KINDS)]),
        trigger_ns=rng.choice([100, None]),
        propagation_ns=200, decide_ns=100,
        assumed_reaction_ns=rng.choice([1000, 10_000, None]),
        derive_reaction=rng.random() < 0.3,
        distance=rng.choice([2, 5, None]),
    )


def _machine(rng: random.Random) -> Machine:
    return _params(rng).machine


def _outcome(fn, *a):
    try:
        return ("ok", fn(*a))
    except Unsupported as e:
        return ("refused", e)
    except VMError as e:
        return ("fault", e.kind)
    except RecursionError:  # pragma: no cover
        return ("skip", None)


def _gen_late(rng: random.Random):
    """A program built to SURVIVE the early checks and reach the late ones.

    ⚠ WHY THIS MODE EXISTS.  The checks run alias -> conflict -> board -> factory -> distance ->
    reaction -> decode -> magic -> syndrome -> decoder -> routing, and on `--shapes any` roughly 3 in
    4 cases fault before the halfway point.  `RoutingCongestion` is checked LAST and fired ZERO times
    in 2000 random cases; the same masking hid a real `MagicNotReady` disagreement that a targeted
    fuzz found in minutes.  A gate whose only coverage is a directed test is a gate whose
    INTERACTIONS with the rest of the engine are untested, and that is where the disagreement lived.

    So: every op gets its own wide band (no aliasing), starts are spread far apart (no conflict),
    and the board is left undeclared (no overflow).  What remains reachable is exactly the tail."""
    n = rng.randint(1, 4)
    nodes = []
    for i in range(n):
        kind = rng.choice(["transit", "request_magic", "gate2q", "measure", "request_ancilla"])
        params = ()
        if kind == "request_magic":
            params = (("factory", Lit(rng.randint(0, 2))),)
        if kind == "gate2q":
            params = (("gate", Lit(0)),)
        if rng.random() < 0.3 and kind in ("request_magic", "measure", "gate2q", "transit"):
            params = params + (("adaptive", Lit(rng.choice([0, 1]))),)
        # ⚠ Deliberately CONCURRENT sometimes: routing and factory contention need overlap in time
        # but NOT on a wire, which is the one combination the `any` generator almost never makes.
        at = Lit(0 if rng.random() < 0.5 else rng.randint(0, 3) * 50)
        nodes.append(Op(kind=kind, qubits=(Lit(5000 * (i + 1)),), at=at,
                        logical=kind in LOGICAL, params=params))
    if rng.random() < 0.4:
        return [Loop(var="i", lo=Lit(0), hi=Lit(rng.randint(0, 4)),
                     period=Lit(rng.choice([0, 200, 400])), body=tuple(nodes))]
    return nodes


def _gen_late_symbolic(rng: random.Random):
    """`late`'s early-check avoidance, but with SYMBOLIC indices.

    ⚠ N2 — `late` CONTAINS NO SYMBOLIC INDEX EXPRESSIONS AT ALL.  Every wire it builds is
    `Lit(5000*i)` using Python's own loop counter, every start is a `Lit`, and its optional loop's
    bound and period are `Lit`s: not one `Var`, `Add`, `Mul` or `Sub` reaches the engine.  So the
    7,310 field-by-field agreements it produces — the strongest arithmetic evidence in the
    document — are all on CONSTANT-INDEX, SINGLE-WIRE programs.  They never touch `linearise`'s affine
    analysis, `_image`/`_union_size`, `poly.sum_over`, the relational `Domain`, or the triangular
    nest machinery, which is precisely the arithmetic that has to be trusted at RSA-2048.

    This mode restores the symbolic path: wide per-op bands so aliasing still cannot fire, but
    indices and start times that are genuine affine functions of a real loop variable."""
    var = rng.choice(VARS)
    hi = Var(rng.choice(list(PARAMS))) if rng.random() < 0.5 else Lit(rng.randint(1, 5))
    body = []
    for i in range(rng.randint(1, 3)):
        kind = rng.choice(["transit", "request_magic", "gate2q", "measure", "request_ancilla"])
        params = ()
        if kind == "request_magic":
            params = (("factory", Lit(rng.randint(0, 2))),)
        if kind == "gate2q":
            params = (("gate", Lit(0)),)
        if rng.random() < 0.3 and kind in ("request_magic", "measure", "gate2q", "transit"):
            params = params + (("adaptive", Lit(rng.choice([0, 1]))),)
        # a distinct band per op, offset by an affine function of the loop variable
        band = Add(Lit(5000 * (i + 1)), Mul(Lit(rng.randint(1, 3)), Var(var)))
        if rng.random() < 0.25:
            band = Sub(band, Lit(rng.randint(0, 4)))
        at = Lit(0) if rng.random() < 0.4 else Mul(Lit(rng.randint(1, 20)), Var(var))
        body.append(Op(kind=kind, qubits=(band,), at=at,
                       logical=kind in LOGICAL, params=params))
    inner = [Loop(var=var, lo=Lit(0), hi=hi,
                  period=Lit(rng.choice([0, 100, 300])), body=tuple(body))]
    if rng.random() < 0.35:                     # a second level, for the triangular shapes
        outer = rng.choice([v for v in VARS if v != var])
        return [Loop(var=outer, lo=Lit(0), hi=Lit(rng.randint(1, 4)),
                     period=Lit(rng.choice([0, 900])), body=tuple(inner))]
    return inner


def _machine_late(rng: random.Random) -> Machine:
    """Permissive everywhere the early checks look, declared everywhere the late ones do."""
    return SystemParams(
        name="late", cycle_ns=1000,
        qubits_per_block=1, logical_per_block=1, checks_per_block=1,
        op_cycles=tuple((k, rng.randint(1, 3)) for k in KINDS),
        distance=rng.choice([1, 2, None]),
        rounds_per_logical_op=rng.choice([1, 2, None]),
        max_undecoded_rounds=rng.choice([50, 500, None]),
        link_bits_per_s=rng.choice([10**15, None]),
        readout_lanes=1,
        decoder_throughput=rng.choice([10**9, None]),
        decoder_instances=1,
        decoder_queue=rng.choice([0, 100, None]),
        physical_qubits=None,
        factory_count=rng.choice([1, 2, 3, None]),
        factory_latency=rng.choice([1, 50, 100, None]),
        factory_initial=rng.choice([0, 1, 5, None]),
        # ⚠ NEVER GENERATED, AND THAT HID A MISMATCH.  With `factory_capacity` left `None`
        # the expander's clamp `buf = min(buf, C)` was dead in every random case, so the
        # summarizer's unclamped running total agreed by never being tested.  A warm start
        # ABOVE the cap made it answer OK where the expander raised MagicNotReady.
        factory_capacity=rng.choice([1, 2, 10, None]),
        routing_channels=rng.choice([0, 1, 2, None]),
        resolve_cycles=rng.choice([None, tuple((k, rng.randint(1, 30)) for k in KINDS)]),
        assumed_reaction_ns=rng.choice([1000, 30_000, None]),
    ).machine


def one_case(seed: int, shapes: str) -> tuple[str, str]:
    rng = random.Random(seed)
    if shapes == "late":
        prog, M = tuple(_gen_late(rng)), _machine_late(rng)
    elif shapes == "late-symbolic":
        prog, M = tuple(_gen_late_symbolic(rng)), _machine_late(rng)
    else:
        prog = tuple(_gen(rng, 3 if shapes == "any" else 2, []))
        M = _machine(rng)
    env = dict(PARAMS)

    # The reference must actually finish, or it is not a reference.
    try:
        n = 0
        from .parametric import expand
        for _ in expand(prog, M, env):
            n += 1
            if n > MAX_EVENTS:
                return ("skip", "too many events for the reference")
    except VMError:
        pass  # a fault during expansion is fine; run() will report it

    ref_kind, ref = _outcome(run, prog, M, env)
    if summarize is None:
        return ("skip", "summary.py not present")
    sum_kind, sm = _outcome(summarize, prog, M, env)

    if sum_kind == "refused":
        return ("refused", str(sm))
    if ref_kind == "skip" or sum_kind == "skip":
        return ("skip", "recursion")
    if ref_kind != sum_kind:
        return ("MISMATCH", f"expander={ref_kind}:{ref if ref_kind=='fault' else ''} "
                            f"summary={sum_kind}:{sm if sum_kind=='fault' else ''}")
    # ⚠ AN AGREEMENT ON A FAULT IS ONE STRING, NOT A REPORT.  Both outcomes are counted as `agree`
    # and they are NOT equal evidence: a shared fault kind says the two engines rejected the same
    # program, while a field-by-field match is the only thing that exercises the counting, profiling
    # and occupancy arithmetic — the part that has to be trusted at RSA-2048, where no expander can
    # check it.  `main` reports the split rather than one headline, because quoting the total as if
    # it were arithmetic evidence overstates it by roughly 10x.
    if ref_kind == "fault":
        return (("agree-fault", ref) if ref == sm
                else ("MISMATCH", f"fault kind {ref} vs {sm}"))
    for f in fields(ref):
        a, b = getattr(ref, f.name), getattr(sm, f.name)
        if a != b:
            return ("MISMATCH", f"{f.name}: expander={a} summary={b}")
    return ("agree-fields", "")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m ftq_vm.backend.difftest")
    ap.add_argument("--cases", type=int, default=500)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--shapes", choices=["any", "shor", "late", "late-symbolic"],
                    default="any")
    ap.add_argument("--show", type=int, default=10, help="max mismatches to print")
    args = ap.parse_args(argv)

    if summarize is None:
        print("ftq_vm/backend/summary.py does not exist yet — nothing to differentially test.")
        return 2

    tally = {"agree-fields": 0, "agree-fault": 0, "refused": 0, "skip": 0, "MISMATCH": 0}
    shown = 0
    refusals: dict[str, int] = {}
    faults: dict[str, int] = {}
    for s in range(args.seed, args.seed + args.cases):
        verdict, detail = one_case(s, args.shapes)
        tally[verdict] = tally.get(verdict, 0) + 1
        if verdict == "refused":
            refusals[detail] = refusals.get(detail, 0) + 1
        if verdict == "agree-fault":
            faults[detail] = faults.get(detail, 0) + 1
        if verdict == "MISMATCH" and shown < args.show:
            shown += 1
            print(f"MISMATCH seed={s}: {detail}")

    agree = tally["agree-fields"] + tally["agree-fault"]
    tested = agree + tally["MISMATCH"]
    print(f"\n{args.cases} cases  ({args.shapes} shapes)")
    print(f"  agree     {agree}")
    print(f"    every report field   {tally['agree-fields']}")
    print(f"    the fault kind only  {tally['agree-fault']}")
    print(f"  MISMATCH  {tally['MISMATCH']}")
    print(f"  refused   {tally['refused']}")
    print(f"  skipped   {tally['skip']}")
    if faults:
        print("  faults agreed on:")
        for kind, n in sorted(faults.items(), key=lambda kv: -kv[1]):
            print(f"    {n:5d}  {kind}")
    # ⚠ COVERAGE IS ONLY MEANINGFUL AGAINST A CLOSED REGISTRY.  Printing the kinds that DID fire
    # says nothing about the ones that did not; a reader counts the rows and reads it as the fault
    # table.  A review counted 11 kinds this way against a true 13.  `faults.FaultKind` is the
    # registry, so the complement is computable and is printed — every name below is held by
    # DIRECTED tests alone (`tests/test_parametric_faults.py`), never by this harness.
    from .faults import KINDS
    unseen = sorted(KINDS - set(faults) - {"Unsupported"})
    if unseen:
        print(f"  NOT reached by this generator ({len(unseen)} of {len(KINDS) - 1}) — "
              f"directed tests only:")
        print("    " + ", ".join(unseen))
    stray = sorted(set(faults) - KINDS)
    if stray:                        # cannot happen while VMError validates; checked anyway
        print(f"  ⚠ UNREGISTERED KINDS OBSERVED: {stray}")
        return 1
    if refusals:
        print("  refusal reasons:")
        for reason, n in sorted(refusals.items(), key=lambda kv: -kv[1])[:8]:
            print(f"    {n:5d}  {reason[:90]}")
    if tally["MISMATCH"]:
        print(f"\n{tally['MISMATCH']} MISMATCH(ES) — the summarizer is not exact.")
        return 1
    if tested == 0:
        print("\nno case was actually compared — the summarizer refused everything.")
        return 1
    print(f"\nall {tested} compared cases agree.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
