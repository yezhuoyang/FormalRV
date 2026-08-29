"""Data flow: syndrome records, decode obligations, and magic-state provenance.

WHY THIS EXISTS
---------------
The VM modelled space, time and ownership, and NOTHING about where data comes from.  Operands were
qubit indices; never values, never measurement records.  So every one of these was accepted:

    decode_syndrome with no measurement anywhere in the program
    a decode scheduled BEFORE the measurement it would decode
    decode_syndrome rounds=999 after a 27-round merge
    a decode of a qubit that was never measured
    1000 merges, never decoded at all
    a d=27 machine running 1-cycle lattice-surgery merges

All six are now faults.  Each was exhibited by running the VM before the fix, which is the only
evidence that a check is doing anything.

THE MODEL
---------
A surface-code patch emits one round of syndrome per cycle for as long as an operation holds it.
That syndrome has to be collected and decoded, or the patch's state is not protected — so:

  * every cycle an op holds a qubit adds one ROUND to that qubit's undecoded backlog;
  * `decode_syndrome rounds=r` on a set of qubits retires exactly `r` rounds from each of them, and
    `r` MUST equal what has actually accumulated;
  * retiring zero rounds is a fault: a decode that decodes nothing is a decode of nothing;
  * letting the backlog exceed `max_undecoded_rounds` is a fault: the data went stale.

⚠ SELF-DECODING OPERATIONS, AND WHY — the reason stated here used to be false.

It said `request_magic`'s duration is `d + 2 + reaction + magic wait` and therefore already contains
its own decode.  It does not: `_durations` returns `d + 2` (29 cycles at d = 27) and the reaction
lives in the SEPARATE `resolve_extra` field, as a delay before the OUTCOME is available, not as
occupancy.  That formula was deleted from `parametric.py` two refactors ago and survived here as the
justification for a modelling choice — which is worse than no justification, because it reads as a
derivation.

The true reason is narrower.  `PRODUCES_RECORD` is the set of operations that leave a
lattice-surgery measurement record needing a separate decode; `request_magic`, `request_ancilla`,
`gate1q` and `pauli_frame_update` are not in it, so they accumulate no backlog.  For `gate1q` and
`pauli_frame_update` that is a fact about the operation.  For `request_magic` it is a MODELLING
CHOICE and should be attacked as one: a magic-state injection does involve a measured merge, and we
model its reaction as a resolve delay rather than as a decode obligation.  If it should carry an
obligation instead, the Shor figures change — every shipped listing is `request_magic`, which is
exactly why this classification is load-bearing and why it is written at the top of the file.

⚠ AND IT IS INCONSISTENT WITH THE RATE MODEL, deliberately.  The backlog below charges only the
cycles an operation HOLDS a wire, while `parametric`'s syndrome rate charges every ALLOCATED patch
on the ground that a patch is measured every round whether or not an operation names it.  So
`DecodeOverdue` cannot fire on an idle patch, even as that same patch is counted in
`peak_syndrome_per_cycle`.  Reconciling them would mean charging idle patches a per-cycle decode
obligation, which no shipped listing would survive; the gap is stated rather than closed.

⚠ WHAT THIS IS NOT.  It is causality on SYNDROME, not on quantum values.  The VM still does not know
what a gate computes, and nothing here checks that a program is a correct factorisation.  It checks
that the classical control loop is being asked for something possible.
"""

from __future__ import annotations

from .parametric import (NEEDS_ALLOCATION, NEEDS_COLOCATION, VMError,
                         effective_factory_period, route_key)

#: Operations that leave a lattice-surgery measurement record needing a separate decode.
PRODUCES_RECORD = {"measure", "gate2q", "transit"}

#: Operations whose own duration already contains their reaction (collect + decode + decide),
#: so they retire their own syndrome and leave no obligation behind.
#: ⚠ `alloc_ancilla` JOINS THIS SET, for the same reason its predecessor did: during a reset
#: the qubit is being INITIALISED, not holding protected data, so the interval leaves no
#: decode obligation behind.  Without it a 30-cycle reset accumulated 30 undecoded rounds and
#: the following decode had to declare `rounds = reset + merge`, which would have made the
#: recycling loop pay a syndrome debt for the very operation that clears the qubit.
#: ⚠ `route` JOINS TOO, AND ITS ABSENCE MADE `NotColocated` UNREACHABLE ON ITS OWN PRESET.  A route
#: holds its operands for `base + per_qubit x n` cycles — 33 at d = 27 — and charging that as
#: undecoded backlog blew `max_undecoded_rounds = d = 27` before the colocation check could run: the
#: CORRECT program (allocate, route, act) faulted `DecodeOverdue` on stock `ge2021-d27-routed`, so
#: the check was exercisable only on a hand-neutered machine. Found by an adversarial sweep; the
#: `checker-clause-never-instantiated` pattern, one namespace over.
#:
#: The modelling reason is the same one that covers `alloc_ancilla`: during transport (or the SWAP
#: chain standing in for it) the patch is being MOVED, not sitting idle accumulating an independent
#: decode obligation that some later `decode_syndrome` must retire.
SELF_DECODING = {"request_magic", "request_ancilla", "alloc_ancilla", "route", "gate1q",
                 "pauli_frame_update"}

#: Operations that consume a magic state from the factory bank.
CONSUMES_MAGIC = {"request_magic"}


def check_distance_rounds(M, events) -> None:
    """A measured logical operation must run for the rounds ITS OWN GADGET requires.

    Below that, the outcome is not protected to the code's distance, so a program declaring a
    1-cycle merge on a machine whose gadget needs 27 rounds is claiming something the code does not
    provide.  Nothing checked this before; the VM accepted d=27 with 1-cycle merges.

    ⚠ THIS USED TO READ `M.distance` AND SO HARD-CODED LATTICE SURGERY AS A UNIVERSAL LAW.
    `r = d` is the SURFACE-CODE instance of the requirement, not the requirement: the general
    condition is `r = Θ(d)` and the constant belongs to the gadget.  Cain–Xu 2026 costs qLDPC code
    surgery at `τ_s ≈ 2·d_p/3` — 14 cycles at `d_p = 20` — so this check rejected that paper's own
    SHIPPED, COSTED architecture as unsound, not merely the speculative ~1-cycle variant it labels
    future work (Library/2603.28627/source/main.tex:238, :279, :489, :586, :766).  A VM that refuses
    a real published architecture is not being conservative, it is being wrong.

    It now reads `Machine.op_rounds`, which defaults to `distance` — so every surface preset behaves
    exactly as before, byte for byte, and a non-surface machine can declare its own gadget length."""
    rounds = M.op_rounds
    if rounds is None:
        return
    for e in events:
        if e.kind in PRODUCES_RECORD and (e.end - e.start) < rounds:
            raise VMError(
                "MergeTooShort",
                f"{e.kind} at cycle {e.start} lasts {e.end - e.start} cycles, but this machine's "
                f"logical operations need {rounds} rounds for an outcome to carry the code's "
                f"distance ({M.distance})")


def check_syndrome_flow(M, events) -> dict:
    """Round accounting per qubit, in time order.  Returns the peak undecoded backlog."""
    pending: dict = {}
    peak = 0
    ordered = sorted(events, key=lambda e: (e.start, e.end))
    for e in ordered:
        if e.kind == "decode_syndrome":
            declared = e.param("rounds")
            for q in e.qubits:
                have = pending.get(q, 0)
                if have == 0:
                    raise VMError(
                        "DecodeOfNothing",
                        f"decode_syndrome at cycle {e.start} names qubit {q}, which has no "
                        f"undecoded syndrome: either nothing has measured it, or the data it "
                        f"would decode has not been produced yet")
                if declared is not None and declared != have:
                    raise VMError(
                        "RoundsMismatch",
                        f"decode_syndrome at cycle {e.start} declares rounds={declared} for "
                        f"qubit {q}, but {have} rounds have accumulated since its last decode")
                pending[q] = 0
            continue
        if e.kind in SELF_DECODING:
            continue                      # its duration already contains its own reaction
        for q in e.qubits:
            pending[q] = pending.get(q, 0) + (e.end - e.start)
            peak = max(peak, pending[q])
            if M.max_undecoded_rounds is not None and pending[q] > M.max_undecoded_rounds:
                raise VMError(
                    "DecodeOverdue",
                    f"qubit {q} has {pending[q]} undecoded rounds at cycle {e.end}, over the "
                    f"limit of {M.max_undecoded_rounds}: syndrome is being produced faster than "
                    f"it is decoded, so the patch is unprotected")
    left = {q: n for q, n in pending.items() if n}
    if left and M.max_undecoded_rounds is not None:
        q, n = max(left.items(), key=lambda kv: kv[1])
        raise VMError(
            "DecodeOverdue",
            f"the program ends with undecoded syndrome on {len(left)} qubit(s) "
            f"(worst: qubit {q}, {n} rounds): every merge must be decoded")
    return {"peak_undecoded_rounds": peak}


def check_allocation(M, events) -> dict:
    """⚠ AN ANCILLA MUST BE MADE FRESH BEFORE IT IS USED, AND MAKING IT FRESH TAKES TIME.

    QEC does not provision ancilla once; it RECYCLES them. A syndrome round measures an ancilla,
    which destroys its state, and the next round needs it reset and back in position. Modelling that
    as free is a large, silent under-charge, because it happens once per check per round — more
    often than anything else in the machine.

    The rule, stated once:

      * `alloc_ancilla [q...]` makes those qubits FRESH, `alloc_latency_base + per_qubit x n` cycles
        after it starts;
      * an operation that physically touches a qubit (`NEEDS_ALLOCATION`) requires it to be fresh;
      * an op DESTROYS the wires it names in `consumes [...]`, which are stale afterwards and must
        be re-allocated before reuse.

    That last clause is the recycling loop, and it is why allocation is a repeated cost rather than
    a prologue. A schedule that measures an ancilla and reuses it without a reset is rejected.

    ⚠ WHICH OPERAND DIES IS A PROPERTY OF THE PROGRAM, NOT OF THE OPCODE.  A lattice-surgery merge
    consumes its ANCILLA and leaves its DATA patches intact; `measure` does both at once, so a rule
    keyed on the opcode must either destroy the data (forcing a correct schedule to re-prepare its
    own register mid-computation) or destroy nothing. The program names the wires it destroys.

    ⚠ AND IT IS SKIPPED WHEN THE MACHINE DECLARES NO ALLOCATION COST.  `None` = NOT DECLARED, the
    rule every capacity here follows: a machine that has not said what a reset costs is declining to
    model allocation, not claiming it is free."""
    if M.alloc_latency_base is None:
        return {}
    fresh: dict = {}                       # qubit -> cycle it became usable
    allocs = 0
    for e in sorted(events, key=lambda e: (e.start, e.end)):
        if e.kind == "alloc_ancilla":
            allocs += 1
            for q in e.qubits:
                fresh[q] = e.end
            continue
        if e.kind not in NEEDS_ALLOCATION:
            continue                       # classical bookkeeping touches no qubit
        for q in e.qubits:
            if q not in fresh:
                raise VMError(
                    "NotAllocated",
                    f"{e.kind} at cycle {e.start} uses qubit {q}, which has never been allocated. "
                    f"An ancilla must be reset and brought into position before it holds a state, "
                    f"and that costs "
                    f"{M.alloc_latency_base} + {M.alloc_latency_per_qubit}xn cycles on this "
                    f"machine; emit an `alloc_ancilla` naming it first")
        for q in e.consumes:
            # NAMED as destroyed => the next use needs a fresh allocation.  That is the recycling
            # cost this check exists to charge, and it is charged to the wires the program says
            # die — not to every operand of every merge.
            fresh.pop(q, None)
    return {"allocations": allocs}


def check_colocation(M, events) -> dict:
    """⚠ A JOINT OPERATION REQUIRES ITS OPERANDS TO HAVE BEEN BROUGHT TOGETHER, AND THAT COSTS TIME.

    The model, stated once: before a joint operation may act on a group of qubits, a `route` must
    have COMPLETED on exactly that group, and neither operand may have been routed into a different
    group since.  The VM never learns why a route takes as long as it does.

      * neutral atoms / trapped ions — physical transport (AOD rearrangement, QCCD shuttling);
      * superconducting — nothing moves, so the same latency absorbs the whole SWAP network that
        would be needed to make the operands adjacent.

    ⚠ WHY IT IS ONE MECHANISM-FREE SYSCALL AND NOT A TRANSPORT MODEL.  The instant a cost depends on
    HOW qubits are brought together it depends on WHERE they are, and a position-dependent cost
    cannot be lifted from a loop body to `R` trips — which is the only reason the summarizer prices
    RSA-2048 at all.  Abstracting to "a declared latency, then permission" keeps every per-operation
    cost position-independent, and therefore compositional.

    ⚠ WHAT THIS BUYS THAT `routing_channels` DID NOT.  `peak_routing` is a CONCURRENCY count: it
    caps how many corridors are open at once, and measured on the shipped listings it is 1 on 15 of
    16, so it can only reject a program that routes nothing simultaneously.  It never made a
    two-qubit gate WAIT.  This does: the gate is a fault until a route has completed.

    ⚠ A ROUTE LICENSES EVERY PAIR INSIDE ITS GROUP.  `route [A, B, C]` pays once to make A, B and C
    mutually operable, and any joint operation among them is then permitted — it would be perverse
    for the more expensive three-qubit call to license less than a two-qubit one.  The group's SIZE
    is charged where it belongs, in the route's own latency: `Machine.dur_of` makes a `route` cost
    `base + per_qubit x n`, declared per machine.

    ⚠ AND MEMBERSHIP IS PER QUBIT, NOT PER GROUP.  A later `route [A, D]` moves only A; B and C stay
    together, so `gate2q [B, C]` still works while `gate2q [A, B]` does not.  That is the whole
    reason this is a walk in time order and not a set membership test, and the reason the summarizer
    declines to lift it.

    ⚠ AND IT IS SKIPPED WHEN THE MACHINE DECLARES NO ROUTING LATENCY.  `None` means NOT DECLARED,
    the repository's rule for every capacity — a machine that has not said what routing costs is not
    thereby claiming it is free, and the check says nothing rather than inventing a number."""
    if M.routing_latency_base is None:
        return {}
    # `zone_of[q] = (zone key, cycle the group became mutually operable)`.  Membership, not the key,
    # is what is tracked: a later route naming `q` moves ONLY `q` into the new zone.
    zone_of: dict = {}
    peak_wait = 0
    for e in sorted(events, key=lambda e: (e.start, e.end)):
        if e.kind == "route":
            key = route_key(e.qubits)
            for q in e.qubits:
                zone_of[q] = (key, e.end)
            continue
        if e.kind not in NEEDS_COLOCATION or len(e.qubits) < 2:
            continue
        seen = [zone_of.get(q) for q in e.qubits]
        if any(z is None for z in seen) or len({z[0] for z in seen}) != 1:
            missing = [q for q, z in zip(e.qubits, seen) if z is None]
            raise VMError(
                "NotColocated",
                f"{e.kind} at cycle {e.start} acts jointly on {sorted(e.qubits)}, but "
                + (f"{sorted(missing)} " + ("has" if len(missing) == 1 else "have")
                   + " never been routed"
                   if missing else
                   "they are not all in the same routing zone — a later `route` moved one of them "
                   "away from the others")
                + ". A joint operation on arbitrary qubits is free on no hardware: on atoms or ions "
                  "they must be transported, and on superconducting hardware a SWAP network must "
                  "make them adjacent. Emit a `route` covering all of them first")
        ready = max(z[1] for z in seen)
        peak_wait = max(peak_wait, e.start - ready)
    return {"peak_colocation_slack": peak_wait}


def check_magic_supply(M, events) -> dict:
    """A magic state must have been PRODUCED before it can be consumed.

    The bank runs continuously — that is the point of declaring a period rather than folding the
    latency into the consumer's duration.  By time `t` it has delivered
    `initial + floor(t / period)` states, capped by the buffer depth; a `request_magic` that finds
    the buffer empty is a fault, not a wait.

    ⚠ Distillation is PROBABILISTIC and this model is deterministic — `period` is the MEAN
    delivery interval.  The repo's older engine modelled retries explicitly
    (`ftq_vm/backend/factory.py`); the parametric engine dropped that, and this does not restore it.
    A deterministic bank is optimistic, and saying so is the point of this paragraph."""
    P = effective_factory_period(M)
    if P is None:
        return {}
    B = M.factory_initial or 0
    C = M.factory_capacity
    consumers = sorted((e for e in events if e.kind in CONSUMES_MAGIC),
                       key=lambda e: e.start)
    buf = B
    last_t = 0
    low = B
    for e in consumers:
        produced = (e.start // P) - (last_t // P) if P else 0
        buf += produced
        if C is not None:
            buf = min(buf, C)
        last_t = e.start
        if buf <= 0:
            raise VMError(
                "MagicNotReady",
                f"request_magic at cycle {e.start} finds the factory buffer empty: the bank "
                f"delivers one state every {P} cycles from an initial {B}, and consumption has "
                f"outrun it")
        buf -= 1
        low = min(low, buf)
    return {"min_magic_buffer": low}


def check_reaction(M, events) -> dict:
    """⚠ THE REACTION MUST BIND SOMEWHERE, OR SHORTENING THE HOLD IS JUST PERMISSIVENESS.

    An op marked `adaptive` chooses its measurement basis from a previous outcome on one of its
    wires, so it cannot start until that outcome has RESOLVED — `end + reaction`, not `end`.  This
    is GE2021's reaction limit (main.tex:1818) made checkable rather than assumed, and it is the
    obligation that pays for a hold shorter than hold+reaction.

    An op NOT marked adaptive is Pauli-frame corrected: its predecessor's outcome is folded into
    the classical frame (G25 L1515) and it waits only for the wire."""
    last_resolve: dict = {}
    worst = 0
    for e in sorted(events, key=lambda e: (e.start, e.end)):
        if e.param("adaptive"):
            need = max((last_resolve.get(q, 0) for q in e.qubits), default=0)
            if e.start < need:
                raise VMError(
                    "ReactionViolation",
                    f"{e.kind} at cycle {e.start} chooses its basis from an outcome that does not "
                    f"resolve until cycle {need}: the control system cannot have decided yet")
            worst = max(worst, need)
        for q in e.qubits:
            last_resolve[q] = max(last_resolve.get(q, 0), e.resolved)
    return {"reaction_frontier": worst}


def check(M, events) -> dict:
    """All causality checks, in a fixed order so both engines can agree."""
    check_distance_rounds(M, events)
    out = check_reaction(M, events)
    out.update(check_syndrome_flow(M, events))
    out.update(check_allocation(M, events))
    out.update(check_colocation(M, events))
    out.update(check_magic_supply(M, events))
    return out
