"""The fault vocabulary, as a closed set.

WHY THIS EXISTS
---------------
`VMError(kind: str, detail: str)` took its kind as a free string with no registry.  Three
consequences, all of which bit:

  * **A typo in a new `raise` was undetectable.**  Fault-kind equality is `difftest`'s PRIMARY
    assertion — when both engines fault, the comparison is `e.kind == e.kind` and nothing else.
    A misspelled kind in one engine makes every such case a MISMATCH; a kind misspelled the SAME
    way in both makes it silently agree on a fault neither documents.
  * **"Which kinds exist" could only be answered by grep**, and a multiline `raise` defeats the
    obvious regex.  A review's count of the fault table came out at 11 kinds against a true 13,
    and the design document simultaneously listed a DELETED kind (`FactoryStarved`) and omitted
    three live ones (`ScheduleMismatch`, `FactoryOutOfRange`, `BadProgram`).
  * **Coverage histograms could not be checked for completeness**, because there was nothing to
    check them against.

⚠ THIS IS A REGISTRY, NOT A HIERARCHY.  The kinds are deliberately flat strings so that
`e.kind == "MergeTooShort"` keeps working everywhere it already appears — in `difftest`'s
comparison, in the tests' assertions, and in the `RUNTIME FAULT <kind>` line the CLI prints.
`FaultKind` is a `str` subclass for exactly that reason: nothing downstream has to change.

⚠ DELETING A KIND IS A REAL EVENT, so deleted ones are recorded rather than removed.  `FactoryStarved`
became unreachable when `FactoryOutOfRange` was added — membership plus no-double-booking imply
concurrency ≤ bank size — and a check that cannot fire is a claim, not a check.  Keeping the name
here, in `RETIRED`, is what stops it drifting back into a document.
"""

from __future__ import annotations

from enum import Enum


class FaultKind(str, Enum):
    """Every fault the VM can raise.  `str` subclass: compares equal to its own spelling."""

    # ── ownership and space ──────────────────────────────────────────────────
    ALIASED_SITES = "AliasedSites"
    RESOURCE_CONFLICT = "ResourceConflict"
    BOARD_OVERFLOW = "BoardOverflow"
    ZERO_DURATION = "ZeroDuration"

    # ── classical service and routing ────────────────────────────────────────
    SYNDROME_OVERFLOW = "SyndromeOverflow"
    DECODER_OVERFLOW = "DecoderOverflow"
    ROUTING_CONGESTION = "RoutingCongestion"
    #: ⚠ A joint operation whose operands were never brought together.  `RoutingCongestion` caps how
    #: many corridors are open AT ONCE and never makes a gate wait; this is the LATENCY half — the
    #: gate is a fault until a `route` on exactly that operand group has completed.  Mechanism-free
    #: by construction: transport on atoms/ions, an absorbed SWAP network on superconducting.
    NOT_COLOCATED = "NotColocated"
    #: ⚠ A qubit used before it was made fresh.  QEC RECYCLES ancilla — a measure destroys the
    #: state and the next round needs it reset and repositioned — so allocation is a repeated cost,
    #: not a prologue.  Its predecessor `request_ancilla` cost 1 cycle, was emitted by nothing and
    #: enforced nothing.
    NOT_ALLOCATED = "NotAllocated"

    # ── data causality ───────────────────────────────────────────────────────
    DECODE_OF_NOTHING = "DecodeOfNothing"
    ROUNDS_MISMATCH = "RoundsMismatch"
    DECODE_OVERDUE = "DecodeOverdue"
    #: ⚠ The DECLARED syndrome is not what the declared code has generators for.  The program says
    #: how many records it extracts (`-> [s[b:n]]`); this fires when that count is not a complete
    #: extraction for the code.  Its predecessor `DecodePayloadOverrun` was RETIRED: it compared a
    #: volume RECONSTRUCTED from `checks_per_round` against a reaction constant, so it checked the
    #: model against itself and was invariant to what the listing actually transmits.
    EXTRACTION_INCOMPLETE = "ExtractionIncomplete"
    MERGE_TOO_SHORT = "MergeTooShort"
    REACTION_VIOLATION = "ReactionViolation"

    # ── magic-state provenance ───────────────────────────────────────────────
    MAGIC_NOT_READY = "MagicNotReady"
    FACTORY_CONFLICT = "FactoryConflict"
    FACTORY_OUT_OF_RANGE = "FactoryOutOfRange"

    # ── provenance of the listing itself ─────────────────────────────────────
    SCHEDULE_MISMATCH = "ScheduleMismatch"

    # ── front end ────────────────────────────────────────────────────────────
    PARSE_ERROR = "ParseError"
    BAD_MACHINE = "BadMachine"
    BAD_PROGRAM = "BadProgram"
    UNBOUND_PARAMETER = "UnboundParameter"

    # ── the summarizer's refusal.  Not a defect in the program. ──────────────
    UNSUPPORTED = "Unsupported"


#: Kinds that once existed and were DELETED, with why.  Kept so the name cannot quietly return to a
#: document as if it were still a check.
RETIRED = {
    "DecodePayloadOverrun":
        "compared a decode volume RECONSTRUCTED as rounds x patches x checks_per_round against a "
        "reaction-model constant. Both sides came from the machine, so it checked the model against "
        "itself: the figure was invariant to what the program actually transmits, which is the "
        "defect it was written to catch. Replaced by ExtractionIncomplete, which reads the record "
        "bands the listing DECLARES",
    "FactoryStarved":
        "unreachable once FactoryOutOfRange existed: every request_magic carries a factory= "
        "operand, an index outside [0, F) faults, and two concurrent requests on one index fault, "
        "so concurrent requests carry distinct indices from a set of size F and cannot exceed F",
}

#: Every valid spelling, for membership tests.
KINDS = frozenset(k.value for k in FaultKind)


def check_kind(kind: str) -> str:
    """Raise if `kind` is not a registered fault.  Called from `VMError.__init__`.

    ⚠ An unregistered kind is a PROGRAMMING error, not a resource fault, so this raises `ValueError`
    rather than a `VMError` — a VM fault about the VM's own vocabulary would be caught by the very
    handlers that are supposed to report it."""
    if kind in KINDS:
        return kind
    hint = ""
    if kind in RETIRED:
        hint = f"  It was RETIRED: {RETIRED[kind]}."
    raise ValueError(
        f"{kind!r} is not a registered fault kind. Add it to `FaultKind` in ftq_vm/backend/faults.py "
        f"and to the fault table in docs/design/SYSTEM_LAYER_DESIGN.md §2.3, or fix the spelling.{hint}")
