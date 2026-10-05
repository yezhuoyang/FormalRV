#!/usr/bin/env python3
"""Layering guard for the QEC refactor (2026-06).

The QEC layer is the *demand side* of fault-tolerant Shor: a syntactic object
over infinitely many virtual qubits, with logical-cycle time only.  Hardware
mapping, wallclock time, and system calls live in FormalRV/System (the supply
side).  This script enforces the import discipline that keeps those layers
separate:

  R1. No file under FormalRV/QEC/ may directly import FormalRV.System.*
      (hardware/scheduling must not leak into the demand layer).
  R2. No file under FormalRV/QEC/ may import FormalRV.Shor.* or
      FormalRV.Audit.* (no upward imports from the algorithm/audit layers).
  R3. No file under FormalRV/Resource/ may import anything except
      FormalRV.Core.*, FormalRV.QEC.Circuit.* (circuit IRs), or other
      FormalRV.Resource.* modules (counters import only IRs, never gadget
      builders or proofs — see FormalRV/Resource/README.md).

Known residue (documented, NOT checked here): some QEC/LatticeSurgery files
import PPM contract modules that *transitively* reach FormalRV.System
(e.g. MagicInjectionSurgery -> PPM.CircuitToPPMToffoliMagic).  Direct imports
are the enforceable boundary; the transitive cleanup is tracked in
FormalRV/QEC/README.md.

WARN-ONLY rules (2026-07 spec-driven migration; printed, do NOT fail the build
until burned down and hardened by category — see docs/history/refactoring/REFACTOR_PLAN_SPEC_DRIVEN.md C1
and docs/reference/ARCHITECTURE.md §2):
  R4. No paper imports a DIFFERENT paper (Audit/<A> !-> Audit/<B>). Aggregators
      Gidney2025Core / Gidney2025Extensions normalize to the Gidney2025 paper.
  R5. No upward imports: FormalRV.Arithmetic.* !-> FormalRV.Shor.*/Audit.*;
      FormalRV.Core.* imports only FormalRV.Core.* (+ Mathlib).
  R6. No whole-library `import Mathlib` in production internals.
  R8. The frozen program layer (ShorLanguage / Shor.Program / Shor.Specification)
      imports no backend / proof / resource / paper / Public module. (No-op until
      those greenfield paths exist.)
  R9 is NOT an import rule: "do not edit a high-fan-in module" is enforced in CI
      as (changed-files ∩ allowlist), not here. See docs/reference/ARCHITECTURE.md §4.

HARD rules for the CONTRACT HIERARCHY (R10-R11; see FormalRV/Contract/README.md
"The layering", which is authoritative for the prose).

The hierarchy is a stratification by WHAT A MODULE MUST KNOW, and each tier is
named for its subject matter rather than numbered, because the name is the rule:

    OBLIGATION   knows nothing            what must be proved, as data
    TRANSFER     knows the obligations    lemmas relating obligations
    SYNTAX       knows one IR's syntax    properties of the emitted TERM
    SEMANTICS    knows one IR's action    an Interp, and what needs one
    TRANSLATION  knows two IRs            cross-IR bridges
    CERTIFICATE  knows a gadget           one gadget discharges one obligation
    COMPOSITION  knows the paper          capstones, witnesses, assembly

  R10. No UPWARD import inside the layered tree (FormalRV/Contract/** and
       FormalRV/Shor/ProgramAdapters/**). Every module is assigned a tier by
       TIER_PATTERNS below, and an edge u -> v must satisfy
       rank(tier(u)) >= rank(tier(v)).
  R11. The lower tiers are pure, on their DIRECT imports: OBLIGATION imports no
       FormalRV at all; TRANSFER imports only the obligations; SYNTAX imports
       only IR *syntax* and the proof gate, never a semantics module.

Why ">=" and not "strictly below": "a module may import only from strictly
below" is the design aspiration, but same-tier edges are legitimate and
unavoidable (QROM/Shipped/Lowering needs QROM/Shipped/Config; Adder/Functional
needs Adder/Anchor). Cycles are already impossible — Lean's own module system
rejects them. The invariant that actually carries the design, and the only one a
checker can enforce without lying, is that no edge points UP.

R10/R11 carry an explicit baseline: KNOWN_LEVEL_VIOLATIONS lists the edges that
are broken TODAY, each with its repair. A listed edge prints "[known]" and does
not fail; an UNLISTED violation fails the build; a listed edge that no longer
fires prints "[tighten]" so the baseline cannot silently over-permit. Same
discipline as scripts/checks/check_closure.py: a criterion the repo does not yet meet
is visible and monotone, not dropped.

Exit code 0 = clean of HARD (R1-R3, R10-R11) violations, 1 = hard violation.
WARN-ONLY rules never change the exit code; they print a "[warn]" block.
"""

import re
import sys
from fnmatch import fnmatch
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent.parent
IMPORT_RE = re.compile(r"^import\s+(FormalRV\.[A-Za-z0-9_.]+)", re.M)

RULES = [
    # (rule id, file glob, forbidden module prefixes, allowed exceptions)
    ("R1", "FormalRV/QEC/**/*.lean", ("FormalRV.System.", "FormalRV.System"), ()),
    ("R2", "FormalRV/QEC/**/*.lean", ("FormalRV.Shor.", "FormalRV.Audit."), ()),
]

# Only LEAF IR modules are importable by counters — NOT the compiler /
# semantics / count-theorem modules under QEC/Circuit/, which import gadget
# builders and proofs (the Resource charter forbids counters seeing those).
RESOURCE_ALLOWED_PREFIXES = (
    "FormalRV.Core.",
    "FormalRV.Resource.",
)
RESOURCE_ALLOWED_EXACT = {
    "FormalRV.QEC.Circuit.PhysCircuit",   # the QEC physical-circuit leaf IR
    "FormalRV.PPM.Syntax.Program",        # the PPM program leaf IR (zero imports)
    "FormalRV.PauliRotation.Syntax",      # the Pauli-rotation leaf IR (imports only the PPM leaf)
    # The SysCall leaf IR, in two pieces.  `SysCallCount` counts `List SysCall`,
    # so it must be able to NAME its subject — exactly the PhysCircuit case above.
    # Both are data/IR only: no gadget builders, no correctness proofs.
    #   Architecture : `SysCall`/`SysCallKind`/`Architecture` + Bool/Prop well-formedness
    #                  predicates + cited platform constants.  Its ONLY import is
    #                  FormalRV.Core.Basic, which R3 already allows via Core.* — so this
    #                  entry widens the counters' import closure by ZERO modules.
    #   CodedLayout  : declares `namespace FormalRV.System.Architecture` and extends the
    #                  same IR in place; supplies `syscall_acts_on`, the site map the SPACE
    #                  counters (`sitesTouched`/`qubitFootprint`) walk.  15 defs, 0 theorems.
    #                  Adds only FormalRV.Framework.L4_QECCode to the closure — a 51-line,
    #                  ZERO-import stub (`structure QECCode` + `f_code`), still IR/data.
    # NOT allowlisted (deliberately): FormalRV.System.Core.ScheduleCombinators — it is a
    # COMBINATOR module, not an IR, and it imports FormalRV.Resource.SysCallCount, so
    # allowing it would sanction a Resource -> System -> Resource round-trip.  The laws
    # that needed it were moved OUT of Resource/ to System/Core/SysCallCountLaws.lean.
    "FormalRV.System.Core.Architecture",
    "FormalRV.System.Core.CodedLayout",
}
# Examples.lean is deliberately off the default build path and demonstrates the
# (object, proof, count) triple, so it may import gadget-land.
RESOURCE_EXEMPT_FILES = {"Examples.lean"}

# ── WARN-ONLY rule support (R4-R8) ───────────────────────────────────────────
# The frozen program layer (R8) — greenfield paths, no-op until they exist.
FROZEN_LAYER_PREFIXES = (
    "FormalRV.ShorLanguage.",
    "FormalRV.Shor.Program.",
    "FormalRV.Shor.Specification.",
)
# R8 forbids the frozen layer from importing "backends, proofs, resource, papers, or Public/"
# (docs/history/refactoring/REFACTOR_PLAN_SPEC_DRIVEN.md:412, docs/reference/ARCHITECTURE.md §2).  Listing only Audit/Public/Resource
# implemented the "papers" clause and none of the others, so ~21 of ~30 real breaches were
# invisible -- e.g. Program/Equiv.lean -> 7x Arithmetic.Cuccaro.*, Program/SpecTransplant.lean ->
# Shor.VerifiedShor.*, Program/SemiClassicalWeld.lean -> QFT.SemiClassical.*.
#
# The frozen layer may import ONLY: itself, FormalRV.Core.* (the IRs it is a language over), and
# Mathlib.  Anything else is a backend, a proof or a paper.  Expressed as an ALLOWLIST rather
# than a blocklist, because a blocklist silently admits every folder nobody thought of.
FROZEN_ALLOWED_PREFIXES = ("FormalRV.Core.",)

# ── R10/R11: the Contract hierarchy (HARD, with a baseline) ──────────────────
# The layered tree.  Modules outside it have no level: edges INTO the tree from
# outside are exactly what a consumer does and are unconstrained; edges OUT of
# the tree are constrained only at the three lowest tiers, by R11.
TREE_PREFIXES = ("FormalRV.Contract", "FormalRV.Shor.ProgramAdapters")

# The tiers, in strictly increasing order of what a module is allowed to know.
# Named, not numbered: the name IS the admission rule, so a reviewer can decide
# a new module's tier from its statement without consulting a table.
TIER_ORDER: tuple[str, ...] = (
    "OBLIGATION",   # knows nothing -- obligations as data
    "TRANSFER",     # knows the obligations -- lemmas relating them
    "SYNTAX",       # knows one IR's syntax -- properties of the emitted TERM
    "SEMANTICS",    # knows one IR's action -- an Interp, and what needs one
    "TRANSLATION",  # knows two IRs -- cross-IR bridges
    "CERTIFICATE",  # knows a gadget -- one gadget discharges one obligation
    "COMPOSITION",  # knows the paper -- capstones, witnesses, assembly
)
RANK: dict[str, int] = {t: i for i, t in enumerate(TIER_ORDER)}

# fnmatch patterns, FIRST MATCH WINS -- order is significant, most specific
# first.  A certificate module's tier is set by WHICH OBLIGATION IT DISCHARGES,
# not by which gadget it is about (Contract/README.md, "The layering").  That is
# the whole point: "prove this gadget's layout" is a SYNTAX job needing no
# semantics, so `*.Layout` is SYNTAX wherever it lives, while `*.Functional` and
# `*.Workspace` are CERTIFICATE wherever THEY live.  Were a gadget's
# certificates tiered by gadget instead, one module would sit at the max of its
# categories and drag every consumer up with it.
TIER_PATTERNS: list[tuple[str, str, str]] = [
    ("FormalRV.Contract.Obligation",          "OBLIGATION", "obligations as data"),
    ("FormalRV.Contract.Transfer",            "TRANSFER",   "lemmas about the obligations"),
    # ⚠ ADDED 2026-07-29.  A `*.Spec` module is the PURE SPECIFICATION tier: it DEFINES what must
    # hold, discharges nothing, and its import closure contains NO IR.  `Contract.Obligation` is the
    # repo-wide instance of exactly that character and is already pinned at OBLIGATION above, so
    # this generalises the existing rule rather than carving out an exception for one folder.
    # Verified when added: of the four `*.Spec` modules in the repo, three import Mathlib only
    # (`ControlledModAdd.Spec`, `ModAddReg.Spec`, `Gidney2025.Direct.Spec`); the fourth,
    # `ModMult.Internal.Spec`, does import an IR and is NOT in the layered tree.  ★ If a `*.Spec`
    # module ever grows an IR import, this tier becomes a lie -- that is the invariant to police.
    ("*.Spec",                                "OBLIGATION", "pure spec -- no IR, discharges nothing"),
    # The syntactic half of the Circ instance -- layout / space / cost columns,
    # no Interp anywhere.  MUST precede the Instances.* catch-all below.
    ("FormalRV.Contract.Instances.CircSyntax", "SYNTAX",
     "Circ syntactic columns (no Interp)"),
    ("FormalRV.Contract.Instances.*",         "SEMANTICS",  "semantic instance (Interp per IR)"),
    # ⚠ REFINEMENT, found by this checker on 2026-07-28.  `*.Cost`/`*.Layout` are SYNTAX only when
    # the obligation is stated on the emitted TERM.  A cost stated on an IR IMAGE obtained through a
    # lowering (`toEGate …`) is not syntax: it needs the lowering certificate, so it is a
    # CERTIFICATE.  The `QROM/Live/` family is exactly that case -- `Live/Cost` transports
    # `toffoli_unaryQROMAt` across `live_eflat_eq`, which lives in `Live/Config`.
    ("*.QROM.Live.*",                         "CERTIFICATE", "per-configuration certificate (needs the lowering)"),
    # EXTENDED 2026-07-28, same reason, one level more general: `QROM/Forall/` is the ∀-`d` version
    # of the same story -- `Forall/Cost` transports the SAME `toffoli_unaryQROMAt` across
    # `qromX_eflat` (`Forall/Lowering`) instead of across `live_eflat_eq`.  A cost obtained through
    # a lowering is a certificate whether the lowering is pinned to one configuration or proved at
    # every depth.  (The other `Forall/` modules already defaulted to CERTIFICATE; this entry
    # changes only `Forall/Cost`.)
    ("*.QROM.Forall.*",                       "CERTIFICATE", "∀-d certificate (needs the lowering)"),
    # SYNTAX -- properties of the emitted TERM, never of its action.
    ("*.CircCostLoops",                       "SYNTAX",     "Circ/Cost loop algebra"),
    ("*.Runway.Base",                         "SYNTAX",     "shared program binding, syntax only"),
    ("*.Bodies",                              "SYNTAX",     "gadget AST + library anchor, no obligation"),
    ("*.Layout",                              "SYNTAX",     "layout column"),
    ("*.Cost",                                "SYNTAX",     "cost column"),
    # TRANSLATION -- two IRs' actions.
    ("*.CircGateBridge",                      "TRANSLATION", "Circ <-> Gate"),
    ("*.CircEGateBridge",                     "TRANSLATION", "Circ <-> EGate"),
    ("*.CircEGateRail",                       "TRANSLATION", "Circ/EGate rail"),
    ("*.CircBaseComBridge",                   "TRANSLATION", "Circ <-> BaseCom (density channel)"),
    ("*.CircRecordChannel",                   "TRANSLATION", "Circ mzRecord <-> recordResetBody"),
    ("*.EGateFlatten",                        "TRANSLATION", "EGate atom flattener"),
    ("*.Equiv",                               "TRANSLATION", "program gadget <-> repo definition"),
    # COMPOSITION -- capstones, witnesses, assembly.
    ("*.Witness",                             "COMPOSITION", "gadget witness"),
    ("*.Witness.*",                           "COMPOSITION", "witness support"),
    ("*.VanillaManifest",                     "COMPOSITION", "vanilla capstone manifest"),
    # Everything else in the tree discharges an obligation for one gadget.
    ("*",                                     "CERTIFICATE", "per-gadget certificate (default)"),
]

# R11 external allowlists, by tier.  An entry ending in "." is a prefix, else it
# is exact.  Tiers above SYNTAX are unconstrained outward.
#   SYNTAX may see the IR SYNTAX (`FormalRV.Shor.Program.*` -- the paper programs --
#   plus `FormalRV.QParam.GateLang`, the QParam circuit language itself) and the proof
#   gate, and nothing else.  The syntax layer's own purity is R8's job, not this rule's.
#
# ⚠ 2026-08-21: `GateLang` (`Circ`/`GExpr`/`GPred`/`MapExpr`) MOVED from
# `FormalRV.Shor.Program.GateLang` to `FormalRV.QParam.GateLang` -- it is the repo's universal
# circuit language and was misfiled under a directory named for one algorithm, which is what made
# ruling R-2 unimplementable (R2 forbids QEC from importing `FormalRV.Shor.*`, but permits
# `FormalRV.QParam.*`).  Re-listed here as an EXACT module, not the `FormalRV.QParam.` prefix:
# `FormalRV/QParam/` also holds semantics modules (`Unitary`, `Elab`, the `Ex*` examples) that a
# SYNTAX-tier module must still NOT import.  So this is a TIGHTENING of the old prefix rule.
EXTERNAL_ALLOWED: dict[str, tuple[str, ...]] = {
    "OBLIGATION": (),
    "TRANSFER": ("FormalRV.Contract.Obligation",),
    "SYNTAX": ("FormalRV.Shor.Program.", "FormalRV.QParam.GateLang",
               "FormalRV.Verifier.ProofGate"),
}

# The edges that are broken TODAY, each with its repair.  Listed => "[known]",
# does not fail.  Unlisted violation => FAILS.  Listed but no longer firing =>
# "[tighten]".  A criterion the repo does not meet is visible and monotone.
#
# CLOSED 2026-07-27: both `*.Layout -> Contract.Instances.CircIR` edges.  CircIR
# fused the SYNTAX columns (confinedTo / typedWithin / width / cost?) with the
# SEMANTICS `interp`, so a layout certificate could not reach `confinedTo`
# without importing an Interp.  Repaired by splitting
# Contract/Instances/CircSyntax.lean out; both files share one namespace, so no
# consumer was renamed.  The remaining three are one root cause.
_ADDER_ANCHOR_SPLIT = (
    "the adder's layout column leans on the gadget ANCHOR (CERTIFICATE tier), "
    "which carries the literal-gadget binding through the Circ->Gate bridge, "
    "and through it on Equiv (TRANSLATION) and AdderContract (semantics). "
    "Repair: give the adder a syntax-only base the way Runway/Base.lean already "
    "does -- Runway/Layout needs no anchor at all, which is the proof the shape "
    "is achievable. Blocked on RESTATING the cMajBody/cUmaBody ASTs, i.e. new "
    "text rather than a re-homing; see the module's own header."
)
KNOWN_TIER_VIOLATIONS: dict[str, str] = {
    "FormalRV.Shor.ProgramAdapters.GE2021.Adder.Layout"
    " -> FormalRV.Shor.ProgramAdapters.GE2021.Adder.Anchor": _ADDER_ANCHOR_SPLIT,
    "FormalRV.Shor.ProgramAdapters.GE2021.Adder.Layout"
    " -> FormalRV.Shor.ProgramAdapters.Equiv": _ADDER_ANCHOR_SPLIT,
    "FormalRV.Shor.ProgramAdapters.GE2021.Adder.Layout"
    " -> FormalRV.Arithmetic.AdderContract":
        "a layout claim reaching a SEMANTICS module. AdderContract is the "
        "functional spec; `confined` does not depend on its content, only on "
        "`AddSite`, its call-site record. Repair: a site-only module beneath "
        "AdderContract, or the anchor split above.",
}


def _tier_of(mod: str) -> tuple[str, str]:
    """Tier of a tree module, by FIRST-MATCHING pattern."""
    for pat, tier, why in TIER_PATTERNS:
        if fnmatch(mod, pat):
            return tier, why
    return "CERTIFICATE", "per-gadget certificate (default)"


def _external_ok(tier: str, imp: str) -> bool:
    allowed = EXTERNAL_ALLOWED.get(tier)
    if allowed is None:          # above SYNTAX: unconstrained outward
        return True
    return any(imp.startswith(a) if a.endswith(".") else imp == a for a in allowed)


def _hierarchy_rules(
    files: dict[str, set], aggregators: set[str]
) -> tuple[list[str], list[str], list[str], dict[str, str]]:
    """R10 (no upward edge) + R11 (lower-tier outward purity), vs the baseline.

    Returns (hard, known, stale, tiers)."""
    tiers: dict[str, str] = {}
    for mod in files:
        if not any(mod == p or mod.startswith(p + ".") for p in TREE_PREFIXES):
            continue
        if mod in aggregators:
            # A re-export root sits at the top by construction: its only job is
            # to import its own subtree, so every edge out of it points down.
            tiers[mod] = "COMPOSITION"
        else:
            tiers[mod], _ = _tier_of(mod)

    hard: list[str] = []
    known: list[str] = []
    fired: set[str] = set()

    for mod in sorted(tiers):
        tier = tiers[mod]
        for imp in sorted(files[mod]):
            msg = None
            if imp in tiers:                        # R10: intra-tree edge
                if RANK[tiers[imp]] > RANK[tier]:
                    msg = (f"R10: {mod} -> {imp}  "
                           f"({tier} imports {tiers[imp]} -- UPWARD)")
            elif tier in EXTERNAL_ALLOWED:          # R11: outward from a low tier
                if not _external_ok(tier, imp):
                    allowed = EXTERNAL_ALLOWED[tier] or ("nothing from FormalRV",)
                    msg = (f"R11: {mod} -> {imp}  "
                           f"({tier} may import only {', '.join(allowed)})")
            if msg is None:
                continue
            key = f"{mod} -> {imp}"
            if key in KNOWN_TIER_VIOLATIONS:
                fired.add(key)
                known.append(f"{msg}\n        repair: {KNOWN_TIER_VIOLATIONS[key]}")
            else:
                hard.append(msg)

    stale = sorted(set(KNOWN_TIER_VIOLATIONS) - fired)
    return hard, known, stale, tiers


def _self_test() -> tuple[list[str], int]:
    """Prove R10/R11 HAVE TEETH, on synthetic graphs.

    A rule engine nobody falsifies is a comment with a shebang.  Every rule is
    asserted BOTH to fire on a violation AND to stay silent on the legal shape
    it is meant to permit -- a check that fires on everything is as useless as
    one that fires on nothing.  Runs on every invocation; costs microseconds.
    """
    P = "FormalRV.Shor.ProgramAdapters.SelfTest"
    C = "FormalRV.Contract"
    fails: list[str] = []
    total = 0

    def run(files, aggregators=()):
        return _hierarchy_rules({k: set(v) for k, v in files.items()}, set(aggregators))

    def expect(name: str, cond: bool) -> None:
        nonlocal total
        total += 1
        if not cond:
            fails.append(name)

    # -- The tier is the OBLIGATION, not the gadget (Contract/README.md). -----
    *_, tv = run({f"{P}.AnyGadget.Layout": (), f"{P}.AnyGadget.Cost": (),
                  f"{P}.AnyGadget.Functional": (), f"{P}.AnyGadget.Witness": ()})
    expect("Layout is SYNTAX in ANY gadget folder",
           tv[f"{P}.AnyGadget.Layout"] == "SYNTAX")
    expect("Cost is SYNTAX in ANY gadget folder",
           tv[f"{P}.AnyGadget.Cost"] == "SYNTAX")
    expect("Functional is CERTIFICATE", tv[f"{P}.AnyGadget.Functional"] == "CERTIFICATE")
    expect("Witness is COMPOSITION", tv[f"{P}.AnyGadget.Witness"] == "COMPOSITION")

    # -- The Circ instance is SPLIT: syntax below semantics. ------------------
    *_, tv = run({f"{C}.Instances.CircSyntax": (), f"{C}.Instances.CircIR": (),
                  f"{C}.Instances.GateIR": ()})
    expect("CircSyntax is SYNTAX", tv[f"{C}.Instances.CircSyntax"] == "SYNTAX")
    expect("CircIR is SEMANTICS", tv[f"{C}.Instances.CircIR"] == "SEMANTICS")
    expect("the Instances.* catch-all still gives GateIR SEMANTICS",
           tv[f"{C}.Instances.GateIR"] == "SEMANTICS")
    hard, *_ = run({f"{C}.Instances.CircIR": (f"{C}.Instances.CircSyntax",),
                    f"{C}.Instances.CircSyntax": ()})
    expect("SEMANTICS may import SYNTAX (the split's own edge)", hard == [])
    hard, *_ = run({f"{C}.Instances.CircSyntax": (f"{C}.Instances.CircIR",),
                    f"{C}.Instances.CircIR": ()})
    expect("SYNTAX importing SEMANTICS FIRES (the split, undone)",
           len(hard) == 1 and "UPWARD" in hard[0])

    # -- R10: fires UP, silent DOWN and SIDEWAYS. ----------------------------
    hard, *_ = run({f"{P}.G.Layout": (f"{P}.G.Functional",), f"{P}.G.Functional": ()})
    expect("R10 FIRES on an upward edge (SYNTAX -> CERTIFICATE)",
           len(hard) == 1 and "UPWARD" in hard[0])
    hard, *_ = run({f"{P}.G.Witness": (f"{P}.G.Functional",), f"{P}.G.Functional": ()})
    expect("R10 silent on a downward edge (COMPOSITION -> CERTIFICATE)", hard == [])
    hard, *_ = run({f"{P}.G.Functional": (f"{P}.G.Workspace",), f"{P}.G.Workspace": ()})
    expect("R10 silent on a same-tier edge (CERTIFICATE -> CERTIFICATE)", hard == [])

    # -- R11: the lower-tier outward purity. ---------------------------------
    hard, *_ = run({f"{P}.G.Layout": ("FormalRV.Arithmetic.AdderContract",)})
    expect("R11 FIRES on SYNTAX -> a semantics module",
           len(hard) == 1 and hard[0].startswith("R11"))
    hard, *_ = run({f"{P}.G.Layout": ("FormalRV.Shor.Program.GateLang",
                                      "FormalRV.Verifier.ProofGate")})
    expect("R11 silent on SYNTAX -> IR syntax + the proof gate", hard == [])
    # ⚠ 2026-08-21: the QParam language's new home.  Without these two the allowlist entry added
    # for the GateLang move would be UNTESTED -- and the pair is what makes it a control rather
    # than a permission: the EXACT module is admitted, a SIBLING under the same directory is not.
    hard, *_ = run({f"{P}.G.Layout": ("FormalRV.QParam.GateLang",)})
    expect("R11 silent on SYNTAX -> FormalRV.QParam.GateLang (the QParam language)", hard == [])
    hard, *_ = run({f"{P}.G.Layout": ("FormalRV.QParam.Unitary",)})
    expect("R11 FIRES on SYNTAX -> a SIBLING QParam module (entry is EXACT, not a prefix)",
           len(hard) == 1 and hard[0].startswith("R11"))
    hard, *_ = run({f"{C}.Obligation": ("FormalRV.Core.Gate",)})
    expect("R11 FIRES on OBLIGATION -> any FormalRV at all", len(hard) == 1)
    hard, *_ = run({f"{C}.Transfer": (f"{C}.Obligation",), f"{C}.Obligation": ()})
    expect("R11 silent on TRANSFER -> OBLIGATION", hard == [])
    hard, *_ = run({f"{C}.Transfer": ("FormalRV.Core.Gate",)})
    expect("R11 FIRES on TRANSFER -> a non-obligation", len(hard) == 1)

    # -- Aggregators are re-export roots: top of the order, never violators. --
    hard, _, _, tv = run({f"{P}.G": (f"{P}.G.Functional",), f"{P}.G.Functional": ()},
                         aggregators=(f"{P}.G",))
    expect("an aggregator sits at COMPOSITION and its edges point down",
           hard == [] and tv[f"{P}.G"] == "COMPOSITION")

    # -- The baseline is PER EDGE, not per shape.  This is the property that
    #    stops KNOWN_TIER_VIOLATIONS from quietly becoming an amnesty. --------
    eq = "FormalRV.Shor.ProgramAdapters.Equiv"
    al = "FormalRV.Shor.ProgramAdapters.GE2021.Adder.Layout"
    rl = "FormalRV.Shor.ProgramAdapters.GE2021.Runway.Layout"
    hard, known, *_ = run({al: (eq,), eq: ()})
    expect("a BASELINED edge is [known], not a failure",
           hard == [] and len(known) == 1)
    hard, known, *_ = run({rl: (eq,), eq: ()})
    expect("an UNLISTED edge of the same shape still FAILS",
           len(hard) == 1 and known == [])

    return fails, total


def _paper_of(mod: str) -> str | None:
    """Which audited paper a module belongs to (None if not paper-specific).
    Normalizes the Gidney2025Core/Extensions aggregators to the Gidney2025 paper."""
    if mod.startswith("FormalRV.Audit.Gidney2025"):
        return "Gidney2025"          # covers Gidney2025, Gidney2025Core, Gidney2025Extensions
    parts = mod.split(".")
    if len(parts) > 2 and parts[1] == "Audit":
        return parts[2]
    return None


def _warn_rules(files: dict) -> list[str]:
    """Return WARN-ONLY (R4-R8) findings; never affects the exit code."""
    warns: list[str] = []
    for path, mods in files.items():
        m = path  # module name of the importer
        pm = _paper_of(m)
        for imp in mods:
            # R4: paper -> different paper
            pi = _paper_of(imp)
            if pm and pi and pm != pi:
                warns.append(f"R4: {m} -> {imp} (cross-paper)")
            # R5: upward imports
            if m.startswith("FormalRV.Arithmetic.") and imp.startswith(
                ("FormalRV.Shor.", "FormalRV.Audit.")
            ):
                warns.append(f"R5: {m} -> {imp} (Arithmetic upward)")
            if m.startswith("FormalRV.Core.") and not imp.startswith("FormalRV.Core."):
                warns.append(f"R5: {m} -> {imp} (Core impurity)")
            # R8: frozen program layer firewall.  ALLOWLIST: the frozen layer may import only
            # itself, Core/* and Mathlib.  Everything else is a backend, a proof or a paper.
            if m.startswith(FROZEN_LAYER_PREFIXES):
                if not (
                    imp.startswith(FROZEN_LAYER_PREFIXES)
                    or imp.startswith(FROZEN_ALLOWED_PREFIXES)
                ):
                    warns.append(
                        f"R8: {m} -> {imp} "
                        f"(frozen layer may import only itself, Core/* and Mathlib)"
                    )
    return warns


def main() -> int:
    violations = []

    st_fails, st_total = _self_test()
    if st_fails:
        print(f"SELF-TEST FAILED ({len(st_fails)}/{st_total}) -- "
              f"the hierarchy rules do not have teeth; fix them before trusting a pass:")
        for s in st_fails:
            print(" ", s)
        return 1
    print(f"[self-test] R10/R11 fire-and-stay-silent: {st_total}/{st_total} OK")

    for rule, glob, forbidden, exceptions in RULES:
        for path in sorted(REPO.glob(glob)):
            text = path.read_text(encoding="utf-8")
            for mod in IMPORT_RE.findall(text):
                if mod in exceptions:
                    continue
                if any(mod == p.rstrip(".") or mod.startswith(p) for p in forbidden):
                    violations.append(f"{rule}: {path.relative_to(REPO)} imports {mod}")

    for path in sorted(REPO.glob("FormalRV/Resource/**/*.lean")):
        if path.name in RESOURCE_EXEMPT_FILES:
            continue
        text = path.read_text(encoding="utf-8")
        for mod in IMPORT_RE.findall(text):
            if mod.startswith(RESOURCE_ALLOWED_PREFIXES) or mod in RESOURCE_ALLOWED_EXACT:
                continue
            violations.append(
                f"R3: {path.relative_to(REPO)} imports {mod} "
                f"(counters may import only Core/*, Resource/*, or leaf IR modules)"
            )

    # ── WARN-ONLY (R4-R8 + R6 whole-Mathlib); never changes the exit code ─────
    mathlib_re = re.compile(r"^import\s+Mathlib\s*$", re.M)
    files: dict[str, set] = {}
    r6 = []
    src_files = {}
    for p in sorted(REPO.glob("FormalRV/**/*.lean")):
        rel = p.relative_to(REPO).with_suffix("")
        mod = ".".join(rel.parts)
        src_files[mod] = p
    # An AGGREGATOR is `X.lean` sitting next to a directory `X/` — a re-export
    # root, not a participant in the level order.
    aggregators = {m for m, p in src_files.items() if p.with_suffix("").is_dir()}
    known = set(src_files)
    for mod, p in src_files.items():
        text = p.read_text(encoding="utf-8", errors="replace")
        files[mod] = {i for i in IMPORT_RE.findall(text) if i in known}
        if mathlib_re.search(text):
            r6.append(mod)
    warns = _warn_rules(files)
    for mod in r6:
        warns.append(f"R6: {mod} imports Mathlib (whole library)")
    if warns:
        # de-dup + stable order
        warns = sorted(set(warns))
        print(f"[warn] {len(warns)} warn-only rule finding(s) (R4-R8 migration; not failing the build):")
        for w in warns:
            print("   ", w)

    # ── HARD R10/R11: the Contract hierarchy ─────────────────────────────────
    h_hard, h_known, h_stale, tiers = _hierarchy_rules(files, aggregators)
    by_tier: dict[str, int] = {}
    for t in tiers.values():
        by_tier[t] = by_tier.get(t, 0) + 1
    census = "  ".join(f"{t}:{by_tier[t]}" for t in TIER_ORDER if t in by_tier)
    print(f"[hierarchy] {len(tiers)} tiered module(s) in the layered tree -- {census}")
    if h_known:
        print(f"[known] {len(h_known)} baselined hierarchy violation(s) "
              f"(recorded with a repair; not failing the build):")
        for k in h_known:
            print("   ", k)
    for s in h_stale:
        print(f"[tighten] baseline entry no longer fires: {s} "
              f"-- delete it from KNOWN_TIER_VIOLATIONS")
    violations.extend(h_hard)

    if violations:
        print(f"layering check FAILED ({len(violations)} HARD violation(s)):")
        for v in violations:
            print(" ", v)
        return 1

    print("layering check OK (no hard R1-R3 / R10-R11 violations beyond baseline)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
