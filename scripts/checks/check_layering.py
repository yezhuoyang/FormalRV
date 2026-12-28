#!/usr/bin/env python3
"""The import rules of the Lean library (docs/reference/ARCHITECTURE.md, "Import rules").

Enforced; a violation gives exit code 1:

  R1   FormalRV/QEC does not import FormalRV.System: the demand of a program does not depend on
       the hardware that serves it.
  R2   FormalRV/QEC does not import FormalRV.Shor or FormalRV.Audit.
  R3   FormalRV/Resource imports only Core, Resource and the syntax of the languages it counts
       (`RESOURCE_ALLOWED_EXACT`), never a gadget or a proof.
  R10  In the layered tree (FormalRV/Contract and FormalRV/Shor/ProgramAdapters) no module imports
       a module of a higher tier. Imports inside one tier are allowed.
  R11  The three lowest tiers import nothing outside their subject.

Printed only:

  R4   A paper audit does not import another paper's audit, and the shared modules of Audit import
       none. Audit/Semantic/CrossPaper, which compares papers, may import all of them.
  R5   FormalRV/Arithmetic does not import Shor or Audit; FormalRV/Core imports only Core.
  R6   No module imports all of Mathlib.

The rules look at direct imports. The tiers and their meaning are in FormalRV/Contract/README.md. The
script first runs R10 and R11 on small graphs with a known answer.
"""

import re
import sys
from fnmatch import fnmatch
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent.parent
IMPORT_RE = re.compile(r"^import\s+(FormalRV\.[A-Za-z0-9_.]+)", re.M)
MATHLIB_RE = re.compile(r"^import\s+Mathlib\s*$", re.M)

# R1, R2: (rule, importing folder, forbidden module prefixes)
RULES = [
    ("R1", "FormalRV/QEC/**/*.lean", ("FormalRV.System.",)),
    ("R2", "FormalRV/QEC/**/*.lean", ("FormalRV.Shor.", "FormalRV.Audit.")),
]

# R3: a counter names the syntax of the language it counts, and nothing that builds gadgets.
RESOURCE_ALLOWED_PREFIXES = ("FormalRV.Core.", "FormalRV.Resource.")
RESOURCE_ALLOWED_EXACT = {
    "FormalRV.QEC.Circuit.PhysCircuit",
    "FormalRV.PPM.Syntax.Program",
    "FormalRV.PauliRotation.Syntax",
}

# R10, R11: the layered tree and its tiers, in increasing order of what a module may know.
TREE_PREFIXES = ("FormalRV.Contract", "FormalRV.Shor.ProgramAdapters")
TIER_ORDER = (
    "OBLIGATION",   # what must be proved, as data
    "TRANSFER",     # lemmas relating obligations
    "SYNTAX",       # properties of a program's text: layout, width, cost
    "SEMANTICS",    # the action of one language
    "TRANSLATION",  # bridges between two languages
    "CERTIFICATE",  # one gadget meets one obligation
    "COMPOSITION",  # capstones and witnesses
)
RANK = {tier: i for i, tier in enumerate(TIER_ORDER)}

# The tier of a module is set by the obligation it discharges, not by its gadget: `*.Layout` is
# SYNTAX and `*.Functional` is CERTIFICATE in every gadget folder. The first match counts.
TIER_PATTERNS = [
    ("FormalRV.Contract.Obligation", "OBLIGATION"),
    ("FormalRV.Contract.Transfer", "TRANSFER"),
    ("*.Spec", "OBLIGATION"),           # a specification whose imports contain no language
    ("FormalRV.Contract.Instances.CircSyntax", "SYNTAX"),
    ("FormalRV.Contract.Instances.*", "SEMANTICS"),
    ("*.QROM.Live.*", "CERTIFICATE"),   # their cost rows go through a lowering, so they are not
    ("*.QROM.Forall.*", "CERTIFICATE"), # statements about the program's text alone
    ("*.CircCostLoops", "SYNTAX"),
    ("*.Runway.Base", "SYNTAX"),
    ("*.Bodies", "SYNTAX"),
    ("*.Layout", "SYNTAX"),
    ("*.Cost", "SYNTAX"),
    ("*.CircGateBridge", "TRANSLATION"),
    ("*.CircEGateBridge", "TRANSLATION"),
    ("*.CircEGateRail", "TRANSLATION"),
    ("*.CircBaseComBridge", "TRANSLATION"),
    ("*.CircRecordChannel", "TRANSLATION"),
    ("*.EGateFlatten", "TRANSLATION"),
    ("*.Equiv", "TRANSLATION"),
    ("*.Witness", "COMPOSITION"),
    ("*.Witness.*", "COMPOSITION"),
    ("*.VanillaManifest", "COMPOSITION"),
    ("*", "CERTIFICATE"),
]

# R11: what the low tiers may import from outside the tree. An entry ending in "." is a prefix, any
# other entry is one module.
EXTERNAL_ALLOWED = {
    "OBLIGATION": (),
    "TRANSFER": ("FormalRV.Contract.Obligation",),
    "SYNTAX": ("FormalRV.Shor.Program.", "FormalRV.QParam.GateLang",
               "FormalRV.Verifier.ProofGate"),
}


def tier_of(module: str) -> str:
    return next(tier for pattern, tier in TIER_PATTERNS if fnmatch(module, pattern))


def allowed_outside(tier: str, imported: str) -> bool:
    allowed = EXTERNAL_ALLOWED.get(tier)
    return allowed is None or any(
        imported.startswith(a) if a.endswith(".") else imported == a for a in allowed)


def hierarchy_rules(files: dict, aggregators: set) -> tuple[list[str], dict]:
    """The violations of R10 and R11, and the tier of every module of the layered tree."""
    tiers = {
        # `X.lean` beside a folder `X/` exports the folder, so it stands above it.
        module: "COMPOSITION" if module in aggregators else tier_of(module)
        for module in files
        if any(module == p or module.startswith(p + ".") for p in TREE_PREFIXES)
    }
    violations = []
    for module in sorted(tiers):
        tier = tiers[module]
        for imported in sorted(files[module]):
            if imported in tiers:
                if RANK[tiers[imported]] > RANK[tier]:
                    violations.append(f"R10: {module} -> {imported} "
                                      f"({tier} imports {tiers[imported]}, a higher tier)")
            elif not allowed_outside(tier, imported):
                allowed = ", ".join(EXTERNAL_ALLOWED[tier]) or "nothing"
                violations.append(f"R11: {module} -> {imported} ({tier} may import {allowed})")
    return violations, tiers


def self_test() -> tuple[list[str], int]:
    """R10 and R11 on small graphs: each rule fires on a violation and is silent on what it allows."""
    P, C = "FormalRV.Shor.ProgramAdapters.SelfTest", "FormalRV.Contract"
    failed, count = [], 0

    def run(files, aggregators=()):
        return hierarchy_rules({k: set(v) for k, v in files.items()}, set(aggregators))

    def expect(name, holds):
        nonlocal count
        count += 1
        if not holds:
            failed.append(name)

    for module, tier in [(f"{P}.G.Layout", "SYNTAX"), (f"{P}.G.Cost", "SYNTAX"),
                         (f"{P}.G.Functional", "CERTIFICATE"), (f"{P}.G.Witness", "COMPOSITION"),
                         (f"{C}.Instances.CircSyntax", "SYNTAX"),
                         (f"{C}.Instances.CircIR", "SEMANTICS"),
                         (f"{C}.Instances.GateIR", "SEMANTICS")]:
        expect(f"{module} is {tier}", tier_of(module) == tier)

    for name, importer, imported, rule in [
            ("syntax imports a certificate", f"{P}.G.Layout", f"{P}.G.Functional", "R10"),
            ("syntax imports semantics", f"{C}.Instances.CircSyntax", f"{C}.Instances.CircIR", "R10"),
            ("semantics imports syntax", f"{C}.Instances.CircIR", f"{C}.Instances.CircSyntax", None),
            ("a witness imports a certificate", f"{P}.G.Witness", f"{P}.G.Functional", None),
            ("certificates import each other", f"{P}.G.Functional", f"{P}.G.Workspace", None),
            ("transfer imports the obligations", f"{C}.Transfer", f"{C}.Obligation", None)]:
        found, _ = run({importer: (imported,), imported: ()})
        expect(name, len(found) == 1 and found[0].startswith(rule) if rule else found == [])

    for name, importer, imported, fires in [
            ("syntax imports semantics outside", f"{P}.G.Layout", "FormalRV.Arithmetic.AdderContract", True),
            ("syntax imports a program", f"{P}.G.Layout", "FormalRV.Shor.Program.Gadgets", False),
            ("syntax imports the proof gate", f"{P}.G.Layout", "FormalRV.Verifier.ProofGate", False),
            ("syntax imports the circuit language", f"{P}.G.Layout", "FormalRV.QParam.GateLang", False),
            ("syntax imports a neighbour of it", f"{P}.G.Layout", "FormalRV.QParam.Unitary", True),
            ("an obligation imports anything", f"{C}.Obligation", "FormalRV.Core.Gate", True),
            ("transfer imports anything else", f"{C}.Transfer", "FormalRV.Core.Gate", True)]:
        found, _ = run({importer: (imported,)})
        expect(name, (len(found) == 1 and found[0].startswith("R11")) if fires else found == [])

    found, tiers = run({f"{P}.G": (f"{P}.G.Functional",), f"{P}.G.Functional": ()}, (f"{P}.G",))
    expect("a folder's export module stands above it", found == [] and tiers[f"{P}.G"] == "COMPOSITION")
    return failed, count


def paper_of(module: str) -> str | None:
    """The paper of an audit module; a study (`Gidney2025Fixed`) belongs to its paper's audit."""
    parts = module.split(".")
    if len(parts) < 4 or parts[1] != "Audit" or parts[3] == "CrossPaper":
        return None
    return "shared" if parts[2] in ("Semantic", "SharedGadgets") else parts[2].split("Fixed")[0]


def other_paper(module: str, imported: str) -> bool:
    a, b = paper_of(module), paper_of(imported)
    return bool(a and b) and b != "shared" and not (a.startswith(b) or b.startswith(a))


def printed_rules(files: dict) -> list[str]:
    """The findings of R4 and R5."""
    out = []
    for module, imports in files.items():
        for imported in imports:
            if other_paper(module, imported):
                out.append(f"R4: {module} -> {imported}")
            if module.startswith("FormalRV.Arithmetic.") and imported.startswith(
                    ("FormalRV.Shor.", "FormalRV.Audit.")):
                out.append(f"R5: {module} -> {imported}")
            if module.startswith("FormalRV.Core.") and not imported.startswith("FormalRV.Core."):
                out.append(f"R5: {module} -> {imported}")
    return out


def main() -> int:
    failed, count = self_test()
    if failed:
        print(f"self-test FAILED ({len(failed)} of {count}):", *failed, sep="\n  ")
        return 1
    print(f"self-test: {count} of {count}")

    violations = []
    for rule, glob, forbidden in RULES:
        for path in sorted(REPO.glob(glob)):
            for imported in IMPORT_RE.findall(path.read_text(encoding="utf-8")):
                if any(imported == p.rstrip(".") or imported.startswith(p) for p in forbidden):
                    violations.append(f"{rule}: {path.relative_to(REPO)} imports {imported}")
    for path in sorted(REPO.glob("FormalRV/Resource/**/*.lean")):
        for imported in IMPORT_RE.findall(path.read_text(encoding="utf-8")):
            if not (imported.startswith(RESOURCE_ALLOWED_PREFIXES)
                    or imported in RESOURCE_ALLOWED_EXACT):
                violations.append(f"R3: {path.relative_to(REPO)} imports {imported}")

    sources = {".".join(p.relative_to(REPO).with_suffix("").parts): p
               for p in sorted(REPO.glob("FormalRV/**/*.lean"))}
    aggregators = {m for m, p in sources.items() if p.with_suffix("").is_dir()}
    files, findings = {}, []
    for module, path in sources.items():
        text = path.read_text(encoding="utf-8", errors="replace")
        files[module] = {i for i in IMPORT_RE.findall(text) if i in sources}
        if MATHLIB_RE.search(text):
            findings.append(f"R6: {module} imports Mathlib")
    findings = sorted(set(findings + printed_rules(files)))
    print(f"printed rules: {len(findings)} finding(s)")
    for finding in findings:
        print("  " + finding)

    found, tiers = hierarchy_rules(files, aggregators)
    violations += found
    print("layered tree: " + ", ".join(
        f"{sum(t == tier for t in tiers.values())} {tier.lower()}" for tier in TIER_ORDER))
    if violations:
        print(f"layering check FAILED ({len(violations)} violations):", *violations, sep="\n  ")
        return 1
    print("layering check OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
