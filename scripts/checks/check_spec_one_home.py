#!/usr/bin/env python3
"""check_spec_one_home — the spec LANGUAGE has one home; refuse a second of anything.

`check_one_grammar.py` pins the readers and printers of the PROGRAM surface.  This is the same
guard for the SPEC surface, and it exists because the failure mode is silent: a lane that adds
its own `SProp2`, its own `holdsAt`, or its own little `parseResource` still BUILDS, and nothing
in the logic objects to a second definition.  Only a check over the SOURCE TEXT can say "there
must be exactly one".

Every Lean file under FormalRV/ is scanned, so the four spec folders (`QParamSpec`,
`QParamSpecPPM`, `QParamSpecQEC`, `QParamSpecSys`) and every other folder are covered.  For each
PIECE of the spec language below, the definition sites are a baseline that may only shrink:

  * the proposition AST, the comparison operator, the expression AST;
  * the interpreter (`SProp… → Prop`) and the scope check;
  * the spec parser, the `resource` parser, the spec printer;
  * the reflection command (`…spec_def`), and the resource check (`spec…CostOK`).

The home of the language is `QParamSpec/QParamExpr.lean`, `QParamAst.lean`, `QParamParser.lean`
(one expression language, one `SpecBlock`, one reader): the audits and 448 to 591 Lean files use
them.  The older AST in `QParamSpec/Core/SpecAst.lean` (3 user files; it still reads `requires`)
and each lower layer's own `resource` parser are in the baseline as copies to retire.  (Until
2026-10-10 this check scanned `QParamSpec` and `Examples` only and named `Core/SpecAst.lean` as
the home, so it refused the AST that is in use.)

Self-tests every detector on a synthetic sample first, so a broken detector cannot pass silently.
Exit 0 = no site outside the baseline.  Exit 1 = a new site, or a baseline line that names nothing.

    python3 scripts/checks/check_spec_one_home.py            # the gate
    python3 scripts/checks/check_spec_one_home.py --list     # every site, by piece
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ratchet

HOME = "HOME"
START = r"^[ \t]*" + ratchet.MODIFIERS


def piece(label, pattern, sample, sites):
    return {"label": label, "rx": re.compile(START + pattern, re.M), "sample": sample, "sites": sites}


# A piece: what it is, the regex that finds a definition of it (group 1 is the name), a sample the
# regex must fire on, and the sites that exist TODAY (2026-10-10) with their role.  HOME marks the
# one to extend; every other line is a copy, and deleting it MUST delete its line.
PIECES = [
    piece("proposition AST", r"inductive\s+(SProp[\w']*)", "inductive SProp2 where\n", {
        "FormalRV.QParamSpec.QParam.QParamExpr::SProp'": HOME,
        "FormalRV.QParamSpec.Core.SpecAst::SProp": "older AST; still reads `requires`",
    }),
    piece("comparison operator", r"inductive\s+(CmpOp[\w']*)", "inductive CmpOp where\n", {
        "FormalRV.QParamSpec.QParam.QParamExpr::CmpOp": HOME,
        "FormalRV.QParamSpec.Core.SpecAst::CmpOp": "older AST",
    }),
    piece("expression AST", r"inductive\s+(SExpr[\w']*)", "inductive SExpr where\n", {
        "FormalRV.QParamSpec.QParam.QParamExpr::SExpr": HOME,
    }),
    piece("interpreter", r"def\s+(SProp'?\.(?:holds[\w']*|denote|interp))", "noncomputable def SProp.holdsAt : X := y\n", {
        "FormalRV.QParamSpec.QParam.QParamExpr::SProp'.holds": HOME,
        "FormalRV.QParamSpec.Core.SpecAst::SProp.holdsIn": "interpreter of the older AST",
        "FormalRV.QParamSpec.Core.SpecAst::SProp.holds": "`holdsIn` with `dim` bound",
    }),
    piece("scope check", r"def\s+(SProp'?\.(?:freeVars|arrSyms))", "def SProp.freeVars (b : List String) : X := y\n", {
        "FormalRV.QParamSpec.Core.SpecAst::SProp.freeVars": "scope check of the older AST",
        "FormalRV.QParamSpec.Core.SpecAst::SProp.arrSyms": "scope check of the older AST",
    }),
    piece("spec parser", r"def\s+(parse(?:SProp|SpecBlock|SpecFile)[\w']*)", "partial def parseSProp (s : String) : X := y\n", {
        "FormalRV.QParamSpec.QParam.QParamParser::parseSpecBlock": HOME,
        "FormalRV.QParamSpec.QParam.QParamParser::parseSpecFile": HOME + ": the file reader over `parseSpecBlock`",
        "FormalRV.QParamSpec.Parser.Expressions::parseSProp": "parser of the older AST",
        "FormalRV.QParamSpec.Parser.StatementsAndSpecs::parseSpecBlock": "parser of the older AST",
    }),
    piece("resource parser", r"def\s+(parseResource[\w']*)", "def parseResource (src : String) : X := y\n", {
        "FormalRV.QParamSpec.QParam.QParamParser::parseResource": HOME,
        "FormalRV.QParamSpecQEC.Spec::parseResource": "the `.qec` layer's own `resource` parser",
        "FormalRV.QParamSpecSys.Core.Spec.ResourceLine::parseResource": "the `.sysprog` layer's own `resource` parser",
        "FormalRV.QParamSpecSys.Core.NamedResourceSpec::parseResourceClause": "named `resource` clauses of a `.sysprog`",
    }),
    piece("spec printer", r"def\s+(render(?:SProp|Spec)[\w']*)", "def renderSProp (p : SProp) : String := s\n", {
        "FormalRV.QParamSpec.Show::renderSProp": "printer of the older AST (the current AST has none)",
        "FormalRV.QParamSpec.Show::renderSpec": "printer of the older AST",
        "FormalRV.QParamSpecSys.Core.Spec.ResourceLine::renderSpec": "prints a `spec { … }` line for a `.sysprog` from its counted cost",
        "FormalRV.QParamSpecSys.Core.Spec.ResourceLine::renderSpecFloor": "prints the derived magic-supply floor of a `.sysprog`",
    }),
    piece("reflection command", r"syntax\s*\(\s*name\s*:=\s*(\w*[sS]pec\w*)\s*\)",
          'syntax (name := specDef) "spec_def " ident : command\n', {
        "FormalRV.QParamSpec.QParam.QParamFromProg::specTemDef": HOME + ": `qparmspec_def`",
        "FormalRV.QParamSpec.QParam.QParamFromProg::specTemDefs": HOME + ": `qparmspec_defs`",
        "FormalRV.QParamSpec.FromProg::specDef": "`spec_def`, into the older AST",
        "FormalRV.QParamSpecPPM.Surface.SpecParse::qppmSpecDef": "`qppm_spec_def`: reads a `.qppm` spec into `SpecBlock`",
        "FormalRV.Descent.Passes.SpecText::specTransportDef": "`spec_transport_def`, of the `.prog` -> `.qppm` chain",
        "FormalRV.Descent.Passes.SpecText::specTextTransport": "`#spec_text_transport`, of the `.prog` -> `.qppm` chain",
    }),
    piece("resource check", r"def\s+(spec\w*CostOK[\w']*)", "def specMyCostOK (b : SpecBlock) : Bool := true\n", {
        "FormalRV.QParamSpec.QParam.QParamMeaning::specCostOK": HOME,
        "FormalRV.QParamSpecPPM.Surface.Spec::specPPMCostOK": "the `.qppm` layer's check against its counted cost",
        "FormalRV.QParamSpecQEC.Spec::specQECCostOK": "the `.qec` layer's check against its counted cost",
        "FormalRV.QParamSpecSys.Core.Spec.ResourceLine::specSysCostOK": "the `.sysprog` layer's check against its counted cost",
    }),
]


def self_test():
    """Every detector must fire on its own sample and stay silent on a negative."""
    for p in PIECES:
        if not p["rx"].search(p["sample"]):
            print(f"  SELF-TEST FAILED: detector {p['label']!r} did not fire on its own sample")
            return False
        if p["rx"].search("def unrelated : Nat := 0\ndef specTriple (b : SpecBlock) : Prop := True\n"):
            print(f"  SELF-TEST FAILED: detector {p['label']!r} fired on a negative sample")
            return False
    print(f"  self-test OK: {len(PIECES)} detector(s), all fired on their sample and none on the negative")
    return True


def main():
    ratchet.utf8_stdout()
    if not self_test():
        return 1

    found = [dict() for _ in PIECES]
    files = ratchet.lean_files()
    for rel in files:
        raw = ratchet.raw(rel)
        if "SProp" not in raw and "Spec" not in raw and "spec" not in raw and "CmpOp" not in raw \
                and "SExpr" not in raw and "parseResource" not in raw:
            continue
        text = ratchet.code(rel)
        for p, sites in zip(PIECES, found):
            for m in p["rx"].finditer(text):
                sites.setdefault(f"{ratchet.module_of(rel)}::{m.group(1)}", f"{rel}:{ratchet.line_of(text, m.start(1))}")

    if "--list" in sys.argv:
        for p, sites in zip(PIECES, found):
            print(f"\n{p['label']}: {len(sites)} site(s)")
            for site in sorted(sites):
                print(f"  {site:72} {sites[site]}\n      {p['sites'].get(site, 'NEW')}")
        return 0

    ok = True
    for p, sites in zip(PIECES, found):
        new, stale = ratchet.compare(sites, p["sites"])
        if new:
            homes = [s for s, role in p["sites"].items() if role.startswith(HOME)]
            print(f"The spec language has one {p['label']}"
                  + (f": extend {', '.join(homes)}." if homes else "; this piece has no home yet."))
        ok &= ratchet.report(p["label"], new, stale, sites, "PIECES in scripts/checks/check_spec_one_home.py")

    total = sum(len(p["sites"]) for p in PIECES)
    homes = sum(1 for p in PIECES for role in p["sites"].values() if role.startswith(HOME))
    counts = ", ".join(f"{p['label']} {len(sites)}" for p, sites in zip(PIECES, found))
    if ok:
        print(f"  OK: {len(files)} Lean file(s) under FormalRV/ — {counts}; every site is in the baseline.")
    else:
        print("check_spec_one_home: REFUSED")
    ratchet.summary("spec languages", ok, f"{counts}; baseline {total} sites, {homes} home")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
