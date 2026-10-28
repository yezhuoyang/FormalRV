#!/usr/bin/env python3
"""
ONE GRAMMAR.  `FormalRV/QParamSpec/Parser.lean` is the ONLY concrete syntax for `Circ`, and the legacy
dialect it replaced has no production left.  This script refuses a reintroduction, and it refuses a
new reader or printer of any of the four program languages.

WHY A SCRIPT AND NOT A THEOREM.  The things it checks are statements ABOUT THE SOURCE TEXT, and no
Lean theorem can express them: "no `.prog` file contains the token `..<`" and "no second parser
module exists" are both propositions about files, not about terms.  A second parser would simply be
a second constant, and nothing inside the logic objects to that.  Same reasoning as
`scripts/checks/check_semantics_rails.py` and `scripts/checks/check_prog_sole_source.py`.

WHAT IS CHECKED, and each is a thing that has actually gone wrong in this repo:

  1. NO LEGACY SPELLING in any `.prog` program under `FormalRV/` (read through
     `scripts/program_sources.py`, so a stage folder is one program).  The old grammar was the
     inverse of the FROZEN debug printer `Circ.render`, which is why the surface never modernised.
  2. NO `.qprog` FILE SURVIVES.  A stale file left beside the live one is how a reader ends up
     reviewing the wrong program.
  3. NO NEW READER OR PRINTER.  For each language (`.prog`, `.qppm`, `.qec`, `.sysprog`) the Lean
     files that define a reader (a function of one `String` whose result holds the language's file
     type) or a printer (`render…`/`pretty…` of a program or file type to text) are a baseline
     that may only shrink.  One of each per language is the target and is marked CANONICAL; a
     second `String -> Circ` or `Circ -> String` is a second grammar even if it is never called.

EXIT 0 = no legacy spelling, no stale file, no reader or printer outside the baseline.
EXIT 1 = one of those, or a baseline line that names a file without a reader or printer.

SELF-TEST FIRST: a detector that silently matches nothing is worse than no detector, so the
patterns are proved to FIRE on a synthetic sample before the real tree is allowed to pass.
"""
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ratchet
from program_sources import read_program, iter_programs

ROOT = Path(ratchet.ROOT)
PROGRAMS = ROOT / "FormalRV"
# Where a stale `.qprog` could sit (build and scratch directories are not searched).
SOURCE_TREES = ("FormalRV", "compiler", "ftq_vm", "scripts", "docs")

# (pattern, what it is, what to write instead)
LEGACY = [
    (r"\.\.<",                       "`..<` range",            "`for lo <= v < hi:`"),
    (r"\bat offset\b",               "`at offset`",            "`@ shift(e):`"),
    (r"\bforH\b",                    "`forH`",                 "`for lo <= v < hi headfirst:`"),
    (r"down to 0",                   "`for v = hi-1 down to 0`", "`for hi > v >= 0:`"),
    (r"controlled by qubit",         "`controlled by qubit`",  "`ctrl q:`"),
    (r"^\s*reverse\s*:",             "`reverse:`",             "`inv:`"),
    (r"^\s*unless\b",                "`unless p:`",            "`if not p:`"),
    (r"\bif c\[",                    "`if c[q]:`",             "`when q:`"),
    (r"→\s*c\[",                     "`measure(q) -> c[k]`",   "`measure q`"),
    (r"^\s*prims\b",                 "the `prims` header",     "nothing — `prim` is deleted"),
    (r"^\s*calls\b",                 "the `calls` header",     "nothing — calls resolve against the file's own gadgets"),
    (r"-π/2\^",                      "`Rz(q, -π/2^k)`",        "`Rz(q, k)`"),
    (r"^program\s*$",                "the bare `program` header", "`program:`"),
]

# ── clause 3: readers and printers ───────────────────────────────────────────────────
# The type a whole file of each language is read into.
FILE_TYPES = {
    "ProgFile": ".prog",
    "QppmFile": ".qppm", "SourceFile": ".qppm",
    "QecFile": ".qec", "QecSource": ".qec", "File": ".qec", "QECStmt": ".qec", "QecStmtS": ".qec", "QecProgS": ".qec",
    "SysFile": ".sysprog", "SysProg": ".sysprog",
}
# The types a printer prints: the file types and the program syntaxes.
PROGRAM_TYPES = dict(FILE_TYPES, Circ=".prog", QParamPPMAST=".qppm", QECProg=".qec", Prog=".qec")
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
READER_RESULT = re.compile(r"(?:Except\s+String|Option|IO)\b")
PRINTER_NAME = re.compile(r"^(?:\w+\.)*(?:render\w*|pretty\w*|print\w*|show\w*|toText|toSource)$")
PRINTER_RESULT = re.compile(r"(?:String|List\s+String)\b")
CANONICAL = "CANONICAL"

# The files that define a reader or a printer TODAY (2026-10-10), as `<language> <path>`.  A debt
# register: one CANONICAL file per language and kind is the target; every other line is a second
# grammar to retire.  Deleting one MUST delete its line.
READERS = {
    ".prog FormalRV/QParamSpec/Parser/FileAndChecks.lean": CANONICAL + ": `parseFile` (and `parseChecked`, which calls it)",
    ".qppm FormalRV/QParamPPM/File.lean": CANONICAL + ": `parseFile`",
    ".qppm FormalRV/Compile/Artifact/ArtifactRead.lean": "`source`: a second reader, into `SourceFile`",
    ".qppm FormalRV/QParamSpecPPM/Resources/BoundContract.lean": "`readSurface`: calls the canonical `parseFile`",
    ".qppm FormalRV/Examples/CompilerExport/PassesKernelSupport.lean": "`sourceFileNative`: `ArtifactRead.source` on natively split lines",
    ".qec FormalRV/QParamQEC/File/FileReader.lean": CANONICAL + ": `parseQecFile`, into the kernel AST",
    ".qec FormalRV/QParamQEC/ParserProgram.lean": "`parseProgram`: a second reader, into `List QECStmt`",
    ".qec FormalRV/Compile/Artifact/ArtifactRead.lean": "`target`: a third reader, into `QParamQEC.Syntax.File`",
    ".qec FormalRV/Examples/CompilerExport/PassesKernelSupport.lean": "`targetNative`: `ArtifactRead.target` on natively split lines",
    ".sysprog FormalRV/QParamSys/Parser.lean": CANONICAL + ": `parseFile` (and `parseProg`, which calls it)",
}
PRINTERS = {
    ".prog FormalRV/QParamSpec/Show.lean": CANONICAL + ": `renderFile`",
    ".prog FormalRV/QParam/GateLang/CircAndGadgets.lean": "`Circ.render`, `Circ.pretty`: the frozen debug printer of the old grammar",
    ".qppm FormalRV/QParamPPM/Render.lean": CANONICAL + ": `renderFile`",
    ".qec FormalRV/QParamQEC/Render.lean": CANONICAL + ": `renderFile`",
    ".qec FormalRV/QEC/Kernel/Syntax.lean": "`QECProg.pretty`: a second printer",
    ".qec FormalRV/QEC/Parametric/Render.lean": "`render`: a third printer, of `QecProgS`",
    ".sysprog FormalRV/System/SysProg.lean": CANONICAL + ": `SysProg.pretty`",
    ".sysprog FormalRV/QParamSys/Parser.lean": "`prettySafe`, `prettyFile`",
    ".sysprog FormalRV/QParamSpecSys/Core/Spec/ResourceLine.lean": "`renderSpec`, `renderResource`: the spec text of a program",
}


def scan_text(text, path):
    """Return a list of (lineno, line, description, replacement)."""
    hits = []
    for i, line in enumerate(text.splitlines(), 1):
        if line.lstrip().startswith("#"):        # comments may DISCUSS the old spelling
            continue
        for pat, what, instead in LEGACY:
            if re.search(pat, line, re.MULTILINE):
                hits.append((i, line.rstrip(), what, instead))
    return hits


def readers_and_printers(body):
    """(languages read, languages printed) by the definitions of one Lean file's code."""
    read, printed = set(), set()
    for m in ratchet.DECL.finditer(body):
        if m.group(1) != "def":
            continue
        binders, ty, _ = ratchet.split_header(body[m.end(): m.end() + 3000])
        if not ty.strip():
            continue
        segs = ratchet.split_arrows(ty)
        result = " ".join(segs[-1].split())
        explicit = re.findall(r"\(([^()]*)\)", binders)
        args = [g.split(":", 1)[1].strip() for g in explicit if ":" in g] + segs[:-1]
        if len(args) == 1 and args[0] == "String" and READER_RESULT.match(result):
            read |= {FILE_TYPES[w] for w in WORD.findall(result) if w in FILE_TYPES}
        if PRINTER_NAME.match(m.group(2)) and PRINTER_RESULT.match(result):
            printed |= {PROGRAM_TYPES[w] for a in args for w in WORD.findall(a) if w in PROGRAM_TYPES}
    return read, printed


def self_test():
    """The detectors must FIRE before they are allowed to pass."""
    sample = "\n".join([
        "for i in 0 ..< n do",
        "at offset m:",
        "forH k in 0 ..< bits do",
        "for k = n-1 down to 0 do",
        "controlled by qubit 3:",
        "  reverse:",
        "  unless bit i of s:",
        "  if c[2]:",
        "measure(2) → c[2]",
        "prims npar_H",
        "calls djOracle",
        "Rz(1, -π/2^0)",
        "program",
    ])
    hits = scan_text(sample, "<self-test>")
    found = {h[2] for h in hits}
    missing = {what for _, what, _ in LEGACY} - found
    if missing:
        print("SELF-TEST FAILED — these detectors matched nothing on the synthetic sample:")
        for m in sorted(missing):
            print(f"    {m}")
        sys.exit(1)
    samples = [
        ("def parseAgain (src : String) : Except String ProgFile := do\n  throw \"\"\n", ({".prog"}, set())),
        ("def load (text : String) : Option SysFile := none\n", ({".sysprog"}, set())),
        ("def renderMine (f : QppmFile) : String := \"\"\n", (set(), {".qppm"})),
        ("def Circ.prettyAgain (c : Circ) : List String := []\n", (set(), {".prog"})),
        ("def parseSlot (s : String) : Except String CSite := throw \"\"\n", (set(), set())),
        ("def lookup (nm : String) : Option Circ := none\n", (set(), set())),
        ("def width (f : QecFile) : Nat := 0\n", (set(), set())),
    ]
    wrong = [src.splitlines()[0] for src, want in samples if readers_and_printers(src) != want]
    if wrong:
        print("SELF-TEST FAILED — the reader/printer detector is wrong on:")
        for w in wrong:
            print(f"    {w}")
        sys.exit(1)
    print(f"self-test OK: {len(LEGACY)} legacy detector(s) and {len(samples)} reader/printer samples")


def main():
    ratchet.utf8_stdout()
    self_test()
    failed = False

    # 1. no legacy spelling in the live program files
    progs = iter_programs(PROGRAMS, "*.prog")
    if not progs:
        print(f"FAIL: no .prog program under {PROGRAMS}")
        ratchet.summary("readers and printers", False, "no .prog program found")
        sys.exit(1)
    for p in progs:
        hits = scan_text(read_program(p), p)
        for lineno, line, what, instead in hits:
            print(f"FAIL {p.relative_to(ROOT).as_posix()}:{lineno}: {what} — write {instead}")
            print(f"     {line}")
            failed = True

    # 2. no stale .qprog beside the live files
    for top in SOURCE_TREES:
        for rel, _full in ratchet.walk(top, (".qprog",)):
            print(f"FAIL: stale legacy file {rel} — the grammar it is written in "
                  f"no longer exists; delete it")
            failed = True

    # 3. no reader or printer outside the baseline
    readers, printers = {}, {}
    for rel in ratchet.lean_files():
        read, printed = readers_and_printers(ratchet.code(rel))
        for language in read:
            readers[f"{language} {rel}"] = rel
        for language in printed:
            printers[f"{language} {rel}"] = rel
    for kind, found, baseline in (("reader", readers, READERS), ("printer", printers, PRINTERS)):
        new, stale = ratchet.compare(found, baseline)
        if new:
            print(f"One grammar means one {kind} per language, the CANONICAL one of the baseline.")
        if not ratchet.report(f"{kind} of a program language", new, stale, found,
                              f"{kind.upper()}S in scripts/checks/check_one_grammar.py"):
            failed = True

    def per_language(found):
        return ", ".join(f"{lang} {sum(1 for site in found if site.startswith(lang + ' '))}"
                         for lang in (".prog", ".qppm", ".qec", ".sysprog"))

    detail = (f"{len(progs)} .prog programs, 0 legacy spellings; reader files: {per_language(readers)}; "
              f"printer files: {per_language(printers)}; baseline {len(READERS)} + {len(PRINTERS)}")
    if failed:
        print("\nEXIT 1 — a legacy spelling, a stale file, or a second grammar.")
    else:
        print(f"OK: {len(progs)} .prog program(s), 0 legacy spellings, 0 stale .qprog; "
              f"{len(readers)} reader file(s) and {len(printers)} printer file(s), all in the baseline.")
    ratchet.summary("readers and printers", not failed,
                    detail if not failed else "see the FAIL lines of check_one_grammar.py")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
