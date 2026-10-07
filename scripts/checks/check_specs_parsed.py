#!/usr/bin/env python3
"""check_specs_parsed.py — ★★★ THE LAW: EVERY PROOF OBLIGATION IS PARSED FROM A `.prog` FILE.

Owner, 2026-08-20: *"You cannot define any proof obligation in Lean.  All proof obligations are
parsed from `QParamSpec/*.prog`.  Some internal Lean lemmas are allowed, but eventually all proof
obligations are parsed.  Make sure this law is enforced for all Exercises."*

`check_prog_sole_source.py` already enforces the PROGRAM half — no lane may define its `Circ` in
Lean.  This is the SPEC half, and until now nothing checked it.  The two are the same law applied
to the two halves of a `.prog` file.

WHAT IS AN OBLIGATION.  `GadgetSpec` (FormalRV/QParamSpec/Norm.lean) has two kinds of field:

  * OBLIGATION-STATING (what must be true) — `W`, `S`, `A`, `R_count`, `R_depth`, `N_moves`,
    `N_false_at`.  These are the spec.  Every one MUST be the parse of a `.prog` spec line.
  * PROOF-CARRYING (the evidence) — `lowers`, `loopsLive`, `S_holds`, `A_holds`, `R_holds`,
    `R_depth_holds`, `N_moves_holds`, `N_refuted`.  These are Lean proofs and are allowed to be
    anything; internal Lean lemmas live here.

⚠ THIS SCRIPT REPORTS, IT DOES NOT YET REFUSE.  Thirty of the thirty-five obligation fields are
Lean-side today because `FormalRV/QParamSpec/Parser.lean` reads `requires` ONLY (`specLinesNotYet` refuses
`assumes`/`ensures`/`outcomes`/`resource` BY NAME).  A gate that fails on day one is a gate someone
disables; this one prints the ledger and exits 0 while `--strict` is off, and the ledger is the
work list.  Turn on `--strict` when the count reaches zero so it can never regress.
"""
from __future__ import annotations
import re, sys, pathlib
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import read_program_bytes

# Windows consoles default to cp1252; this gate prints the tree's own Unicode.
try:
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')
except Exception:
    pass

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
SPEC = ROOT / "FormalRV" / "QParamSpec"
# the example lane moved to FormalRV/Examples/; a gate that scans only the old root is vacuous
SPEC_EXTRA = ROOT / "FormalRV" / "Examples"
PROGRAMS = ROOT / "Exercise" / "programs"
# The QParam DESIGN CORPUS (`GRAMMAR.md`, `primer.prog` … `Gidney2025.prog`).
# ⚠ The old name `SPECTERM` was carried through four renames and ended up pointing at
#   `FormalRV/QParamSpec/QParamSpec`, which does not exist — a path built by string rewriting
#   rather than by looking. Renamed to say what it is.
QPARAM_CORPUS = ROOT / "FormalRV" / "QParamSpec" / "QParam"

# `GadgetSpec`'s two kinds of field.
OBLIGATION_FIELDS = ["W", "S", "A", "R_count", "R_depth", "N_moves", "N_false_at"]
PROOF_FIELDS = ["lowers", "loopsLive", "S_holds", "A_holds", "R_holds",
                "R_depth_holds", "N_moves_holds", "N_refuted"]

# The five surface lines of `FormalRV/QParamSpec/QParam/GRAMMAR.md` §7, and which obligation each one carries.
SURFACE = {
    "requires": ["W"],
    "assumes":  ["S", "A"],
    "ensures":  ["S", "A"],
    "outcomes": ["S"],
    "resource": ["R_count", "R_depth"],
}
LANES = ["dj", "grover", "measAdder", "lookup", "shor"]


def lean_sources() -> list[tuple[pathlib.Path, str]]:
    return [(p, p.read_text(encoding="utf-8", errors="replace"))
            for p in sorted(list(SPEC.rglob("*.lean")) + list(SPEC_EXTRA.rglob("*.lean")))]


def parsed_obligations() -> set[str]:
    """Names produced by `spec_def` — these ARE parses, by construction."""
    names: set[str] = set()
    for _, txt in lean_sources():
        names.update(re.findall(r"^\s*spec_def\s+(\w+)\s+from\s", txt, re.M))
    return names


def def_bodies() -> dict[str, str]:
    """name -> its Lean definition body, so a one-line wrapper over a parse still counts as
    PARSED.  ⚠ Without this the five `W` fields read as violations: `dj_W` is a Lean `def`, but
    its BODY is `dj_requires.holds dim env []` — the parse, wrapped.  A gate that cannot see one
    level of indirection would order a lane to re-transplant work already done."""
    out: dict[str, str] = {}
    for _, txt in lean_sources():
        # ⚠ TWO traps, both of which made this gate LIE about already-transplanted work:
        #  1. the signature may contain `:` (binders like `(dim : Nat)`), so the pre-`:=` run must
        #     be a non-greedy ANY, not a negated class — `[^:=]*` matched nothing;
        #  2. the body is usually on the FOLLOWING lines (`def shor_W … :=\n  shor_requires.holds
        #     dim env []`), so a same-line capture returns "" and the parse is invisible.
        # Capture to the next blank line or top-level declaration.
        for m in re.finditer(
                r"^\s*(?:noncomputable\s+)?(?:def|abbrev)\s+(\w+)\b.*?:=(.*?)(?=\n\s*\n|\n(?:/-|@\[|noncomputable |def |theorem |abbrev |end |#))",
                txt, re.S):
            out.setdefault(m.group(1), " ".join(m.group(2).split()))
    return out


def traces_to_parse(val: str, parsed: set[str], bodies: dict[str, str], depth: int = 3) -> bool:
    """Does `val`, or anything it unfolds to within `depth` steps, mention a `spec_def` name?"""
    if any(p in val for p in parsed):
        return True
    if depth == 0:
        return False
    return any(traces_to_parse(bodies[tok], parsed, bodies, depth - 1)
               for tok in re.findall(r"\w+", val) if tok in bodies)


def field_bindings() -> dict[str, str]:
    """Every `<field> := <value>` inside a `GadgetSpec` literal, across the spec column."""
    out: dict[str, str] = {}
    for path, txt in lean_sources():
        # a `GadgetSpec where` / `: GadgetSpec where` block, up to the next top-level decl
        for m in re.finditer(r"GadgetSpec\s+where\b(.*?)(?=\n(?:/-|@\[|noncomputable |def |theorem |end ))",
                             txt, re.S):
            block = m.group(1)
            for fm in re.finditer(r"^\s{2,}(\w+)\s*:=\s*(.+?)\s*$", block, re.M):
                fld, val = fm.group(1), fm.group(2)
                if fld in OBLIGATION_FIELDS:
                    out.setdefault(f"{path.name}:{fld}", val)
    return out


def surface_lines_present(progdir: pathlib.Path) -> dict[str, set[str]]:
    """Which of the five surface lines each lane actually WRITES.

    ⚠⚠ **A LANE IS NOW TWO FILES, AND SCANNING ONLY `*.prog` MADE THIS LEDGER LIE.**
    2026-08-22 split the suite into a PROGRAM file (`DJLegacy.prog`, QParam) and a SPECIFICATION file
    (`DJLegacy.spec`, QParamSpec) joined by the grammar's `use` production.  The spec lines moved to the
    `.spec`; this function still globbed `*.prog`, so it reported all five lanes as missing ALL
    FIVE columns while every one of them was still written and still proved.  A ledger that
    under-reports is worse than none — it invites someone to "fix" a column that is already closed.

    ⇒ A lane is keyed by its STEM (`DJ`), and its surface is the UNION over `DJLegacy.prog` and
    `DJLegacy.spec`.  A lane that was never split is unaffected: it simply has no `.spec` half."""
    out: dict[str, set[str]] = {}
    if not progdir.is_dir():
        return out
    for p in sorted(list(progdir.glob("*.prog")) + list(progdir.glob("*.spec"))):
        present = {k for k in SURFACE if re.search(rf"^\s*{k}\s", read_program_bytes(p).decode("utf-8",
                                                                             "replace"), re.M)}
        out.setdefault(p.stem, set()).update(present)
    return out


def parser_refusals() -> list[str]:
    """The lines `FormalRV/QParamSpec/Parser.lean` refuses BY NAME — the mechanical cause of the gap."""
    txt = (ROOT / "FormalRV" / "QParamSpec" / "Parser.lean").read_text(encoding="utf-8", errors="replace")
    m = re.search(r"specLinesNotYet\s*:\s*List String\s*:=\s*\[(.*?)\]", txt, re.S)
    return re.findall(r'"([^"]+)"', m.group(1)) if m else []


def selftest() -> None:
    """★ The gate must FIRE on a synthetic violation, or it is decoration."""
    fake = 'x : GadgetSpec where\n  name := "f"\n  W := myLeanW\n  R_count := myLeanR\n'
    hits = re.findall(r"^\s{2,}(\w+)\s*:=\s*(.+?)\s*$", fake, re.M)
    found = {f for f, _ in hits if f in OBLIGATION_FIELDS}
    assert found == {"W", "R_count"}, f"self-test FAILED: {found}"
    assert "R_holds" not in found, "self-test FAILED: proof field misclassified as obligation"
    print("  self-test OK: the detector fires on a Lean-side `W`/`R_count`, "
          "and does not fire on `R_holds`")


def main() -> int:
    strict = "--strict" in sys.argv
    selftest()

    refused = parser_refusals()
    parsed = parsed_obligations()
    bindings = field_bindings()
    ex = surface_lines_present(PROGRAMS)
    st = surface_lines_present(QPARAM_CORPUS)

    print(f"\n  parser reads: 'requires' only; REFUSES by name: {refused}")
    print(f"  `spec_def` parses in the tree: {sorted(parsed) if parsed else 'none'}")

    print("\n  ── surface lines WRITTEN, per corpus " + "─" * 40)
    print(f"  {'file':<22}{'requires':<10}{'assumes':<9}{'ensures':<9}{'outcomes':<10}resource")
    for label, table in (("Exercise/programs", ex), ("QParamSpec", st)):
        print(f"  -- {label}")
        for fn, present in table.items():
            cells = "".join(("yes" if k in present else "-").ljust(w)
                            for k, w in zip(SURFACE, (10, 9, 9, 10, 8)))
            print(f"  {fn:<22}{cells}")

    print("\n  ── obligation fields bound to a LEAN definition " + "─" * 26)
    violations = sorted(bindings.items())
    bodies = def_bodies()
    for where, val in violations:
        parsed_hit = traces_to_parse(val, parsed, bodies)
        mark = "PARSED " if parsed_hit else "LEAN   "
        print(f"  {mark}{where:<38} := {val[:44]}")

    # ⚠⚠ THE LEDGER IS COMPUTED FROM THE `.prog` SURFACE, NOT FROM THE LEAN BODIES.
    # Tracing a Lean field back to its parse needs a Lean parser, not a regex; two attempts at it
    # here both LIED (one reported every `W` as a violation, the next reported none as parsed).
    # The surface table above is exact and decides the question outright: an obligation can only
    # be parsed if the LINE THAT CARRIES IT EXISTS in the shipped `.prog` file.  So the count
    # below is a LOWER BOUND on the violations, derived from what the files actually contain.
    shipped = {fn: present for fn, present in ex.items()}
    per_lane_missing = {}
    for fn, present in shipped.items():
        missing_cols = {c for k in SURFACE if k not in present for c in SURFACE[k]}
        per_lane_missing[fn] = sorted(missing_cols)

    unparseable = sum(len(v) for v in per_lane_missing.values())
    total = len(violations)
    print(f"\n  ── LEDGER " + "─" * 62)
    print(f"  `GadgetSpec` obligation fields found in Lean : {total}")
    print("  obligation columns that CANNOT be parsed today, because the shipped `.prog`")
    print("  file does not contain the line that carries them:")
    for fn, missing in sorted(per_lane_missing.items()):
        print(f"    {fn:<20} missing columns: {', '.join(missing) if missing else '(none)'}")
    print(f"  ⚠ obligation columns with NO source line     : {unparseable}")
    lean_side = [w for w, v in violations if not traces_to_parse(v, parsed, bodies)]

    # ── SECOND LEDGER: the obligations that ARE parses ───────────────────────
    # ⚠ The `GadgetSpec` ledger above CANNOT see these: a parsed obligation is a THEOREM applying a
    #   meaning function, not a record field.  Without this section the gate reported "35/35 LEAN"
    #   on a tree with four columns closed as parses — it could not tell no progress from progress.
    stated, proved, rules = scan_parsed_obligations()
    print("\n  ── PARSED OBLIGATIONS " + "─" * 50)
    if not stated and not proved:
        print("    (none — no declaration in FormalRV/QParamSpec/Spec applies a meaning function)")
    for nm, meaning, where, tgt in proved:
        via = meaning + (f" [{tgt}]" if tgt else "")
        print(f"    PROVED  {nm:<30} via {via:<34} {where}")
    for nm, meaning, where in stated:
        print(f"    stated  {nm:<30} via {meaning:<34} {where}")
    if rules:
        print("    ── generic CALCULUS RULES (not lane obligations; no `.prog` block named) ──")
        for nm, meaning, where, _t in rules:
            print(f"    RULE    {nm:<30} via {meaning:<34} {where}")
    print(f"  obligations PROVED as a parse  : {len(proved)}")
    print(f"  generic rules (NOT obligations): {len(rules)}")
    print(f"  obligations STATED, not proved : {len(stated)}")
    print("  ⚠ a TEXT SCAN, so a FLOOR and not a proof — `theorem` vs `def` is what separates")
    print("    PROVED from STATED, and the tree's convention is a `def`, never a `sorry`.")

    print("\n  THE LAW: every obligation field must be a parse.  ⚠ THE OLD BLOCKER IS GONE —")
    print("  `FormalRV/QParamSpec/Parser.lean` now SKIPS the four spec lines AND the `define` column")
    print("  (refusing a `requires` that calls into it), and `qparmspec_defs` carries the `define`")
    print("  table into Lean.  What remains is per-lane PROOF — plus `GadgetSpec` itself, whose")
    print("  fields are TYPES, so re-pointing them is a record change and not a lane edit.")

    if strict and lean_side:
        print("\n  REFUSED (--strict): obligations are still defined in Lean.")
        return 1
    return 0


# ★ A PARSED BLOCK reaches Lean only as a `qparmspec_def` constant, and every one is named
# `<lane><Unit>Req`.  Requiring that token separates a LANE OBLIGATION from a general RULE or
# from a DEFINITION of the spec language itself.
# ⚠ WRITTEN AS A RAW STRING ON PURPOSE.  A shell heredoc turns `` into a literal BACKSPACE
#   byte (U+0008); the resulting pattern '[a-z]\w*Req' matches NOTHING, and on
#   2026-08-21 that silently reported 0 obligations and 40 'rules'.
BLOCK_RX = re.compile(r"\b[a-z]\w*Req\b")

MEANINGS = ("specTriple", "specOutcomes", "specCostOK", "specLayeringOK", "SpecBlock.pre")


def scan_parsed_obligations():
    """Find declarations whose STATEMENT applies a meaning function.

    ⚠ A TEXT SCAN, deliberately reported as a floor.  `def` = the obligation is STATED (the tree's
    convention is a `def`, never a `sorry`, so nothing downstream mistakes it for discharged);
    `theorem` = something proves it.
    """
    DECL = re.compile(r"^(noncomputable def|private def|def|theorem|lemma)[ ]+"
                      r"([A-Za-z_][\w'.]*)", re.M)
    # ⚠ A DECLARATION IS BOUNDED BY THE NEXT ONE.  Without that bound a pattern-matching `def`
    #   (no `:=` at all) swallows everything after it, and a COMMENT mentioning a meaning function
    #   registers as an obligation.  That false positive was live in the first version of this scan.
    decls = []          # (kind, name, signature, "file:line")
    for f in sorted(list(SPEC.rglob("*.lean")) + list(SPEC_EXTRA.rglob("*.lean"))):
        raw = f.read_text(encoding="utf-8", errors="replace")
        # ⚠⚠ BLANK THE COMMENTS *BEFORE* MATCHING, NOT AFTER.  The scan used to run `DECL` over
        #   the RAW text and strip comments only from the already-matched body, so any PROSE line
        #   starting with `theorem `/`lemma ` inside a docstring registered as a declaration.  Two
        #   were LIVE on 2026-08-21 and were being counted among the PROVED obligations:
        #     "lemma someone had to prove ABOUT gidneyForward."  (MeasAdderGadgets.lean:539)
        #     "theorem about a single MeasAdder gadget."         (MeasAdderGadgets.lean:694)
        #   Newlines are PRESERVED so the reported `file:line` stays correct.
        def _blank(m):
            return re.sub(r"[^\n]", " ", m.group(0))
        txt = re.sub(r"/-[-!]?[\s\S]*?-/", _blank, raw)
        txt = re.sub(r"--[^\n]*", _blank, txt)
        ms = list(DECL.finditer(txt))
        for i, m in enumerate(ms):
            end = ms[i + 1].start() if i + 1 < len(ms) else len(txt)
            body = txt[m.end():end]
            cut = re.search(r":=|\bby\b", body)
            sig = body[:cut.start()] if cut else body
            kind = "theorem" if m.group(1) in ("theorem", "lemma") else "def"
            # ⚠ WHERE THE MEANING FUNCTION SITS DIFFERS BY KIND, and getting this wrong makes the
            #   scan silently UNDER-report.  A `theorem` NAMES its obligation in its TYPE (before
            #   `:=` / `by`); a `def` APPLIES the meaning function in its BODY (after `:=`).
            #   Searching only the signature found 1 of the 4 closed columns.
            # ⚠ BLOCK COMMENTS TOO, not just `--`.  A declaration's slice runs to the NEXT
            #   declaration, so it swallows the section header and docstring that precede that one —
            #   and `QParamLayering`'s §2 header says the words "specCostOK is untouched", which
            #   registered `resourceIsFullyMeant` as an obligation it is not.
            look = re.sub(r"/-[-!]?[\s\S]*?-/", "", sig if kind == "theorem" else body)
            look = re.sub(r"--[^\n]*", "", look)
            decls.append((kind, m.group(2), look,
                          f"{f.name}:{txt[:m.start()].count(chr(10)) + 1}"))

    # pass 1 -- `def`s that APPLY a meaning function: the obligations, as STATED
    stated = {}
    for kind, name, sig, where in decls:
        if kind != "def":
            continue
        if name in MEANINGS or name.split(".")[-1] in MEANINGS:
            continue                                     # the DEFINITION of a meaning function
        hit = next((k for k in MEANINGS if k in sig), None)
        if hit:
            stated[name] = (hit, where, sig)
    # ⚠ THE SAME DISCRIMINATOR THE `proved` TALLY USES, AND FOR THE SAME REASON.  A `def` that
    #   applies a meaning function to a BOUND block is a DEFINITION of the language's semantics,
    #   not a lane's obligation.  `QParamMeaning.specSat` — "program ⊨ spec", ∀-quantified over
    #   `b : SpecBlock` — began registering as a STATED obligation on 2026-08-21 the moment the
    #   suite moved under `FormalRV/QParamSpec/` and brought the meaning layer into this scan's scope.
    #   Coverage widened, which is right; counting a definition as an obligation is not.

    # pass 2 -- theorems.  ⚠ TWO SHAPES, and the INDIRECT one is the common one: a lane states
    #   the obligation as `def foo_parsed ... : Prop := specTriple ...` and then proves
    #   `theorem foo_parsed_holds ... : foo_parsed ...`.  A scan that only looked for the meaning
    #   function IN the theorem's own statement missed EVERY closed column in the tree.
    # \u26a0\u26a0\u2605\u2605\u2605 AN OBLIGATION NAMES A PARSED BLOCK; A *RULE* QUANTIFIES OVER ONE.
    #   `FormalRV/QParamSpec/QParamCompose.lean`'s calculus rules (`SpecCost.seq`, `.seqAdd`, `.conseq`,
    #   `.intro`, `.unrollAsc`, `.det`) all apply `specCostOK` \u2014 through the `SpecCost` judgment \u2014
    #   but they mention NO `.prog` file and NO lane: their blocks are bound variables `B`, `B1`,
    #   `B2`.  Counting them among "obligations PROVED as a parse" inflated the headline by SIX and
    #   was live on 2026-08-21.  A parsed block reaches Lean only as a `qparmspec_def` constant, and
    #   every one of those is named `<lane><Unit>Req`; requiring that token is the discriminator.
    #   \u2605 They are still REPORTED \u2014 as rules, which is what they are.
    BLOCK = re.compile(r"\b[a-z]\w*Req\b")
    proved, rules = [], []
    for kind, name, sig, where in decls:
        if kind != "theorem":
            continue
        if "\u00ac" in sig or "Not " in sig:
            continue                                     # a REFUTATION is a control, not a column
        tgt = next((s for s in stated if re.search(r"\b" + re.escape(s) + r"\b", sig)), None)
        hit = tgt and stated[tgt][0] or next((k for k in MEANINGS if k in sig), None)
        if not hit:
            continue
        row = (name, hit, where, tgt)
        # ⚠ THE INDIRECT SHAPE INHERITS ITS TARGET'S BLOCK.  A lane states the column as
        #   `def dj_A_parsed ... := specTriple djReq ...` and proves `theorem dj_A_parsed_holds :
        #   dj_A_parsed ...` — whose own signature names NO block.  Testing only the theorem's
        #   signature demoted five real lane obligations to "rules"; the target's signature is the
        #   one that has to carry the block.
        is_obl = bool(BLOCK_RX.search(sig)) or bool(tgt and BLOCK_RX.search(stated[tgt][2]))
        (proved if is_obl else rules).append(row)

    closed = {t for _, _, _, t in proved if t} | {t for _, _, _, t in rules if t}
    # ⚠ THE DISCRIMINATOR BELONGS HERE, NOT ON `stated` ITSELF.  Filtering the dict broke
    #   TARGET RESOLUTION in pass 2 and silently dropped 8 declarations from BOTH tallies.
    #   `stated` stays complete; only the REPORTED list is narrowed to real lane obligations,
    #   which is what excludes `QParamMeaning.specSat` (∀ b : SpecBlock — a definition of
    #   the ⊨ relation, not any lane's obligation).
    open_stated = [(n, m, w) for n, (m, w, _s) in stated.items()
                   if n not in closed and BLOCK_RX.search(_s)]
    return open_stated, proved, rules


if __name__ == "__main__":
    raise SystemExit(main())
