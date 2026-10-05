#!/usr/bin/env python3
"""survey_basis_rows.py — WHICH CORPUS ROWS ARE REACHABLE BY THE BASIS RAIL, AND WHICH ARE PROVED.

  ★ WHY THIS EXISTS.  `CorpusRail.specTriple_of_basis_relabel` proves a row only when BOTH halves
  are basis objects: the gadget body must be `X`/`CX`/`CCX` only (transitively through its calls),
  and the `assumes`/`ensures` must be plain kets.  `H` creates superposition and `CZ` is
  diagonal-with-phase, so neither has a `gate_*_acts_on_basis` and neither ever will —
  a row over them is BLOCKED ON THE PHASE LAYER, not on effort.

  ⚠ Two sessions in a row picked rows by reading a handoff instead of measuring, and both
  mis-stated what was reachable ("MeasAdder is 13/13 basis" — true of the assertion pair, false of
  the gadget BODY).  Run this before planning; it takes a second.

  ⚠ THIS IS A TRIAGE TOOL, NOT A CHECKER.  It reads the `.prog` text, not the parse.  A row it
  calls reachable may still need machinery that does not exist yet (strided bands, tensor writers,
  `elab_ite` at a symbolic predicate) — see the `corpus-basis-reachability-census` note.  It never
  reports a row as PROVED that has no `_correct` theorem, because that column is grepped from the
  Lean files.

  ★★ THE PROVED COLUMN IS KEYED ON THE `qparmspec_def`, NOT ON A THEOREM'S NAME (2026-08-24).  A
  row is proved when some `<x>_correct` theorem's STATEMENT applies `specTriple` to the constant
  that `qparmspec_def <Req> from "<file>" for "<block>"` binds to that block.  The old stem+ALIAS
  grep survives as a FALLBACK only, and anything it alone catches is printed by name — because a
  ledger keyed on a name loses a row the moment its author abbreviates the stem, which is exactly
  how `gmfr_correct` and `gdiff_correct` went missing while COMPILING and AXIOM-CLEAN.
  The reverse leak is printed too: every `_correct` theorem that no block claims.

  ⚠ RUN IT FROM THE REPO, NOT FROM A COPY.  `ROOT` is derived from `__file__`, so executing this
  file out of a scratch directory surveys that directory and prints a serene "0 of 0".

  usage:  python scripts/surveys/survey_basis_rows.py
"""
import io, re, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder, read_program_bytes


def _stage_text(path):
    """`io.open(path, encoding='utf-8').read()` of a `.prog` that may be a stage folder (program_sources.py)."""
    return read_program_bytes(path).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')


ROOT  = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PROGS = os.path.join(ROOT, "FormalRV", "QParamSpec", "QParam")
LEAN  = os.path.join(ROOT, "FormalRV", "QParamSpec")

# the six DESIGN-corpus files.  GE2021 / Gidney2025 are out of scope for the proof pass.
# ★★ BOTH LISTS ARE NOW GLOBS.  They were hardcoded filenames in one directory, and the
# 2026-08-23 restructure to `Corpus/<Name>/{<file>.prog,Proof.lean}` made every one of them
# resolve to nothing: the survey reported 0 blocks and 0 proved rows while printing four
# "does not exist" warnings.  The warnings were the only thing that stopped it reading as a pass.
# ⚠⚠ **`SKIP` IS NOW EMPTY, AND THAT IS THE POINT (2026-08-25).**  It used to hold
# `("GE2021", "Gidney2025")` with the comment *"stay OUT of the proof pass"* — true when the
# three paper `.prog`s had no `specTriple` at all.  On 2026-08-25 the SEMANTIC column opened
# (`FormalRV/Audit/{GidneyEkera2021,CainXu2026}/SemanticProof.lean`) and those rows became real
# work with real proofs — and this survey, THE ONLY LEDGER IN THE TREE, could not see any of them.
#
# ★ A name-based filter is a hardcoded path with extra steps, exactly as the four glob defects
# above record.  A lane is WHATEVER BINDS IT.  `CainXu2026.prog` was never even listed here, so
# it was excluded by an accident of spelling rather than by a decision.
#
# ⚠ The consequence, stated so nobody reads a regression into it: the TOTAL grows by the three
# papers' blocks (77 of them).  The design corpus's own numbers are unchanged — compare per FILE,
# not against a remembered TOTAL.
SKIP = ()


def _glob(root, pred):
    out = []
    for dp, dirs, fs in os.walk(root):
        out += [os.path.join(dp, d) for d in dirs if pred(d) and is_stage_folder(os.path.join(dp, d))]
        dirs[:] = [d for d in dirs if d != '.lake' and not is_stage_folder(os.path.join(dp, d))]
        for f in sorted(fs):
            if pred(f):
                out.append(os.path.join(dp, f))
    return sorted(out)


_QS = os.path.join(ROOT, "FormalRV", "QParamSpec")

# the DIRECTORY reading — kept only so the two can be compared and a move REPORTED.
_CORPUS_LEAN_BYDIR = _glob(_QS, lambda f: f == 'Proof.lean' or
                           (f.startswith('Corpus') and f.endswith('.lean') and f != 'CorpusRail.lean'))

_QPDEF_SRC = re.compile(r'qparmspec_defs?\s+\w+\s+from\s+"([^"]+)"')


def _lean_binding_a_corpus_prog():
    """★★★ EVERY `.lean` ANYWHERE IN THE TREE THAT BINDS A `Corpus/` `.prog`.

    ⚠⚠ **FOURTH INSTANCE OF THE SAME DEFECT, 2026-08-24.**  `CORPUS_LEAN` was a glob rooted at
    `FormalRV/QParamSpec`.  Another session moved `Corpus/Small/Proof.lean` to
    `FormalRV/PPM/Proofs/SmallProgSpecs.lean` — in a commit whose subject is about GE2021 and
    mentions neither file — and the survey stopped seeing its six `_correct` theorems:
        TOTAL proved 57 -> 51,  basis 35/35 -> 34/35,  and the script still EXITED 0.
    The rows were never unproved; they were UNSCANNED.  The `.prog` half already followed the
    binder rail and was unaffected, which is why only the PROVED column moved — the most
    misleading possible shape, since it reads as a regression in the proofs.

    ★ THE RULE THIS ENCODES: a lane is WHATEVER BINDS IT, not whatever directory it sits in.
    Scanning for the binding cannot be broken by a move, because the binding is what the
    elaborator checks — a lane that moves without updating its `from "…"` breaks the BUILD."""
    out = []
    for dp, dirs, fs in os.walk(os.path.join(ROOT, "FormalRV")):
        dirs[:] = [d for d in dirs if d != '.lake']
        for f in sorted(fs):
            if not f.endswith('.lean'):
                continue
            p = os.path.join(dp, f)
            try:
                t = io.open(p, encoding='utf-8').read()
            except OSError:
                continue
            if 'qparmspec_def' not in t:
                continue
            for rel in _QPDEF_SRC.findall(t):
                r = rel.replace(os.sep, '/')
                # ⚠ `/Audit/` ADDED 2026-08-25.  The scan was restricted to `/Corpus/`, so the
                # three PAPER lanes — which bind their `.prog` exactly the same way, from
                # `FormalRV/Audit/<Paper>/` — were invisible to the ledger no matter how many
                # rows they proved.  Same defect class as the four globs above, one directory over.
                if '/Corpus/' in r or '/Audit/' in r:
                    out.append(p)
                    break
    return sorted(set(out))


_QPDEF_NAME = re.compile(r'qparmspec_def\s+([A-Za-z_][A-Za-z0-9_]*)\s+from\s+"')


def _req_names(files):
    """the `qparmspec_def` constants those files bind — the bootstrap for the scan below."""
    names = set()
    for f in files:
        try:
            t = io.open(f, encoding='utf-8').read()
        except OSError:
            continue
        names.update(_QPDEF_NAME.findall(t))
    return names


def _lean_proving_against_a_binding(reqs):
    """\u2605\u2605\u2605 EVERY `.lean` THAT PROVES A ROW AGAINST A BINDING MADE IN ANOTHER FILE.

    \u26a0\u26a0 **FIFTH INSTANCE OF THE SAME DEFECT, 2026-08-29.**  The scan above follows the
    BINDING (`qparmspec_def`), which fixed the fourth instance.  But a row's PROOF need not live
    in the file that binds it: `Audit/Gidney2025/Semantic/Loop2RowCorrect.lean` proves
    `gLoop2_correct` about `gL2Row`, which `Loop2Row.lean` binds.  It was never scanned, so
    `gLoop2` read as OPEN while COMPILING and AXIOM-CLEAN \u2014 the same shape as `gmfr_correct`,
    one indirection further out.

    \u2605 THE RULE THIS ENCODES: a lane is whatever binds it OR PROVES AGAINST ITS BINDING.  The
    binding is a `qparmspec_def` constant; a file that applies `specTriple`/`specOutcomes` to one
    of those constants is part of that lane wherever it sits.  Keyed on the CONSTANT, so no
    theorem name and no directory can defeat it."""
    if not reqs:
        return []
    heads = re.compile(r'\b(?:specTriple|specOutcomes)\s+(' + '|'.join(sorted(map(re.escape, reqs))) + r')\b')
    out = []
    for dp, dirs, fs in os.walk(os.path.join(ROOT, "FormalRV")):
        dirs[:] = [d for d in dirs if d != '.lake']
        for f in sorted(fs):
            if not f.endswith('.lean'):
                continue
            p = os.path.join(dp, f)
            try:
                t = io.open(p, encoding='utf-8').read()
            except OSError:
                continue
            if 'specTriple' not in t and 'specOutcomes' not in t:
                continue
            if heads.search(t):
                out.append(p)
    return sorted(set(out))


_BINDERS = sorted(set(_CORPUS_LEAN_BYDIR) | set(_lean_binding_a_corpus_prog()))
_PROVERS = _lean_proving_against_a_binding(_req_names(_BINDERS))
CORPUS_LEAN = sorted(set(_BINDERS) | set(_PROVERS))

# \u26a0 files that PROVE a row but bind nothing \u2014 reported, so the next reader sees the
#   indirection rather than a phantom open row.
_PROVE_ONLY = sorted(set(_PROVERS) - set(_BINDERS))

# ⚠ a lane that has LEFT the directory is reported, not silently absorbed — the whole point is
#   that the next reader sees the move rather than a phantom regression.
_MOVED_OUT = sorted(set(_lean_binding_a_corpus_prog()) - set(_CORPUS_LEAN_BYDIR))


# ═══════════════════════════════════════════════════════════════════════════════════════════════
# ★★★ THE CORPUS IS **WHAT THE LEAN FILES BIND**, NOT WHAT LIVES IN ONE DIRECTORY.
#
#   ⚠⚠ THIS LIST USED TO BE `glob(FormalRV/QParamSpec/**/*.prog)`, AND IT SILENTLY LOST A WHOLE
#   LANE ON 2026-08-24.  Another session moved `MeasAdder.prog` to
#   `FormalRV/Arithmetic/MeasuredAdder/` (its Lean binder was updated and still builds green).  The
#   survey's root did not move, so the file simply stopped being seen:
#       TOTAL 63 -> 50 blocks,  proved 50 -> 40.
#   TEN PROVED ROWS LEFT THE LEDGER AND THE SCRIPT EXITED 0.  They were never unproved — they were
#   unscanned.  A ledger that quietly drops ten green rows is the same class of defect as one that
#   inflates: `gmfr_correct`/`gdiff_correct` all over again, by a different route.
#
#   ★ THIS IS THE THIRD INSTANCE IN ONE SESSION (`CainXu2026` -> `Audit/`, the paper lanes ->
#   `Audit/`, `MeasAdder` -> `Arithmetic/`), and the SECOND script to have it — see
#   `scripts/checks/check_record_slot_disjoint.py`, fixed the same day for the same reason.
#   **A GLOB ROOTED AT ONE SUBTREE IS A HARDCODED PATH WITH EXTRA STEPS.**
#
#   ★ THE FIX IS NOT A WIDER GLOB — it is to FOLLOW THE BINDING.  A row's identity already rests on
#   `qparmspec_def <Req> from "<path>.prog" for "<block>"`, and that path is checked by the
#   elaborator: if a lane moves and its binder is not updated, the BUILD breaks, loudly.  So the
#   binder is the one authority that cannot silently drift.  Deriving the file list from it makes
#   this survey move-proof by construction.
#
#   ⚠ UNION, not replacement.  A `.prog` sitting in `Corpus/` with NO binding at all must still be
#   counted, or it vanishes from the denominator and its rows stop being reported as open —
#   `Lookup.prog` is exactly that file (no `qparmspec_defs` table anywhere; see the UNSTATABLE
#   warning below).  Dropping it would hide three open rows instead of naming them.
# ═══════════════════════════════════════════════════════════════════════════════════════════════
_BOUND_PROG = re.compile(r'from\s+"([^"]*\.prog)"')


def _bound_progs():
    """every `.prog` a Corpus Lean file BINDS, as an absolute path (deduped, existing only)."""
    out = set()
    for f in CORPUS_LEAN:
        try:
            t = io.open(f, encoding='utf-8').read()
        except OSError:
            continue
        for rel in _BOUND_PROG.findall(t):
            p = os.path.join(ROOT, rel.replace('/', os.sep))
            if os.path.exists(p):
                out.add(os.path.abspath(p))
    return out


# ⚠ UNION over BOTH homes: a `.prog` with no binder at all must still be counted, or its rows
#   vanish from the denominator instead of being reported as open.
_CORPUS_DIR_PROGS = ({os.path.abspath(p)
                      for p in _glob(os.path.join(_QS, "Corpus"), lambda f: f.endswith('.prog'))}
                     | {os.path.abspath(p)
                        for p in _glob(os.path.join(ROOT, "FormalRV", "Audit"),
                                       lambda f: f.endswith('.prog'))})
FILES = sorted(p for p in (_bound_progs() | _CORPUS_DIR_PROGS)
               if not any(k in os.path.basename(p) for k in SKIP))

# a gate with no basis action, or a construct that leaves the unitary basis fragment
NONBASIS_GATE = re.compile(r'^\s*(H|Rz|Rx|Ry|S|T|Z|CZ|SWAP|measure|when|ctrl|uncompute)\b')
CALL          = re.compile(r'^\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(')
# a writer that is not a plain ket:  |+>/|->, a sum, a root of unity, a phase, an amplitude family
NONBASIS_KET  = re.compile(r'\|[+−\-]⟩|Σ|ω\(|sqrt|cos\(|sin\(|\(-1\)\^|α')


def parse(path):
    """gadget/program name -> body lines, and spec name -> spec lines."""
    gadgets, specs, cur, mode = {}, {}, None, None
    for ln in _stage_text(path).split('\n'):
        m = re.match(r'^(gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\[', ln)
        if m:
            cur, mode = m.group(2), 'body'; gadgets[cur] = []; continue
        m = re.match(r'^spec\s+([A-Za-z_][A-Za-z0-9_]*)\s*:', ln)
        if m:
            cur, mode = m.group(1), 'spec'; specs[cur] = []; continue
        if re.match(r'^(define|params|map|use|amps|arrays)\b', ln):
            cur, mode = None, None; continue
        if cur is None: continue
        (gadgets if mode == 'body' else specs)[cur].append(ln)
    return gadgets, specs


# ⚠⚠ A CORPUS ROW'S `_correct` DOES NOT COVER ITS `outcomes` LINE.  Be precise about which claim
# this is, because the weaker version of it is now FALSE: a checker DOES exist -- `Meaning.
# specOutcomes` / `outcomesHolds` / `bandReadsProb`, landed 2026-08-23 -- and `DJParsed` and
# `GroverParsed` consume it on their own lanes.  What is missing is the WIRING: `specTriple`
# conjoins `requires`/`assumes`/`ensures` and nothing else, and every corpus row is stated as
# `specTriple`, so for the handful of blocks whose POINT is the measurement statistics the proved
# column means the STATE half only.  Fixing this is a fold, not new physics.  Measured, printed,
# and not rounded off.
OUTCOMES = re.compile(r'^\s*outcomes\s+(.*)$')


def outcomes_blocks(path):
    """spec names in `path` whose `outcomes` line is not `none`."""
    out, cur = [], None
    for ln in _stage_text(path).splitlines():
        m = re.match(r'^spec\s+([A-Za-z_][A-Za-z0-9_]*)\s*:', ln)
        if m:
            cur = m.group(1); continue
        m2 = OUTCOMES.match(ln)
        if m2 and cur is not None:
            if m2.group(1).strip() != 'none':
                out.append(cur)
            cur = None
    return out


def _spec_bodies(text):
    """(name, body) for every `spec` block in `text`.

    ⚠ A block ENDS at the next line that starts in column 0 — the next `spec`, `gadget`,
    `define`, `program`, or comment.  Delimiting by "the next `spec`" instead would let a keyword
    inside an intervening GADGET body be read as part of the previous spec, which is the same
    class of defect as `bulk-sweeps-over-prog-hit-define-bodies`."""
    out, name, buf = [], None, []
    for ln in text.splitlines():
        m = re.match(r'^spec\s+([A-Za-z_][A-Za-z0-9_]*)\s*:', ln)
        if m:
            if name is not None:
                out.append((name, "\n".join(buf)))
            name, buf = m.group(1), []
            continue
        if name is not None:
            if ln and not ln[0].isspace():          # a new top-level item ends the block
                out.append((name, "\n".join(buf)))
                name, buf = None, []
            else:
                buf.append(ln)
    if name is not None:
        out.append((name, "\n".join(buf)))
    return out


NONUNITARY_STMT = re.compile(r'^\s*(measure\b|when\b)')


def _nonunitary(path):
    """gadget name -> does it reach `measure` / `when` transitively?

    ⚠ `comUnitary` is `none` on `Com.meas`, and `Circ.cif` ("when c[...]") lowers to
    `Com.meas` (`GateLangLower.lean`).  So a gadget that reaches either has NO extracted
    unitary, and `specTriple_of_phase_eigen` -- the one driver that actually checks a parsed
    scalar -- cannot be pointed at it."""
    gad = {n: b for n, b in _kw_blocks(_stage_text(path), 'gadget')}
    nu = {n: any(NONUNITARY_STMT.match(l) for l in b.split("\n")) for n, b in gad.items()}
    calls = {n: {m.group(1) for m in map(CALL.match, b.split("\n"))
                 if m and m.group(1) in gad and m.group(1) != n}
             for n, b in gad.items()}
    changed = True
    while changed:
        changed = False
        for n in gad:
            if not nu[n] and any(nu.get(m, False) for m in calls[n]):
                nu[n] = True; changed = True
    return nu


def _kw_blocks(text, kw):
    out, name, buf = [], None, []
    for l in text.split("\n"):
        m = re.match(r'^' + kw + r'\s+([A-Za-z_][A-Za-z0-9_]*)\s*[\[(:]', l)
        if m:
            if name: out.append((name, "\n".join(buf)))
            name, buf = m.group(1), []
            continue
        if name is not None:
            if l and not l[0].isspace():
                out.append((name, "\n".join(buf))); name, buf = None, []
            else:
                buf.append(l)
    if name: out.append((name, "\n".join(buf)))
    return out


def unpinned_scalar_blocks(path):
    """spec names whose `ensures` is a TOP-LEVEL scalar times a writer AND whose gadget is
    non-unitary -- i.e. whose headline scalar NO obligation in the tree pins.

    \u26a0\u26a0 `specTriple`'s state-equality arm compares DENSITY matrices, and
    `toVec (.smul e k) * (\u2026)\u1d34 = (e * conj e) \u2022 (toVec k * (toVec k)\u1d34)`.  A scalar of modulus one
    therefore VANISHES: `ensures {{ (-1)^v * K }}` and `ensures {{ 1 * K }}` are the SAME
    obligation (`CorpusRail.toVec_outer_phase_blind`).  That is not a defect -- a GLOBAL phase is
    genuinely unobservable -- but it means a row can go green while saying nothing about the sign
    the `.prog` wrote.

    \u2605 THE TREE'S ANSWER IS `specTriple_of_phase_eigen`, which demands `U u = \u03bb u` and so really
    checks the scalar.  It needs `comUnitary C = some U`.  A gadget reaching `measure` or `when`
    has none, so for THOSE blocks the scalar is pinned by nothing at all -- and that is what this
    reports.  A scalar INSIDE a \u03a3 is a RELATIVE phase, is observable, and is not in this class."""
    nu = _nonunitary(path)
    out = []
    for nm, body in _kw_blocks(_stage_text(path), 'spec'):
        m = re.search(r'^\s*ensures\s+(.*?)(?=^\s*(outcomes|resource)\b)', body, re.S | re.M)
        if not m: continue
        ens = " ".join(m.group(1).split())
        inner = ens[ens.find("{{") + 2:].strip() if "{{" in ens else ens.strip()
        if inner.startswith("\u03a3"):
            continue
        if "*" in inner and "|" in inner and inner.index("*") < inner.index("|") \
                and nu.get(nm, False):
            out.append(nm)
    return out


def _selftest_unpinned():
    """\u26a0\u26a0 THE CHECKER GETS CHECKED.  A \u03a3-internal scalar and a UNITARY gadget must both be
    passed over; only the top-level scalar on a non-unitary gadget is reported."""
    fx = """gadget meas1[q: 1](n):
  measure 0 \u21a6 c[0]

gadget pure1[q: 1](n):
  X(0)

spec unpinned:
  ensures   {{ (-1)^v * |y\u27e9_q[0, 1) }}
  outcomes  none

spec relative:
  ensures   {{ \u03a3 z < 2 . (-1)^z * |z\u27e9_q[0, 1) }}
  outcomes  none

spec fine:
  ensures   {{ |y\u27e9_q[0, 1) }}
  outcomes  none
"""
    nu = {'meas1': True, 'pure1': False, 'unpinned': True, 'relative': True, 'fine': True}
    got = []
    for nm, body in _kw_blocks(fx, 'spec'):
        m = re.search(r'^\s*ensures\s+(.*?)(?=^\s*(outcomes|resource)\b)', body, re.S | re.M)
        if not m: continue
        ens = " ".join(m.group(1).split())
        inner = ens[ens.find("{{") + 2:].strip()
        if inner.startswith("\u03a3"): continue
        if "*" in inner and "|" in inner and inner.index("*") < inner.index("|") and nu[nm]:
            got.append(nm)
    assert got == ['unpinned'], got


_selftest_unpinned()


def ensureless_blocks(path):
    """spec names in `path` that declare NO `ensures` line.

    ⚠⚠ THESE ARE NOT OPEN `specTriple` ROWS, AND COUNTING THEM AS SUCH INFLATES THE LEDGER
    IN ITS OWN BLIND DIRECTION.  `specTriple` reads a MISSING `ensures` as **False**
    (`QParamMeaning.lean`), so a block without one is not an unproved obligation — it is an
    UNSTATABLE one, and nobody can ever move it out of the open column by proving anything.
    Both blocks in this class tree-wide (2026-08-26: `Exercise/programs/LookupLegacy.prog`'s `program`,
    and `Gidney2025.prog`'s `gQftMeasure`, the only one this survey scans) carry a NON-`none`
    `outcomes` line, which is the whole of what they claim: they are Born-rule rows, and
    `outcomes` is a separate obligation this survey already tracks on its own line.

    ★ So they are reported by NAME instead of padding "OPEN rows".  A reader who wants them
    stated in the state column has to add an `ensures` to the `.prog` — a decision about the
    ARTIFACT, not something a ledger should paper over."""
    return [n for n, b in _spec_bodies(_stage_text(path))
            if not re.search(r'^\s*ensures\b', b, re.M)]


def _selftest_ensureless():
    """⚠⚠ THE CHECKER GETS CHECKED.  Two fixtures that must be FOUND and two that must not."""
    fx = """spec hasIt:
  requires  a
  ensures   {{ |0> }}
  outcomes  none

spec lacksIt:
  requires  a
  outcomes  Pr[c = r] = 1

gadget g[q: 1](n):
  ensures nothing -- an indented keyword inside a GADGET body, after a spec that has none
  X(0)

spec lastLacksIt:
  requires  b
  outcomes  Pr[c = r] = 1
"""
    got = [n for n, b in _spec_bodies(fx) if not re.search(r'^\s*ensures\b', b, re.M)]
    assert got == ['lacksIt', 'lastLacksIt'], got
    # and a file whose ONLY block has an `ensures` must come back empty
    assert [n for n, b in _spec_bodies("spec only:\n  ensures {{ |0> }}\n")
            if not re.search(r'^\s*ensures\b', b, re.M)] == []


_selftest_ensureless()


def classify(fname):
    gadgets, specs = parse(fname)
    # ★ TRANSITIVE: a gadget that CALLS a measuring gadget is itself off the basis rail.
    nb    = {n: any(NONBASIS_GATE.match(l) for l in b) for n, b in gadgets.items()}
    calls = {n: {m.group(1) for m in map(CALL.match, b) if m and m.group(1) in gadgets and m.group(1) != n}
             for n, b in gadgets.items()}
    changed = True
    while changed:
        changed = False
        for n in nb:
            if not nb[n] and any(nb.get(c, False) for c in calls[n]):
                nb[n] = True; changed = True
    out = []
    for name, lines in specs.items():
        ket_lines = [l for l in lines
                     if 'assumes' in l or 'ensures' in l or l.strip().startswith(('{{', '⊗', '+', 'Σ'))]
        out.append((name, nb.get(name), any(NONBASIS_KET.search(l) for l in ket_lines)))
    return out


# ⚠⚠ AN EXPLICIT TABLE, NOT SUBSTRING MATCHING.  The first version of this script matched a block
# to a `_correct` theorem by substring, and `maj_correct` then "proved" `majChain`, `majChainInv`
# and (via `uma`) `umaChainRev` — it reported Shor at 8/22 when the truth was 5/22.  A triage tool
# that INFLATES the proved column is worse than no tool.  Where a block's Lean name differs from
# its `.prog` name, it is written down here and nowhere else.
#
# ★ SINCE 2026-08-24 THIS TABLE IS A FALLBACK, NOT THE LEDGER.  Rows are keyed on the
# `qparmspec_def` a theorem is stated about (see `claimed_rows`); this table only catches rows the
# def rail cannot see, and every row it alone catches is NAMED in the ALIAS-ONLY warning.  It is
# kept — not deleted — because it is the only thing that keeps `primer`'s `MAJ` and `Shor`'s
# `MAJ` apart if either proof is ever restated without naming its `Req`.  Right now it catches
# nothing: all 8 entries are also resolved by the def rail, which is why the survey prints
# "0 by ALIAS/stem fallback only".
ALIAS = {
    ("primer.prog", "MAJ"):        "maj",
    ("Shor.prog",   "MAJ"):        "shMaj",
    ("Shor.prog",   "UMA"):        "uma",
    ("Shor.prog",   "MAJinv"):     "majinv",
    ("Shor.prog",   "qubitSwap"):  "qubitSwapW",
    # ⚠⚠ ADDED 2026-08-23 AFTER IT INFLATED THE TOTAL BY ONE.  `primer` and `Shor` BOTH
    # declare `nparH`, and `proved()` collects `_correct` stems GLOBALLY — so the moment
    # `CorpusPrimer.nparH_correct` landed, this table's absence made the survey report Shor's
    # `nparH` as proved too, though nothing had proved it.  The two blocks are not even the same
    # parse: Shor's binder is `v`, the primer's is `x`.
    # ★ Both are proved now — `CorpusRail.specTriple_of_hband` is parametric in the binder name and
    # is instantiated once per file — so this entry RESOLVES rather than merely suppressing.  Keep
    # it: it is what keeps the two blocks distinct if either proof is ever removed.
    ("Shor.prog",   "nparH"):      "shNparH",
    # `DJ.prog`'s block is `dj`; its Lean stem is `djC` (`dj` alone would collide with the
    # dozens of `dj*` names `FormalRV/QParamSpec/DJ.lean` already owns).
    ("DJ.prog",     "dj"):         "djC",
    # `hLayerCollapsed`'s Lean stem is `hLayer` — the block name is long and the file's other
    # `hLayer_*` pins share the shorter prefix.
    ("primer.prog", "hLayerCollapsed"): "hLayer",
}


# ═══════════════════════════════════════════════════════════════════════════════════════════════
# ★★ THE LEDGER IS KEYED ON THE `qparmspec_def`, NOT ON THE THEOREM'S NAME.
#
#   ⚠⚠ THE DEFECT THIS REPLACES.  The ledger used to be a grep for `^theorem <stem>_correct` plus
#   the ALIAS table below, i.e. a row's identity was its AUTHOR'S CHOICE OF THEOREM NAME.  Twice in
#   one session a row was PROVED, COMPILING and AXIOM-CLEAN and still read as UNPROVED because the
#   author abbreviated the stem — `gmfr_correct` for `gidneyMeasFirstRev`, `gdiff_correct` for
#   `groverDiffusion`.  Both were caught only because the printed total came in one BELOW hand
#   arithmetic.  A ledger that UNDER-reports silently is exactly the same class of defect as the
#   over-reporting one the ALIAS table exists to stop (`maj_correct` once "proved" three blocks).
#
#   ★ WHAT MAKES A ROW ABOUT A BLOCK.  It is the declaration
#       qparmspec_def <Req> from "<...>/<file>.prog" for "<block>"
#   and the fact that the theorem's STATEMENT applies `specTriple` to THAT constant.  That binding
#   is checked by the elaborator, it is what the theorem is literally about, and NO rename of the
#   theorem can defeat it.  So: learn `<Req> -> (file, block)` from the `qparmspec_def` sites, then
#   attribute each `_correct` theorem by the `specTriple <Req>` in its own statement.
#
#   ⚠ The `specTriple <Req>` must be found in the STATEMENT, not the proof — a proof may cite
#   another row's lemma, and counting that would re-create the inflation failure.  `_statement()`
#   cuts at the depth-0 `:=` that opens the proof.
# ═══════════════════════════════════════════════════════════════════════════════════════════════
QSPEC_DEF = re.compile(
    r'qparmspec_def\s+([A-Za-z_][A-Za-z0-9_]*)\s+from\s+"([^"]*)"\s+for\s+"([^"]*)"', re.S)
_BLOCK_COMMENT = re.compile(r'/-.*?-/', re.S)
_LINE_COMMENT  = re.compile(r'--[^\n]*')
# a line that opens a new top-level declaration — the backstop for `_statement()`
_DECL_HEAD = re.compile(r'^(?:theorem|lemma|def|abbrev|instance|example|namespace|end|section|'
                        r'open|variable|set_option|attribute|noncomputable|private|protected|'
                        r'structure|inductive|qparmspec_def|qparmspec_defs)\b|^[@#]')
# the head each column's row is stated with:  suffix -> applied constant
COLUMN_HEAD = {'correct': 'specTriple', 'outcomes': 'specOutcomes'}

_TEXT_CACHE, _MISSING_WARNED = {}, set()


def _blank(m):
    """same length, same newlines, no content — so offsets and `^` anchors survive."""
    return re.sub(r'[^\n]', ' ', m.group(0))


def _corpus_text(path):
    """Lean source with COMMENTS BLANKED, or None if the file is gone.

    ⚠ Blanking matters: a `/-- … -/` docstring that quotes `theorem foo_correct` (they do, all over
    this corpus) would otherwise be grepped as a real theorem and credit a row to a comment."""
    if path in _TEXT_CACHE:
        return _TEXT_CACHE[path]
    if not os.path.exists(path):
        if path not in _MISSING_WARNED:
            _MISSING_WARNED.add(path)
            # ⚠ A MISSING FILE USED TO BE SILENT, so adding a Corpus* module (or renaming one)
            # made its rows invisible and the survey under-reported without saying anything.
            # ⚠⚠ This print carried a `⚠` until 2026-08-24 — i.e. the one path that reports a
            # BROKEN ledger was itself a UnicodeEncodeError on this repo's cp1252 console.  ASCII.
            print("  !! survey: %s is in CORPUS_LEAN but does not exist - its rows are NOT counted"
                  % path)
        _TEXT_CACHE[path] = None
        return None
    t = io.open(path, encoding='utf-8').read()
    _TEXT_CACHE[path] = _LINE_COMMENT.sub(_blank, _BLOCK_COMMENT.sub(_blank, t))
    return _TEXT_CACHE[path]


def _statement(t, start):
    """the declaration at `start`, cut at the depth-0 `:=` that opens its proof.

    Bracket depth is what separates the proof's `:=` from a `{ ket := … }` or a binder default
    inside the statement, both of which occur in this corpus."""
    d, i, n = 0, start, len(t)
    while i < n - 1:
        ch = t[i]
        if ch in '([{':
            d += 1
        elif ch in ')]}':
            d -= 1
        elif ch == ':' and t[i + 1] == '=' and d <= 0:
            return t[start:i]
        elif ch == '\n' and i > start + 8 and _DECL_HEAD.match(t, i + 1):
            return t[start:i]          # a statement with no proof — take the whole declaration
        i += 1
    return t[start:]


def qspec_rows():
    """`qparmspec_def` constant -> (prog basename, block name), read from the Corpus Lean files."""
    out = {}
    for f in CORPUS_LEAN:
        t = _corpus_text(f)
        if t is None:
            continue
        for m in QSPEC_DEF.finditer(t):
            out[m.group(1)] = (os.path.basename(m.group(2).replace('\\', '/')), m.group(3))
    return out


def _stems(suffix):
    """the `_<suffix>` theorem stems actually present in the Corpus* files, lowercased."""
    return set(_stems_by_file(suffix).keys())


def _stems_by_file(suffix):
    """stem (lowercased) -> set of Lean files declaring a `<stem>_<suffix>` theorem.

    ⚠⚠ THE FILE IS THE POINT.  A bare stem set cannot tell `CorpusLookup`'s
    `unaryQROMSegCoh_correct` (about `lkSegReq`) from a GE2021 row of the same NAME — and on
    2026-08-26 it did not: `GE2021.prog`'s `unaryQROMSegCoh` was counted PROVED by matching
    Lookup's theorem, which is about a different block in a different lane.  See `_binds`."""
    out = {}
    for f in CORPUS_LEAN:
        t = _corpus_text(f)
        if t is None:
            continue
        for m in re.finditer(r'^theorem\s+([A-Za-z_][A-Za-z0-9_]*)_' + suffix + r'\b', t, re.M):
            out.setdefault(m.group(1).lower(), set()).add(f)
    return out


def _binds():
    """Lean file -> set of `.prog` BASENAMES it binds, via `qparmspec_def` / `qparmspec_defs` /
    `prog_env`.  A stem match in a file that does not bind the block's `.prog` is not evidence
    about that block."""
    out = {}
    pat = re.compile(r'(?:qparmspec_defs?|prog_env)\s+[A-Za-z_][A-Za-z0-9_]*\s+from\s+"([^"]+)"')
    for f in CORPUS_LEAN:
        t = _corpus_text(f)
        if t is None:
            continue
        out[f] = {os.path.basename(m.group(1).replace('\\', '/')) for m in pat.finditer(t)}
    return out


def claimed_rows(suffix):
    """(prog basename, block) -> [theorem names], via the `qparmspec_def` constant in the STATEMENT.

    Also returns every `_<suffix>` theorem seen, as `(lean file, theorem name, [blocks claimed])`,
    so the caller can name the ones that claim nothing."""
    req = qspec_rows()
    head = re.compile(r'\b' + COLUMN_HEAD[suffix] + r'\s+([A-Za-z_][A-Za-z0-9_]*)\b')
    rows, seen = {}, []
    for f in CORPUS_LEAN:
        t = _corpus_text(f)
        if t is None:
            continue
        for m in re.finditer(r'^theorem\s+([A-Za-z_][A-Za-z0-9_]*)_' + suffix + r'\b', t, re.M):
            hit = sorted({req[r] for r in head.findall(_statement(t, m.start())) if r in req})
            for k in hit:
                rows.setdefault(k, []).append(m.group(1))
            seen.append((f, m.group(1), hit))
    return rows, seen


def proved():
    """stems with a `_correct` theorem — the STATE column (`specTriple`)."""
    return _stems('correct')


# ★ THE BORN COLUMN IS A SEPARATE THEOREM, SO IT NEEDS A SEPARATE GREP.  `specTriple` does not
# conjoin `specOutcomes`, so a row's `_correct` cannot discharge its `outcomes` line; a row that
# has proved its Born read ships `<stem>_outcomes` alongside (`CorpusDJ.djC_outcomes` is the
# first).  ⚠ Do NOT fold this into `proved()`: the two columns must stay countable apart, or the
# warning below silently stops warning — which is the failure this whole block exists to prevent.
def proved_outcomes():
    """stems with an `_outcomes` theorem — the BORN column (`specOutcomes`)."""
    return _stems('outcomes')


def main():
    done  = proved()
    doneb = proved_outcomes()
    # ★ THE PRIMARY RAIL: `qparmspec_def`-keyed.  The stem+ALIAS grep is kept STRICTLY as a
    # fallback so that nothing which counted before stops counting — but a row that can only be
    # found that way is a row whose identity is not evident from its own statement, and it is
    # named in the ALIAS-ONLY warning below.
    req_rows,  req_seen  = claimed_rows('correct')
    outb_rows, _outb_seen = claimed_rows('outcomes')

    stem_files = _stems_by_file('correct')
    binds      = _binds()

    def by_stem(base, n):
        """the old rail: block name, through ALIAS, matched against a `_correct` theorem stem.

        ⚠⚠ **AND THE MATCHING FILE MUST BIND THIS BLOCK'S `.prog`** (2026-08-26).  Without that
        clause the stem `unaryQROMSegCoh_correct` — `CorpusLookup`'s row about `lkSegReq` — was
        counted as a proof of `GE2021.prog`'s block of the same name, which has NO `specTriple`
        anywhere.  A name is not an identity."""
        stem = ALIAS.get((base, n), n).lower()
        if stem not in done:
            return False
        return any(base in binds.get(f, set()) for f in stem_files.get(stem, set()))

    def rail(base, n):
        """'def' (keyed on the qparmspec_def), 'alias' (stem fallback only), or None."""
        if (base, n) in req_rows:
            return 'def'
        return 'alias' if by_stem(base, n) else None

    def is_proved(base, n):
        return rail(base, n) is not None

    alias_only = []
    open_phase = []                # (basename, block) for every UNPROVED phase/sum/meas row
    ensureless = []                # (basename, block) for every block that declares NO `ensures`
    claimed_stems = set()          # theorem stems some block is actually counting on
    tb = tr = tp = tph = tphp = 0
    outcomes_warn = []
    outcomes_ok = []
    # ★★ THE OUTCOMES COLUMN'S OWN OPEN LIST.  Until now a block open in BOTH columns fell
    #   through unlisted: `outcomes_warn` catches only blocks whose specTriple IS proved, so the
    #   four HEADLINE blocks -- open in both -- appeared in no outcomes accounting at all.
    outcomes_open = []
    print("%-16s %6s %6s %6s %6s %6s   %s"
          % ("file", "blocks", "basis", "proved", "phase", "ph.pr", "OPEN basis rows"))
    print("-" * 110)
    for f in FILES:
        rows  = classify(f)
        base  = os.path.basename(f)
        for (n, _b, _k) in rows:
            r = rail(base, n)
            if r == 'alias':
                alias_only.append((base, n, ALIAS.get((base, n), n)))
            if r is not None:
                claimed_stems.add(ALIAS.get((base, n), n).lower())
                for th in req_rows.get((base, n), []):
                    claimed_stems.add(th.lower())
        reach = [n for (n, b, k) in rows
                 if b is False and k is False and n not in set(ensureless_blocks(f))]
        openr = [n for n in reach if not is_proved(base, n)]
        p     = len(reach) - len(openr)
        # ★★ THE PHASE COLUMN.  A row the BASIS rail cannot reach is NOT automatically unproved:
        # `CorpusRail` §14 `specTriple_of_phase_eigen` closes phase rows, and `kickbackCX` is the
        # first one closed (2026-08-23).  Before this column existed the summary line called every
        # non-basis row "blocked", so a PROVED phase row kept being reported as outstanding work —
        # the same inflate/deflate failure the ALIAS table above exists to prevent, in the other
        # direction.  ★ Since 2026-08-24 this column rides the same `qparmspec_def` rail as the
        # basis one, so it is no longer hostage to a theorem's chosen name either.
        # ★★ A BLOCK WITH NO `ensures` IS NOT AN OPEN ROW — IT IS AN UNSTATABLE ONE.
        # `specTriple` reads a missing `ensures` as False, so such a block can never leave the open
        # column no matter what anyone proves.  Held out here and reported by name below.
        nens = set(ensureless_blocks(f))
        ensureless.extend((base, n) for n in sorted(nens))
        phase = [n for (n, b, k) in rows if not (b is False and k is False) and n not in nens]
        php   = [n for n in phase if is_proved(base, n)]
        # ★★ COLLECT THE OPEN PHASE ROWS BY NAME.  This table printed open BASIS rows only, and
        # the basis column has been 34-of-34 since 2026-08-24 — so the "OPEN basis rows" cell has
        # read `-` on every line while THIRTEEN rows were open, and the ONLY ledger in the tree
        # could not tell you which thirteen.  Every handoff has had to carry the list by hand,
        # which is exactly how a name drifts out of the ledger (`gmfr_correct`, `gdiff_correct`).
        open_phase.extend((base, n) for n in phase if not is_proved(base, n))
        print("%-16s %6d %6d %6d %6d %6d   %s"
              % (base, len(rows), len(reach), p, len(phase), len(php), ', '.join(openr) or '-'))
        tb += len(rows); tr += len(reach); tp += p; tph += len(phase); tphp += len(php)
        for nm in outcomes_blocks(f):
            born = (base, nm) in outb_rows or ALIAS.get((base, nm), nm).lower() in doneb
            if born:
                outcomes_ok.append((base, nm))
            else:
                outcomes_open.append((base, nm))
                if is_proved(base, nm):
                    outcomes_warn.append((base, nm))
    print("-" * 110)
    print("%-16s %6d %6d %6d %6d %6d" % ("TOTAL", tb, tr, tp, tph, tphp))
    print()
    # ⚠ ASCII ONLY in the PRINTED strings.  The Windows console this repo is developed on is
    # cp1252, and a `Σ`/`§` here raises UnicodeEncodeError *after* the table has printed — the
    # survey then looks like it ran and exits 1.  The original summary line said
    # "PHASE/SUM/MEASUREMENT" for exactly this reason.  Comments may use any character; prints
    # may not.
    print("  basis rows    : %d of %d proved, %d OPEN" % (tp, tr, tr - tp))
    print("  phase/sum/meas: %d of %d proved, %d OPEN   (CorpusRail S14 specTriple_of_phase_eigen)"
          % (tphp, tph, tph - tphp))
    nb_tot = len(outcomes_ok) + len(outcomes_open)
    print("  outcomes col  : %d of %d proved, %d OPEN   (Meaning.specOutcomes -- a SEPARATE"
          % (len(outcomes_ok), nb_tot, len(outcomes_open)))
    print("                  column; `specTriple` does not read it, so the row totals above say")
    print("                  NOTHING about it. This is where each paper's algorithmic claim lives.")
    unpinned = []
    for f in FILES:
        for nm in unpinned_scalar_blocks(f):
            unpinned.append((os.path.basename(f), nm))
    if unpinned:
        print()
        print("  !! %d block(s) carry a TOP-LEVEL scalar in `ensures` on a NON-UNITARY gadget."
              % len(unpinned))
        print("     `specTriple` compares DENSITY matrices, so a modulus-one scalar CANCELS; the")
        print("     one driver that checks it (`specTriple_of_phase_eigen`) needs `comUnitary`,")
        print("     which is `none` once a gadget reaches `measure` or `when`.  For these the")
        print("     headline sign is pinned by NOTHING -- closing the row would be green and")
        print("     content-free in exactly the coordinate the block is about:")
        for base, nm in unpinned:
            print("       %-24s %s" % (base, nm))
        print("     (A scalar INSIDE a sum is a RELATIVE phase, is observable, and is not here.)")
        print()
    if ensureless:
        print()
        print("  !! %d block(s) declare NO `ensures`, so `specTriple` reads them as **False** and"
              % len(ensureless))
        print("     they are UNSTATABLE in the state column - NOT open rows.  Each carries a")
        print("     non-`none` `outcomes` line, which is the whole of what it claims:")
        for base, n in ensureless:
            print("       %-24s %s" % (base, n))
        print("     They are excluded from every count above.  Adding an `ensures` is a decision")
        print("     about the ARTIFACT; a ledger must not paper over it.")
        print()
    print("  CORPUS TOTAL  : %d of %d blocks proved" % (tp + tphp, tb))
    print("  keyed on      : %d row(s) by qparmspec_def, %d by ALIAS/stem fallback only"
          % (tp + tphp - len(alias_only), len(alias_only)))

    # ⚠⚠ A LANE THAT HAS LEFT `FormalRV/QParamSpec/` IS REPORTED, NOT SILENTLY ABSORBED.
    #   Four times now a lane has moved and the ledger has quietly lost its rows.  The scan
    #   follows the BINDING so a move no longer costs anything — but a reader comparing today's
    #   number to yesterday's still deserves to be told the shape changed under them.
    if _MOVED_OUT:
        print()
        print("  i %d Lean file(s) BIND a Corpus `.prog` from OUTSIDE `FormalRV/QParamSpec/`."
              % len(_MOVED_OUT))
        print("    Their rows ARE counted — the scan follows the `qparmspec_def`, not the path."
              )
        print("    Listed because a lane move is worth seeing, not because anything is wrong:")
        for p in _MOVED_OUT:
            print("      %s" % os.path.relpath(p, ROOT).replace(os.sep, '/'))

    # ─── (1b) THE OPEN ROWS, BY NAME — AND WHICH OF THEM CANNOT EVEN BE STATED ───────────────
    # ⚠⚠ A ROW WITH NO `qparmspec_def` IS NOT "UNPROVED", IT IS UNSTATABLE.  `specTriple <Req> …`
    # needs a `Req`, and a lane with no binder file has none — so no theorem about that block can
    # be written at all, and any `¬ specTriple` "refutation" of it is necessarily stated over a
    # HAND-BUILT sibling env and is therefore not about the corpus.  This distinction was invisible
    # here: `Lookup.prog`'s three rows counted as ordinary open rows for a whole session, and a
    # handoff costed them as "one `specTriple` arm unblocks four rows" when three of the four also
    # need a `Corpus/Lookup/Proof.lean` that does not exist.
    bound      = set(qspec_rows().values())
    bound_file = {b for (b, _n) in bound}      # .prog basenames some Corpus file binds at all
    if open_phase:
        print()
        print("  OPEN rows (%d) - the phase/sum/measuring ones the table above cannot name:" % len(open_phase))
        cur = None
        for base, n in open_phase:
            if base != cur:
                print("     %s" % base); cur = base
            if (base, n) in bound:
                mark = ""
            elif base in bound_file:
                mark = "   <-- no `qparmspec_def` line yet (lane IS bound; one line)"
            else:
                mark = "   <-- NO LANE BINDER AT ALL - unstatable"
            print("       %-24s%s" % (n, mark))
        noline = [(b, n) for (b, n) in open_phase if (b, n) not in bound and b in bound_file]
        nolane = [(b, n) for (b, n) in open_phase if (b, n) not in bound and b not in bound_file]
        if noline or nolane:
            print()
            print("  !! %d of those %d CANNOT BE STATED TODAY - `specTriple <Req> ...` needs a `Req`,"
                  % (len(noline) + len(nolane), len(open_phase)))
            print("     and these blocks have no `qparmspec_def`.  The two grades cost differently:")
            if noline:
                print("       %d need ONE `qparmspec_def` LINE (their lane's Proof.lean already binds"
                      % len(noline))
                print("          the file): %s" % ", ".join(n for _b, n in noline))
            if nolane:
                print("       %d have NO BINDER FILE FOR THEIR LANE AT ALL - a whole Proof.lean is owed"
                      % len(nolane))
                print("          before any of them can be stated: %s"
                      % ", ".join("%s (%s)" % (n, b) for b, n in nolane))
                print("       => any `not specTriple` REFUTATION of one of these is necessarily stated")
                print("          over a HAND-BUILT sibling env, so it is not about the corpus.")

    # ─── (2) ROWS COUNTED ONLY BY THE OLD RAIL ───────────────────────────────────────────────
    # ⚠ A row here is counted, but its identity rests on a NAME rather than on the
    # `qparmspec_def` its theorem is stated about — which is precisely the arrangement that lost
    # `gmfr_correct` and `gdiff_correct`.  Fix by stating the theorem as `specTriple <Req> …`.
    if alias_only:
        print()
        print("  !! %d block(s) are counted ONLY via the ALIAS/stem fallback - their identity is"
              % len(alias_only))
        print("     NOT evident from the theorem statement (no `specTriple <Req>` naming the")
        print("     block's `qparmspec_def`), so a rename of the theorem would silently drop them:")
        for a, b, st in alias_only:
            print("       %-18s %-24s (stem `%s_correct`)" % (a, b, st))

    # ─── (3) PROOFS NO ROW CLAIMS ────────────────────────────────────────────────────────────
    # ★ THE OTHER DIRECTION OF THE SAME DEFECT.  A `_correct` theorem that no block counts is
    # either (a) a parametric SHAPE driver over an arbitrary `b : SpecBlock` — legitimate, and
    # deliberately not a row — or (b) a real row proof the ledger is failing to see, i.e. the
    # `gmfr_correct` case.  The two are indistinguishable from a total, so they are NAMED.
    unclaimed = [(f, th) for (f, th, hit) in req_seen
                 if not hit and th.lower() not in claimed_stems]
    if unclaimed:
        print()
        print("  ?? %d `_correct` theorem(s) are claimed by NO block. Each is either a parametric"
              % len(unclaimed))
        print("     shape driver (fine) or a row proof this ledger is failing to count (not fine):")
        for f, th in unclaimed:
            print("       %-40s %s" % (th + "_correct", os.path.relpath(f, ROOT)))

    dup = {k: v for k, v in req_rows.items() if len(v) > 1}
    if dup:
        print()
        print("  !! %d block(s) are claimed by MORE THAN ONE `_correct` theorem:" % len(dup))
        for k in sorted(dup):
            print("       %-18s %-24s %s" % (k[0], k[1], ', '.join(dup[k])))

    # ⚠⚠ ASCII ONLY in printed strings (cp1252 console) - see the note in main() below.
    if outcomes_warn:
        print()
        print("  !! %d PROVED block(s) carry an `outcomes` line their row does not cover."
              % len(outcomes_warn))
        print("     A checker EXISTS (Meaning.specOutcomes) but is not folded into `specTriple`,")
        print("     and every corpus row is a `specTriple`. So the proved column means the STATE")
        print("     half; the measurement statistics are NOT verified BY THIS ROW:")
        for a, b in outcomes_warn:
            print("       %-18s %s" % (a, b))
    if outcomes_open:
        print()
        print("  !! %d block(s) declare a `Pr[...]` OUTCOMES line that NOTHING proves." % len(outcomes_open))
        print("     This is the column each paper's ALGORITHMIC claim lives in. A block can be")
        print("     `specTriple`-PROVED and still be here -- the empty circuit satisfies the")
        print("     Gidney-2025 top row (`SemanticEnforcement.cskip_satisfies_the_gidney2025_row`),")
        print("     because that row is ancilla cleanliness and the claim is in `outcomes`:")
        for a, b in outcomes_open:
            print("       %-18s %-24s %s" % (a, b, "(specTriple proved)" if (a, b) in outcomes_warn else ""))
    if outcomes_ok:
        print()
        print("  ok %d block(s) have their Born column proved SEPARATELY (`<stem>_outcomes`):"
              % len(outcomes_ok))
        for a, b in outcomes_ok:
            print("       %-18s %s" % (a, b))


if __name__ == "__main__":
    main()
