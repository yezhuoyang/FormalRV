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

  usage:  python scripts/survey_basis_rows.py
"""
import io, re, os, sys

ROOT  = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROGS = os.path.join(ROOT, "FormalRV", "QParamSpec", "QParam")
LEAN  = os.path.join(ROOT, "FormalRV", "QParamSpec")

# the six DESIGN-corpus files.  60_GE2021 / 70_Gidney2025 are out of scope for the proof pass.
# ★★ BOTH LISTS ARE NOW GLOBS.  They were hardcoded filenames in one directory, and the
# 2026-08-23 restructure to `Corpus/<Name>/{<file>.prog,Proof.lean}` made every one of them
# resolve to nothing: the survey reported 0 blocks and 0 proved rows while printing four
# "does not exist" warnings.  The warnings were the only thing that stopped it reading as a pass.
# ⚠ `60_GE2021` / `70_Gidney2025` stay OUT of the proof pass, so they are filtered by name.
SKIP = ("60_GE2021", "70_Gidney2025")


def _glob(root, pred):
    out = []
    for dp, dirs, fs in os.walk(root):
        dirs[:] = [d for d in dirs if d != '.lake']
        for f in sorted(fs):
            if pred(f):
                out.append(os.path.join(dp, f))
    return sorted(out)


_QS = os.path.join(ROOT, "FormalRV", "QParamSpec")
FILES = [p for p in _glob(_QS, lambda f: f.endswith('.prog'))
         if not any(k in os.path.basename(p) for k in SKIP)]
CORPUS_LEAN = _glob(_QS, lambda f: f == 'Proof.lean' or
                    (f.startswith('Corpus') and f.endswith('.lean') and f != 'CorpusRail.lean'))

# a gate with no basis action, or a construct that leaves the unitary basis fragment
NONBASIS_GATE = re.compile(r'^\s*(H|Rz|Rx|Ry|S|T|Z|CZ|SWAP|measure|when|ctrl|uncompute)\b')
CALL          = re.compile(r'^\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(')
# a writer that is not a plain ket:  |+>/|->, a sum, a root of unity, a phase, an amplitude family
NONBASIS_KET  = re.compile(r'\|[+−\-]⟩|Σ|ω\(|sqrt|cos\(|sin\(|\(-1\)\^|α')


def parse(path):
    """gadget/program name -> body lines, and spec name -> spec lines."""
    gadgets, specs, cur, mode = {}, {}, None, None
    for ln in io.open(path, encoding='utf-8').read().split('\n'):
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
    for ln in io.open(path, encoding='utf-8').read().splitlines():
        m = re.match(r'^spec\s+([A-Za-z_][A-Za-z0-9_]*)\s*:', ln)
        if m:
            cur = m.group(1); continue
        m2 = OUTCOMES.match(ln)
        if m2 and cur is not None:
            if m2.group(1).strip() != 'none':
                out.append(cur)
            cur = None
    return out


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
ALIAS = {
    ("01_primer.prog", "MAJ"):        "maj",
    ("50_Shor.prog",   "MAJ"):        "shMaj",
    ("50_Shor.prog",   "UMA"):        "uma",
    ("50_Shor.prog",   "MAJinv"):     "majinv",
    ("50_Shor.prog",   "qubitSwap"):  "qubitSwapW",
    # ⚠⚠ ADDED 2026-08-23 AFTER IT INFLATED THE TOTAL BY ONE.  `01_primer` and `50_Shor` BOTH
    # declare `nparH`, and `proved()` collects `_correct` stems GLOBALLY — so the moment
    # `CorpusPrimer.nparH_correct` landed, this table's absence made the survey report Shor's
    # `nparH` as proved too, though nothing had proved it.  The two blocks are not even the same
    # parse: Shor's binder is `v`, the primer's is `x`.
    # ★ Both are proved now — `CorpusRail.specTriple_of_hband` is parametric in the binder name and
    # is instantiated once per file — so this entry RESOLVES rather than merely suppressing.  Keep
    # it: it is what keeps the two blocks distinct if either proof is ever removed.
    ("50_Shor.prog",   "nparH"):      "shNparH",
    # `10_DJ.prog`'s block is `dj`; its Lean stem is `djC` (`dj` alone would collide with the
    # dozens of `dj*` names `FormalRV/QParamSpec/DJ.lean` already owns).
    ("10_DJ.prog",     "dj"):         "djC",
    # `hLayerCollapsed`'s Lean stem is `hLayer` — the block name is long and the file's other
    # `hLayer_*` pins share the shorter prefix.
    ("01_primer.prog", "hLayerCollapsed"): "hLayer",
}


def _stems(suffix):
    """the `_<suffix>` theorem stems actually present in the Corpus* files, lowercased."""
    names = set()
    for f in CORPUS_LEAN:
        p = f
        if not os.path.exists(p):
            # ⚠ A MISSING FILE USED TO BE SILENT, so adding a Corpus* module (or renaming one)
            # made its rows invisible and the survey under-reported without saying anything.
            print("  ⚠ survey: %s is in CORPUS_LEAN but does not exist — its rows are NOT counted"
                  % f)
            continue
        for m in re.finditer(r'^theorem\s+([A-Za-z_][A-Za-z0-9_]*)_' + suffix + r'\b',
                             io.open(p, encoding='utf-8').read(), re.M):
            names.add(m.group(1).lower())
    return names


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
    done = proved()
    doneb = proved_outcomes()
    tb = tr = tp = tph = tphp = 0
    outcomes_warn = []
    outcomes_ok = []
    print("%-16s %6s %6s %6s %6s %6s   %s"
          % ("file", "blocks", "basis", "proved", "phase", "ph.pr", "OPEN basis rows"))
    print("-" * 110)
    for f in FILES:
        rows  = classify(f)
        base  = os.path.basename(f)
        reach = [n for (n, b, k) in rows if b is False and k is False]
        openr = [n for n in reach if ALIAS.get((base, n), n).lower() not in done]
        p     = len(reach) - len(openr)
        # ★★ THE PHASE COLUMN.  A row the BASIS rail cannot reach is NOT automatically unproved:
        # `CorpusRail` §14 `specTriple_of_phase_eigen` closes phase rows, and `kickbackCX` is the
        # first one closed (2026-08-23).  Before this column existed the summary line called every
        # non-basis row "blocked", so a PROVED phase row kept being reported as outstanding work —
        # the same inflate/deflate failure the ALIAS table above exists to prevent, in the other
        # direction.  ⚠ `proved()` greps `_correct` stems, so this column is as honest as that.
        phase = [n for (n, b, k) in rows if not (b is False and k is False)]
        php   = [n for n in phase if ALIAS.get((base, n), n).lower() in done]
        print("%-16s %6d %6d %6d %6d %6d   %s"
              % (base, len(rows), len(reach), p, len(phase), len(php), ', '.join(openr) or '-'))
        tb += len(rows); tr += len(reach); tp += p; tph += len(phase); tphp += len(php)
        for nm in outcomes_blocks(f):
            stem = ALIAS.get((base, nm), nm).lower()
            if stem in done and stem not in doneb:
                outcomes_warn.append((base, nm))
            elif stem in doneb:
                outcomes_ok.append((base, nm))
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
    print("  CORPUS TOTAL  : %d of %d blocks proved" % (tp + tphp, tb))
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
    if outcomes_ok:
        print()
        print("  ok %d block(s) have their Born column proved SEPARATELY (`<stem>_outcomes`):"
              % len(outcomes_ok))
        for a, b in outcomes_ok:
            print("       %-18s %s" % (a, b))


if __name__ == "__main__":
    main()
