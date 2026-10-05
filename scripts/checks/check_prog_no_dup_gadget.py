#!/usr/bin/env python3
"""check_prog_no_dup_gadget.py — NO GADGET NAME MAY BE DECLARED IN TWO `.prog` FILES.

  ★ WHY THIS EXISTS.  `GRAMMAR.md` §9.6 rules: *"A name declared in two files in scope is an
  error, not a shadowing."*  `Core/SourceLoad.lean:79 expandUses` implements `use` as real textual
  inclusion — but it does NOT enforce that rule, so the corpus can and does declare the same gadget
  twice with DIVERGENT bodies and nothing complains.  §9.6 records the same failure for `define`s:
  `cliffPP` is `k + 1` in `GE2021` and `5*(2^k - k - 1) + 2*k + 2` in `Gidney2025`, both
  feeding shipped `clifford:` keys.

  ★ WHAT IT CHECKS, and it is the SCOPE that matters, not the file.  Two things are errors:
    (1) one name declared by two DIFFERENT `.prog` files — the §9.6 rule verbatim;
    (2) one name declared twice inside a single file's `use`-EXPANDED scope, which is (1) seen from
        a consumer's side and is what actually breaks a call.
  `use` is expanded here the same way `expandUses` does it — sibling-relative first, then repo
  root, cycle-refusing, fuel 8 — so a `use` added later changes this script's answer automatically.

  ⚠⚠ **TODAY IT REPORTS 21, AND THAT IS THE BASELINE, NOT A PASS.**  `PLAN_ARITHMETIC_PORT.md` §S2
  is the stage that drives it to 0 by hoisting every LEAF cell into `05_cells.prog`.  Until then
  this script exits 0 and prints the count; a count ABOVE the baseline exits 1, because that means
  the port introduced a new collision.  ⚠ Diff every pair before collapsing it — some are
  body-identical (`nparH`) and some DIVERGE (`MAJ`, `qubitSwap`).  A divergence is an adjudication.

  usage:  python scripts/checks/check_prog_no_dup_gadget.py
"""
import io, os, re, sys, collections
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder, read_program_bytes


def _stage_text(path):
    """`io.open(path, encoding='utf-8').read()` of a `.prog` that may be a stage folder (program_sources.py)."""
    return read_program_bytes(path).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')


ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PROGS = os.path.join(ROOT, "FormalRV", "QParamSpec", "QParam")

# ⚠ the number `check_prog_no_dup_gadget` reports on the commit that introduced it.  It may only
#   go DOWN.  Raising it is not "updating the baseline"; it is recording a regression.
BASELINE = 21

DECL = re.compile(r'^(gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\[')
USE = re.compile(r'^\s*use\s+(\S+)\s*$')


def resolve(target, using_dir):
    """`expandUses` (SourceLoad.lean:95-101): sibling-relative FIRST, then repo-root."""
    sib = os.path.join(using_dir, target)
    if os.path.exists(sib):
        return sib
    root = os.path.join(ROOT, target)
    return root if os.path.exists(root) else None


def scope_of(path, fuel=8, seen=()):
    """every (kind, name, file:line) visible in `path`'s scope, `use` chased transitively."""
    if fuel == 0:
        raise SystemExit("`use` chain too deep at %s — cycle, or more than 8 files deep" % path)
    if path in seen:
        raise SystemExit("`use` cycle: %s already in scope via %s" % (path, " -> ".join(seen)))
    out = []
    lines = _stage_text(path).split('\n')
    for ln in lines:
        m = USE.match(ln)
        if m:
            tgt = resolve(m.group(1), os.path.dirname(path))
            if tgt is None:
                raise SystemExit("`use %s` in %s: no such file" % (m.group(1), path))
            out += scope_of(tgt, fuel - 1, seen + (path,))
    rel = os.path.relpath(path, ROOT).replace(os.sep, '/')
    for i, ln in enumerate(lines):
        m = DECL.match(ln)
        if m and m.group(1) == 'gadget':
            out.append((m.group(2), "%s:%d" % (rel, i + 1)))
    return out


def arith_progs():
    """★ the ARITHMETIC-PORT corpus, by GLOB.  It is a SEPARATE SCOPE GROUP from the design corpus:
    no design file `use`s an Arithmetic one or the other way round, and GRAMMAR.md §9.6 forbids
    a name declared twice **IN SCOPE**, not a name that happens to appear in two unrelated trees.
    Collapsing the two groups would report `ccMAJ` against `MAJ`-style design names and make the
    check unusable — so each group is counted on its own, and clause (2) below, which IS scope-
    exact, spans everything.

    ⚠⚠ `_scratch_*` DIRECTORIES ARE EXCLUDED, AND WITHOUT THAT THIS CHECK IS UNUSABLE.  Sessions
    working a lane drop a WHOLE COPY of a `.prog` under `FormalRV/Arithmetic/_scratch_<topic>/`.
    Every gadget in the copy then collides with its original, so the guard reports the entire file
    as duplicated: measured 2026-08-24, two scratch trees took it from the documented `3` to `43`
    duplicates — 43 of 43 being `<real file>` vs `_scratch_*/<copy>`, not one a genuine clash.
    ★ A gate that fails on everything gets ignored, which is worse than one that is vacuously
    green; and excluding the copies hides nothing, because a copy's names are by construction
    already checked on the original."""
    base = os.path.join(ROOT, "FormalRV", "Arithmetic")
    out = []
    for dp, dirs, fs in os.walk(base):
        out += [os.path.join(dp, d) for d in dirs
                if d.endswith('.prog') and is_stage_folder(os.path.join(dp, d))]
        dirs[:] = [d for d in dirs if d != '.lake' and not d.startswith('_scratch')
                   and not is_stage_folder(os.path.join(dp, d))]
        for f in sorted(fs):
            if f.endswith('.prog'):
                out.append(os.path.join(dp, f))
    return sorted(out)


def design_progs():
    """★★ THE DESIGN CORPUS, BY GLOB UNDER `FormalRV/QParamSpec/` — deliberately not a directory
    constant.

    ⚠⚠ MEASURED 2026-08-23: this function used to read one hardcoded directory
    (`FormalRV/QParamSpec/QParam`).  When the corpus was restructured to
    `FormalRV/QParamSpec/Corpus/<Name>/<file>.prog`, the check found ZERO files, printed a notice
    and **still ran** — a duplicate-name gate covering nothing.  That is
    `renames-silently-disable-check-scripts` in its most dangerous form: not a wrong answer, an
    absent one.  Globbing removes the failure mode instead of re-pointing the constant."""
    base = os.path.join(ROOT, 'FormalRV', 'QParamSpec')
    out = []
    for dp, dirs, fs in os.walk(base):
        out += [os.path.join(dp, d) for d in dirs
                if d.endswith('.prog') and is_stage_folder(os.path.join(dp, d))]
        dirs[:] = [d for d in dirs if d != '.lake' and not is_stage_folder(os.path.join(dp, d))]
        for f in sorted(fs):
            if f.endswith('.prog'):
                out.append(os.path.join(dp, f))
    return sorted(out)


def main():
    design = design_progs()
    arith = arith_progs()
    if not design:
        print("check_prog_no_dup_gadget: NO .prog FILES FOUND anywhere under "
              "FormalRV/QParamSpec/ — the check ran on nothing.  This is a FAILURE, not a pass.")
        return 1

    # (1) one name, two files — WITHIN a scope group
    owners = collections.defaultdict(set)
    for p in design:
        for name, loc in scope_of(p):
            owners[name].add(loc.split(':')[0])
    cross = sorted(n for n, s in owners.items() if len(s) > 1)

    aowners = collections.defaultdict(set)
    for p in arith:
        for name, loc in scope_of(p):
            aowners[name].add(loc.split(':')[0])
    across = sorted(n for n, s in aowners.items() if len(s) > 1)

    # (2) one name twice inside a single use-expanded scope — EVERY file, both groups
    inscope = []
    for p in design + arith:
        f = os.path.relpath(p, ROOT).replace(os.sep, '/')
        c = collections.Counter(n for n, _ in scope_of(p))
        for n, k in sorted(c.items()):
            if k > 1:
                inscope.append((f, n, k))

    files = design
    print("check_prog_no_dup_gadget — design corpus: %d files, %d names; arithmetic port: %d "
          "files, %d names" % (len(design), len(owners), len(arith), len(aowners)))
    if across:
        print()
        print("  ARITHMETIC-PORT duplicates (%d):" % len(across))
        for n in across:
            print("      %-24s %s" % (n, ', '.join(sorted(aowners[n]))))
    print()
    print("(1) declared in TWO OR MORE FILES: %d" % len(cross))
    for n in cross:
        print("      %-24s %s" % (n, ', '.join(sorted(owners[n]))))
    print()
    print("(2) declared TWICE IN ONE `use`-EXPANDED SCOPE: %d" % len(inscope))
    for f, n, k in inscope:
        print("      %-24s x%d in the scope of %s" % (n, k, f))
    print()
    if len(cross) > BASELINE:
        print("FAIL: %d cross-file duplicates, ABOVE the baseline of %d — the port introduced a "
              "new collision" % (len(cross), BASELINE))
        return 1
    if across:
        print("FAIL: %d gadget name(s) declared twice inside the ARITHMETIC port, which has no "
              "baseline — it is new, so it starts and stays at 0." % len(across))
        return 1
    if inscope:
        print("FAIL: a name is declared twice in one scope — a call to it cannot resolve")
        return 1
    if len(cross) == 0:
        print("PASS: no gadget name is declared twice.  §S2 is closed.")
        return 0
    print("BASELINE: %d cross-file duplicates, at or below the recorded baseline of %d."
          % (len(cross), BASELINE))
    print("  PLAN_ARITHMETIC_PORT.md §S2 is the stage that drives this to 0.  Not a pass.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
