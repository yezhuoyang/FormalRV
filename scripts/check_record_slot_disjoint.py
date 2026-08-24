#!/usr/bin/env python3
"""check_record_slot_disjoint.py — A RECORD SLOT LIVES ON A WIRE, SO IT CAN COLLIDE WITH DATA.

  ⚠⚠ **`checkFile` CANNOT EXPRESS THIS CHECK, AND THAT IS WHY IT EXISTS HERE.**  `Parser.lean` has
  29 `Err` constructors and **none** compares a slot expression against the `q:` band:
  clause (2b) checks slots against `c:`, clause (3) checks wires against `q:`, `wireExprsB`
  deliberately EXCLUDES the record index, and `Core/WireCensus.lean` excludes records by design
  ("Counting them would put two different index spaces into one disjointness claim").  So the two
  index spaces are never compared anywhere in the tree and a colliding unit passes every gate green.

  ★ Four blocks were found by hand on 2026-08-23 to be FALSE at a parameter point their own
  `requires` admits — `mz` (missing `0 < q0`), `measANDNRelease` (missing `anc < s`, counterexample
  `s=0, r=0, tgt=1, anc=2, dim=3`), `gidneyMeasFirstRev` (`5 <= cb`), `gidneyMeasLastRev`
  (`3*i+3 <= cb`).  This script is the tool that would have found them.

  ⚠⚠ **WHAT THIS DOES *NOT* DO, STATED SO THE OUTPUT IS NOT READ AS MORE THAN IT IS.**  Slot and
  width expressions are SYMBOLIC (`cb + n`, `3*i+3`, `rec + m`), so deciding real disjointness
  needs arithmetic this script does not do.  It checks the ONE syntactic obligation that makes
  disjointness *statable*: some `requires` conjunct must be a COMPARISON naming BOTH the record
  base and a symbol the `q:` width is built from.  `anc < s` qualifies; `s < dim` does not.  So:
      FLAG  ⇒ nothing in the block relates its record band to its data band; go read it.
      clean ⇒ a relating conjunct EXISTS, not that it is the RIGHT bound.
  A triage tool that lets a verdict mean more than it does is worse than no tool
  (`renames-silently-disable-check-scripts`).

  ⚠⚠ **THE FIRST VERSION OF THIS SCRIPT ASKED ONLY WHETHER `requires` MENTIONED THE BASE, AND IT
  REPORTED ALL FOUR KNOWN-BAD BLOCKS CLEAN** — `measANDNRelease`'s `requires` does contain `s`, in
  `s < dim`.  Mentioning is not constraining.  The four hand-found blocks are the CALIBRATION SET
  for this check: if a future edit stops flagging any of them, the check has silently regressed and
  its other verdicts are worthless.  Do not weaken the comparison rule without re-checking them.

  ★ PROGRAMS are exempt: `Parser.lean:1697` substitutes `#rec` with the program's own `q:` width,
  so "records sit immediately above the data band, disjoint by construction" (:1688).  The exposure
  is GADGETS, whose `#rec` is DELETED by `dropRecBase` (:956) and whose base is a formal the caller
  supplies — or, for a base-less gadget, literally wire 0, which clause (1d-iii) at :2479 does not
  merely permit but REQUIRES.

  usage:  python scripts/check_record_slot_disjoint.py
  exit 1 if any measuring gadget fails to constrain its record base.
"""
import io, os, re, sys, glob

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# ⚠ GLOB, never a hand-written file list.  A hand-written list is what `renames-silently-disable-
#   check-scripts` is about: the corpus moved to `Corpus/<Lane>/` and a stale constant would make
#   this script report a green verdict over an empty set.
PROGS = sorted(glob.glob(os.path.join(ROOT, "FormalRV", "QParamSpec", "Corpus", "*", "*.prog")))

UNIT = re.compile(r'^(gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\[(.*)$')
SPEC = re.compile(r'^spec\s+([A-Za-z_][A-Za-z0-9_]*)\s*:')
REQ  = re.compile(r'^\s*requires\s+(.*)$')
SLOT = re.compile(r'c\[([^\]]*)\]')
IDENT = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')


def strip_comment(line):
    return line.split('#', 1)[0]


def read_units(path):
    """(kind, name, qwidth, cwidth, params, slot-exprs) per unit, headers may wrap."""
    lines = [strip_comment(l).rstrip() for l in io.open(path, encoding='utf-8').read().splitlines()]
    units, i = [], 0
    while i < len(lines):
        m = UNIT.match(lines[i].strip())
        if not m:
            i += 1
            continue
        kind, name = m.group(1), m.group(2)
        # ★ ACCUMULATE THE HEADER UNTIL ITS BRACKETS BALANCE.  `check_gadget_body_scope.py` warns
        #   "multi-line gadget header, NOT SCANNED" on four Gidney/GE2021 gadgets; a declared hole
        #   is honest, but here it is avoidable and a skipped unit is exactly a missed collision.
        head, j = lines[i].strip(), i
        while head.count('[') > head.count(']') and j + 1 < len(lines):
            j += 1
            head += ' ' + lines[j].strip()
        inner = head[head.index('[') + 1:head.rindex(']')] if ']' in head else ''
        # split the `q:`/`c:` fields at TOP-LEVEL commas only (`max(a, b)` must not split)
        fields, depth, cur = [], 0, ''
        for ch in inner:
            if ch in '([':
                depth += 1
            elif ch in ')]':
                depth -= 1
            if ch == ',' and depth == 0:
                fields.append(cur); cur = ''
            else:
                cur += ch
        fields.append(cur)
        qw = next((f.split(':', 1)[1].strip() for f in fields if f.strip().startswith('q:')), None)
        cw = next((f.split(':', 1)[1].strip() for f in fields if f.strip().startswith('c:')), None)
        params = []
        tail = head[head.rindex(']') + 1:] if ']' in head else ''
        if '(' in tail:
            params = [p.strip() for p in tail[tail.index('(') + 1:tail.rindex(')')].split(',')] \
                if ')' in tail else []
        # body: until the next top-level declaration
        slots, k = [], j + 1
        while k < len(lines):
            t = lines[k].strip()
            if UNIT.match(t) or SPEC.match(t) or t.startswith(('params', 'define', 'map', 'use')):
                break
            slots += SLOT.findall(lines[k])
            k += 1
        units.append((kind, name, qw, cw, params, slots))
        i = j + 1
    return units


def read_requires(path):
    """name -> the block's `requires` text (continuations folded in)."""
    lines = [strip_comment(l).rstrip() for l in io.open(path, encoding='utf-8').read().splitlines()]
    out, cur, i = {}, None, 0
    while i < len(lines):
        m = SPEC.match(lines[i].strip())
        if m:
            cur = m.group(1)
        r = REQ.match(lines[i])
        if r and cur:
            text, k = r.group(1), i + 1
            # a `requires` may wrap; the next column keyword ends it
            while k < len(lines) and not re.match(
                    r'^\s*(assumes|ensures|outcomes|resource|spec|gadget|program)\b', lines[k]) \
                    and lines[k].strip():
                text += ' ' + lines[k].strip(); k += 1
            out[cur] = text
            i = k
            continue
        i += 1
    return out


def main():
    flagged, checked, exempt, nospec = [], 0, 0, []
    print("  unit                      kind     q:                     record base   base BOUNDED vs q:?")
    print("  " + "-" * 104)
    for p in PROGS:
        rel = os.path.relpath(p, ROOT).replace('\\', '/')
        reqs = read_requires(p)
        rows = []
        for kind, name, qw, cw, params, slots in read_units(p):
            if cw is None or not slots:
                continue          # not a measuring unit
            checked += 1
            if kind == 'program':
                exempt += 1
                continue          # `#rec` is substituted with `q:` — disjoint by construction
            # the record base: the parameter every slot expression is rooted in, else literal
            roots = set()
            for s in slots:
                names = [w for w in IDENT.findall(s) if w in params]
                roots |= set(names) if names else {'<literal>'}
            base = ', '.join(sorted(roots)) if roots else '<literal>'
            req = reqs.get(name, '')
            # ⚠⚠ **MENTIONING THE BASE IS NOT CONSTRAINING IT, AND THE FIRST VERSION OF THIS
            #   SCRIPT CONFLATED THEM** — it reported `measANDNRelease` CLEAN because its
            #   `requires` contains `s`, in `s < dim`.  That says the slot is inside the machine,
            #   not that it is above the data band; the block is still false at `s = 0`.
            #   ★ The real obligation is a COMPARISON relating the record base to the `q:` width:
            #   at least one conjunct must name the base AND a symbol the `q:` expression is built
            #   from.  `anc < s` qualifies; `s < dim` does not.  All four hand-found blocks flip to
            #   FLAG under this rule, and that is the only reason to trust the other verdicts.
            qsyms = {w for w in IDENT.findall(qw or '') if w != 'dim'}
            bounded = False
            for conj in re.split(r'∧|/\\|\band\b', req):
                if not re.search(r'[<>≤≥]|<=|>=', conj):
                    continue
                cs = set(IDENT.findall(conj))
                # ⚠ A LITERAL `q:` WIDTH HAS NO SYMBOLS, so requiring one is UNSATISFIABLE and the
                #   unit can never come clean.  `gidneyMeasFirstRev` is declared `q: 5`, and after
                #   `5 <= cb` was added to its `requires` this check still refused it — a FALSE
                #   POSITIVE the tool found in itself.  When the width is a numeral, a comparison
                #   naming the base and a NUMBER is the whole obligation.
                ok_here = (cs & roots) and (cs & qsyms if qsyms
                                            else re.search(r'\d', conj) is not None)
                if ok_here:
                    bounded = True
                    break
            # ⚠⚠ **"NO SPEC" IS NOT "A FALSE SPEC", AND CONFLATING THEM INFLATED THIS COUNT.**
            #   `70_Gidney2025.prog` re-declares `gidneyMeas{First,Interior,Last}Rev` as GADGET
            #   BODIES with no `spec` block of their own (they are among the 21 cross-file
            #   duplicates `check_prog_no_dup_gadget.py` baselines).  With no `requires` there is
            #   nothing to omit a conjunct FROM, so refusing them said "this spec is false" about a
            #   spec that does not exist.  They are reported separately and do NOT set exit 1 —
            #   their defect is DUPLICATION, and that is another script's job.
            if not req.strip():
                nospec.append((rel, name))
                rows.append((name, kind, (qw or '?')[:21], base[:13], '(no spec)'))
                continue
            ok = bounded and base != '<literal>'
            rows.append((name, kind, (qw or '?')[:21], base[:13], 'yes' if bounded else 'NO'))
            if not ok:
                flagged.append((rel, name, qw, base, req.strip()[:60] or '(no requires)'))
        if rows:
            print("  -- %s" % rel)
            for r in rows:
                print("  %-25s %-8s %-22s %-13s %s" % r)
    print()
    print("  measuring units: %d   (programs exempt: %d - `#rec` is substituted with `q:`)"
          % (checked, exempt))
    if nospec:
        print()
        print("  note %d measuring gadget(s) have NO `spec` block, so there is no `requires` to"
              % len(nospec))
        print("       constrain -- reported, NOT refused.  Their defect (if any) is DUPLICATION;")
        print("       see scripts/check_prog_no_dup_gadget.py.")
        for a, b in nospec:
            print("       %-22s %s" % (b, a.split('/')[-1]))
    if flagged:
        print()
        print("REFUSED: %d measuring GADGET(s) do not constrain their record base in `requires`."
              % len(flagged))
        print("  A record slot is a WIRE.  `requires` must relate the base to the `q:` width -- a")
        print("  conjunct naming BOTH.  Merely mentioning the base (`s < dim`) does not separate the")
        print("  record band from the data band, and the block is false where they meet.  !! This is")
        print("  the ONE syntactic obligation this script decides; a clean line is NOT a proof.")
        for rel, name, qw, base, req in flagged:
            print("       %-22s %-28s q: %-18s base=%s" % (name, rel.split('/')[-1], qw, base))
            # !! ASCII-FOLD BEFORE PRINTING.  The `requires` text is ECHOED from the .prog, so it
            #   carries the language's own operators (a logical-and, <=, forall).  On the cp1252
            #   console this raises UnicodeEncodeError AFTER the table has printed -- a RED run
            #   then looks like a crash in the tool rather than a refusal.  Third time this trap
            #   fired here; the fix belongs on every path that echoes source text, not on the
            #   author remembering.
            print("         requires: %s" % req.encode("ascii", "replace").decode("ascii"))
        return 1
    print("every measuring gadget names its record base in its own `requires`")
    return 0


if __name__ == "__main__":
    sys.exit(main())
