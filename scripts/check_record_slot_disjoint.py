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
  (`3*i+3 <= cb`).  This script is the tool that would have found them.  They are now the
  CALIBRATION SET and `check_calibration()` re-asserts them mechanically on every run.

  ────────────────────────────────────────────────────────────────────────────────────────────
  WHAT A VERDICT MEANS.  Precisely, because this tool's whole value is that its output is not
  read as more than it is.

  The check decides ONE SYNTACTIC QUESTION and nothing else:

      does some `requires` conjunct COMPARE the record base against a symbol the `q:`
      width is built from?

  `anc < s` does.  `s < dim` does not — it says the slot is inside the machine, not that it is
  above the data band.  From that, exactly two readings are licensed:

      FLAG  ⇒ NOTHING in the block relates its record band to its data band.  Go read it.
              It is NOT a proof that the block is false; see the KNOWN CORNERS below for
              shapes that flag and cannot ever do otherwise.
      clean ⇒ a relating conjunct EXISTS.  It is **NOT**:
                • that the bound is the RIGHT one (`anc < s` vs the needed `anc + 1 <= s`),
                • that the bound is TIGHT, or implied by the rest of the `requires`,
                • that the arithmetic works out — slot and width expressions are SYMBOLIC
                  (`cb + n`, `3*i+3`, `rec + m`) and this script does NO arithmetic at all,
                • that the block is TRUE.  A clean line is a triage result, not a proof.

  ⚠ KNOWN CORNERS, each pinned by a fixture in `selftest()`:
    • `q: dim` — the data band is the whole machine, so there is no symbol to compare against
      (`dim` is excluded on purpose: admitting it would let `s < dim` count).  Such a block can
      NEVER come clean.  It flags, and the flag carries no information beyond its shape.
    • a NUMERAL width (`q: 5`) has no symbols either, so there the obligation weakens to "a
      comparison naming the base and a NUMBER".  `5 <= cb` passes — and so does `0 < cb`, which
      relates nothing.  That hole is deliberate (see below) and is asserted, as a hole, by the
      `fxNumeralWeak` fixture.
    • the record base is read as EVERY FORMAL a slot expression names, so a slot `c[cb + 2^d - 2]`
      has roots `{cb, d}` and a conjunct about `d` alone can satisfy the rule.
    • a slot rooted in a LOOP VARIABLE (`c[i]`) has no formal at all: base `<literal>`, i.e. wire
      0, which relates to nothing and therefore always flags.
    • PROGRAMS are exempt: `Parser.lean:1697` substitutes `#rec` with the program's own `q:`
      width, so "records sit immediately above the data band, disjoint by construction" (:1688).
      The exposure is GADGETS, whose `#rec` is DELETED by `dropRecBase` (:956) and whose base is a
      formal the caller supplies — or, for a base-less gadget, literally wire 0, which clause
      (1d-iii) at :2479 does not merely permit but REQUIRES.
    • NO `spec` BLOCK is not A FALSE SPEC.  Blocks with no `requires` to omit a conjunct FROM are
      reported and NOT refused; their defect (if any) is DUPLICATION, another script's job.

  ────────────────────────────────────────────────────────────────────────────────────────────
  ⚠⚠ THIS CHECK HAS BEEN WRONG FIVE TIMES.  Every one was found by RUNNING it, and every one is
  now a fixture in `selftest()`, which runs before the table and exits 1 if any fixture misfires.

    1. v1 asked only whether `requires` MENTIONED the base and reported ALL FOUR known-bad blocks
       clean — `measANDNRelease`'s `requires` does contain `s`, in `s < dim`.  Mentioning is not
       constraining.                                                   [fx: fxMentionsOnly]
    2. a LITERAL `q:` width has no symbols, so demanding one was UNSATISFIABLE: `gidneyMeasFirstRev`
       is `q: 5` and stayed refused after `5 <= cb` was added.          [fx: fxNumeralWidth]
    3. "no spec block" was conflated with "a false spec", inflating the count 17 -> 10.
                                                                       [fx: fxNoSpec]
    4. the header accumulator balanced only `[...]`, so a header whose PARAMS list wrapped parsed
       with ZERO formals — every slot then rooted to `<literal>` and the rule became unsatisfiable
       for 7 units.  Two of them (`gExpAllMeasure`, `gExpWindowRead`) carry a real relating
       conjunct (`expWire + numMults*wExp <= recBase`) and were refused anyway.
                                                                       [fx: fxWrappedParams]
    5. with (4) fixed, two FALSE CLEANS surfaced — the worse direction: `q: dim` made `qsyms`
       empty, which handed a non-numeral width to the numeral digit-fallback (`0 < d` read as a
       bound), and a QUANTIFIER BINDER `(∀ k < width . ...)` supplied the band symbol while the
       only real comparisons in the conjunct were `... < dim`.  The digit-fallback is now
       restricted to a width with NO identifiers, and binders are stripped before a conjunct is
       tested.                                    [fx: fxWholeMachine, fxBinderOnly]

  Do not weaken the comparison rule without re-running the fixtures AND the calibration set.

  usage:  python scripts/check_record_slot_disjoint.py
  exit 1 if a fixture misfires, if a calibration block regressed, or if any measuring gadget
  fails to constrain its record base.
"""
import io, os, re, sys, glob

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# ⚠ GLOB, never a hand-written file list.  A hand-written list is what `renames-silently-disable-
#   check-scripts` is about: the corpus moved to `Corpus/<Lane>/` and a stale constant would make
#   this script report a green verdict over an empty set.
#
# ⚠⚠ **AND A GLOB IS NOT ENOUGH IF IT IS ROOTED AT ONE SUBTREE — THAT IS THE SAME DEFECT WEARING
#   A GLOB'S CLOTHES, AND IT HAPPENED HERE.**  This was
#     glob(ROOT/FormalRV/QParamSpec/Corpus/*/*.prog)
#   which was right on 2026-08-23, when the paper lanes lived under `Corpus/`.  They were moved to
#   `FormalRV/Audit/<Paper>/` on 2026-08-24, and from that commit this guard silently STOPPED
#   SEEING THEM: the handoff records "10 real refusals, all in 60_GE2021 / 70_Gidney2025", and the
#   run after the move reported ONE refusal in total.  Ten live false specs vanished from the
#   output and the exit code went the RIGHT way, which is the worst possible combination.
#   ⇒ WALK THE WHOLE TREE.  A `.prog` anywhere is a `.prog` this rule applies to, and the run
#   now PRINTS the roots and the file count so a future move is visible instead of silent.
def _all_progs():
    out = []
    for top in ("FormalRV", "Exercise"):
        for dp, dirs, fs in os.walk(os.path.join(ROOT, top)):
            dirs[:] = [d for d in dirs if d != '.lake']
            out += [os.path.join(dp, f) for f in fs if f.endswith('.prog')]
    return sorted(out)


PROGS = _all_progs()

UNIT = re.compile(r'^(gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\[(.*)$')
SPEC = re.compile(r'^spec\s+([A-Za-z_][A-Za-z0-9_]*)\s*:')
REQ  = re.compile(r'^\s*requires\s+(.*)$')
SLOT = re.compile(r'c\[([^\]]*)\]')
IDENT = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
CMP = re.compile(r'[<>≤≥]|<=|>=')
# a quantifier BINDER — `(∀ k < width . …` — up to and including its `.`
QUANT = re.compile(r'[∀∃][^.]*\.')
CONJ = re.compile(r'∧|/\\|\band\b')
COLUMN = re.compile(r'^\s*(assumes|ensures|outcomes|resource|spec|gadget|program)\b')


def strip_comment(line):
    return line.split('#', 1)[0]


def header_complete(head):
    """Has a unit header ENDED?  ⚠ BOTH bracket kinds and the trailing `:`, not `[...]` alone.

    The `[q:…, c:…]` band and the `(formals)` list wrap independently, and four real shapes occur:
    `[` wraps; `(` wraps; `(` starts on the NEXT line entirely; neither wraps.  Balancing only
    `[...]` stopped at the first line for three of them and produced ZERO formals — see defect (4)
    in the docstring.  Every corpus header terminates in `:`, and requiring it is what makes
    "the params list is still open" detectable.
    """
    return (head.count('[') <= head.count(']')
            and head.count('(') <= head.count(')')
            and head.rstrip().endswith(':'))


def parse_units(text):
    """(kind, name, qwidth, cwidth, params, slot-exprs) per unit, headers may wrap."""
    lines = [strip_comment(l).rstrip() for l in text.splitlines()]
    units, i = [], 0
    while i < len(lines):
        m = UNIT.match(lines[i].strip())
        if not m:
            i += 1
            continue
        kind, name = m.group(1), m.group(2)
        # ★ ACCUMULATE THE HEADER UNTIL IT IS COMPLETE.  `check_gadget_body_scope.py` warns
        #   "multi-line gadget header, NOT SCANNED" on four Gidney/GE2021 gadgets; a declared hole
        #   is honest, but here it is avoidable and a skipped unit is exactly a missed collision.
        #   ⚠ The walk STOPS at a blank line or the next declaration so a malformed header can
        #   never swallow a body — an over-long header would silently eat the `c[...]` slots.
        head, j = lines[i].strip(), i
        while j + 1 < len(lines) and not header_complete(head):
            nxt = lines[j + 1].strip()
            if not nxt or UNIT.match(nxt) or SPEC.match(nxt):
                break
            j += 1
            head += ' ' + nxt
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


def read_units(path):
    return parse_units(io.open(path, encoding='utf-8').read())


def parse_requires(text):
    """name -> the block's `requires` text (continuations folded in)."""
    lines = [strip_comment(l).rstrip() for l in text.splitlines()]
    out, cur, i = {}, None, 0
    while i < len(lines):
        m = SPEC.match(lines[i].strip())
        if m:
            cur = m.group(1)
        r = REQ.match(lines[i])
        if r and cur:
            text_, k = r.group(1), i + 1
            # a `requires` may wrap; the next column keyword ends it
            while k < len(lines) and not COLUMN.match(lines[k]) and lines[k].strip():
                text_ += ' ' + lines[k].strip(); k += 1
            out[cur] = text_
            i = k
            continue
        i += 1
    return out


def read_requires(path):
    return parse_requires(io.open(path, encoding='utf-8').read())


# ── the rule ────────────────────────────────────────────────────────────────────────────────

def is_measuring(cw, slots):
    """A unit is MEASURING iff it declares a `c:` band and writes at least one slot into it."""
    return cw is not None and bool(slots)


def record_roots(slots, params):
    """The formals a slot expression is rooted in — `<literal>` when it names none.

    ⚠ EVERY formal the expression names, not "the base": `c[cb + 2^d - 2]` gives `{cb, d}`.
    That is why `0 < d` can satisfy the rule; stated in the docstring's KNOWN CORNERS.
    """
    roots = set()
    for s in slots:
        names = [w for w in IDENT.findall(s) if w in params]
        roots |= set(names) if names else {'<literal>'}
    return roots


def band_symbols(qw):
    """The symbols the `q:` width is built from.

    ⚠ `dim` IS EXCLUDED ON PURPOSE.  Admitting it would let `s < dim` count as a bound, which is
    the very conflation that made v1 report all four known-bad blocks clean.
    """
    return {w for w in IDENT.findall(qw or '') if w != 'dim'}


def relates_bands(qw, roots, req):
    """Does some `requires` conjunct COMPARE the record base to the `q:` band?  -> the conjunct.

    ⚠⚠ MENTIONING THE BASE IS NOT CONSTRAINING IT.  v1 reported `measANDNRelease` CLEAN because
    its `requires` contains `s`, in `s < dim`.  That says the slot is inside the machine, not that
    it is above the data band; the block is still false at `s = 0`.
    """
    qsyms = band_symbols(qw)
    # ⚠ A TRUE NUMERAL WIDTH ONLY.  `q: 5` has no symbols, so demanding one is unsatisfiable and
    #   the unit can never come clean — a FALSE POSITIVE the tool found in itself.  There the
    #   obligation weakens to "a comparison naming the base and a NUMBER".
    #   ⚠⚠ BUT `q: dim` ALSO YIELDS AN EMPTY `qsyms`, and it is NOT a numeral.  Handing it to the
    #   digit-fallback made `0 < d` read as a bound — a false CLEAN.  Test the WIDTH, never the
    #   emptiness of `qsyms`.
    numeral_width = qw is not None and not IDENT.search(qw)
    for conj in CONJ.split(req):
        # ⚠ STRIP QUANTIFIER BINDERS FIRST.  `(∀ k < width . mBase + stride*k < dim)` names the
        #   band symbol `width` only in its BINDER, while every real comparison in it is
        #   `... < dim`.  Counting the binder made `ventCorrectAt` read clean on exactly the
        #   `s < dim` shape this rule exists to reject.
        conj = QUANT.sub(' ', conj)
        if not CMP.search(conj):
            continue
        cs = set(IDENT.findall(conj))
        if not (cs & roots):
            continue
        if qsyms:
            if cs & qsyms:
                return conj.strip()
        elif numeral_width and re.search(r'\d', conj):
            return conj.strip()
    return None


def classify(kind, qw, params, slots, req):
    """(status, base) for a MEASURING unit.  status in {'exempt', 'no spec', 'clean', 'FLAG'}."""
    if kind == 'program':
        return 'exempt', ''                # `#rec` is substituted with `q:` — disjoint by construction
    roots = record_roots(slots, params)
    base = ', '.join(sorted(roots)) if roots else '<literal>'
    # ⚠⚠ "NO SPEC" IS NOT "A FALSE SPEC", AND CONFLATING THEM INFLATED THIS COUNT 17 -> 10.
    #   `70_Gidney2025.prog` re-declares `gidneyMeas{First,Interior,Last}Rev` as GADGET BODIES with
    #   no `spec` block of their own (they are among the cross-file duplicates
    #   `check_prog_no_dup_gadget.py` baselines).  With no `requires` there is nothing to omit a
    #   conjunct FROM, so refusing them said "this spec is false" about a spec that does not exist.
    if not req.strip():
        return 'no spec', base
    # ★ `relates_bands` can only fire on a REAL formal, so a base of exactly `<literal>` already
    #   forces FLAG: `<literal>` is not an identifier and can never appear in `cs & roots`.
    return ('clean' if relates_bands(qw, roots, req) else 'FLAG'), base


# ── self-test ───────────────────────────────────────────────────────────────────────────────
# ★ Every fixture is a real `.prog` TEXT run through the REAL `parse_units` / `parse_requires` /
#   `classify` path.  A self-test that re-implements the rule tests a fiction: it would have
#   passed through all five defects above, because all five were in the PARSE or in the rule's
#   inputs, not in some restatement of the rule.
# ⚠ THE POINT IS THE NEGATIVE CONTROL.  A checker that only ever says "clean" is worthless, so
#   more than half of these fixtures MUST be refused.

FIXTURES = [
    # (name, expected status, note, prog text)
    ("fxBounded", "clean", "positive control: `q0 + 1 <= cb` names the base AND a `q:` symbol", """
gadget fxBounded[q: q0 + 1, c: cb + 1](q0, cb):
  measure q0 → c[cb]

spec fxBounded:
  requires   q0 < dim  ∧  q0 + 1 ≤ cb
"""),
    ("fxMentionsOnly", "FLAG", "NEGATIVE CONTROL (defect 1): `s < dim` MENTIONS the base "
                               "without constraining it", """
gadget fxMentionsOnly[q: anc + 1, c: s + 1](r, tgt, anc, s):
  measure anc → c[s]

spec fxMentionsOnly:
  requires   anc < dim  ∧  s < dim
"""),
    ("fxNumeralWidth", "clean", "defect 2: a NUMERAL `q:` width has no symbols, so `5 ≤ cb` is "
                                "the whole obligation", """
gadget fxNumeralWidth[q: 5, c: cb + 1](cb):
  measure 3 → c[cb]

spec fxNumeralWidth:
  requires   5 ≤ cb  ∧  cb + 1 ≤ dim
"""),
    ("fxNumeralNoBound", "FLAG", "NEGATIVE CONTROL: the numeral rule is not `any comparison "
                                 "naming the base` -- `cb < dim` carries no number", """
gadget fxNumeralNoBound[q: 5, c: cb + 1](cb):
  measure 3 → c[cb]

spec fxNumeralNoBound:
  requires   cb < dim
"""),
    ("fxNumeralWeak", "clean", "!! KNOWN HOLE, ASSERTED AS ONE: under a numeral width `0 < cb` "
                               "relates nothing yet passes.  Tighten the rule and this fixture "
                               "is the deliberate thing to update", """
gadget fxNumeralWeak[q: 5, c: cb + 1](cb):
  measure 3 → c[cb]

spec fxNumeralWeak:
  requires   0 < cb
"""),
    ("fxNoSpec", "no spec", "defect 3: no `spec` block, so there is no `requires` to omit a "
                            "conjunct from -- reported, NOT refused", """
gadget fxNoSpec[q: q0 + 1, c: cb + 1](q0, cb):
  measure q0 → c[cb]
"""),
    ("fxProgram", "exempt", "a PROGRAM's `#rec` is substituted with its own `q:` width", """
program fxProgram[q: n + 1, c: cb + 1](n, cb):
  measure n → c[cb]

spec fxProgram:
  requires   0 < n
"""),
    ("fxWrappedParams", "clean", "defect 4: the `[...]` band closes on line 1 and the FORMALS "
                                 "wrap -- the header walk must still find them", """
gadget fxWrappedParams[q: max(d + n, a + 1), c: cb + 1]
                      (d, a, n, cb):
  measure a → c[cb]

spec fxWrappedParams:
  requires   a < dim  ∧  a + 1 ≤ cb
"""),
    ("fxWholeMachine", "FLAG", "defect 5a: `q: dim` has NO comparable symbol, so the digit "
                               "fallback must NOT fire and `0 < d` must not read as a bound", """
gadget fxWholeMachine[q: dim, c: cb + 2^d - 1](d, cb):
  measure d → c[cb + 2^d - 2]

spec fxWholeMachine:
  requires   0 < d  ∧  cb < dim
"""),
    ("fxBinderOnly", "FLAG", "defect 5b: the band symbol `width` appears only in the QUANTIFIER "
                             "BINDER; every real comparison is `... < dim`", """
gadget fxBinderOnly[q: tgtBase + tgtStride*width, c: mBase + stride*width](mBase, stride, width, tgtBase, tgtStride):
  when c[mBase + stride*b]:
    X(tgtBase)

spec fxBinderOnly:
  requires   0 < stride ∧ 0 < tgtStride ∧ (∀ k < width . mBase + stride*k < dim ∧ tgtBase + tgtStride*k < dim)
"""),
    ("fxLiteralSlot", "FLAG", "a slot rooted in a LOOP VARIABLE names no formal: base is wire 0, "
                              "which relates to nothing", """
gadget fxLiteralSlot[q: wBase + n, c: n](wBase, n):
  for 0 ≤ i < n:
    measure wBase + i → c[i]

spec fxLiteralSlot:
  requires   0 < n  ∧  wBase + n ≤ dim
"""),
    ("fxNotMeasuring", "not measuring", "no `c:` band and no slot: not this check's business", """
gadget fxNotMeasuring[q: n](n):
  H(0)

spec fxNotMeasuring:
  requires   0 < n
"""),
]


def run_fixture(text, name):
    """Drive the REAL pipeline over an in-memory `.prog`.  -> (status, base, params)."""
    reqs = parse_requires(text)
    for kind, nm, qw, cw, params, slots in parse_units(text):
        if nm != name:
            continue
        if not is_measuring(cw, slots):
            return 'not measuring', '', params
        status, base = classify(kind, qw, params, slots, reqs.get(nm, ''))
        return status, base, params
    return 'NOT PARSED', '', []


def selftest():
    """★ The gate must REFUSE a genuinely bad fixture, or it is decoration."""
    bad = []
    texts = {}
    for name, expect, note, text in FIXTURES:
        texts[name] = text
        got, _base, _params = run_fixture(text, name)
        if got != expect:
            bad.append((name, expect, got, note))
    # defect (4) again, asserted on the PARSE and not only on the verdict: the wrapped header
    # must yield its four formals.  Without them every slot roots to `<literal>` and the rule is
    # unsatisfiable -- the verdict would be right for the wrong reason.
    _s, _b, wrapped = run_fixture(texts["fxWrappedParams"], "fxWrappedParams")
    if wrapped != ['d', 'a', 'n', 'cb']:
        bad.append(("fxWrappedParams", "formals d,a,n,cb", ",".join(wrapped) or "(none)",
                    "a wrapped formals list must still parse"))
    refused = sum(1 for f in FIXTURES if f[1] == 'FLAG')
    clean = sum(1 for f in FIXTURES if f[1] == 'clean')
    # ⚠ THE SUITE ITSELF NEEDS A FLOOR.  A fixture set that only ever expects `clean` would pass
    #   while the rule refused nothing at all -- "a tally is not a text, and a self-test can test
    #   a fiction".  Five of these must be REFUSALS.
    if refused < 5:
        bad.append(("<suite>", ">=5 refusing", str(refused),
                    "a self-test with no negative control proves nothing"))
    if bad:
        print("!! SELF-TEST FAILED -- the checker's verdicts below are WORTHLESS.")
        print("   A fixture is a real `.prog` text run through the real parse and the real rule,")
        print("   so a misfire here is a defect in the check, not in the corpus.")
        for name, expect, got, note in bad:
            print("     %-18s expected %-16s got %-16s  %s" % (name, expect, got, note))
        raise SystemExit(1)
    print("  self-test OK: %d fixtures through the real parse+rule -- %d REFUSED (mentions-only,"
          % (len(FIXTURES), refused))
    print("                numeral-without-a-number, whole-machine `q: dim`, binder-only,")
    print("                literal slot), %d clean, `no spec` reported not refused, program"
          % clean)
    print("                exempt, non-measuring unit ignored, wrapped formals parsed")


# ── calibration ─────────────────────────────────────────────────────────────────────────────
# ★ The four blocks found FALSE by hand on 2026-08-23 and since fixed.  They are the only
#   ground truth this check has: each one FLAGGED under the rule and reads clean now.  If any
#   ever reads FLAG again a `.prog` regressed; if any goes MISSING the calibration has been
#   silently disabled by a rename or a move, which is worse (`renames-silently-disable-check-
#   scripts`) -- both are loud, and both set exit 1.
CALIBRATION = [
    ("01_primer.prog", "mz", "was missing `0 < q0`"),
    ("30_MeasAdder.prog", "measANDNRelease", "was missing `anc < s` (false at s=0,r=0,tgt=1,anc=2,dim=3)"),
    ("30_MeasAdder.prog", "gidneyMeasFirstRev", "was missing `5 <= cb`"),
    ("30_MeasAdder.prog", "gidneyMeasLastRev", "was missing `3*i+3 <= cb`"),
]


def check_calibration(seen):
    """`seen` maps (basename, unit) -> status.  -> True when all four still read clean."""
    bad = []
    for fn, name, why in CALIBRATION:
        got = seen.get((fn, name))
        if got is None:
            bad.append((fn, name, "NOT FOUND", why))
        elif got != 'clean':
            bad.append((fn, name, got, why))
    if not bad:
        print("  calibration OK: %d/%d hand-found blocks still read clean "
              "(mz, measANDNRelease, gidneyMeasFirstRev, gidneyMeasLastRev)"
              % (len(CALIBRATION), len(CALIBRATION)))
        return True
    print()
    print("!! CALIBRATION REGRESSED -- a block that was FIXED no longer reads clean.")
    print("   These four are the only ground truth this check has.  A `NOT FOUND` means a rename")
    print("   or a move silently disabled the calibration; a `FLAG` means the `.prog` lost the")
    print("   conjunct that was added to fix it.  Either way, re-read the block before trusting")
    print("   any other verdict on this run.")
    for fn, name, got, why in bad:
        print("     %-22s %-24s now: %-10s (%s)" % (name, fn, got, why))
    return False


def main():
    selftest()
    print()
    flagged, checked, exempt, nospec, seen = [], 0, 0, [], {}
    print("  unit                      kind     q:                     record base   base BOUNDED vs q:?")
    print("  " + "-" * 104)
    for p in PROGS:
        rel = os.path.relpath(p, ROOT).replace('\\', '/')
        base_fn = os.path.basename(p)
        reqs = read_requires(p)
        rows = []
        for kind, name, qw, cw, params, slots in read_units(p):
            if not is_measuring(cw, slots):
                continue
            checked += 1
            req = reqs.get(name, '')
            status, base = classify(kind, qw, params, slots, req)
            seen[(base_fn, name)] = status
            if status == 'exempt':
                exempt += 1
                continue
            label = {'clean': 'yes', 'FLAG': 'NO', 'no spec': '(no spec)'}[status]
            rows.append((name, kind, (qw or '?')[:21], base[:13], label))
            if status == 'no spec':
                nospec.append((rel, name))
            elif status == 'FLAG':
                flagged.append((rel, name, qw, base, req.strip()[:60] or '(no requires)'))
        if rows:
            print("  -- %s" % rel)
            for r in rows:
                print("  %-25s %-8s %-22s %-13s %s" % r)
    print()
    print("  measuring units: %d   (programs exempt: %d - `#rec` is substituted with `q:`)"
          % (checked, exempt))
    calibrated = check_calibration(seen)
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
        print("  the ONE syntactic obligation this script decides; a clean line is NOT a proof, and")
        print("  a `q: dim` width can never come clean -- see KNOWN CORNERS in the docstring.")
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
    if not calibrated:
        return 1
    print("every measuring gadget names its record base in its own `requires`")
    return 0


if __name__ == "__main__":
    sys.exit(main())
