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

  usage:  python scripts/checks/check_record_slot_disjoint.py
  exit 1 if a fixture misfires, if a calibration block regressed, or if any measuring gadget
  fails to constrain its record base.
"""
import io, os, re, sys, glob
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder, read_program_bytes


def _stage_text(path):
    """`io.open(path, encoding='utf-8').read()` of a `.prog` that may be a stage folder (program_sources.py)."""
    return read_program_bytes(path).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')


ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

# ⚠ GLOB, never a hand-written file list.  A hand-written list is what `renames-silently-disable-
#   check-scripts` is about: the corpus moved to `Corpus/<Lane>/` and a stale constant would make
#   this script report a green verdict over an empty set.
#
# ⚠⚠ **AND A GLOB IS NOT ENOUGH IF IT IS ROOTED AT ONE SUBTREE — THAT IS THE SAME DEFECT WEARING
#   A GLOB'S CLOTHES, AND IT HAPPENED HERE.**  This was
#     glob(ROOT/FormalRV/QParamSpec/Corpus/*/*.prog)
#   which was right on 2026-08-23, when the paper lanes lived under `Corpus/`.  They were moved to
#   `FormalRV/Audit/<Paper>/` on 2026-08-24, and from that commit this guard silently STOPPED
#   SEEING THEM: the handoff records "10 real refusals, all in GE2021 / Gidney2025", and the
#   run after the move reported ONE refusal in total.  Ten live false specs vanished from the
#   output and the exit code went the RIGHT way, which is the worst possible combination.
#   ⇒ WALK THE WHOLE TREE.  A `.prog` anywhere is a `.prog` this rule applies to, and the run
#   now PRINTS the roots and the file count so a future move is visible instead of silent.
def _all_progs():
    out = []
    for top in ("FormalRV", "Exercise"):
        for dp, dirs, fs in os.walk(os.path.join(ROOT, top)):
            out += [os.path.join(dp, d) for d in dirs
                    if d.endswith('.prog') and is_stage_folder(os.path.join(dp, d))]
            dirs[:] = [d for d in dirs if d != '.lake' and not is_stage_folder(os.path.join(dp, d))]
            out += [os.path.join(dp, f) for f in fs if f.endswith('.prog')]
    return sorted(out)


PROGS = _all_progs()

UNIT = re.compile(r'^(gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\[(.*)$')
SPEC = re.compile(r'^spec\s+([A-Za-z_][A-Za-z0-9_]*)\s*:')
REQ  = re.compile(r'^\s*requires\s+(.*)$')
SLOT = re.compile(r'c\[([^\]]*)\]')
IDENT = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
# ⚠⚠ `≠` IS IN HERE AND `=` IS DELIBERATELY NOT (defect 6, 2026-08-26).  A DISEQUALITY IS
#    the canonical separation claim -- `base + stride*i ≠ cb + j` is exactly what a repaired
#    measuring block says -- and without it this tool FLAGGED every block that had just been
#    fixed, which trains a reader to ignore it.  An EQUALITY separates nothing (`gradBase = 0`
#    names a root and a band symbol and constrains their relationship not at all), so `=`
#    must stay out or the rule admits a false CLEAN.
CMP = re.compile(r'[<>≤≥≠]|<=|>=')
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
    return parse_units(_stage_text(path))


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
    return parse_requires(_stage_text(path))


# ── the rule ────────────────────────────────────────────────────────────────────────────────

def is_measuring(cw, slots):
    """A unit is MEASURING iff it declares a `c:` band and writes at least one slot into it.

    ⚠ DIRECTLY.  This sees only the unit's OWN body text — see `measuring_names` for why that is
    not enough on its own."""
    return cw is not None and bool(slots)


CALLSITE = re.compile(r'^\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(')


def call_graph(text, names):
    """unit -> the OTHER DECLARED units its body calls.

    ⚠ The callee must be a DECLARED unit name.  `bulk-sweeps-over-prog-hit-define-bodies` is about
    exactly this: a bare `ident(` regex reads a wrapped `define` continuation as a call.  Requiring
    the name to be a unit removes that whole class rather than guarding against it.
    """
    out = {n: set() for n in names}
    cur = None
    for raw in text.splitlines():
        t = strip_comment(raw).strip()
        m = UNIT.match(t)
        if m:
            cur = m.group(2)
            continue
        if SPEC.match(t) or t.startswith(('define', 'params', 'map', 'use')):
            cur = None
            continue
        if cur is None:
            continue
        c = CALLSITE.match(t)
        if c and c.group(1) in names and c.group(1) != cur:
            out.setdefault(cur, set()).add(c.group(1))
    return out


def measuring_names(units, text):
    """★★★ **MEASURING, TRANSITIVELY** — the set this guard must actually range over.

    ⚠⚠ **A GADGET THAT MEASURES ONLY THROUGH A CALL WAS INVISIBLE TO THIS CHECK.**  `is_measuring`
    reads the unit's own body, so a wrapper whose body is nothing but calls has no `c[...]` of its
    own and was SKIPPED — even though it declares a `c:` band, really does own record wires, and is
    subject to the identical rule.  On 2026-08-24 that hid THREE blocks in `MeasAdder.prog`
    alone (`gidneyMeasReverse`, `gidneyAddMeasured`, `measAdder`), each a pure-call wrapper over
    measuring cells; the guard printed their sub-gadgets and said nothing about them.

    ★ `scripts/surveys/survey_basis_rows.py` already did this ("★ TRANSITIVE: a gadget that CALLS a
    measuring gadget is itself off the basis rail").  The two scripts disagreed and this one was
    the weaker; they now use the same closure.

    ⚠ A unit is included only if it DECLARES a `c:` band — the obligation is to constrain ITS OWN
    record base, and a caller with no `c:` of its own has none to constrain.
    """
    names = {n for (_k, n, _q, _c, _p, _s) in units}
    meas = {n for (_k, n, _q, cw, _p, slots) in units if is_measuring(cw, slots)}
    g = call_graph(text, names)
    changed = True
    while changed:                      # a fixpoint: wrappers may nest (measAdder -> … -> cell)
        changed = False
        for (_k, n, _q, cw, _p, _s) in units:
            if n not in meas and cw is not None and (g.get(n) or set()) & meas:
                meas.add(n)
                changed = True
    return meas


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
        # ⚠⚠⚠ DEFECT 7 (2026-08-26): **`cb + W ≤ dim` IS NOT A SEPARATION**, and it read as one.
        #   The docstring's rule has always been "`s < dim` says the slot is inside the machine,
        #   not that it is above the data band" -- but the IMPLEMENTATION only rejected it when
        #   the conjunct mentioned no band symbol at all.  `cb + W ≤ dim` mentions `W`, which is a
        #   `q:` symbol *because it is the band WIDTH*, so it passed `cs & qsyms` and came CLEAN.
        #   That is exactly how `mzDescending`/`mxDescending` (Gidney2025) escaped this tool
        #   while being FALSE at `W=3, base=0, stride=2, cb=0, dim=8`.
        #   ⇒ A comparison whose RIGHT side is bare `dim` is an "inside the machine" bound and
        #     relates nothing, however many band symbols its LEFT side happens to name.
        m = CMP.search(conj)
        if m is not None:
            rhs = conj[m.end():].lstrip('= ').strip().rstrip(')').strip()
            if rhs == 'dim':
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
    #   `Gidney2025.prog` re-declares `gidneyMeas{First,Interior,Last}Rev` as GADGET BODIES with
    #   no `spec` block of their own (they are among the cross-file duplicates
    #   `check_prog_no_dup_gadget.py` baselines).  With no `requires` there is nothing to omit a
    #   conjunct FROM, so refusing them said "this spec is false" about a spec that does not exist.
    if not req.strip():
        return 'no spec', base
    # ★ `relates_bands` can only fire on a REAL formal, so a base of exactly `<literal>` already
    #   forces FLAG: `<literal>` is not an identifier and can never appear in `cs & roots`.
    return ('clean' if relates_bands(qw, roots, req) else 'FLAG'), base


# ── the `q: dim` CORNER, and its ADMISSION TEST ─────────────────────────────────────────────
#
# ⚠⚠ **THIS IS NOT `relates_bands` WEAKENED, AND IT MUST NEVER BECOME THAT.**  `relates_bands` is
#   the ONE rule this script decides, its 14 fixtures pin it, and defect (5) was precisely a
#   `q: dim` width leaking into a weaker fallback and buying a FALSE CLEAN.  So the rule is left
#   exactly as it is, and a `q: dim` unit still FLAGS.
#
# ★ WHAT THIS ADDS instead is an ADMISSION TEST for a hand-declared BASELINE.  A `q: dim` unit
#   declares the whole machine as its data band, so there is no `q:` SYMBOL for any conjunct to
#   name and the unit can never come clean however correct its `requires` becomes — the docstring
#   has said so since the first version.  Wiring this script into CI (2026-08-26) made that corner
#   the difference between a gate with teeth and a gate that is permanently red, i.e. ignored.
#
# ⚠ THE TEST IS TIGHT ON PURPOSE — it reads the base from the `c:` WIDTH (`c: cb + 2^d - 1` ⟶
#   `cb`), NOT from `record_roots`, and that is the whole point.  `record_roots` returns EVERY
#   formal a slot expression names, so under `q: dim` a conjunct like `addrBase + d ≤ ancBase`
#   names a "root" (`d`) and a non-`dim` wire expression and would be admitted by any rule built
#   on roots — which is EXACTLY the conjunct `GE2021.prog`'s `unaryQROMSegCoh` carried while
#   it was FALSE (`ddd85dbc`).  Reading the base from the `c:` width refuses it: `cb` appears on
#   neither side.  ★ Both shapes are fixtures below (`fxQdimPlaced` / `fxQdimUnplaced`).


def cwidth_base(cw, params, slots):
    """The record BASE, as the DECLARATION names it — the leading formal of the `c:` width.

    `c: cb + 2^d - 1` ⟶ `cb`.  ⚠ THE `c:` WIDTH CAN NAME NO FORMAL AT ALL: `GE2021.prog`'s
    `unaryQROMSegCoh` declares `c: dim`, the whole machine, where its `Lookup.prog` twin
    declares `c: cb + 2^d - 1`.  (That is a defect of its own — a record band as wide as the
    machine says nothing — but it is not this script's to fix.)  There the base is taken from the
    LEADING formal of the first slot expression instead, which for `c[cb + 2^d - 2]` is `cb`.
    ⚠ LEADING, never `record_roots`: roots would also hand back `d`, and a rule that accepts a
    conjunct about `d` is the one that admits `addrBase + d ≤ ancBase` — see `fxQdimUnplaced`.
    """
    for src in ([cw] if cw else []) + list(slots):
        for w in IDENT.findall(src):
            if w in params:
                return w
    return None


def qdim_base_is_placed(qw, cw, params, slots, req):
    """Does a `q: dim` unit's `requires` place its record base against a WIRE EXPRESSION?

    The conjunct must have the base on one side of a comparison and, on the OTHER side, at least
    one formal that is not the base.  A bare `dim` on the far side is rejected for the same reason
    `relates_bands` rejects it: "inside the machine" is not "above the data".
    """
    if (qw or '').strip() != 'dim':
        return None
    base = cwidth_base(cw, params, slots)
    if base is None:
        return None
    others = set(params) - {base}
    for conj in CONJ.split(req):
        conj = QUANT.sub(' ', conj)
        m = CMP.search(conj)
        if m is None:
            continue
        lhs = set(IDENT.findall(conj[:m.start()]))
        rhs = set(IDENT.findall(conj[m.end():].lstrip('= ')))
        if base in lhs and base not in rhs:
            far = rhs
        elif base in rhs and base not in lhs:
            far = lhs
        else:
            continue
        if far == {'dim'} or not (far & others):
            continue
        return conj.strip()
    return None


# ★ THE BASELINE — hand-declared, one line per unit, and it may only SHRINK.  An entry that stops
#   flagging, stops existing, or stops passing `qdim_base_is_placed` is a HARD REFUSAL, so this
#   cannot rot into a blanket pardon the way a bare skip-list would.
QDIM_CORNER = [
    ("GE2021.prog", "unaryQROMSegCoh",
     "repaired ddd85dbc: `ctrl < cb` + `posWire(...) < cb` put the band above every data wire"),
    ("measuredsqrt.prog", "msuMeasBitUncompute",
     "repaired d947cbd4: the record base became a FORMAL (`c: cb + 1`) and `pos < cb` places it"),
]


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
    ("fxNeSeparates", "clean", "defect 6 POSITIVE control: a `≠` separation is the canonical "
                                "repair shape and must read CLEAN", """
gadget fxNeSeparates[q: base + stride*W, c: cb + W](W, base, stride, cb):
  for 0 ≤ k < W:
    measure base + stride*k → c[cb + k]

spec fxNeSeparates:
  requires   0 < stride ∧ cb + W ≤ dim ∧ (∀ i < W . ∀ j < W . base + stride*i ≠ cb + j)
"""),
    ("fxUpperBoundOnly", "FLAG", "defect 7 NEGATIVE control: `cb + W ≤ dim` names the band symbol "
                                 "`W` only because `W` is the WIDTH -- it bounds the slot from "
                                 "ABOVE and separates nothing.  This is the `mzDescending` shape", """
gadget fxUpperBoundOnly[q: base + stride*W, c: cb + W](W, base, stride, cb):
  for 0 ≤ k < W:
    measure base + stride*k → c[cb + k]

spec fxUpperBoundOnly:
  requires   0 < stride ∧ (∀ k < W . base + stride*k < dim) ∧ cb + W ≤ dim
"""),
    ("fxQdimPlaced", "FLAG", "the `q: dim` CORNER: `pos < cb` places the base, but the unit "
                             "still FLAGS -- the main rule is NOT weakened.  `CORNER_FIXTURES` "
                             "below is what asserts the placement is SEEN", """
gadget fxQdimPlaced[q: dim, c: cb + 1](pos, cb):
  measure pos → c[cb]

spec fxQdimPlaced:
  requires   pos < dim  ∧  pos < cb  ∧  cb < dim
"""),
    ("fxQdimUnplaced", "FLAG", "NEGATIVE CONTROL for the corner: `addrBase + d ≤ ancBase` names "
                               "a ROOT (`d`) and a wire expression, and is the conjunct GE2021 "
                               "carried while FALSE -- the base `cb` is on neither side", """
gadget fxQdimUnplaced[q: dim, c: cb + 2^d - 1](d, addrBase, ancBase, cb):
  measure ancBase → c[cb + 2^d - 2]

spec fxQdimUnplaced:
  requires   0 < d  ∧  addrBase + d ≤ ancBase  ∧  cb + 2^d - 1 ≤ dim
"""),
    ("fxNotMeasuring", "not measuring", "no `c:` band and no slot: not this check's business", """
gadget fxNotMeasuring[q: n](n):
  H(0)

spec fxNotMeasuring:
  requires   0 < n
"""),
]


# ★ THE CORNER TEST'S OWN CONTROLS.  `FIXTURES` above pins the VERDICT (both stay `FLAG`); these
#   pin whether `qdim_base_is_placed` — the baseline's admission test — SEES the placement.
CORNER_FIXTURES = [
    ("fxQdimPlaced",   True,  "`pos < cb`: base on one side, a formal on the other"),
    ("fxQdimUnplaced", False, "`addrBase + d ≤ ancBase` never names the base `cb` at all"),
]


def run_corner(text, name):
    """Drive `qdim_base_is_placed` over an in-memory `.prog`. -> the conjunct, or None."""
    reqs = parse_requires(text)
    for kind, nm, qw, cw, params, slots in parse_units(text):
        if nm == name:
            return qdim_base_is_placed(qw, cw, params, slots, reqs.get(nm, ''))
    return None


def run_fixture(text, name):
    """Drive the REAL pipeline over an in-memory `.prog`.  -> (status, base, params)."""
    reqs = parse_requires(text)
    units = parse_units(text)
    meas = measuring_names(units, text)          # ★ same closure `main` uses, so fixtures test it
    for kind, nm, qw, cw, params, slots in units:
        if nm != name:
            continue
        if nm not in meas:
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
    # ★ …and the CORNER test's own controls, driven through the same real parse.
    for name, expect, note in CORNER_FIXTURES:
        got = run_corner(texts[name], name) is not None
        if got != expect:
            bad.append((name, "placed=%s" % expect, "placed=%s" % got, note))
    refused = sum(1 for f in FIXTURES if f[1] == 'FLAG')
    clean = sum(1 for f in FIXTURES if f[1] == 'clean')
    # ⚠ THE SUITE ITSELF NEEDS A FLOOR.  A fixture set that only ever expects `clean` would pass
    #   while the rule refused nothing at all -- "a tally is not a text, and a self-test can test
    #   a fiction".  Five of these must be REFUSALS.
    if refused < 8:
        bad.append(("<suite>", ">=6 refusing", str(refused),
                    "a self-test with no negative control proves nothing"))
    if bad:
        print("!! SELF-TEST FAILED -- the checker's verdicts below are WORTHLESS.")
        print("   A fixture is a real `.prog` text run through the real parse and the real rule,")
        print("   so a misfire here is a defect in the check, not in the corpus.")
        for name, expect, got, note in bad:
            print("     %-18s expected %-16s got %-16s  %s" % (name, expect, got, note))
        raise SystemExit(1)
    print("  self-test OK: %d fixtures + %d corner controls through the real parse+rule -- "
          "%d REFUSED" % (len(FIXTURES), len(CORNER_FIXTURES), refused))
    print("                (mentions-only, numeral-without-a-number, whole-machine `q: dim`,")
    print("                binder-only, literal slot, upper-bound-only, and BOTH `q: dim` corner")
    print("                shapes), %d clean, `no spec` reported not refused, program exempt," % clean)
    print("                non-measuring unit ignored, wrapped formals parsed, and the corner's")
    print("                admission test SEES `pos < cb` and REFUSES `addrBase + d <= ancBase`")


# ── calibration ─────────────────────────────────────────────────────────────────────────────
# ★ The four blocks found FALSE by hand on 2026-08-23 and since fixed.  They are the only
#   ground truth this check has: each one FLAGGED under the rule and reads clean now.  If any
#   ever reads FLAG again a `.prog` regressed; if any goes MISSING the calibration has been
#   silently disabled by a rename or a move, which is worse (`renames-silently-disable-check-
#   scripts`) -- both are loud, and both set exit 1.
CALIBRATION = [
    ("primer.prog", "mz", "was missing `0 < q0`"),
    ("MeasAdder.prog", "measANDNRelease", "was missing `anc < s` (false at s=0,r=0,tgt=1,anc=2,dim=3)"),
    ("MeasAdder.prog", "gidneyMeasFirstRev", "was missing `5 <= cb`"),
    ("MeasAdder.prog", "gidneyMeasLastRev", "was missing `3*i+3 <= cb`"),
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


def check_qdim_baseline(corner):
    """Every `QDIM_CORNER` entry must still be a FLAG that PASSES the admission test.

    ⚠ A STALE ENTRY IS A REFUSAL, not a silent pass.  That is the whole difference between a
    baseline and a skip-list: if a unit is renamed, moved, deleted, repaired into cleanliness, or
    loses the conjunct that placed its base, this says so and exits 1.  The list may only shrink,
    and only deliberately.
    """
    live = {(rel.split('/')[-1], name) for rel, name, _q, _b, _c in corner}
    stale = [(fn, nm, why) for fn, nm, why in QDIM_CORNER if (fn, nm) not in live]
    if not stale:
        print("  `q: dim` baseline OK: %d/%d entries still flag AND still place their base"
              % (len(QDIM_CORNER), len(QDIM_CORNER)))
        return True
    print()
    print("!! THE `q: dim` BASELINE IS STALE -- an entry no longer flags, no longer exists, or no")
    print("   longer places its record base.  Do not 'fix' this by editing the list blindly:")
    print("     * unit GONE or RENAMED  -> the guard silently stopped covering it; find it.")
    print("     * unit now CLEAN        -> good news; DELETE its line from QDIM_CORNER.")
    print("     * base no longer PLACED -> the `.prog` lost the conjunct that repaired it.")
    for fn, nm, why in stale:
        print("     %-22s %-24s (%s)" % (nm, fn, why))
    return False


def main():
    selftest()
    print()
    flagged, checked, exempt, nospec, seen = [], 0, 0, [], {}
    corner = []            # baselined `q: dim` units — reported, not refused; see QDIM_CORNER
    wrappers = []          # transitively measuring, no `c[...]` of their own — see the walk below
    print("  unit                      kind     q:                     record base   base BOUNDED vs q:?")
    print("  " + "-" * 104)
    for p in PROGS:
        rel = os.path.relpath(p, ROOT).replace('\\', '/')
        base_fn = os.path.basename(p)
        reqs = read_requires(p)
        _text = _stage_text(p)
        _units = parse_units(_text)
        _meas = measuring_names(_units, _text)    # ★ TRANSITIVE — see `measuring_names`
        rows = []
        for kind, name, qw, cw, params, slots in _units:
            if name not in _meas:
                continue
            # ★★ TRANSITIVE-ONLY WRAPPERS ARE **REPORTED, NOT REFUSED**.  `measuring_names` makes
            # them visible (they were skipped entirely before), but a unit with no `c[...]` of its
            # own gives `record_roots` nothing to work with, so `classify` would FLAG all 24 of
            # them for want of a base rather than on the merits.  ⚠ That is the failure mode
            # `renames-silently-disable-check-scripts` names in its "Why": a gate that fails on
            # everything carries no information, so people learn to ignore it — WORSE than one
            # that is vacuously green, because the red is expected.
            # ⚠⚠ AND DERIVING THE BASE FROM THE `c:` WIDTH DOES NOT RESCUE IT.  For
            # `gidneyMeasReverse[q: 3*n, c: cb+n]` that yields roots {cb, n}, and the requires
            # conjunct `cb + n ≤ dim` then names a base root AND a `q:` symbol — so the present
            # SYNTACTIC rule ("a conjunct naming BOTH") would read it CLEAN.  It is not clean: the
            # separation it needs is `3*n ≤ cb`, and `cb + n ≤ dim` is a TOP bound in the opposite
            # direction.  Deciding these needs a DIRECTION-AWARE rule, which this script does not
            # have.  Until it does, refusing them would be guessing and clearing them would be
            # lying — so they are listed, with the gap stated.
            if not is_measuring(cw, slots):
                wrappers.append((rel, name, qw, cw))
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
                # ★ THE `q: dim` CORNER, and it is admitted ONLY for a BASELINED unit that still
                #   passes `qdim_base_is_placed`.  Everything else still refuses.
                placed = qdim_base_is_placed(qw, cw, params, slots, req)
                if (base_fn, name) in {(a, b) for a, b, _ in QDIM_CORNER} and placed:
                    corner.append((rel, name, qw, base, placed))
                else:
                    flagged.append((rel, name, qw, base, req.strip()[:60] or '(no requires)'))
        if rows:
            print("  -- %s" % rel)
            for r in rows:
                print("  %-25s %-8s %-22s %-13s %s" % r)
    print()
    print("  measuring units: %d   (programs exempt: %d - `#rec` is substituted with `q:`)"
          % (checked, exempt))
    calibrated = check_calibration(seen)
    baselined = check_qdim_baseline(corner)
    if nospec:
        print()
        print("  note %d measuring gadget(s) have NO `spec` block, so there is no `requires` to"
              % len(nospec))
        print("       constrain -- reported, NOT refused.  Their defect (if any) is DUPLICATION;")
        print("       see scripts/checks/check_prog_no_dup_gadget.py.")
        for a, b in nospec:
            print("       %-22s %s" % (b, a.split('/')[-1]))
    if wrappers:
        print()
        print("  note %d unit(s) measure ONLY THROUGH A CALL - reported, NOT refused." % len(wrappers))
        print("       They declare a `c:` band and really do own record wires, but write no")
        print("       `c[...]` in their OWN body, so this script has no base expression to test.")
        print("       ** THEY WERE INVISIBLE ALTOGETHER BEFORE 2026-08-24 ** -- `is_measuring` read")
        print("       only the unit's own body, so a pure-call wrapper was skipped even though the")
        print("       identical obligation applies to it.  `survey_basis_rows.py` had the")
        print("       transitive closure and this script did not; they now agree.")
        print("       !! DECIDING THESE NEEDS A DIRECTION-AWARE RULE THIS SCRIPT DOES NOT HAVE.")
        print("       Taking the base from the `c:` width does NOT work: for")
        print("       `gidneyMeasReverse[q: 3*n, c: cb+n]` the conjunct `cb + n <= dim` names a")
        print("       base root AND a `q:` symbol, so the syntactic rule would call it CLEAN -- but")
        print("       the separation it needs is `3*n <= cb`, a bound in the OPPOSITE direction.")
        print("       Refusing them would be guessing; clearing them would be lying.")
        for a, b, qw, cw in wrappers:
            print("       %-22s %-28s q: %-22s c: %s"
                  % (b, a.split('/')[-1], (qw or '?')[:22], cw or '?'))
    if corner:
        print()
        print("  note %d `q: dim` unit(s) FLAG and are BASELINED (`QDIM_CORNER`) -- reported, NOT"
              % len(corner))
        print("       refused.  A `q: dim` width declares the whole machine as the data band, so")
        print("       there is no `q:` SYMBOL for a conjunct to name and the unit can NEVER come")
        print("       clean.  Each one below nonetheless PLACES its base against a wire expression,")
        print("       which `qdim_base_is_placed` checks and the self-test controls.")
        for rel, name, qw, base, conj in corner:
            print("       %-22s %-24s placed by: %s"
                  % (name, rel.split('/')[-1],
                     conj.encode("ascii", "replace").decode("ascii")))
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
    if not calibrated or not baselined:
        return 1
    print("every measuring gadget names its record base in its own `requires`")
    return 0


if __name__ == "__main__":
    sys.exit(main())
