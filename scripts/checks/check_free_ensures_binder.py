#!/usr/bin/env python3
"""check_free_ensures_binder.py — A BINDER THAT OCCURS ONLY IN `ensures` MAKES THE ROW CLAIM
   EVERY VALUE AT ONCE, AND IS THEREFORE UNSATISFIABLE.

  ★★★ THE ARGUMENT, and it is CIRCUIT-INDEPENDENT.  `specTriple`'s writer arm is
  `satisfiesWriter`, i.e. `P ρ Pᴴ = ρ` for the `ensures` writer's projector `P`.  If a block opens
  `∀ v < K .` with `K ≥ 2` and `v` occurs in the `ensures` but NOWHERE in the `assumes`, then the
  SAME output state `ρ` (the `assumes` does not depend on `v`, so neither does `ρ`) must be
  stabilised by `P_v` for every `v < K`.  Take `v = 0` and `v = 1`: those projectors are ORTHOGONAL
  (`P₀ P₁ = 0`), so

        ρ = P₁ ρ P₁ = P₁ (P₀ ρ P₀) P₁ = (P₁ P₀) ρ (P₀ P₁) = 0.

  So the row holds only of the ZERO operator — and `c_eval` of a channel on a unit-trace state has
  trace 1.  **The block is false, whatever its circuit does.**

  ⚠ THIS IS NOT THE SAME DEFECT AS A WEAK SPEC.  `check_spec_claims.py` finds blocks that assert
  too LITTLE; this one finds blocks that assert something IMPOSSIBLE.  A weak spec is provable and
  uninformative; this one is unprovable, and a lane that spends a week failing to close it will
  blame the proof rail.

  ⚠⚠ **THE BINDER MUST BE FREE IN THE KET'S *VALUE* WHILE ITS *BAND* IGNORES IT — AND THAT
  DISTINCTION IS THE WHOLE CHECK.**  The first version of this script compared the binder against
  the `ensures` as one blob and reported TWO hits; one was `GE2021.prog`'s `powerProduct`:

        ∀ a < 2^k . ∀ S < 2^k .
          ensures {{ |ppSpec(k, a, S)⟩_q[ppBase + S] }}

  Here `S` selects the WIRE.  Each `S` constrains a DIFFERENT wire, those projectors act on
  disjoint wires and COMMUTE, and the conjunction over all `S` is exactly the intended — and
  satisfiable — statement "for every `S`, wire `ppBase + S` holds `ppSpec(k, a, S)`".  It is a
  good idiom, not a defect.  The two-projector argument needs the SAME band for two different
  values, which only happens when the band does not mention the binder.

  ★ THE TELL IS MECHANICAL, which is why this is a script and not a review note: for each
  `|value⟩_q[band]` factor, flag only when the binder occurs in `value` and NOT in `band`.

  ⚠ `outcomes` IS FINE with such a binder — `Pr[c = r] = 1/2^w` under `∀ r` is an honest statement
  about a DISTRIBUTION and is exactly how a measured block should read.  Only the `ensures`
  (a state stabilisation) breaks.  So the repair is never "delete the binder"; it is to stop the
  `ensures` from naming it.

  usage:  python scripts/checks/check_free_ensures_binder.py
"""
import io, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder, read_program_bytes

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def _stage_text(path):
    """`io.open(path, encoding='utf-8').read()` of a `.prog` that may be a stage folder (program_sources.py)."""
    return read_program_bytes(path).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')

# every `.prog` in the tree — a lane is whatever ships a `spec`, not whatever sits in one directory
def progs():
    out = []
    for dp, dirs, fs in os.walk(os.path.join(ROOT, "FormalRV")):
        out += [os.path.join(dp, d) for d in dirs
                if d.endswith('.prog') and is_stage_folder(os.path.join(dp, d))]
        dirs[:] = [d for d in dirs if d != '.lake' and not is_stage_folder(os.path.join(dp, d))]
        for f in sorted(fs):
            if f.endswith('.prog'):
                out.append(os.path.join(dp, f))
    return sorted(out)


COLS = ('requires', 'assumes', 'ensures', 'outcomes', 'resource')
BINDER = re.compile(r'∀\s*([A-Za-z_]\w*)\s*<')
IDENT = re.compile(r'[A-Za-z_]\w*')
# a ket factor: `|value⟩_q[band)` or `|value⟩_q[band]`
KETBAND = re.compile(r'\|([^⟩]*)⟩_[qc]\[([^\)\]]*)[\)\]]')


def specs(path):
    txt = _stage_text(path).split('\n')
    out, i = [], 0
    while i < len(txt):
        m = re.match(r'^spec\s+([A-Za-z_]\w*)\s*:', txt[i])
        if not m:
            i += 1
            continue
        name, j, body = m.group(1), i + 1, []
        while j < len(txt) and (txt[j].startswith(' ') or txt[j].startswith('\t')):
            body.append(txt[j])
            j += 1
        out.append((name, i + 1, body))
        i = j
    return out


def col(body, key):
    got, on = [], False
    for L in body:
        s = L.strip()
        if s.startswith('#'):
            continue
        m = re.match(r'^(%s)\b' % '|'.join(COLS), s)
        if m:
            on = (m.group(1) == key)
            if on:
                got.append(s[len(m.group(1)):].strip())
            continue
        if on:
            got.append(s)
    return ' '.join(got).strip()


def binder_prefix(body):
    """the `∀ v < e .` names a block opens with — they sit before `requires`."""
    head = []
    for L in body:
        s = L.strip()
        if s.startswith('#'):
            continue
        if re.match(r'^(%s)\b' % '|'.join(COLS), s):
            break
        head.append(s)
    return BINDER.findall(' '.join(head))


def main():
    bad = []
    n_blocks = 0
    for p in progs():
        rel = os.path.relpath(p, ROOT).replace(os.sep, '/')
        for name, line, body in specs(p):
            n_blocks += 1
            bs = binder_prefix(body)
            if not bs:
                continue
            a = col(body, 'assumes')
            e = col(body, 'ensures')
            req = col(body, 'requires')
            if not e:
                continue
            aids = set(IDENT.findall(a)) | set(IDENT.findall(req))
            # ★ per KET FACTOR: the value and the band it is written on, separately.
            #   A band closes with `)` for a range/strided form and `]` for a one-wire form.
            for val, band in KETBAND.findall(e):
                vids, bids = set(IDENT.findall(val)), set(IDENT.findall(band))
                for v in bs:
                    if v in vids and v not in bids and v not in aids:
                        bad.append((rel, name, line, v))
    print("scanned %d spec block(s) in %d .prog file(s)" % (n_blocks, len(progs())))
    print()
    if not bad:
        print("  OK - no `ensures` names a binder its `assumes`/`requires` does not constrain.")
        return 0
    print("  !! %d block(s) whose `ensures` names a binder the `assumes` never constrains." % len(bad))
    print("     Such a block claims EVERY value of that binder simultaneously, so it holds only")
    print("     of the ZERO operator - it is FALSE whatever the circuit does.  See this file's")
    print("     header for the two-projector argument.")
    print()
    print("     %-46s %-22s %6s  %s" % ("file", "block", "line", "free binder"))
    for rel, name, line, v in bad:
        print("     %-46s %-22s %6d  %s" % (rel[-46:], name[:22], line, v))
    print()
    print("     REPAIR: the binder is usually fine in `outcomes` (a distribution IS quantified")
    print("     that way).  Stop the `ensures` from naming it - do not delete the binder.")
    # ⚠ EXIT 1: unlike `check_spec_claims.py`, this one finds a block that CANNOT be true.
    #   That is a defect, not a design choice, so it should be able to turn a gate red.
    return 1


if __name__ == "__main__":
    sys.exit(main())
