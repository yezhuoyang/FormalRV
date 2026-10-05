#!/usr/bin/env python3
"""check_spec_claims.py — WHAT DOES EACH `spec` ACTUALLY CLAIM ABOUT ITS COMPUTATION?

  ★★★ WHY THIS EXISTS.  A coverage number ("N of M rows proved") says how many obligations were
  DISCHARGED.  It says nothing about how much each obligation ASSERTS.  A block whose `ensures`
  names only `|0⟩` bands is a CLEAN-ANCILLA claim: it says the gadget tidied its scratch, and
  says NOTHING about what it computed.  Proving such a row is honest work and carries no
  information about the paper — a circuit computing garbage that then clears its scratch satisfies
  it exactly as well.

  ⚠⚠ THIS IS NOT HYPOTHETICAL.  Measured 2026-08-25, the SIX top-of-stack blocks across the three
  papers are all CLEAN-ANCILLA ONLY:

      Gidney2025.prog   gidney2025          the whole program
      Gidney2025.prog   gApproxModexp       the modular exponentiation
      Gidney2025.prog   gOnePrime           one prime's pass
      GE2021.prog       ge2021Ideal         the whole program
      GE2021.prog       gModExpIdealLoaded  the modular exponentiation
      CainXu2026.prog   cainxu2026          the whole program

  So "does the spec account for the gadget being APPROXIMATE?" has, for those blocks, an answer
  that is sharper than yes-or-no: **the spec never states what the gadget computes at all**, so the
  exact/approximate distinction cannot arise in it.

  ⚠ A `CLEAN-ANCILLA ONLY` verdict is NOT automatically a defect.  For a genuinely reversible
  scratch-clearing unit it may be the whole intent.  It IS a defect when the block is the one that
  carries the paper's headline claim — which is exactly the six above.

  ## ⚠⚠ THE SECOND FAILURE MODE THIS TOOL CANNOT SEE, NAMED SO NOBODY READS IT AS COVERED

  A spec can state a value, be TRUE, and still be blind to the approximation — because the
  `assumes` is chosen where the approximation is invisible.  `spec gQftMeasure` is the worked
  example and it is worth reading before trusting any `outcomes` line:

      assumes   {{ |x⟩_q[base, base+w) }}          -- a COMPUTATIONAL BASIS state
      outcomes  Pr[ c[cb, cb+w) = r ] = 1/2^w      -- exactly uniform

  ⚠ ITS `ensures` WAS SEPARATELY UNSATISFIABLE AND WAS REMOVED 2026-08-25 — a different defect,
  found by `check_free_ensures_binder.py`; see that script.  This triage now reports the block as
  `NO ENSURES`.  The `outcomes` insensitivity described here is NOT repaired and is the point:

  The body is the semiclassical QFT and it TRUNCATES its phase kickback at `d < min(g, u+1)` —
  that truncation IS Gidney's approximate QFT.  But on a BASIS input every phase correction acts
  diagonally and the following `H` maps each wire to an equal superposition, so each outcome is
  50/50 whatever the corrections are — truncated, exact, or ABSENT.  The `outcomes` line is
  therefore TRUE of the paper's circuit, of the ideal circuit, and of `H`-then-measure with no
  QFT at all.  It cannot distinguish them.

  ⇒ THE APPROXIMATION ONLY SHOWS UP ON A SUPERPOSITION INPUT, which is how the QFT is actually
  used.  A spec that wants to constrain it must say so in its `assumes`.

  usage:  python scripts/checks/check_spec_claims.py
"""
import io, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import read_program_bytes


def _stage_text(path):
    """`io.open(path, encoding='utf-8').read()` of a `.prog` that may be a stage folder (program_sources.py)."""
    return read_program_bytes(path).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')


ROOT  = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FILES = [("Gidney2025",      "FormalRV/Audit/Gidney2025/Gidney2025.prog"),
         ("GidneyEkera2021", "FormalRV/Audit/GidneyEkera2021/GE2021.prog"),
         ("CainXu2026",      "FormalRV/Audit/CainXu2026/CainXu2026.prog")]

COLS = ('requires', 'assumes', 'ensures', 'outcomes', 'resource')

# ★ the blocks that carry a PAPER-LEVEL claim.  A clean-ancilla verdict on one of these is what
#   this script exists to surface; on a scratch-clearing helper it is unremarkable.
HEADLINE = {"gidney2025", "gApproxModexp", "gOnePrime",
            "ge2021Ideal", "gModExpIdealLoaded", "cainxu2026"}


def specs(path):
    txt = _stage_text(os.path.join(ROOT, path)).split('\n')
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


KET = re.compile(r'\|([^⟩]*)⟩')


def classify(body):
    a, e = col(body, 'assumes'), col(body, 'ensures')
    outc = col(body, 'outcomes')
    akets, ekets = KET.findall(a), KET.findall(e)
    enz = [k for k in ekets if k.strip() != '0']
    has_out = bool(outc) and outc != 'none'
    if not e:
        return "NO ENSURES (specTriple reads it as False)", has_out, len(akets), len(ekets)
    if 'Σ' in e or '(-1)^' in e or 'ω' in e:
        return "state/phase equality", has_out, len(akets), len(ekets)
    if not enz:
        return "CLEAN-ANCILLA ONLY", has_out, len(akets), len(ekets)
    return "value on %d of %d band(s)" % (len(enz), len(ekets)), has_out, len(akets), len(ekets)


def main():
    print("%-16s %-22s %5s %6s %6s %4s  %s"
          % ("paper", "block", "line", "A:kets", "E:kets", "out", "what the `ensures` CLAIMS"))
    print("-" * 116)
    flagged = []
    tally = {}
    for paper, path in FILES:
        if not os.path.exists(os.path.join(ROOT, path)):
            print("  !! %s does not exist - its blocks are NOT counted" % path)
            continue
        for name, line, body in specs(path):
            verdict, has_out, na, ne = classify(body)
            mark = ""
            if verdict == "CLEAN-ANCILLA ONLY" and name in HEADLINE:
                mark = "   <== HEADLINE BLOCK, states no computation"
                flagged.append((paper, name, line))
            tally.setdefault(verdict, 0)
            tally[verdict] += 1
            print("%-16s %-22s %5d %6d %6d %4s  %s%s"
                  % (paper[:16], name[:22], line, na, ne,
                     "yes" if has_out else "-", verdict, mark))
    print("-" * 116)
    for k, v in sorted(tally.items(), key=lambda kv: -kv[1]):
        print("  %3d  %s" % (v, k))
    print()
    if flagged:
        print("  !! %d HEADLINE block(s) state only that the ancillas came back clean:" % len(flagged))
        for paper, name, line in flagged:
            print("       %-16s %-22s (line %d)" % (paper, name, line))
        print("     Proving these rows would say nothing about the paper's claim.")
        print("     See this file's header for the second, invisible failure mode (gQftMeasure).")
    # ⚠ EXIT 0 DELIBERATELY.  This is a TRIAGE tool, not a gate: a clean-ancilla `ensures` is a
    #   design choice on most blocks, and turning the build red on it would train people to
    #   suppress it.  It reports; a human decides.
    return 0


if __name__ == "__main__":
    sys.exit(main())
