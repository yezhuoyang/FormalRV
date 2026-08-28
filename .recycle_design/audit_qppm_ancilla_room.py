"""SCREEN every `.qppm` spec row for the `mz` vacuity trap.

## What the trap is

`ppmSpecSat`'s precondition is the block's own `requires`, which constrains the PROGRAM
parameters.  It says nothing about the COMPILATION parameters (`ancBase`, `mBase`, `measAnc`).
A row therefore has to carry a placement hypothesis of the shape

    hplace : forall dim env, requires -> anc < dim /\ <anc avoids every program wire>

and if `requires` admits a `dim` at which the program band is the WHOLE register, that hypothesis
is FALSE and the row is vacuous -- it typechecks, prints clean axioms, and constrains nothing.

That is exactly what happened to `01_primer`/`10_DJ`'s `mz` row: `cb + 1 <= dim` admits
`dim = 2, q0 = 0, cb = 1`, leaving no wire for the ancilla.  It was reported CLOSED for two days.
Fixed 2026-08-27 by reserving a wire in the ARTIFACT (`cb + 2 <= dim`), which turned `hplace`
from a false hypothesis into a theorem (`PrimerMz.mz_hplace_at_reserved`).

## What this script does, and does NOT

The compiler needs, above a gadget's DATA band: one wire per measurement (record slots --
`toCircFresh` freshens per site, measured 1118 writes / 1118 slots), one resource ancilla, and one
parity ancilla.  The `resource` line's `meas:` count IS the record count, so the requirement is
derivable from the artifact itself.

⚠⚠ THIS IS A SCREEN, NOT A VERDICT.  It flags a row when `requires` shows no arithmetic slack of
the form `<expr> + k <= dim` with `k >= 2`.  A flagged row is NOT proved vacuous -- some rows bound
their band through a parameter that is already above the data (Grover's `anc`), and the script
cannot see that.  An UNFLAGGED row is not proved safe either: the slack must be at least
`meas + 2`, and this does not evaluate symbolic `meas` counts.

⇒ Use it to decide WHERE TO LOOK.  The verdict is a Lean proof: either `hplace` discharged from
`requires` (as `mz_hplace_at_reserved` does) or a refutation (as `no_room_under_the_old_requires`
records).  Never report a row closed until one of those exists.
"""
import re, glob, io, sys

sys.stdout.reconfigure(encoding='utf-8')

SLACK = re.compile(r'\+\s*(\d+)\s*(?:≤|<=)\s*dim')


def rows_of(path):
    txt = io.open(path, encoding='utf-8').read().splitlines()
    out, i = [], 0
    while i < len(txt):
        m = re.match(r'^spec\s+(\S+?):\s*$', txt[i])
        if not m:
            i += 1
            continue
        name, req, meas = m.group(1), None, None
        j = i + 1
        while j < len(txt) and not re.match(r'^\S', txt[j]):
            s = txt[j].strip()
            if s.startswith('requires') and req is None:
                req = s[len('requires'):].strip()
            if s.startswith('resource'):
                mm = re.search(r'meas:\s*([^,}]+)', s)
                if mm:
                    meas = mm.group(1).strip()
            j += 1
        out.append((name, req or '(none)', meas or '?'))
        i = j
    return out


total = flagged = 0
detail = []
for path in sorted(glob.glob('FormalRV/PPM/Examples/*.qppm')):
    rs = rows_of(path)
    if not rs:
        continue
    for name, req, meas in rs:
        total += 1
        slack = max((int(x) for x in SLACK.findall(req)), default=0)
        # a row that measures nothing needs no record band; it still needs no ancilla either,
        # because with `meas: 0` the gadget emits no measurement and no parity ladder.
        needs_room = (meas not in ('0',))
        risky = needs_room and slack < 2
        if risky:
            flagged += 1
        detail.append((path, name, meas, slack, risky, req))

print("=" * 100)
print("  .qppm ANCILLA-ROOM SCREEN  --  does each row's `requires` leave the compiler any wires?")
print("=" * 100)
cur = None
for path, name, meas, slack, risky, req in detail:
    if path != cur:
        cur = path
        print(f"\n{path}")
    tag = "FLAG" if risky else ("n/a " if meas == '0' else "ok  ")
    print(f"  [{tag}] {name:<22} meas={meas[:34]:<34} slack={slack}")
    if risky:
        print(f"         requires: {req[:110]}")

print()
print("=" * 100)
print(f"  {flagged} of {total} rows show no reserved room.")
print("  KNOWN-GOOD REFERENCE: `mz` (slack 2) -- `hplace` is discharged, not assumed:")
print("      PrimerMz.mz_hplace_at_reserved / dj_mz_qppm_spec_holds_at_reserved")
print("  ⚠ A FLAG IS A PLACE TO LOOK, NOT A VERDICT.  Confirm in Lean before believing either way.")
print("=" * 100)
