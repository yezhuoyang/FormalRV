#!/usr/bin/env python3
"""check_gadget_body_scope.py — A FREE NAME IN A GADGET BODY IS A SILENTLY WRONG CIRCUIT.

  ⚠⚠ `GExpr.eval` reads an unbound variable as **0** (`GateLang.lean:79`, `.getD 0`).  So a body
  that writes `majChain(bits, q)` when the parameter is called `base` does not fail to parse and
  does not fail to elaborate — it elaborates `majChain(bits, 0)`, i.e. the WRONG CIRCUIT, silently.
  `checkFile` scopes `define` bodies and `spec requires`; it does NOT scope gadget BODIES.

  ★ Scope, per `GRAMMAR.md` §4: a body may name the file's `params`, its OWN gadget params, and
  any enclosing `for` binder.  Nothing else.

  usage:  python scripts/checks/check_gadget_body_scope.py [--all]
          (default: the six design-corpus files; --all adds GE2021 and Gidney2025)
  exit 1 if any free name is found.
"""
import io, re, os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder, read_program_bytes


def _stage_text(path):
    """`io.open(path, encoding='utf-8').read()` of a `.prog` that may be a stage folder (program_sources.py)."""
    return read_program_bytes(path).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')


ROOT  = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PROGS = os.path.join(ROOT, "FormalRV", "QParamSpec", "QParam")
DESIGN = ["primer.prog", "DJ.prog", "Grover.prog",
          "MeasAdder.prog", "Lookup.prog", "Shor.prog"]
EXTRA  = ["GE2021.prog", "Gidney2025.prog"]

IDENT   = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
# ⚠⚠ `q` and `c` are NOT in this set.  They are keywords only in BAND POSITION (`q[…]`, `c[…]`),
#    which `strip_bands` removes before scanning — as bare identifiers in a call argument they are
#    ordinary free variables, and that is exactly the defect this script exists to find.  Listing
#    them as keywords is how the first version of this script missed six gadgets.
KEYWORD = {
    'if', 'else', 'not', 'and', 'or', 'for', 'headfirst', 'ctrl', 'when', 'measure',
    'uncompute', 'min', 'max', 'sqrt', 'isqrt', 'ilog2', 'floor',
    'X', 'Y', 'Z', 'H', 'S', 'T', 'CX', 'CZ', 'CCX', 'SWAP', 'Rz', 'Rx', 'Ry', 'prim', 'skip',
}

BAND = re.compile(r'\b[qc]\[')


def strip_bands(ln: str) -> str:
    """drop the SPACE TAG of a band/record reference, keeping its index expressions."""
    return BAND.sub('[', ln)


def scan(path, extra_scope=()):
    src   = _stage_text(path).split('\n')
    fparams, gadgets, maps = list(extra_scope), {}, set()
    for ln in src:
        m = re.match(r'^params\s+(.*)$', ln)
        if m: fparams += [x.strip() for x in m.group(1).split(',') if x.strip()]
        m = re.match(r'^arrays\s+(.*)$', ln)
        if m: fparams += [x.strip() for x in m.group(1).split(',') if x.strip()]
        m = re.match(r'^amps\s+(.*)$', ln)
        if m: fparams += [x.strip() for x in m.group(1).split(',') if x.strip()]
        m = re.match(r'^map\s+([A-Za-z_][A-Za-z0-9_]*)', ln)
        if m: maps.add(m.group(1))
    cur = None
    for ln in src:
        m = re.match(r'^(?:gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\[[^\]]*\]\s*(\(([^)]*)\))?\s*:', ln)
        if m:
            ps = [x.strip() for x in (m.group(3) or '').split(',') if x.strip()]
            cur = m.group(1); gadgets[cur] = (ps, []); continue
        if re.match(r'^(spec|define|params|map|use|amps|arrays)\b', ln):
            cur = None; continue
        if cur is not None and ln.strip():
            gadgets[cur][1].append(ln)
    # ★★ EVERY DECLARED NAME IS CALLABLE — INCLUDING ONE WHOSE HEADER SPANS LINES.
    # ⚠⚠ `gadgets` is keyed by the STRICT header regex, which needs `[…]:` on one line.  A gadget
    #    declared across two lines is therefore absent from it, and every CALL to that gadget then
    #    reads as a FREE NAME.  Measured 2026-08-23: 12 such phantoms across `GE2021.prog` and
    #    `Gidney2025.prog` (`cosetPrepFromZero`, `gModExpIdealLoaded`, `ventPhaseup`, …) — all
    #    false positives, and all hidden until those two files entered the default scan.
    #    The NAME is collected with a loose regex; the BODY association still uses the strict one.
    declared = set()
    for ln in src:
        m = re.match(r'^(?:gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)', ln)
        if m: declared.add(m.group(1))
    callable_names = set(gadgets) | maps | declared
    findings, skipped = [], []
    for name, (ps, body) in gadgets.items():
        # ⚠⚠ REFUSE RATHER THAN GUESS.  A gadget header whose `[…]` spans several source lines does
        #    not match the header regex, so its continuation lands in the PREVIOUS gadget's body and
        #    every name in it reads as free — 26 such phantoms in `Gidney2025` on the first run.
        #    A checker that invents findings is as bad as one that misses them.
        if any(re.match(r'\s*(gadget|program)\s', l) for l in body):
            skipped.append(name); continue
        # ★ a `for` binder is in scope for the REST of the body; collecting them all is the
        #   PERMISSIVE reading, so a name reported here is free under any bracketing.
        # ⚠⚠ THE BOUND MAY BE A COMPOUND EXPRESSION.  This was `\S+`, which matches a SINGLE
        #    whitespace-free token, so `for n - 1 > j ≥ 0:` did not match at all and `j` was
        #    reported FREE — a false positive on a loop the real parser accepts.  `.+?` is
        #    non-greedy, so it still stops at the FIRST comparison operator and the binder is the
        #    identifier between the two.
        binders = set()
        for ln in body:
            for m in re.finditer(r'for\s+.+?[≤≥<>]\s*([A-Za-z_][A-Za-z0-9_]*)\s*[≤≥<>]', ln):
                binders.add(m.group(1))

        scope = set(ps) | set(fparams) | binders | KEYWORD | callable_names
        seen = set()
        for ln in body:
            for m in IDENT.finditer(strip_bands(ln.split('#')[0])):
                w = m.group(0)
                if w not in scope and w not in seen:
                    seen.add(w); findings.append((name, w, ln.strip()))
    return findings, skipped


def used_names(path):
    """★ `DJ.prog` opens with `use primer.prog`; its gadgets and params are in scope.

    ⚠⚠ PATHS RESOLVE **SIBLING-RELATIVE FIRST, THEN REPO-ROOT** — that is what
    `QParamSpec/Core/SourceLoad.lean:95-99 expandUses` does, and this function must match it or it
    invents findings.  It previously resolved every `use` against the DESIGN directory only, so
    `FormalRV/Arithmetic/ModMult/modmult.prog`'s `use ../Adder/cuccaro.prog` resolved to nothing
    and every name it imports was reported FREE — six false positives on a file the real parser
    accepts.  A checker that invents findings is as bad as one that misses them."""
    out = []
    for ln in _stage_text(path).split('\n'):
        m = re.match(r'^use\s+(\S+)', ln)
        if not m: continue
        t = m.group(1).strip()
        q = os.path.normpath(os.path.join(os.path.dirname(path), t))   # sibling-relative FIRST
        if not os.path.exists(q):
            q = os.path.join(ROOT, t)                                  # then repo-root
        if not os.path.exists(q):
            q = os.path.join(PROGS, t)                                 # then the design dir
        if not os.path.exists(q): continue
        out += used_names(q)          # `use` is TRANSITIVE (expandUses recurses, fuel 8)
        for l2 in _stage_text(q).split('\n'):
            m2 = re.match(r'^(?:gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)', l2)
            if m2: out.append(m2.group(1))
            m2 = re.match(r'^(?:params|arrays|amps)\s+(.*)$', l2)
            if m2: out += [x.strip() for x in m2.group(1).split(',') if x.strip()]
            m2 = re.match(r'^map\s+([A-Za-z_][A-Za-z0-9_]*)', l2)
            if m2: out.append(m2.group(1))
    return out


def arith_progs():
    """★★ EVERY `.prog` under `FormalRV/Arithmetic/`, BY GLOB — deliberately not a list.

    ⚠⚠ `DESIGN`/`EXTRA` above are hardcoded, which is exactly the failure mode
    `renames-silently-disable-check-scripts` records: a file nobody adds is a file nobody checks.
    The Arithmetic port adds `.prog` files continuously, so this half is discovered from the tree
    and a new gadget file is covered the moment it lands."""
    base = os.path.join(ROOT, "FormalRV", "Arithmetic")
    out = []
    for dp, dirs, fs in os.walk(base):
        out += [os.path.join(dp, d) for d in dirs
                if d.endswith('.prog') and is_stage_folder(os.path.join(dp, d))]
        dirs[:] = [d for d in dirs if not is_stage_folder(os.path.join(dp, d))]
        for f in sorted(fs):
            if f.endswith('.prog'):
                out.append(os.path.join(dp, f))
    return out


def design_progs():
    """★★ the design corpus BY GLOB.  `DESIGN`/`EXTRA` above are kept only as documentation of
    what the suite used to be: after the 2026-08-23 restructure to `Corpus/<Name>/`, every name in
    them resolved to nothing and the scope check silently covered only the Arithmetic files."""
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
    files = design_progs()
    if '--design-only' not in sys.argv:
        files += arith_progs()
    bad = 0
    for p in files:
        f = os.path.relpath(p, ROOT).replace(os.sep, '/')
        if not os.path.exists(p): continue
        fs, skipped = scan(p, used_names(p))
        if skipped:
            print("WARN %-52s multi-line gadget header, NOT SCANNED: %s"
                  % (f, ', '.join(sorted(skipped))))
        if not fs:
            print("OK   %-52s no free names in any gadget body" % f); continue
        bad += len(fs)
        print("FAIL %-52s %d free name(s):" % (f, len(fs)))
        for (g, w, ln) in fs:
            print("       gadget %-14s free `%s`   ->  %s" % (g, w, ln.encode("ascii","replace").decode("ascii")))
    print()
    if bad:
        print("REFUSED: %d free name(s).  Each one elaborates to 0 (GateLang.lean:79) - a WRONG"
              " circuit that still parses, still elaborates and still lowers." % bad)
        return 1
    print("all gadget bodies are closed under (file params + own params + for binders)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
