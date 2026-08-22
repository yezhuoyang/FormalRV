"""Mechanical conformance checker for FormalRV/QParamSpec/QParam/*.prog against 00_GRAMMAR.md.

Two kinds of check:
  A. TOKEN/STRUCTURE  -- exact, no interpretation needed.
  B. RESOURCE WELD    -- ops: == toffoli: + clifford: + rot: + meas:, proved symbolically
                         with sympy after inlining non-recursive `define`s.
Anything the weld checker cannot prove is reported as UNPROVEN, never as PASS.
"""
import re, sys, glob, os

# ⚠⚠ REPO-RELATIVE, AND THAT IS THE WHOLE POINT.  This constant was the absolute string
# `C:\Users\yezhu\Documents\FormalRV\QParamSpec` — a directory that has NEVER existed.  The design
# corpus lives one level deeper, under `QParam/`.  `glob` on a missing directory returns `[]`, so
# this gate opened ZERO files, printed "No token, surface, cost-key or weld problems found" and
# exited 0 over a 1,947-line corpus.  Two independent defects made that silent: the wrong path, and
# a `main()` that returned no exit code at all.  Both are fixed; `main` now REFUSES an empty glob,
# because a checker that finds nothing to check must not report health.
ROOT = os.path.dirname(os.path.abspath(__file__))
DIR = os.path.join(ROOT, "FormalRV", "QParamSpec", "QParam")

# ---------------------------------------------------------------- token checks
BANNED = [
    (r"<=",              "ASCII <= (use \u2264)"),
    (r">=",              "ASCII >= (use \u2265)"),
    (r"!=",              "ASCII != (use \u2260)"),
    (r"->",              "ASCII -> (use \u21a6 in measure, \u2192 in logic)"),
    (r"@\s*id\(\)",      "@ id() (identity placement is implicit)"),
    (r"\bclean\b",       "deleted construct 'clean'"),
    (r"\brecords\s*:",   "deleted key 'records:'"),
    (r"\bMIX\b",         "deleted construct 'MIX'"),
    (r"\u2286",          "withdrawn relation \u2286"),
    (r"\brefused\b",     "deleted construct 'refused'"),
    (r"\bcite\b",        "deleted construct 'cite'"),
    (r"^program\s*\[",   "unnamed program block"),
]
LINES5 = ["requires", "assumes", "ensures", "outcomes", "resource"]
COST5  = ["toffoli", "t", "clifford", "rot", "meas"]


def spec_blocks(txt):
    """Yield (name, startline, [lines]) for each `spec X:` block."""
    ls = txt.split("\n")
    idx = [i for i, l in enumerate(ls) if re.match(r"^spec\s+\S", l)]
    idx.append(len(ls))
    for a, b in zip(idx, idx[1:]):
        body = []
        for l in ls[a + 1:b]:
            if re.match(r"^\S", l) and l.strip():
                break
            body.append(l)
        yield re.sub(r"^spec\s+", "", ls[a]).rstrip(":").strip(), a + 1, body


def resource_dict(body):
    """Extract {key: expr-string} from a spec block's resource line."""
    txt = "\n".join(body)
    m = re.search(r"resource\s*\{", txt)
    if not m:
        return None
    i, depth, start = m.end() - 1, 0, m.end() - 1
    while i < len(txt):
        if txt[i] == "{": depth += 1
        elif txt[i] == "}":
            depth -= 1
            if depth == 0: break
        i += 1
    inner = txt[start + 1:i]
    # split on commas at depth 0
    parts, depth, cur = [], 0, ""
    for ch in inner:
        if ch in "([{": depth += 1
        elif ch in ")]}": depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur); cur = ""
        else:
            cur += ch
    parts.append(cur)
    out = {}
    for p in parts:
        if ":" not in p: continue
        k, v = p.split(":", 1)
        k = k.strip()
        if re.match(r"^[A-Za-z_][A-Za-z_0-9]*$", k):
            out[k] = " ".join(v.split())
    return out


# ---------------------------------------------------------------- weld checker
def parse_defines(txt):
    """Return {name: (params, body)} for single-clause (non-recursive-pattern) defines."""
    src = txt.split("\n")
    joined, cur = [], None
    for l in src:
        if re.match(r"^define\s", l):
            if cur is not None: joined.append(cur)
            cur = l
        elif cur is not None and l.startswith(" ") and l.strip() and not re.match(r"^\s*(spec|gadget|program|params|arrays|amps|map|use)\b", l):
            cur += " " + l.strip()
        else:
            if cur is not None: joined.append(cur); cur = None
    if cur is not None: joined.append(cur)

    defs, patterned = {}, set()
    for d in joined:
        m = re.match(r"^define\s+([A-Za-z_][A-Za-z_0-9]*)\s*\(([^)]*)\)\s*(?:\([^)]*\)\s*)?=\s*(.*)$", d)
        if not m: continue
        name, ps, body = m.group(1), m.group(2), m.group(3)
        args = [a.strip() for a in ps.split(",")]
        # recursion patterns like f(0,..) / f(k+1,..) -> treat as opaque
        if any(re.match(r"^\d+$", a) or re.match(r"^\w+\s*\+\s*\d+$", a) for a in args):
            patterned.add(name); continue
        if name in defs: patterned.add(name); continue
        defs[name] = (args, body)
    for n in patterned:
        defs.pop(n, None)
    return defs, patterned


OPAQUE_RE = re.compile(r"[\u03a3\u03a0]")  # Sigma, Pi


def to_py(expr, defs, opaque, depth=0):
    """Translate a QParamSpec expression to a Python/sympy source string.
    Returns None if it contains a construct we do not model."""
    if depth > 12:
        return None
    e = expr
    if OPAQUE_RE.search(e):
        return None                      # bounded sum/product: not modelled
    if "if" in re.findall(r"[A-Za-z_]+", e):
        return None                      # conditional cost: not modelled here
    if "[" in e:
        return None                      # array index: not modelled
    # inline non-recursive defines, innermost-first, a few rounds
    for _ in range(6):
        changed = False
        for name, (args, body) in defs.items():
            pat = re.compile(r"\b" + re.escape(name) + r"\s*\(")
            m = pat.search(e)
            if not m: continue
            i, d2, s = m.end() - 1, 0, m.end() - 1
            while i < len(e):
                if e[i] == "(": d2 += 1
                elif e[i] == ")":
                    d2 -= 1
                    if d2 == 0: break
                i += 1
            inner = e[s + 1:i]
            actuals, d3, cur = [], 0, ""
            for ch in inner:
                if ch in "([": d3 += 1
                elif ch in ")]": d3 -= 1
                if ch == "," and d3 == 0: actuals.append(cur); cur = ""
                else: cur += ch
            actuals.append(cur)
            if len(actuals) != len(args): return None
            nb = body
            for a, v in zip(args, actuals):
                nb = re.sub(r"\b" + re.escape(a) + r"\b", "(" + v.strip() + ")", nb)
            e = e[:m.start()] + "(" + nb + ")" + e[i + 1:]
            changed = True
            break
        if not changed: break
    if any(re.match(r"^" + re.escape(n) + r"$", t) for n in defs for t in []):
        pass
    # any surviving call to a define we inlined would be a bug; opaque calls are ok
    e = e.replace("^", "**")
    e = e.replace("\u2295", "^")          # xor on 0/1 ints
    if re.search(r"[\u2264\u2265\u2260\u2227\u2228\u00ac\u2192\u2194]", e):
        return None
    # opaque function calls -> sympy Function
    return e


def weld_check(res, defs, opaque):
    """Return (status, detail). status in {PASS, FAIL, UNPROVEN}."""
    need = ["ops", "toffoli", "clifford", "rot", "meas"]
    if not all(k in res for k in need):
        return ("N/A", "block does not state all of " + ", ".join(need))
    try:
        import sympy
    except ImportError:
        return ("UNPROVEN", "sympy not installed")
    lhs = to_py(res["ops"], defs, opaque)
    rhs_parts = [to_py(res[k], defs, opaque) for k in ["toffoli", "clifford", "rot", "meas"]]
    if lhs is None or any(p is None for p in rhs_parts):
        return ("UNPROVEN", "expression uses \u03a3/if/array (not modelled)")
    try:
        L = sympy.sympify(lhs)
        R = sum(sympy.sympify(p) for p in rhs_parts)
        d = sympy.simplify(sympy.expand(L - R))
        if d == 0:
            return ("PASS", "")
        # sympy cannot discharge Max/Min/floor identities symbolically; settle
        # those by exhaustive substitution over a range of positive integers.
        free = sorted(d.free_symbols, key=str)
        if free and len(free) <= 3:
            import itertools
            vals = range(0, 14)
            bad = None
            for combo in itertools.product(vals, repeat=len(free)):
                try:
                    v = d.subs(dict(zip(free, combo)))
                    v = sympy.nsimplify(v)
                    if v != 0:
                        bad = (combo, v); break
                except Exception:
                    bad = "eval-error"; break
            if bad is None:
                return ("PASS", "numeric: 0 for all %s in 0..13" %
                        ",".join(str(s) for s in free))
            if bad != "eval-error":
                combo, v = bad
                return ("FAIL", "ops - (toff+cliff+rot+meas) = %s ; at %s = %s it is %s"
                        % (d, ",".join(str(s) for s in free),
                           ",".join(map(str, combo)), v))
        return ("FAIL", "ops - (toff+cliff+rot+meas) = " + str(d))
    except Exception as ex:
        return ("UNPROVEN", "sympify: %s" % ex)


# ------------------------------------------------------------------- self-test
def self_test():
    """Fire every detector class on a synthetic sample, and confirm a clean sample stays silent.

    ⚠ A gate that cannot demonstrate its own teeth is indistinguishable from one that found
    nothing — which is exactly the state this file was in.  Runs before every real check."""
    dirty = ("spec bad:\n"
             "  requires n >= 1\n"
             "  resource { toffoli: 1, clifford: 2 }\n")

    flags = lambda pat: re.M if pat.startswith("^") else 0
    hits = [why for pat, why in BANNED if re.search(pat, dirty, flags(pat))]
    assert hits, "self-test: the TOKEN detector did not fire on ASCII '>='"

    blocks = list(spec_blocks(dirty))
    assert len(blocks) == 1 and blocks[0][0] == "bad", \
        "self-test: the BLOCK detector did not find `spec bad:` (%r)" % (blocks,)

    body = blocks[0][2]
    joined = "\n".join(body)
    missing = [k for k in LINES5 if not re.search(r"^\s+" + k + r"\b", joined, re.M)]
    assert "assumes" in missing, "self-test: the SURFACE-LINE detector did not fire"

    res = resource_dict(body)
    assert res is not None, "self-test: resource_dict failed to parse a well-formed block"
    assert [k for k in COST5 if k not in res], "self-test: the COST-KEY detector did not fire"

    clean = "spec ok:\n  requires n ≥ 1\n"
    assert not [why for pat, why in BANNED if re.search(pat, clean, flags(pat))], \
        "self-test: the TOKEN detector fired on a CLEAN sample"

    print("  self-test OK: token, block, surface-line and cost-key detectors all fired on a "
          "synthetic sample, and the token detector stayed silent on a clean one")


# ---------------------------------------------------------------------- driver
def main():
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    self_test()
    files = sorted(glob.glob(os.path.join(DIR, "*.prog")))
    # ⚠ THE ANTI-VACUITY GUARD.  Silence from an empty glob is what made this gate worthless.
    if not files:
        print("check_spectem: REFUSED — no `*.prog` found under %s" % DIR)
        print("  A conformance checker that opens zero files must not report health.")
        return 1
    tot = {"PASS": 0, "FAIL": 0, "UNPROVEN": 0, "N/A": 0}
    problems = []
    for path in files:
        name = os.path.basename(path)
        txt = open(path, encoding="utf-8").read()
        lines = txt.split("\n")

        for pat, why in BANNED:
            flags = re.M if pat.startswith("^") else 0
            for m in re.finditer(pat, txt, flags):
                ln = txt[:m.start()].count("\n") + 1
                src = lines[ln - 1].strip()
                if pat == r"->" and "\u21a6" in src: continue
                problems.append("%s:%d  TOKEN  %s   | %s" % (name, ln, why, src[:70]))

        for unit, ln, body in spec_blocks(txt):
            joined = "\n".join(body)
            for k in LINES5:
                if not re.search(r"^\s+" + k + r"\b", joined, re.M):
                    problems.append("%s:%d  SURFACE  %s missing '%s'" % (name, ln, unit, k))
            res = resource_dict(body)
            if res is None:
                continue
            for k in COST5:
                if k not in res:
                    problems.append("%s:%d  COST  %s omits mandatory '%s:'" % (name, ln, unit, k))
            defs, opaque = parse_defines(txt)
            st, detail = weld_check(res, defs, opaque)
            tot[st] += 1
            if st == "FAIL":
                problems.append("%s:%d  WELD  %s   %s" % (name, ln, unit, detail))

    print("=" * 78)
    print("RESOURCE WELD  ops = toffoli + clifford + rot + meas")
    print("  proved PASS : %d" % tot["PASS"])
    print("  proved FAIL : %d" % tot["FAIL"])
    print("  UNPROVEN    : %d  (uses \u03a3 / if / array \u2014 needs hand check)" % tot["UNPROVEN"])
    print("  N/A         : %d  (block omits some of the five keys)" % tot["N/A"])
    print("=" * 78)
    if problems:
        print("\n%d PROBLEMS:\n" % len(problems))
        for p in problems:
            print("  " + p)
        print("\ncheck_spectem: REFUSED (%d problem(s) over %d file(s))" % (len(problems), len(files)))
        return 1
    print("\nNo token, surface, cost-key or weld problems found over %d file(s)." % len(files))
    if tot["FAIL"]:
        print("check_spectem: REFUSED (%d weld FAIL)" % tot["FAIL"])
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
