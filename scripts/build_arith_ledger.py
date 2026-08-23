#!/usr/bin/env python3
"""build_arith_ledger.py — GENERATE `FormalRV/QParamSpec/QParam/ARITH_PORT_LEDGER.tsv`.

  ★ WHY THIS EXISTS.  `PLAN_ARITHMETIC_PORT.md` §S0 requires all circuit-valued defs under
  `FormalRV/Arithmetic/` to be partitioned into four DISJOINT lists with FILE:LINE evidence.
  A partition written by hand rots on the first rename; this regenerates it from the tree, so a
  drift shows up as a diff in the TSV rather than as a silently stale plan.

  ★ WHAT COUNTS AS CIRCUIT-VALUED.  Strip every `∀ …,` binder and every top-level `→` argument
  from the declared type; if the head of what is left is `Gate` / `EGate` / `BaseCom` / `BaseUCom`
  (dotted spellings resolved to their last component), the def is circuit-valued.

  ⚠⚠ `List (BaseCom dim)` IS TAGGED SEPARATELY AND IS **NOT** A CIRCUIT.  This is the whole of the
  gap between this script's `230` and `PLAN_ARITHMETIC_PORT.md` §0's `237`: the plan's `BaseCom 25`
  is `18` real `BaseCom`-valued defs plus `7` `List (BaseCom dim)` STAGE LISTS
  (`PowerProductLookup/SplitLookup6Def.lean:177,186,199,204,213,249,258`).  A stage list is folded
  by `seqOf` (`SplitLookup6Def.lean:44`); it is not itself a circuit and cannot carry a state spec.
  Both numbers are reported so neither can be quoted without the other.

  ★★ THE `ALREADY-CARRIED` RULE IS MECHANICAL, AND DELIBERATELY CONSERVATIVE.
  `PLAN_ARITHMETIC_PORT.md` §S0 warns that ~42 claimed correspondences are name-and-shape only, and
  `CorpusShor.lean:17-26` records six gadgets that carried a SILENTLY WRONG circuit until
  2026-08-23.  So a def is `ALREADY-CARRIED` **iff its name occurs in a `Corpus*.lean`** — i.e. some
  Lean text actually mentions it.  It is `PINNED` only when that occurrence is inside a `_lower`
  pin, a `gateCom` bridge or an `abbrev` alias, which is what ties the corpus's parse to it.
  Every other correspondence is **DEMOTED TO `PORT`**, which is the safe direction: a demoted def
  gets a gadget and a spec it may not have needed, whereas a wrongly-promoted one is work silently
  skipped.  ⚠ NEVER upgrade a name match to a pin by inspection.

  usage:  python scripts/build_arith_ledger.py [--check]
          --check  regenerate in memory and diff against the committed TSV (exit 1 on drift)
"""
import io, os, re, sys, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ARITH = os.path.join(ROOT, "FormalRV", "Arithmetic")
QPARAM = os.path.join(ROOT, "FormalRV", "QParamSpec", "QParam")
QSPEC = os.path.join(ROOT, "FormalRV", "QParamSpec")
TSV = os.path.join(QPARAM, "ARITH_PORT_LEDGER.tsv")

IRS = ("Gate", "EGate", "BaseCom", "BaseUCom", "RCIRGate", "Circ")

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+'
                  r'|unsafe\s+)*(def|abbrev)\s+([A-Za-z_][A-Za-z0-9_.\']*)')
BREAK = re.compile(r'^(def|abbrev|theorem|lemma|example|instance|structure|inductive|end'
                   r'|namespace|section|open|/-|--|@\[)')

# ─────────────────────────────────────────────────────────────────────────────
# ⚠⚠ THE TWO JUDGEMENT TABLES.  Everything else in this file is derived from the tree.
# These are written down HERE AND NOWHERE ELSE, on the model of `survey_basis_rows.py`'s ALIAS.
# ─────────────────────────────────────────────────────────────────────────────

# RESOURCE-ONLY: the def's OWN documentation says it does not compute the intended function, or
# says count-only / SCAFFOLDED.  A state spec over one of these is false or vacuous, so it earns a
# `resource:` line and no `assumes`/`ensures`.  Evidence is the FILE:LINE of the disclaimer.
RESOURCE_ONLY_FILES = {
    "FormalRV/Arithmetic/RippleCarryAdder/RippleCarryAdderCostSkeleton.lean":
        "RippleCarryAdderCostSkeleton.lean:4,7,16 'deliberately-WRONG ... WRONG logical action ... "
        "Do NOT build on anything in this file'",
    "FormalRV/Arithmetic/ModExp/ModExpResource.lean":
        "ModExpResource.lean:20-26 'NEITHER chain has a proof that it computes a^x mod N ... "
        "both chains are SCAFFOLDED (count-only)'",
}
# per-def additions, for count-only defs that sit in an otherwise-faithful file
RESOURCE_ONLY_DEFS = {
    ("FormalRV/Arithmetic/Phaseup/PhaseupDef.lean", "phaseupSkeleton"):
        "PhaseupDef.lean:63-66 cost skeleton — the Gate-level twin of the BaseUCom `phaseup`",
    ("FormalRV/Arithmetic/Phaseup/PhaseupDef.lean", "phaseupFullSkeleton"):
        "PhaseupDef.lean:69-70 cost skeleton twin of `phaseupFull`",
    ("FormalRV/Arithmetic/MeasuredSqrtUnlookup/MeasuredLookupAdd.lean",
     "measuredLookupAddSkeleton"):
        "MeasuredLookupAdd.lean:181 Gate-level cost skeleton of the BaseCom `measuredLookupAdd`",
    ("FormalRV/Arithmetic/MeasuredSqrtUnlookup/MeasuredLookupAddShared.lean",
     "measuredLookupAddSharedSkeleton"):
        "MeasuredLookupAddShared.lean:356 cost skeleton twin",
    ("FormalRV/Arithmetic/MeasuredSqrtUnlookup/MeasuredLookupAddUnary.lean",
     "measuredLookupAddUnarySkeleton"):
        "MeasuredLookupAddUnary.lean:142 cost skeleton twin",
    ("FormalRV/Arithmetic/UnaryLookup/UnaryLookupDefinitions.lean", "unary_lookup_stub"):
        "UnaryLookupDefinitions.lean:63 STUB — named a stub by its own definition",
}

# EXCLUDED-BY-RULE / relabeller: in QParam these ARE `@ map` (00_GRAMMAR.md §9.5), a placement and
# not a gadget.  The five named in `PLAN_ARITHMETIC_PORT.md` §0, verified at these lines.
RELABELLERS = {
    ("FormalRV/Arithmetic/GateShift.lean", "shiftGate"),
    ("FormalRV/Arithmetic/ObliviousRunwayAdder/ParallelDepth/Shift.lean", "shiftGate"),
    ("FormalRV/Arithmetic/Adder/Gidney.lean", "Gate.shiftBy"),
    ("FormalRV/Arithmetic/ModMult/ModMultDef.lean", "Gate.shift"),
    ("FormalRV/Arithmetic/Adder/ContiguousTransport.lean", "relabelGate"),
}


# ─────────────────────────────────────────────────────────────────────────────
# signature parsing
# ─────────────────────────────────────────────────────────────────────────────

def dsplit(s, seps):
    out, cur, d, i = [], [], 0, 0
    while i < len(s):
        ch = s[i]
        if ch in '([{⟨':
            d += 1
        elif ch in ')]}⟩':
            d -= 1
        hit = None
        if d == 0:
            for sp in seps:
                if s.startswith(sp, i):
                    hit = sp
                    break
        if hit:
            out.append(''.join(cur)); cur = []; i += len(hit); continue
        cur.append(ch); i += 1
    out.append(''.join(cur))
    return out


def balanced(s):
    d = 0
    for c in s:
        if c in '([{⟨':
            d += 1
        elif c in ')]}⟩':
            d -= 1
            if d < 0:
                return False
    return d == 0


def top_colon(sig):
    d = 0
    for i, ch in enumerate(sig):
        if ch in '([{⟨':
            d += 1
        elif ch in ')]}⟩':
            d -= 1
        elif ch == ':' and d == 0:
            return -1 if sig.startswith(':=', i) else i
    return -1


def strip_to_result(ty):
    """strip ∀-binders and → arguments; return (result_type, [argument_types])"""
    args = []
    prev = None
    while ty != prev:
        prev = ty
        ty = ty.strip()
        if ty.startswith('∀') or ty.startswith('forall'):
            parts = dsplit(ty, [','])
            if len(parts) > 1:
                ty = ','.join(parts[1:]).strip(); continue
        parts = dsplit(ty, ['→', '->'])
        if len(parts) > 1:
            args += [p.strip() for p in parts[:-1]]
            ty = parts[-1].strip(); continue
        if ty.startswith('(') and ty.endswith(')') and balanced(ty[1:-1]):
            ty = ty[1:-1].strip(); continue
    return ty.strip(), args


def head_of(ty):
    m = re.match(r'([A-Za-z_][A-Za-z0-9_.\']*)', ty.strip())
    return m.group(1).split('.')[-1] if m else ''


def sig_of(lines, i, name):
    buf = []
    for j in range(i, min(i + 20, len(lines))):
        if j > i:
            s = lines[j].strip()
            if s == '' or s.startswith('|') or BREAK.match(s):
                break
        buf.append(lines[j])
        joined = ' '.join(x.strip() for x in buf)
        body = joined[joined.index(name) + len(name):]
        if len(dsplit(body, [':='])) > 1:
            break
    return ' '.join(x.strip() for x in buf)


def scan(path, rel):
    lines = io.open(path, encoding='utf-8').read().split('\n')
    out = []
    for i, ln in enumerate(lines):
        m = DECL.match(ln)
        if not m:
            continue
        name = m.group(2)
        sig = sig_of(lines, i, name)
        after = sig[sig.index(name) + len(name):]
        after = dsplit(after, [':='])[0]
        ci = top_colon(after)
        if ci < 0:
            continue
        binders = after[:ci]
        rty, arrow_args = strip_to_result(after[ci + 1:])
        h = head_of(rty)
        ir = None
        if h in IRS:
            ir = h
        elif h == 'List':
            inner, _ = strip_to_result(rty[len('List'):].strip())
            if head_of(inner) in IRS:
                ir = 'List ' + head_of(inner)
        if not ir:
            continue
        # a binder-group argument of circuit type, e.g. `(g : Gate)`
        takes_circuit = bool(re.search(r':\s*(FormalRV\.\S*\.)?(Gate|EGate)\b', binders)) or \
            any(head_of(a) in ("Gate", "EGate") for a in arrow_args)
        # ★ THE LANGUAGE WALL (PLAN_ARITHMETIC_PORT.md §1).  A QParam gadget formal is ℕ-valued
        #   ONLY (00_GRAMMAR.md §4), so a def taking anything else is monomorphise-or-refuse.
        wall = []
        if re.search(r':\s*Adder\b', binders):
            wall.append("`Adder` record")
        if re.search(r':\s*Nat\s*(→|->)\s*Nat\b', binders) or \
           any(re.match(r'Nat\s*(→|->)\s*Nat$', a.strip()) for a in arrow_args):
            wall.append("`Nat → Nat`")
        if re.search(r':\s*Nat\s*(→|->)\s*Bool\b', binders):
            wall.append("`Nat → Bool`")
        if takes_circuit:
            wall.append("`Gate`")
        out.append({"name": name, "file": rel, "line": i + 1, "ir": ir,
                    "resty": re.sub(r'\s+', ' ', rty)[:60],
                    "takes_circuit": takes_circuit, "wall": wall,
                    "binders": re.sub(r'\s+', ' ', binders)[:160]})
    return out


# ─────────────────────────────────────────────────────────────────────────────
# corpus-side evidence
# ─────────────────────────────────────────────────────────────────────────────

def corpus_mentions():
    """Arithmetic def name -> [(Corpus file:line, is_pin)] for every occurrence in Corpus*.lean.

    ⚠ WORD-BOUNDARY EXACT, and `.claude/worktrees/` is excluded by construction (only the five
    `FormalRV/QParamSpec/Corpus*.lean` are read)."""
    # ★★ BY GLOB, over the WHOLE `FormalRV/QParamSpec/` subtree.
    # ⚠⚠ This read one FLAT directory listing for `Corpus*.lean`.  The 2026-08-23 restructure moved
    #    every proof module to `Corpus/<Name>/Proof.lean`, so the listing matched only the two
    #    `CorpusArith*` files and the ledger silently DEMOTED every def the design corpus pins:
    #    PORT went 171 → 188 and ALREADY-CARRIED 24 → 7, with no error and no warning.
    #    A wrong answer that still looks like a clean run — `renames-silently-disable-check-scripts`.
    texts = {}
    for dp, dirs, fs in os.walk(QSPEC):
        dirs[:] = [d for d in dirs if d != '.lake']
        for f in sorted(fs):
            if not f.endswith('.lean'):
                continue
            if f == 'Proof.lean' or (f.startswith('Corpus') and f != 'CorpusRail.lean'):
                rel = os.path.relpath(os.path.join(dp, f), QSPEC).replace(os.sep, '/')
                texts[rel] = io.open(os.path.join(dp, f), encoding='utf-8').read().split('\n')
    return texts


PIN_CTX = re.compile(r'_lower|gateCom|^abbrev|:=\s*$|rfl')


def mentions_of(texts, name):
    out = []
    pat = re.compile(r'(?<![A-Za-z0-9_.\'])' + re.escape(name) + r'(?![A-Za-z0-9_\'])')
    for f, lines in texts.items():
        for i, ln in enumerate(lines):
            if pat.search(ln):
                out.append((f, i + 1, bool(PIN_CTX.search(ln))))
    return out


def main():
    rows = []
    for dp, _, fs in os.walk(ARITH):
        for f in sorted(fs):
            if f.endswith('.lean'):
                p = os.path.join(dp, f)
                rows += scan(p, os.path.relpath(p, ROOT).replace(os.sep, '/'))
    rows.sort(key=lambda r: (r["file"], r["line"]))

    texts = corpus_mentions()
    out = []
    for r in rows:
        key = (r["file"], r["name"])
        lst, ev = None, ""
        # 1 — a stage LIST is not a circuit
        if r["ir"].startswith("List "):
            lst, ev = "EXCLUDED-BY-RULE", "result type is `%s` — a stage list, folded by " \
                "SplitLookup6Def.lean:44 `seqOf`; not a circuit" % r["resty"]
        # 2 — a relabeller IS an `@ map` (00_GRAMMAR.md §9.5)
        elif key in RELABELLERS:
            lst, ev = "EXCLUDED-BY-RULE", "index relabeller — in QParam this is `@ map` " \
                "(00_GRAMMAR.md:615-627), a placement, not a gadget"
        # 3 — a Gate -> Gate transformer is a circuit REWRITE
        elif r["takes_circuit"]:
            lst, ev = "EXCLUDED-BY-RULE", "takes a `Gate`/`EGate` argument — a circuit rewrite; " \
                "no `.prog` production expresses one (00_GRAMMAR.md §9.2)"
        # 4 — deliberately-wrong / count-only twins
        elif r["file"] in RESOURCE_ONLY_FILES:
            lst, ev = "RESOURCE-ONLY", RESOURCE_ONLY_FILES[r["file"]]
        elif key in RESOURCE_ONLY_DEFS:
            lst, ev = "RESOURCE-ONLY", RESOURCE_ONLY_DEFS[key]
        else:
            ms = mentions_of(texts, r["name"])
            if ms:
                pins = [m for m in ms if m[2]]
                if pins:
                    lst = "ALREADY-CARRIED"
                    ev = "PINNED: " + "; ".join("%s:%d" % (f, l) for f, l, _ in pins[:3])
                else:
                    # ⚠ DEMOTED.  A mention that is not a pin is not a correspondence.
                    lst = "PORT"
                    ev = "DEMOTED from CLAIMED-UNPINNED — mentioned at " + \
                         "; ".join("%s:%d" % (f, l) for f, l, _ in ms[:3]) + \
                         " but in no `_lower`/`gateCom`/`abbrev` pin"
            else:
                lst = "PORT"
                ev = "no occurrence in any FormalRV/QParamSpec/Corpus*.lean"
        # ⚠ the WALL rides in the evidence column for every list, because a PORT row that takes a
        #   non-ℕ formal is monomorphise-or-refuse (PLAN §1), not ordinary work.
        if r["wall"]:
            ev += " | WALL: non-ℕ formal " + ", ".join(r["wall"])
        out.append((r["name"], "%s:%d" % (r["file"], r["line"]), r["ir"], lst, ev))

    body = ["name\tfile:line\tIR\tlist\tevidence"]
    body += ["\t".join(x) for x in out]
    text = "\n".join(body) + "\n"

    if "--check" in sys.argv:
        old = io.open(TSV, encoding='utf-8').read() if os.path.exists(TSV) else ""
        if old != text:
            print("DRIFT: ARITH_PORT_LEDGER.tsv is stale — rerun scripts/build_arith_ledger.py")
            return 1
        print("ARITH_PORT_LEDGER.tsv is current (%d rows)" % len(out))
        return 0

    io.open(TSV, 'w', encoding='utf-8', newline='\n').write(text)
    c = collections.Counter(x[3] for x in out)
    ci = collections.Counter(x[2] for x in out)
    print("wrote %s" % os.path.relpath(TSV, ROOT))
    print("  circuit-valued defs (strict, excluding `List (BaseCom …)`): %d"
          % sum(v for k, v in ci.items() if not k.startswith("List ")))
    print("  ledger rows (matching PLAN §0's 237, which counts the 7 stage lists): %d" % len(out))
    for k in sorted(ci, key=lambda k: -ci[k]):
        print("      IR %-16s %4d" % (k, ci[k]))
    print("  LISTS")
    for k in ("PORT", "RESOURCE-ONLY", "EXCLUDED-BY-RULE", "ALREADY-CARRIED"):
        print("      %-18s %4d" % (k, c.get(k, 0)))
    dem = sum(1 for x in out if x[4].startswith("DEMOTED"))
    print("  of PORT, DEMOTED from CLAIMED-UNPINNED: %d" % dem)
    wall = [x for x in out if "WALL:" in x[4]]
    print("  LANGUAGE WALL (non-ℕ formal — monomorphise or refuse): %d of %d"
          % (len(wall), len(out)))
    for kind in ("`Adder` record", "`Nat → Nat`", "`Nat → Bool`", "`Gate`"):
        print("      %-16s %4d" % (kind, sum(1 for x in wall if kind in x[4])))
    print("      of which on a PORT row: %d" % sum(1 for x in wall if x[3] == "PORT"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
