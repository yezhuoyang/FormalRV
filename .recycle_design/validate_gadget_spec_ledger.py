#!/usr/bin/env python3
"""
validate_gadget_spec_ledger.py
==============================================================================
Checks GE2021/IdealQFT/GadgetSpecLedger.lean against the repo it indexes.

WHAT THIS SCRIPT IS FOR, AND WHAT IT IS NOT FOR
-----------------------------------------------
The ledger carries two kinds of citation.

  * `bound := true`  -- the name is in the ledger's `boundSpecNames`, a
    `List Lean.Name` built from ``-quotations.  Those are resolved by the LEAN
    ELABORATOR: a name that does not exist is a compile error.  Lean already
    checks these; this script only checks that the FILE:LINE is right.
  * `bound := false` -- the declaration lives in a module the ledger does not
    import (Chain, CertInstances, GadgetAntiVacuity*, ArithSemanticDischarge,
    PinnedSeam, Fold/TwoPass, QROM/CoherentReader, Unlookup/{Value,PhaseStage}).
    Nothing in Lean checks these.  THIS SCRIPT IS THE ONLY CHECK THEY GET.

So: a green run here does NOT mean the cited theorems say what the ledger
claims they say.  It means every cited name exists, in the cited file, at the
cited line, under a namespace consistent with the citation.

EVERY CHECK HAS A NEGATIVE CONTROL, AND EACH CONTROL IS NAMED BY WHAT ITS
FIRING MEANS.  A run in which no control fires is INVALID and is reported as
such.

Run:  python .recycle_design/validate_gadget_spec_ledger.py
"""

from __future__ import annotations

import os
import re
import sys

try:  # Windows consoles default to cp1252; the repo's Lean sources are UTF-8.
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:  # pragma: no cover
    pass

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GE = os.path.join(REPO, "FormalRV", "Shor", "ProgramAdapters", "GE2021")
IQ = os.path.join(GE, "IdealQFT")
LEDGER = os.path.join(IQ, "GadgetSpecLedger.lean")

PASS, FAIL, FIRED = [], [], []


def ok(label: str, cond: bool, detail: str = "") -> bool:
    (PASS if cond else FAIL).append(f"{label}{(' :: ' + detail) if detail else ''}")
    return cond


def control(label_when_fired: str, fired: bool, detail: str = "") -> bool:
    """A negative control.  `label_when_fired` states what it MEANS that the
    control fired -- i.e. what the perturbation broke.  A control that does not
    fire is a FAILURE of the check it guards, not a pass."""
    if fired:
        FIRED.append(f"{label_when_fired}{(' :: ' + detail) if detail else ''}")
    else:
        FAIL.append(f"CONTROL DID NOT FIRE (check is not discriminating): {label_when_fired}")
    return fired


def read(path: str) -> list[str]:
    with open(path, encoding="utf-8") as fh:
        return fh.read().splitlines()


# ---------------------------------------------------------------------------
# 0.  Resolve `File.lean:line` citations to real paths.
# ---------------------------------------------------------------------------

def resolve_site(site: str) -> tuple[str | None, int | None]:
    """`GadgetSpecs.lean:148` -> IdealQFT/GadgetSpecs.lean, 148.
       `Coset/Bodies.lean:203` -> GE2021/Coset/Bodies.lean, 203."""
    m = re.match(r"^([A-Za-z0-9_/]+\.lean):(\d+)$", site)
    if not m:
        return None, None
    rel, line = m.group(1), int(m.group(2))
    for base in (IQ, GE):
        cand = os.path.join(base, *rel.split("/"))
        if os.path.isfile(cand):
            return cand, line
    return None, None


NAMESPACE_OF_FILE: dict[str, str] = {}


def namespace_of(path: str) -> str:
    if path not in NAMESPACE_OF_FILE:
        ns = ""
        for ln in read(path):
            m = re.match(r"^namespace\s+(\S+)", ln)
            if m:
                ns = m.group(1)
                break
        NAMESPACE_OF_FILE[path] = ns
    return NAMESPACE_OF_FILE[path]


DECL_RE = r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*" \
          r"(?:theorem|lemma|def|abbrev|structure|inductive)\s+{}\b"


def decl_at(path: str, line: int, short: str, window: int = 4) -> tuple[bool, bool, bool]:
    """(declared anywhere in file, declared within +/-window of `line`,
        `short` merely mentioned within +/-window)."""
    src = read(path)
    pat = re.compile(DECL_RE.format(re.escape(short)))
    anywhere = any(pat.match(ln) for ln in src)
    lo, hi = max(0, line - 1 - window), min(len(src), line + window)
    near_decl = any(pat.match(ln) for ln in src[lo:hi])
    near_any = any(short in ln for ln in src[lo:hi])
    return anywhere, near_decl, near_any


# ---------------------------------------------------------------------------
# 1.  Parse the ledger's citations.
# ---------------------------------------------------------------------------

led_src = read(LEDGER)
led_txt = "\n".join(led_src)

prefixes: dict[str, str] = {}
for ln in led_src:
    m = re.match(r'^private def (\w+) : String := "([^"]*)"', ln)
    if m:
        prefixes[m.group(1)] = m.group(2)

ok("P0  the ledger declares its namespace-prefix abbreviations",
   len(prefixes) >= 15, f"{len(prefixes)} prefixes")

CIT_PREFIXED = re.compile(r'\b(b?cit)\s+\((\w+)\s*\+\+\s*"([^"]+)"\)\s*"([^"]*)"')
CIT_LITERAL = re.compile(r'\b(b?cit)\s+\("([^"]+)"\)\s*\n?\s*"([^"]*)"')
CIT_BARE = re.compile(r'\b(b?cit)\s+"([^"]*)"\s+"([^"]*)"')

citations: list[tuple[str, str, str, bool]] = []  # (decl, site, kind, bound)
for m in CIT_PREFIXED.finditer(led_txt):
    kind, pre, short, site = m.groups()
    citations.append((prefixes.get(pre, "?") + short, site, "prefixed", kind == "bcit"))
for m in CIT_LITERAL.finditer(led_txt):
    kind, decl, site = m.groups()
    citations.append((decl, site, "literal", kind == "bcit"))
for m in CIT_BARE.finditer(led_txt):
    kind, decl, site = m.groups()
    if decl:
        citations.append((decl, site, "bare", kind == "bcit"))

ok("P1  citations parsed out of the ledger", len(citations) >= 100,
   f"{len(citations)} citations")

# ---------------------------------------------------------------------------
# 2.  C1 -- every citation names a declaration that EXISTS in the cited file,
#     at (or beside) the cited line, under a matching namespace.
# ---------------------------------------------------------------------------

unresolved, bad_decl, bad_line, bad_ns, checked = [], [], [], [], 0
for decl, site, _kind, _bound in citations:
    if not decl:
        continue
    path, line = resolve_site(site)
    if path is None:
        # `GadgetSpecLedger.lean §2a` and `.recycle_design/...` are deliberate
        # non-file-line sites; only unexpected shapes are recorded.
        if ".lean:" in site:
            unresolved.append(f"{decl} @ {site}")
        continue
    checked += 1
    short = decl.rsplit(".", 1)[-1]
    ns_claim = decl.rsplit(".", 1)[0]
    anywhere, near_decl, near_any = decl_at(path, line, short)
    if not anywhere:
        bad_decl.append(f"{short} NOT DECLARED in {os.path.relpath(path, REPO)} (cited {site})")
    elif not (near_decl or near_any):
        bad_line.append(f"{short} declared but NOT AT/NEAR line {line} of "
                        f"{os.path.relpath(path, REPO)}")
    ns_file = namespace_of(path)
    if ns_file and not (ns_claim == ns_file or ns_file.startswith(ns_claim)
                        or ns_claim.startswith(ns_file)):
        bad_ns.append(f"{decl} cited in {os.path.relpath(path, REPO)} whose namespace is {ns_file}")

ok("C1a every cited declaration EXISTS in the cited file", not bad_decl,
   "; ".join(bad_decl[:6]))
ok("C1b every cited declaration is AT OR BESIDE the cited line", not bad_line,
   "; ".join(bad_line[:6]))
ok("C1c every citation's namespace matches the cited file's namespace", not bad_ns,
   "; ".join(bad_ns[:6]))
ok("C1d every `File.lean:line` site resolves to a real file", not unresolved,
   "; ".join(unresolved[:6]))
ok("C1e the citation check actually ran on a substantial set", checked >= 90,
   f"{checked} file-line citations checked")

# --- negative controls for C1 ----------------------------------------------
_probe_path = os.path.join(IQ, "GadgetSpecs.lean")
_a, _nd, _na = decl_at(_probe_path, 148, "MajRel")
control("NC-C1a FIRED => a decl name absent from the cited file IS rejected "
        "(the existence test is not vacuously true)",
        not decl_at(_probe_path, 148, "MajRelXYZ")[0])
control("NC-C1b FIRED => a WRONG line number IS rejected "
        "(the proximity test really uses the line)",
        not (decl_at(_probe_path, 148 + 300, "MajRel")[1]
             or decl_at(_probe_path, 148 + 300, "MajRel")[2]))
control("NC-C1c FIRED => the namespace test distinguishes files "
        "(GadgetSpecs' namespace is not Chain's)",
        namespace_of(_probe_path) != namespace_of(os.path.join(IQ, "Chain.lean")))
ok("C1f the POSITIVE side of the C1 probe holds (MajRel really is at GadgetSpecs.lean:148)",
   _a and (_nd or _na))

# ---------------------------------------------------------------------------
# 3.  C2 -- the two CONTENT-FREE obligations the ledger reports in §6.
#     Checked TEXTUALLY here; checked in the KERNEL by the ledger's own
#     development (see the run log quoted in the module header).
# ---------------------------------------------------------------------------

gs = "\n".join(read(os.path.join(IQ, "GadgetSpecs.lean")))
ci = "\n".join(read(os.path.join(IQ, "CertInstances.lean")))


def body_of(src: str, name: str) -> str:
    m = re.search(r"^def " + re.escape(name) + r"\b([^\n]*)\n?", src, re.M)
    if not m:
        return ""
    return m.group(0)


def proof_of(src: str, name: str) -> str:
    m = re.search(r"^theorem " + re.escape(name) + r"\b(?:.|\n)*?:=\s*\n?([^\n]*)", src, re.M)
    return m.group(1).strip() if m else ""


diag = body_of(gs, "MaskedPhaseFlipsIsDiagonal")
needs = body_of(gs, "MaskedPhaseFlipsNeedsPhaseClause")
needs_full = re.search(r"def MaskedPhaseFlipsNeedsPhaseClause[^\n]*\n?[^\n]*", gs)
needs_txt = needs_full.group(0) if needs_full else ""

ok("C2a  MaskedPhaseFlipsIsDiagonal is literally `g = f`",
   "g = f" in diag, diag.strip())
ok("C2b  MaskedPhaseFlipsNeedsPhaseClause applies it at f, f "
   "(so it unfolds to `forall f, f = f`)",
   "MaskedPhaseFlipsIsDiagonal f f" in needs_txt, needs_txt.strip()[-90:])
ok("C2c  ...and its discharge is `fun _ => rfl` -- no circuit is mentioned",
   proof_of(ci, "maskedPhaseFlips_needsPhaseClause") == "fun _ => rfl",
   proof_of(ci, "maskedPhaseFlips_needsPhaseClause"))

step = body_of(gs, "mulAccStepConst")
uses = re.search(r"def MulAccUsesShiftedConstant[^\n]*\n?[^\n]*", gs)
uses_txt = uses.group(0) if uses else ""
ok("C2d  mulAccStepConst IS the expression `(c * 2 ^ i) % 2 ^ bits`",
   "(c * 2 ^ i) % 2 ^ bits" in step, step.strip())
ok("C2e  MulAccUsesShiftedConstant equates it to that same expression "
   "(so it unfolds to `forall i, X = X`)",
   "mulAccStepConst c bits i = (c * 2 ^ i) % 2 ^ bits" in uses_txt,
   uses_txt.strip()[-90:])
ok("C2f  ...and its discharge is `fun _ => rfl`",
   proof_of(ci, "mulAcc_usesShiftedConstant") == "fun _ => rfl",
   proof_of(ci, "mulAcc_usesShiftedConstant"))

# --- negative controls for C2 ----------------------------------------------
# The point of these: `fun _ => rfl` is NOT a universal solvent in this module.
# Two obligations in the SAME file are content-bearing and are not rfl-closed.
p_inv = proof_of(ci, "mulInPlace_inverseIsNotFree")
p_copy = proof_of(ci, "copyWindow_rulesOutIdentity")
control("NC-C2a FIRED => MulInPlaceInverseIsNotFree, in the same module, is NOT closed by "
        "`fun _ => rfl` -- so C2c/C2f are findings about those two obligations, not about `rfl`",
        p_inv != "" and "rfl" not in p_inv, f"proof begins: {p_inv[:40]!r}")
control("NC-C2b FIRED => copyWindow_rulesOutIdentity is NOT closed by `fun _ => rfl` either",
        p_copy != "" and p_copy.strip() != "fun _ => rfl", f"proof begins: {p_copy[:40]!r}")
control("NC-C2c FIRED => the KNOWN third instance (RelocUsesHighScratch) is still `x >= x`, "
        "so the ledger's class of five is not an artefact of this parser",
        "addBase + n ≥ addBase + n" in body_of(gs, "RelocUsesHighScratch")
        or "addBase + n >= addBase + n" in body_of(gs, "RelocUsesHighScratch"),
        body_of(gs, "RelocUsesHighScratch").strip())

# ---------------------------------------------------------------------------
# 4.  C3 -- coverage: the ledger's class split must agree with GadgetLedger's.
#     (Lean `#guard`s check this too; re-checked here so a broken build still
#      reports the disagreement.)
# ---------------------------------------------------------------------------

gl = "\n".join(read(os.path.join(IQ, "GadgetLedger.lean")))


def lean_string_list(src: str, name: str) -> list[str]:
    m = re.search(r"def " + re.escape(name) + r"\s*:\s*List String\s*:=\s*(\[(?:.|\n)*?\])", src)
    return re.findall(r'"([^"]+)"', m.group(1)) if m else []


gl_unitary = lean_string_list(gl, "unitaryGadgets")
gl_channel = lean_string_list(gl, "channelGadgets")

entries = re.findall(r"def (e_\w+) : GadgetSpecEntry where\s*\n\s*name := \"([^\"]+)\""
                     r"(?:.|\n)*?cls := \.(\w+)", led_txt)
led_names = [n for _, n, _ in entries]
led_unitary = [n for _, n, c in entries if c == "unitary"]
led_cdirect = [n for _, n, c in entries if c == "channelDirect"]
led_cvia = [n for _, n, c in entries if c == "channelViaCallees"]

ok("C3a  the ledger has exactly 33 entries", len(entries) == 33, str(len(entries)))
ok("C3b  no duplicate gadget names", len(set(led_names)) == 33, str(len(set(led_names))))
ok("C3c  the ledger's gadget set IS GadgetLedger's 33",
   set(led_names) == set(gl_unitary) | set(gl_channel),
   f"symmetric difference: {sorted(set(led_names) ^ (set(gl_unitary) | set(gl_channel)))}")
ok("C3d  the ledger's UNITARY set IS GadgetLedger.unitaryGadgets (20)",
   set(led_unitary) == set(gl_unitary) and len(led_unitary) == 20,
   f"{len(led_unitary)} vs {len(gl_unitary)}")
ok("C3e  the ledger's two channel sets partition GadgetLedger.channelGadgets (13 = 6 + 7)",
   set(led_cdirect) | set(led_cvia) == set(gl_channel)
   and not (set(led_cdirect) & set(led_cvia))
   and len(led_cdirect) + len(led_cvia) == 13,
   f"direct {len(led_cdirect)} + viaCallees {len(led_cvia)}")
ok("C3f  exactly 7 gadgets are channels ONLY THROUGH CALLEES "
   "(the seven the 27/6 census mis-filed)",
   len(led_cvia) == 7, str(sorted(led_cvia)))

# --- negative controls for C3 ----------------------------------------------
control("NC-C3a FIRED => moving one gadget to the wrong class IS detected by the set test",
        set(led_unitary + ["hadamards"]) != set(gl_unitary))
control("NC-C3b FIRED => dropping one entry IS detected by the 33-count test",
        len(led_names[:-1]) != 33)
control("NC-C3c FIRED => GadgetLedger's own two lists are DISJOINT, so C3e's partition "
        "test is not satisfied by an overlap",
        not (set(gl_unitary) & set(gl_channel)))

# ---------------------------------------------------------------------------
# 5.  C4 -- the ledger declares ZERO THEOREMS (TIER-0 discipline).
# ---------------------------------------------------------------------------

thm_lines = [f"{i+1}: {ln.strip()}" for i, ln in enumerate(led_src)
             if re.match(r"^\s*(theorem|lemma|example)\b", ln)]
ok("C4a  the ledger declares NO theorem, lemma or example", not thm_lines,
   "; ".join(thm_lines[:4]))
ok("C4b  the ledger DOES declare defs/structures (it is not empty)",
   len(re.findall(r"^\s*(?:private\s+|noncomputable\s+)*(?:def|structure|inductive)\s",
                  led_txt, re.M)) >= 40,
   str(len(re.findall(r"^\s*(?:private\s+|noncomputable\s+)*(?:def|structure|inductive)\s",
                      led_txt, re.M))))
control("NC-C4 FIRED => the theorem detector really matches a theorem line "
        "(so C4a is not passing because the regex never matches)",
        bool(re.match(r"^\s*(theorem|lemma|example)\b", "theorem foo : True := trivial")))

# ---------------------------------------------------------------------------
# 6.  C5 -- the ledger is HONEST about what is unbound.
# ---------------------------------------------------------------------------

n_bound = sum(1 for _d, _s, _k, b in citations if b)
n_unbound = sum(1 for d, _s, _k, b in citations if not b and d)
ok("C5a  the ledger contains BOTH bound and unbound citations "
   "(so the `bound` flag carries information)",
   n_bound > 0 and n_unbound > 0, f"bound {n_bound}, unbound {n_unbound}")

STALE_MODULES = ("CertInstances.", "Chain.", "GadgetAntiVacuityArith.",
                 "GadgetAntiVacuityChannel.", "ArithSemanticDischarge.", "PinnedSeam.",
                 "GE2021FoldTwoPass.", "GE2021QROMCoherentReader.",
                 "GE2021UnlookupValue.", "GE2021UnlookupPhaseStage.",
                 "GE2021LookupAddChain.")
mislabelled = [d for d, _s, _k, b in citations
               if b and any(m in d for m in STALE_MODULES)]
ok("C5b  no citation into a NON-IMPORTED module is flagged `bound`",
   not mislabelled, "; ".join(mislabelled[:6]))
control("NC-C5 FIRED => the mislabelling detector really matches a non-imported module name",
        any(m in "FormalRV.x.CertInstances.foo" for m in STALE_MODULES))

# ---------------------------------------------------------------------------
# report
# ---------------------------------------------------------------------------

print("=" * 78)
print("validate_gadget_spec_ledger.py")
print("=" * 78)
for p in PASS:
    print("  PASS    ", p)
print()
for f in FIRED:
    print("  CONTROL ", f)
print()
for f in FAIL:
    print("  FAIL    ", f)
print()
print(f"  {len(PASS)} checks passed, {len(FIRED)} negative controls fired, {len(FAIL)} failures")
if not FIRED:
    print("  ⚠ NO CONTROL FIRED -- this run is INVALID.")
    sys.exit(2)
sys.exit(1 if FAIL else 0)
