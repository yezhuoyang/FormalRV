"""Category 7: who still references each legacy / probe / failed-attempt item.
References are searched by token in: Lean (raw text, so comments count and are reported separately from code),
scripts, OCaml (compiler/lib, bin, test, dune files), ftq_vm, CI, docs and READMEs."""
import collections
import json
import os
import re
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

lean_raw = C.lean_files(strip=False)
lean_code = C.lean_files(strip=True)
other = C.other_texts()
c = C.db()


def kind_of(p):
    if p.startswith("FormalRV/"):
        return "lean" if p.endswith(".lean") else "FormalRV-nonlean"
    if p.startswith("scripts/"):
        return "scripts"
    if p.startswith("compiler/"):
        return "ocaml"
    if p.startswith("ftq_vm/"):
        return "ftq_vm"
    if p.startswith(".github/"):
        return "CI"
    if p.startswith("docs/"):
        return "docs"
    return "root"


def refs(token, exclude_prefix=()):
    rx = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(token) + r"(?![A-Za-z0-9_])")
    out = collections.defaultdict(list)
    for p, t in lean_raw.items():
        if p.startswith(tuple(exclude_prefix)):
            continue
        if token in t and rx.search(t):
            out["lean-code" if rx.search(lean_code.get(p, "")) else "lean-comment"].append(p)
    for p, t in other.items():
        if p.startswith(tuple(exclude_prefix)):
            continue
        if token in t and rx.search(t):
            out[kind_of(p)].append(p)
    return out


report = {}


def add(group, item, token, exclude_prefix=(), note=""):
    r = refs(token, exclude_prefix)
    report.setdefault(group, []).append(dict(item=item, token=token, note=note,
                                             counts={k: len(v) for k, v in r.items()},
                                             first={k: v[:6] for k, v in r.items()}))


# 1. legacy stages in Examples
for n in ("ShorLegacy", "MeasAdderLegacy", "GroverLegacy", "LookupLegacy", "DJLegacy", "oversized_legacy"):
    add("legacy stages (FormalRV/Examples)", n, n)
# 2. scripts/validation/legacy
d = C.ROOT + "/scripts/validation/legacy"
for f in sorted(os.listdir(d)):
    if f.endswith(".py"):
        add("scripts/validation/legacy", f, f[:-3], exclude_prefix=("scripts/validation/legacy/",))
# 3. compiler/lib/legacy_r2
d = C.ROOT + "/compiler/lib/legacy_r2"
for f in sorted(os.listdir(d)):
    if f.endswith(".ml"):
        mod = f[:-3]
        cap = mod[0].upper() + mod[1:]
        r1 = refs(cap, exclude_prefix=("compiler/lib/legacy_r2/",))
        r2 = refs(mod, exclude_prefix=("compiler/lib/legacy_r2/",))
        merged = collections.defaultdict(set)
        for r in (r1, r2):
            for k, v in r.items():
                merged[k] |= set(v)
        report.setdefault("compiler/lib/legacy_r2", []).append(dict(item=f, token=cap + " / " + mod,
                          counts={k: len(v) for k, v in merged.items()}, first={k: sorted(v)[:6] for k, v in merged.items()}))
# 4. scripts/probes
d = C.ROOT + "/scripts/probes"
for f in sorted(os.listdir(d)):
    if f.endswith(".lean"):
        add("scripts/probes (Lean)", f, f[:-5], exclude_prefix=("scripts/probes/",))
# 5. attempt folders
for dp, dn, fn in os.walk(C.ROOT + "/FormalRV"):
    for x in dn:
        if re.match(r"attempt\d+_", x):
            rel = os.path.relpath(os.path.join(dp, x), C.ROOT).replace("\\", "/")
            n_files = sum(len(f) for _, _, f in os.walk(os.path.join(dp, x)))
            size = sum(os.path.getsize(os.path.join(a, b)) for a, _, bs in os.walk(os.path.join(dp, x)) for b in bs)
            add("failed-attempt folders", rel, x, exclude_prefix=(rel + "/",), note=f"{n_files} files, {size/1e6:.1f} MB")
# 6. Lean modules the code map marks legacy
leg = []
for r in c.execute("select module, path, lines, in_full_build, importers, external_refs, component from modules where status='legacy' order by path"):
    leg.append(dict(r))
report["code-map status=legacy Lean modules"] = leg
json.dump(report, open(C.JOB + "/raw/cat7_legacy_refs.json", "w", encoding="utf-8"), indent=1, ensure_ascii=False)
for g, items in report.items():
    print("==", g, len(items))
    if g.startswith("code-map"):
        comp = collections.Counter(x["component"] for x in items)
        print("   components:", dict(comp))
        print("   lines:", sum(x["lines"] for x in items), " in build:", sum(1 for x in items if x["in_full_build"]),
              " with Lean importers:", sum(1 for x in items if x["importers"]), " with outside refs:", sum(1 for x in items if x["external_refs"]))
        continue
    for it in items:
        cs = it["counts"]
        live = {k: v for k, v in cs.items() if k not in ("docs", "lean-comment")}
        print(f"   {it['item'][-70:]:70} {dict(cs)} {it.get('note','')}")
