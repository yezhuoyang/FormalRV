"""Category 8: the FAILED out-of-target modules of today's build -- first error, who names each,
how many blocked modules sit behind each, and a repair/delete recommendation with its evidence."""
import collections
import json
import re
import sys

sys.path.insert(0, "D:/formalrv_work/soundness-20261010/job3")
import corpus as C

S = "D:/formalrv_work/soundness-20261010/scratch/"
status = json.load(open(S + "outside_status.json", encoding="utf-8"))
inv = {r["module"]: r for r in json.load(open(S + "outside_inventory.json", encoding="utf-8"))}
log = open(S + "build_roots.log", encoding="utf-8", errors="replace").read().splitlines()
c = C.db()

first = {}
allerrs = collections.defaultdict(list)
cur = None
for i, line in enumerate(log):
    m = re.match(r"^✖ \[\d+/\d+\] (?:Building|Running|Replayed) (\S+)", line)
    if m:
        cur = m.group(1)
        continue
    if re.match(r"^[✔⚠ℹ] \[\d+/\d+\]", line):
        cur = None
        continue
    if cur and line.startswith("error:"):
        txt = line[len("error:"):].strip()
        extra = []
        for nxt in log[i + 1:i + 4]:
            if nxt.startswith(("error:", "warning:", "✖", "✔", "⚠", "ℹ")):
                break
            extra.append(nxt.strip())
        full = (txt + " " + " ".join(e for e in extra if e))[:330]
        allerrs[cur].append(full)
        first.setdefault(cur, full)

failed = sorted(m for m, s in status.items() if s == "FAILED")
blocked = {m for m, s in status.items() if s == "blocked"}
# which failed modules does each blocked module depend on (transitively)?
imports = collections.defaultdict(set)
for src, dst in c.execute("select src, dst from edges"):
    imports[src].add(dst)
memo = {}


def deps(m):
    if m in memo:
        return memo[m]
    seen, todo = set(), [m]
    while todo:
        x = todo.pop()
        for d in imports.get(x, ()):
            if d not in seen:
                seen.add(d)
                todo.append(d)
    memo[m] = seen
    return seen


behind = collections.defaultdict(set)
unexplained = []
fs = set(failed)
for b in blocked:
    hit = deps(b) & fs
    if not hit:
        unexplained.append(b)
    for f in hit:
        behind[f].add(b)
sole = collections.Counter()
for b in blocked:
    hit = deps(b) & fs
    if len(hit) == 1:
        sole[next(iter(hit))] += 1

rows = []
for m in failed:
    info = C.modinfo(c, m) or {}
    refs = [tuple(r) for r in c.execute("select file, kind from refs where module=?", (m,))]
    imps = C.importers(c, m)
    e = first.get(m, "(no error line captured)")
    kind = ("missing-dependency" if re.search(r"unknown namespace|Unknown identifier|unknown (?:constant|module)|object file .* does not exist|bad import|Unknown constant", e)
            else "decide/evaluation refuted" if re.search(r"decide|native_decide|#guard|evaluat", e)
            else "resource limit" if re.search(r"maximum recursion|heartbeat|timeout|memory|stack overflow|deterministic", e)
            else "type/elaboration" )
    rows.append(dict(module=m, path=C.path_of(m), lines=info.get("lines"), component=info.get("component"), cm_status=info.get("status"),
                     git=info.get("git"), mtime=info.get("mtime"), lean_importers=imps, blocked_behind=len(behind[m]), blocked_sole=sole[m],
                     nonlean_refs=inv.get(m, {}).get("refs"), nonlean_ref_files=inv.get(m, {}).get("ref_files"),
                     codemap_refs=refs[:8], n_errors=len(allerrs[m]), first_error=e, error_kind=kind))
json.dump(dict(failed=rows, blocked_unexplained=sorted(unexplained), n_blocked=len(blocked)),
          open(C.JOB + "/raw/cat8_failed_modules.json", "w", encoding="utf-8"), indent=1, ensure_ascii=False)
print(len(failed), "FAILED;", len(blocked), "blocked;", len(unexplained), "blocked without a FAILED ancestor in the code-map graph")
print(collections.Counter(r["error_kind"] for r in rows))
for r in rows:
    print(f"\n{r['module'].replace('FormalRV.','')}  L={r['lines']} git={r['git']} mtime={r['mtime']} status={r['cm_status']}")
    print(f"   importers={len(r['lean_importers'])} blocked_behind={r['blocked_behind']} (sole cause of {r['blocked_sole']}) nonlean_refs={r['nonlean_refs']} {r['nonlean_ref_files'][:3] if r['nonlean_ref_files'] else ''} cm_refs={[x[0] for x in r['codemap_refs'][:3]]}")
    print(f"   [{r['error_kind']}; {r['n_errors']} errors] {r['first_error'][:260]}")
print("\nunexplained blocked (first 15):", unexplained[:15])
