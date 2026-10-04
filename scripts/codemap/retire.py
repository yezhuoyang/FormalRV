"""Retire Lean modules to archive/ (the owner rule of 2026-10-03: a module that fails in a build target is fixed
by a claiming session or retired). Dry run by default; `--apply` moves files with `git mv` and edits the tree.

Usage:
  python scripts/codemap/retire.py --name <lane> <module or path> ... [--apply]
  python scripts/codemap/retire.py --name <lane> --from-failures [--apply]   (every unclaimed known failure)

What it does, for the given modules plus every module that imports one of them (those cannot build either):
  * aggregators (modules that only import) are kept and lose the import lines instead;
  * the other modules move to archive/<lane>/<their path under FormalRV/>, keeping their names;
  * their import lines are removed from FormalRV.lean, FormalRV/Targets/*.lean and the aggregators;
  * scripts/*.lean that import a retired module move to archive/<lane>/scripts/;
  * every other file that names a retired module (PowerShell drivers, CI, Python, OCaml) is reported, with line
    numbers, for a manual edit: the tool never rewrites code it does not understand.
Paths claimed in docs/codemap/owners.json are refused.
"""
import collections, json, os, re, subprocess, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import codemap  # noqa: E402

IMPORT_LINE = re.compile(r"^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)\s*$")


def module_text(module):
    path = os.path.join(ROOT, module.replace(".", os.sep) + ".lean")
    return open(path, encoding="utf-8", errors="replace").read() if os.path.exists(path) else None


def is_aggregator(module):
    """Only imports, comments and doc blocks: dropping an import line keeps it meaningful."""
    text = module_text(module)
    if text is None:
        return False
    body = re.sub(r"/-.*?-/", "", text, flags=re.S)
    body = re.sub(r"--[^\n]*", "", body)
    lines = [l for l in body.splitlines() if l.strip()]
    glue = re.compile(r"^\s*(open|namespace|end|section|set_option|universe|variable)\b")
    return any(IMPORT_LINE.match(l) for l in lines) and all(IMPORT_LINE.match(l) or glue.match(l) for l in lines)


def main(argv):
    if "--name" not in argv:
        print(__doc__)
        return 2
    os.chdir(ROOT)
    apply = "--apply" in argv
    lane = argv[argv.index("--name") + 1]
    args = [a for i, a in enumerate(argv[1:], 1) if not a.startswith("--") and argv[i - 1] != "--name"]
    graph_db = codemap.connect()
    edges = graph_db.execute("select src, dst from edges").fetchall()
    known = {r[0] for r in graph_db.execute("select module from modules")}
    graph_db.close()
    importers = collections.defaultdict(set)
    for src, dst in edges:
        importers[dst].add(src)
    if "--from-failures" in argv:
        seeds = list(codemap.known_failures())
    else:
        seeds = [a[:-5].replace("/", ".").replace("\\", ".") if a.endswith(".lean") else a for a in args]
    seeds = [s for s in seeds if s in known]
    owners = codemap.load_curated("owners.json")
    claimed = {s for s in seeds if codemap.owners_for(s.replace(".", "/") + ".lean")}
    retire, aggregators, stack = set(), set(), [s for s in seeds if s not in claimed]
    while stack:
        module = stack.pop()
        if module in retire or module in aggregators or module.startswith("FormalRV.Targets."):
            continue
        if is_aggregator(module) and module not in seeds:
            aggregators.add(module)
            continue
        if codemap.owners_for(module.replace(".", "/") + ".lean"):
            claimed.add(module)
            continue
        retire.add(module)
        stack.extend(importers[module])
    # Files that hold import lines to drop: the root, the targets, aggregators.
    holders = ["FormalRV.lean"] + sorted(os.path.join("FormalRV", "Targets", f) for f in os.listdir("FormalRV/Targets")) \
        + [a.replace(".", "/") + ".lean" for a in sorted(aggregators)]
    edits = {}
    for holder in holders:
        lines = open(holder, encoding="utf-8").read().splitlines(keepends=True)
        kept = [l for l in lines if not (IMPORT_LINE.match(l) and IMPORT_LINE.match(l).group(1) in retire)]
        if len(kept) != len(lines):
            edits[holder] = (len(lines) - len(kept), "".join(kept))
    # Scripts that import a retired module: archived with it. Other text references: reported.
    scripts, mentions = [], collections.defaultdict(list)
    tracked = subprocess.run(["git", "ls-files", "scripts", "compiler", "ftq_vm", ".github", "FormalRV"],
                             capture_output=True, text=True).stdout.splitlines()
    names = sorted(retire, key=len, reverse=True)
    pattern = re.compile(r"(?<![A-Za-z0-9_.])(" + "|".join(re.escape(n) for n in names) + r")(?![A-Za-z0-9_]|\.[A-Za-z_])") if names else None
    for path in tracked:
        if not path.endswith((".lean", ".ps1", ".py", ".yml", ".ml", ".sh", ".tsv")) or path.startswith("FormalRV/") and path.endswith(".lean"):
            continue
        if path.startswith(("scripts/codemap/",)) or not os.path.exists(path):
            continue
        text = open(path, encoding="utf-8", errors="replace").read()
        if not pattern or not pattern.search(text):
            continue
        if path.startswith("scripts/") and path.endswith(".lean") and any(
                IMPORT_LINE.match(l) and IMPORT_LINE.match(l).group(1) in retire for l in text.splitlines()):
            scripts.append(path)
            continue
        for number, line in enumerate(text.splitlines(), 1):
            if pattern.search(line):
                mentions[path].append(number)
    by_area = collections.Counter(m.split(".")[1] for m in retire)
    print(f"{'APPLY' if apply else 'DRY RUN'} archive/{lane}: {len(retire)} modules retired ({len(set(seeds) & retire)} seeds, "
          f"{len(retire - set(seeds))} blocked importers) by area {dict(by_area)}")
    print(f"  claimed, refused: {sorted(claimed)}")
    print(f"  aggregators kept, import lines dropped: {sorted(aggregators)}")
    for holder, (count, _) in edits.items():
        print(f"  {holder}: drop {count} import lines")
    print(f"  scripts archived (they import a retired module): {len(scripts)}: {' '.join(os.path.basename(s) for s in scripts)}")
    print(f"  files that name a retired module and need a manual edit: {len(mentions)}")
    for path, numbers in sorted(mentions.items(), key=lambda x: -len(x[1])):
        print(f"    {path}: lines {numbers[:20]}{' ...' if len(numbers) > 20 else ''}")
    report = dict(lane=lane, retire=sorted(retire), aggregators=sorted(aggregators), claimed=sorted(claimed),
                  scripts=scripts, mentions={k: v for k, v in mentions.items()})
    os.makedirs(os.path.join(ROOT, "compiler", "_scratch", "codemap"), exist_ok=True)
    json.dump(report, open(os.path.join(ROOT, "compiler", "_scratch", "codemap", f"retire-{lane}.json"), "w"), indent=1)
    if not apply:
        return 0
    for module in sorted(retire):
        source = module.replace(".", "/") + ".lean"
        target = os.path.join("archive", lane, source[len("FormalRV/"):])
        os.makedirs(os.path.dirname(target), exist_ok=True)
        subprocess.run(["git", "mv", source, target], check=True)
    for path in scripts:
        target = os.path.join("archive", lane, path)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        subprocess.run(["git", "mv", path, target], check=True)
    for holder, (_, text) in edits.items():
        open(holder, "w", encoding="utf-8", newline="\n").write(text)
    print("applied; now edit the reported files, rebuild the code map and run one build")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
