"""Move Lean modules to new paths and rewrite every import of them. Dry run by default; `--apply` changes the tree.

Usage: python scripts/codemap/move.py docs/codemap/moves/compile.tsv [--apply]
The mapping file has one `old/path.lean<TAB>new/path.lean` per line.

What it changes:
  * `git mv` of each file (namespaces inside the files are NOT touched: AGENTS.md keeps them);
  * `import <old module>` lines in every Lean file under FormalRV/, archive is skipped, FormalRV.lean, and
    scripts/**/*.lean;
  * exact module names inside string literals of OCaml, PowerShell, Python and CI files, and exact
    `FormalRV/.../X.lean` path strings, but only where the text is followed by a quote, whitespace, comma or
    closing bracket (a module name used as a namespace prefix, `FormalRV.Compile.X.foo`, is left alone);
It refuses paths claimed in docs/codemap/owners.json, reports every rewrite, and writes the plan to
compiler/_scratch/codemap/move-<name>.json.
"""
import json, os, re, subprocess, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import codemap  # noqa: E402

IMPORT = re.compile(r"^(\s*(?:public\s+)?import\s+(?:all\s+)?)([A-Za-z0-9_.']+)(\s*(?:--.*)?)$")
TEXT_SUFFIXES = (".ml", ".mli", ".ps1", ".py", ".yml", ".yaml", ".sh", ".tsv", "dune")


def module_of(path):
    return path[:-5].replace("/", ".")


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    os.chdir(ROOT)
    apply = "--apply" in argv
    mapping_file = argv[1]
    pairs = [l.split("\t") for l in open(mapping_file, encoding="utf-8").read().splitlines() if l.strip()]
    pairs = [(a.strip(), b.strip()) for a, b in pairs if a.strip() != b.strip()]
    refused = [a for a, _ in pairs if codemap.owners_for(a)]
    missing = [a for a, _ in pairs if not os.path.exists(a)]
    taken = [b for _, b in pairs if os.path.exists(b)]
    pairs = [(a, b) for a, b in pairs if a not in refused and a not in missing and b not in taken]
    modules = {module_of(a): module_of(b) for a, b in pairs}
    paths = dict(pairs)
    # Lean files whose imports change.
    lean_files = [p for p in subprocess.run(["git", "ls-files", "FormalRV", "FormalRV.lean", "scripts"], capture_output=True,
                                            text=True).stdout.splitlines() if p.endswith(".lean") and os.path.exists(p)]
    lean_edits = {}
    for path in lean_files:
        lines = open(path, encoding="utf-8").read().splitlines(keepends=True)
        changed = 0
        for i, line in enumerate(lines):
            m = IMPORT.match(line.rstrip("\r\n"))
            if m and m.group(2) in modules:
                ending = line[len(line.rstrip("\r\n")):]
                lines[i] = m.group(1) + modules[m.group(2)] + m.group(3) + ending
                changed += 1
        if changed:
            lean_edits[path] = (changed, "".join(lines))
    # Other text: exact module names and paths followed by a delimiter.
    names = sorted(list(modules) + list(paths), key=len, reverse=True)
    pattern = re.compile(r"(?<![A-Za-z0-9_./])(" + "|".join(re.escape(n) for n in names) + r")(?=[\"'\s,\])]|$)") if names else None
    text_files = [p for p in subprocess.run(["git", "ls-files", "compiler", "scripts", "ftq_vm", ".github"], capture_output=True,
                                            text=True).stdout.splitlines()
                  if p.endswith(TEXT_SUFFIXES) and not p.startswith("scripts/codemap/") and os.path.exists(p)]
    text_edits, unsure = {}, {}
    for path in text_files:
        text = open(path, encoding="utf-8", errors="replace").read()
        if not pattern or not pattern.search(text):
            continue
        new = pattern.sub(lambda m: modules.get(m.group(1), paths.get(m.group(1))), text)
        text_edits[path] = (len(pattern.findall(text)), new)
        # mentions that are prefixes of a qualified name are not rewritten: report them
        prefix = re.compile(r"(?<![A-Za-z0-9_./])(" + "|".join(re.escape(n) for n in modules) + r")\.[A-Za-z_]")
        hits = [i for i, l in enumerate(text.splitlines(), 1) if prefix.search(l)]
        if hits:
            unsure[path] = hits
    for path in text_files:
        if path in text_edits or not modules:
            continue
    name = os.path.splitext(os.path.basename(mapping_file))[0]
    print(f"{'APPLY' if apply else 'DRY RUN'} {mapping_file}: {len(pairs)} files to move; refused (claimed) {len(refused)}, "
          f"missing {len(missing)}, target exists {len(taken)}")
    if refused:
        print("  refused:", " ".join(refused[:20]))
    print(f"  Lean files with rewritten imports: {len(lean_edits)} ({sum(c for c, _ in lean_edits.values())} lines)")
    print(f"  other files with rewritten module names or paths: {len(text_edits)}")
    for path, (count, _) in sorted(text_edits.items(), key=lambda x: -x[1][0]):
        print(f"    {path}: {count}")
    if unsure:
        print("  qualified uses (namespace prefixes, left unchanged; check by hand):")
        for path, hits in unsure.items():
            print(f"    {path}: lines {hits[:15]}")
    json.dump(dict(pairs=pairs, refused=refused, missing=missing, taken=taken, lean=sorted(lean_edits), text=sorted(text_edits),
                   unsure=unsure), open(os.path.join("compiler", "_scratch", "codemap", f"move-{name}.json"), "w"), indent=1)
    if not apply:
        return 0
    for a, b in pairs:
        os.makedirs(os.path.dirname(b), exist_ok=True)
        subprocess.run(["git", "mv", a, b], check=True)
    for path, (_, text) in list(lean_edits.items()) + list(text_edits.items()):
        target = paths.get(path, path)
        open(target, "w", encoding="utf-8", newline="").write(text)
    print("applied; rebuild the code map, update docs/codemap/areas.json, and run one build")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
