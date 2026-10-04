"""Move Lean modules to new paths and rewrite every reference to them. Dry run by default.

Usage:
  python scripts/codemap/move.py <mapping.tsv>            dry run: what would change
  python scripts/codemap/move.py <mapping.tsv> --apply    move and rewrite, and STAGE only the move's own changes

The mapping file has one `old/path.lean<TAB>new/path.lean` per line.

What changes:
  * each file is moved with `git mv` (namespaces inside the files are NOT touched: AGENTS.md keeps them);
  * `import <old module>` lines in every Lean file under FormalRV/, in FormalRV.lean and in scripts/**/*.lean,
    tracked or not (archive/ is skipped);
  * exact module names and `FormalRV/.../X.lean` paths in OCaml, PowerShell, Python, CI and dune files, and in the
    Python/PowerShell audits and proofs.json manifests under FormalRV/, where the
    name ends at a quote, whitespace, comma, bracket or backslash; a name used as a namespace (after `open`,
    `namespace`, `end` or `namespace:`) or as the prefix of a qualified name (`X.foo`) is left alone and reported.

Staging (--apply): this tree is shared, and many files carry other sessions' uncommitted edits. The tool rewrites
the working tree, and separately applies the same rewrite to the HEAD version of each tracked file and stages only
that (git hash-object + update-index). A plain `git commit` (no pathspec) then commits exactly the move; the other
sessions' edits stay uncommitted in the working tree. The tool refuses to start if anything is already staged.
Paths claimed in docs/codemap/owners.json are refused. The plan is written to compiler/_scratch/codemap/move-<name>.json.
"""
import json, os, re, subprocess, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import codemap  # noqa: E402

IMPORT = re.compile(r"^(\s*(?:public\s+)?import\s+(?:all\s+)?)([A-Za-z0-9_.']+)(\s*(?:--.*)?)$")
TEXT_SUFFIXES = (".ml", ".mli", ".ps1", ".py", ".yml", ".yaml", ".sh", ".tsv", "dune")
# A name used as a namespace keeps its old name: anywhere on an `open`/`namespace`/`end` line (also inside a
# generated string, where the line starts after a quote or an escaped newline), or as a `namespace:` argument.
NAMESPACE_CONTEXT = re.compile(r"(?:(?:^|\\n|\")[ \t]*(?:open|namespace|end)\b[^\"\n]*|namespace:\s*\"?)$", re.M)


def git(*args, data=None):
    result = subprocess.run(["git", *args], cwd=ROOT, input=data, capture_output=True)
    if result.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)}: {result.stderr.decode(errors='replace')}")
    return result.stdout


def module_of(path):
    return path[:-5].replace("/", ".")


class Rewriter:
    def __init__(self, modules, paths):
        self.modules, self.paths = modules, paths
        names = sorted(list(modules) + list(paths), key=len, reverse=True)
        alternatives = "|".join(re.escape(n) for n in names)
        self.text_pattern = re.compile(r"(?<![A-Za-z0-9_./])(" + alternatives + r")(?=[\"'\s,\])\\]|$)")
        self.prefix_pattern = re.compile(r"(?<![A-Za-z0-9_./])(" + "|".join(re.escape(n) for n in modules) + r")\.[A-Za-z_]")

    def lean(self, text):
        """Rewrite import lines; returns (new text, count)."""
        lines = text.splitlines(keepends=True)
        count = 0
        for i, line in enumerate(lines):
            body = line.rstrip("\r\n")
            m = IMPORT.match(body)
            if m and m.group(2) in self.modules:
                lines[i] = m.group(1) + self.modules[m.group(2)] + m.group(3) + line[len(body):]
                count += 1
        return "".join(lines), count

    def other(self, text):
        """Rewrite module names and paths in non-Lean text; returns (new text, count, lines left for review)."""
        count, review = 0, []

        def replace(m):
            nonlocal count
            if NAMESPACE_CONTEXT.search(text[text.rfind("\n", 0, m.start()) + 1:m.start()]):
                review.append(text.count("\n", 0, m.start()) + 1)
                return m.group(1)
            count += 1
            return self.modules.get(m.group(1), self.paths.get(m.group(1)))

        new = self.text_pattern.sub(replace, text)
        review += [i for i, l in enumerate(text.splitlines(), 1) if self.prefix_pattern.search(l)]
        return new, count, sorted(set(review))


def lean_files():
    out = [os.path.join(ROOT, "FormalRV.lean")]
    for base in ("FormalRV", "scripts"):
        for directory, subdirs, files in os.walk(os.path.join(ROOT, base)):
            subdirs[:] = [d for d in subdirs if d not in (".lake", "__pycache__")]
            out.extend(os.path.join(directory, f) for f in files if f.endswith(".lean"))
    return [os.path.relpath(p, ROOT).replace("\\", "/") for p in out]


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
    if not pairs:
        print("nothing to move")
        return 0
    modules = {module_of(a): module_of(b) for a, b in pairs}
    paths = dict(pairs)
    rw = Rewriter(modules, paths)
    tracked = set(git("ls-files").decode("utf-8", errors="surrogateescape").splitlines())

    edits = {}  # path -> (kind, count, new working text)
    review = {}
    for path in lean_files():
        text = open(path, encoding="utf-8", errors="surrogateescape").read()
        new, count = rw.lean(text)
        if count:
            edits[path] = ("lean", count, new)
    def is_text(p):
        if p.startswith(("compiler/", "scripts/", "ftq_vm/", ".github/")) and p.endswith(TEXT_SUFFIXES):
            return not p.startswith("scripts/codemap/")
        # audit drivers and proof manifests that live beside the Lean code (recorded reports are regenerated, not rewritten)
        base = p.rsplit("/", 1)[-1]
        return p.startswith("FormalRV/") and (p.endswith((".py", ".ps1")) or base == "proofs.json" or base.endswith("_proofs.json"))
    text_files = [p for p in tracked if is_text(p) and os.path.exists(p)]
    for path in text_files:
        text = open(path, encoding="utf-8", errors="surrogateescape").read()
        if not rw.text_pattern.search(text):
            continue
        new, count, left = rw.other(text)
        if count:
            edits[path] = ("text", count, new)
        if left:
            review[path] = left

    name = os.path.splitext(os.path.basename(mapping_file))[0]
    lean_count = sum(1 for k, _, _ in edits.values() if k == "lean")
    untracked = sorted(p for p in edits if p not in tracked)
    print(f"{'APPLY' if apply else 'DRY RUN'} {mapping_file}: {len(pairs)} files to move; refused (claimed) {len(refused)}, "
          f"missing {len(missing)}, target exists {len(taken)}")
    if refused:
        print("  refused:", " ".join(refused[:20]))
    print(f"  Lean files with rewritten imports: {lean_count} "
          f"({sum(c for k, c, _ in edits.values() if k == 'lean')} lines; {len(untracked)} untracked, working tree only)")
    print(f"  other files with rewritten module names or paths: {len(edits) - lean_count}")
    for path, (kind, count, _) in sorted(edits.items(), key=lambda x: -x[1][1]):
        if kind == "text":
            print(f"    {path}: {count}")
    if review:
        print("  left unchanged for a hand check (namespace uses and qualified names):")
        for path, lines in review.items():
            print(f"    {path}: lines {lines[:15]}")
    os.makedirs(os.path.join(ROOT, "compiler", "_scratch", "codemap"), exist_ok=True)
    json.dump(dict(pairs=pairs, refused=refused, missing=missing, taken=taken, edited=sorted(edits), untracked=untracked,
                   review=review), open(os.path.join(ROOT, "compiler", "_scratch", "codemap", f"move-{name}.json"), "w"), indent=1)
    if not apply:
        return 0

    if git("diff", "--cached", "--name-only").strip():
        print("REFUSED: something is already staged; commit or unstage it first")
        return 1
    for a, b in pairs:
        os.makedirs(os.path.dirname(b), exist_ok=True)
        git("mv", a, b)
    staged = 0
    for path, (kind, _, new) in edits.items():
        target = paths.get(path, path)
        open(target, "w", encoding="utf-8", newline="", errors="surrogateescape").write(new)
        if path not in tracked:
            continue
        head = git("show", f"HEAD:{path}").decode("utf-8", errors="surrogateescape")
        head_new = rw.lean(head)[0] if kind == "lean" else rw.other(head)[0]
        blob = git("hash-object", "-w", "--stdin", data=head_new.encode("utf-8", errors="surrogateescape")).decode().strip()
        mode = git("ls-files", "-s", "--", target).decode().split(" ")[0] or "100644"
        git("update-index", "--add", "--cacheinfo", f"{mode},{blob},{target}")
        staged += 1
    print(f"applied: {len(pairs)} moves staged, {staged} rewritten files staged from their HEAD version; "
          "other sessions' uncommitted edits stay in the working tree. Next: rebuild the code map, update "
          "docs/codemap/areas.json, run one build, then `git commit` WITHOUT a pathspec.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
