"""Code map of the FormalRV repository: one index that every agent can query.

The index answers four questions before any code is written or removed:
  * what is this file for, and is it alive (in the default build, imported, named by a script)?
  * where does new code of some kind belong?
  * is this file legacy, a duplicate, or a delete candidate, and who checked?
  * who is working on this path right now?

Two inputs:
  * derived facts, recomputed by `build` from the working tree: modules, imports, declarations,
    references from scripts / OCaml / CI, git state;
  * curated facts, hand-maintained under docs/codemap/: areas.json (what each component is for and
    where new code goes), findings.json (legacy / duplicate / delete candidates with the checks that
    were run), owners.json (paths claimed by a live session).

Usage (from the repo root):
  python scripts/codemap/codemap.py build
  python scripts/codemap/codemap.py search "rotation synthesis"
  python scripts/codemap/codemap.py module FormalRV/Compile/ArtifactRead.lean
  python scripts/codemap/codemap.py area FormalRV/Compile
  python scripts/codemap/codemap.py where "a new .qec to .sysprog pass proof"
  python scripts/codemap/codemap.py status compiler/_scratch/sysc
  python scripts/codemap/codemap.py dependents FormalRV/Compile/CursorRegister.lean
  python scripts/codemap/codemap.py findings confirmed-safe
  python scripts/codemap/codemap.py owners
  python scripts/codemap/codemap.py stats
  python scripts/codemap/codemap.py outside          (exit 1 when a module outside every build target is
                                                      not in docs/codemap/outside_targets.txt, or a listed
                                                      one is gone or built; `outside --prune` drops stale lines)

The index is a disposable SQLite file under compiler/_scratch/codemap/ (override with CODEMAP_DB).
The tool only reads the repository; `build` writes nothing but that file.
"""
import fnmatch
import json
import os
import re
import sqlite3
import subprocess
import sys
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
DB = os.environ.get("CODEMAP_DB") or os.path.join(ROOT, "compiler", "_scratch", "codemap", "index.sqlite")
CURATED = os.path.join(ROOT, "docs", "codemap")

LEAN_ROOTS = ["FormalRV"]
FULL_TARGET = "FormalRV.Targets.All"            # the aggregator of every build target
OUTSIDE_LIST = "docs/codemap/outside_targets.txt"
SKIP_DIRS = {".lake", ".git", "_build", "_scratch", "node_modules", "__pycache__", ".pytest_cache"}
# Other source files indexed by path and first doc line: (directory, recursive, suffixes).
SOURCE_DIRS = [
    ("compiler/lib", True, (".ml", ".mli")),
    ("compiler/bin", False, (".ml",)),
    ("compiler/test", False, (".ml", ".py", ".lean")),
    ("scripts", True, (".py", ".lean", ".ps1", ".sh")),
    ("ftq_vm", True, (".py", ".ml")),
]
# Text that can keep a Lean module alive without importing it: build targets, path strings.
REF_DIRS = [
    ("scripts", True), ("compiler/lib", True), ("compiler/bin", False), ("compiler/test", False),
    ("ftq_vm", True), (".github", True),
]
REF_SUFFIXES = (".py", ".ps1", ".sh", ".ml", ".mli", ".lean", ".yml", ".yaml", ".toml", ".tsv", ".json", ".txt")
REF_MAX_BYTES = 2_000_000

IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»']+)", re.M)
DOC = re.compile(r"/-[-!](.*?)-/", re.S)
NAMESPACE = re.compile(r"^namespace\s+([A-Za-z0-9_.«»']+)", re.M)
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|structure|inductive|abbrev|instance|class|opaque|axiom)\s+([A-Za-z0-9_.«»'!?]+)", re.M)
MODULE_REF = re.compile(r"FormalRV(?:\.[A-Za-z0-9_']+)+")
PATH_REF = re.compile(r"FormalRV(?:[/\\][A-Za-z0-9_.'\-]+)+\.lean")


# ---------------------------------------------------------------- patterns

def expand_braces(pattern):
    """`a/{b,c{d,e}}.x` -> [`a/b.x`, `a/cd.x`, `a/ce.x`]."""
    depth, start = 0, -1
    for i, ch in enumerate(pattern):
        if ch == "{":
            if depth == 0:
                start = i
            depth += 1
        elif ch == "}" and depth:
            depth -= 1
            if depth == 0:
                parts, level, last = [], 0, start + 1
                for j in range(start + 1, i):
                    c = pattern[j]
                    if c == "{":
                        level += 1
                    elif c == "}":
                        level -= 1
                    elif c == "," and level == 0:
                        parts.append(pattern[last:j])
                        last = j + 1
                parts.append(pattern[last:i])
                out = []
                for part in parts:
                    out.extend(expand_braces(pattern[:start] + part.strip() + pattern[i + 1:]))
                return out
    return [pattern]


def split_patterns(text):
    """A curated `paths` field: globs separated by commas, semicolons or the words vs / and / into / +;
    braces allowed; notes in parentheses ignored. A later piece without the repo-root directory inherits
    the directory of the piece before it."""
    text = re.sub(r"\([^)]*\)", "", text or "")
    text = re.sub(r"\s+(?:vs|and|into|plus|including)\s+|\s+\+\s+", ",", text)
    pieces, level, last = [], 0, 0
    for i, ch in enumerate(text):
        if ch == "{":
            level += 1
        elif ch == "}":
            level = max(0, level - 1)
        elif ch in ",;" and level == 0:
            pieces.append(text[last:i])
            last = i + 1
    pieces.append(text[last:])
    out, base = [], ""
    for piece in pieces:
        piece = piece.strip().strip("`").replace("\\", "/")
        if not piece:
            continue
        top = piece.split("/", 1)[0]
        rooted = top.startswith(".") or os.path.exists(os.path.join(ROOT, top)) or top in ("FormalRV", "compiler", "scripts")
        if "/" in piece and rooted:
            base = piece.rsplit("/", 1)[0] + "/"
        elif base and not rooted:
            piece = base + piece
        for glob in expand_braces(piece):
            glob = glob.strip().rstrip("/")
            if glob and " " not in glob:
                out.append(glob)
    return out


def glob_regex(glob):
    out, i = [], 0
    while i < len(glob):
        if glob.startswith("**", i):
            out.append(".*")
            i += 2
            if glob.startswith("/", i):
                i += 1
        elif glob[i] == "*":
            out.append("[^/]*")
            i += 1
        elif glob[i] == "?":
            out.append("[^/]")
            i += 1
        else:
            out.append(re.escape(glob[i]))
            i += 1
    body = "".join(out)
    last = glob.rsplit("/", 1)[-1]
    below = "" if ("*" in last or "?" in last) and "**" not in last else "(?:/.*)?"
    return re.compile(r"^(?:%s)%s$" % (body, below), re.I)


class PatternSet:
    """Curated entries matched against repo paths; the most specific entry wins."""

    def __init__(self, entries):
        self.items = []
        for index, entry in enumerate(entries):
            for glob in split_patterns(entry.get("paths", "")):
                rank = (entry.get("level") != "layer", len(glob.replace("*", "").replace("?", "")), -glob.count("*"))
                self.items.append((rank, glob_regex(glob), glob, index))
        self.items.sort(key=lambda item: item[0], reverse=True)
        self.entries = entries

    def match_all(self, path):
        seen, out = set(), []
        for _, regex, _, index in self.items:
            if index not in seen and regex.match(path):
                seen.add(index)
                out.append(self.entries[index])
        return out

    def best(self, path):
        for _, regex, _, index in self.items:
            if regex.match(path) and self.entries[index].get("classify", True):
                return index
        return None

    def covering(self, path):
        """Entries that match `path` or lie under it (for directory queries)."""
        prefix = path.rstrip("/") + "/"
        seen, out = set(), []
        for _, regex, glob, index in self.items:
            if index in seen:
                continue
            if regex.match(path) or glob.lower().startswith(prefix.lower()) or glob.lower() == path.lower():
                seen.add(index)
                out.append(self.entries[index])
        return out


def known_failures():
    """docs/codemap/known_failures.tsv, written by record_build.py from the last full lake build."""
    path = os.path.join(CURATED, "known_failures.tsv")
    if not os.path.exists(path):
        return {}
    out = {}
    for line in open(path, encoding="utf-8").read().splitlines()[1:]:
        parts = line.split("	")
        if len(parts) >= 3:
            out[parts[0]] = (parts[1], parts[2])
    return out


def load_curated(name):
    path = os.path.join(CURATED, name)
    if not os.path.exists(path):
        return []
    with open(path, encoding="utf-8") as handle:
        return json.load(handle)


# ---------------------------------------------------------------- build

def git_lines(*args):
    result = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace")
    return result.stdout.splitlines()


def walk(base, recursive, suffixes):
    top = os.path.join(ROOT, base)
    if not os.path.isdir(top):
        return
    for directory, subdirs, files in os.walk(top):
        subdirs[:] = [d for d in subdirs if d not in SKIP_DIRS and not d.startswith("_build")] if recursive else []
        for name in files:
            if name.endswith(suffixes):
                full = os.path.join(directory, name)
                yield os.path.relpath(full, ROOT).replace("\\", "/"), full


def first_doc(text, suffix):
    if suffix == ".lean":
        match = DOC.search(text[:8000])
        return " ".join(match.group(1).split())[:300] if match else ""
    if suffix in (".ml", ".mli"):
        match = re.search(r"\(\*+(.*?)\*\)", text[:6000], re.S)
        return " ".join(match.group(1).split())[:300] if match else ""
    match = re.search(r'"""(.*?)"""', text[:6000], re.S) or re.search(r"<#(.*?)#>", text[:6000], re.S)
    if match:
        return " ".join(match.group(1).split())[:300]
    lines = [line.lstrip("# ").strip() for line in text[:2000].splitlines() if line.startswith("#") and not line.startswith("#!")]
    return " ".join(lines)[:300]


def default_target_imports():
    """The modules FormalRV.lean imports: the roots of the default `lake build` target."""
    root_file = os.path.join(ROOT, "FormalRV.lean")
    if not os.path.exists(root_file):
        return []
    with open(root_file, encoding="utf-8") as handle:
        return IMPORT.findall(handle.read())


def import_closure(imports, starts):
    """The modules reachable from `starts` along project imports; `imports` maps a module to what it imports."""
    seen, stack = set(), [m for m in starts if m in imports]
    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)
        stack.extend(i for i in imports[current] if i in imports and i not in seen)
    return seen


def lean_imports():
    """{module: the modules it imports} for every Lean file under FormalRV/, read from the working tree."""
    out = {}
    for base in LEAN_ROOTS:
        for rel, full in walk(base, True, (".lean",)):
            try:
                with open(full, encoding="utf-8", errors="replace") as handle:
                    out[rel[:-5].replace("/", ".")] = IMPORT.findall(handle.read())
            except OSError:
                continue
    return out


def outside_targets(imports=None):
    """The modules that no build target reaches: not imported, directly or through other modules, by
    FormalRV.lean (the default target) or by FormalRV/Targets/All.lean.  `lake build` does not check them."""
    imports = lean_imports() if imports is None else imports
    built = import_closure(imports, default_target_imports()) | import_closure(imports, [FULL_TARGET])
    return sorted(set(imports) - built)


def build(verbose=True):
    started = time.time()
    tracked = set(git_lines("ls-files"))
    status = {}
    for line in git_lines("status", "--porcelain", "--untracked-files=all"):
        status[line[3:].strip('"')] = line[:2].replace(" ", "_")

    areas = PatternSet(load_curated("areas.json"))
    modules, decls, sources = {}, [], []
    for base in LEAN_ROOTS:
        for rel, full in walk(base, True, (".lean",)):
            try:
                with open(full, encoding="utf-8", errors="replace") as handle:
                    text = handle.read()
            except OSError:
                continue
            stat = os.stat(full)
            name = rel[:-5].replace("/", ".")
            namespace = NAMESPACE.search(text)
            modules[name] = dict(
                path=rel, imports=IMPORT.findall(text), lines=text.count("\n") + 1,
                mtime=time.strftime("%Y-%m-%d", time.localtime(stat.st_mtime)),
                tracked=int(rel in tracked), git=status.get(rel, "__" if rel in tracked else "??"),
                doc=first_doc(text, ".lean"), namespace=namespace.group(1) if namespace else "",
                sorry=len(re.findall(r"\bsorry\b", COMMENT.sub("", text))),
                axioms=len(re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?axiom\s", COMMENT.sub("", text), re.M)))
            for match in DECL.finditer(text):
                decls.append((match.group(2), match.group(1), name, text.count("\n", 0, match.start()) + 1))
    counts = {}
    for _, _, module, _ in decls:
        counts[module] = counts.get(module, 0) + 1
    for name, info in modules.items():
        info["decls"] = counts.get(name, 0)

    root_imports = default_target_imports()
    imports = {name: info["imports"] for name, info in modules.items()}

    def closure(starts):
        return import_closure(imports, starts)

    in_root = closure(root_imports)
    # Build targets: the default (core) root, and the aggregators FormalRV/Targets/*.lean.
    targets = {}
    for name in sorted(modules):
        if name.startswith("FormalRV.Targets.") and name != FULL_TARGET:
            for member in closure([name]) - in_root:
                targets.setdefault(member, []).append(name.rsplit(".", 1)[1])
    in_full = closure([FULL_TARGET]) | in_root

    edges = [(src, dst) for src, info in modules.items() for dst in info["imports"] if dst in modules]
    importers = {}
    for src, dst in edges:
        importers[dst] = importers.get(dst, 0) + 1

    by_path = {info["path"]: name for name, info in modules.items()}
    refs = set()
    for base, recursive in REF_DIRS:
        for rel, full in walk(base, recursive, REF_SUFFIXES):
            if os.path.getsize(full) > REF_MAX_BYTES or rel.startswith("scripts/codemap/"):
                continue
            try:
                with open(full, encoding="utf-8", errors="replace") as handle:
                    text = handle.read()
            except OSError:
                continue
            is_lean = rel.endswith(".lean")
            for match in MODULE_REF.finditer(text):
                token = match.group(0)
                while token and token not in modules:
                    token = token.rpartition(".")[0]
                if token:
                    refs.add((token, rel, "import" if is_lean else "name"))
            for match in PATH_REF.finditer(text):
                target = by_path.get(match.group(0).replace("\\", "/"))
                if target:
                    refs.add((target, rel, "path"))
    for base, recursive, suffixes in SOURCE_DIRS:
        for rel, full in walk(base, recursive, suffixes):
            try:
                with open(full, encoding="utf-8", errors="replace") as handle:
                    text = handle.read(12000)
            except OSError:
                continue
            index = areas.best(rel)
            sources.append((rel, os.path.splitext(rel)[1], int(rel in tracked), status.get(rel, "__" if rel in tracked else "??"),
                            time.strftime("%Y-%m-%d", time.localtime(os.path.getmtime(full))),
                            first_doc(text, os.path.splitext(rel)[1]), areas.entries[index]["name"] if index is not None else ""))

    os.makedirs(os.path.dirname(DB), exist_ok=True)
    temporary = f"{DB}.building.{os.getpid()}"
    if os.path.exists(temporary):
        os.remove(temporary)
    db = sqlite3.connect(temporary)
    db.executescript("""
        create table modules(module text primary key, path text, component text, status text, tracked int, git text,
            in_root_build int, in_full_build int, targets text, root_import int, importers int, imports int, external_refs int, lines int, decls int,
            sorry int, axioms int, mtime text, namespace text, doc text);
        create table edges(src text, dst text);
        create table decls(name text, kind text, module text, line int);
        create table refs(module text, file text, kind text);
        create table sources(path text primary key, suffix text, tracked int, git text, mtime text, doc text, component text);
        create table meta(key text primary key, value text);
        create index edges_src on edges(src); create index edges_dst on edges(dst);
        create index decls_name on decls(name); create index decls_module on decls(module);
        create index refs_module on refs(module); create index modules_path on modules(path);
        create virtual table search using fts5(kind unindexed, ref unindexed, title, body, tokenize='unicode61');
    """)
    ref_count = {}
    for module, _, _ in refs:
        ref_count[module] = ref_count.get(module, 0) + 1
    rows = []
    for name, info in modules.items():
        index = areas.best(info["path"])
        entry = areas.entries[index] if index is not None else {}
        rows.append((name, info["path"], entry.get("name", ""), entry.get("status", ""), info["tracked"], info["git"],
                     int(name in in_root), int(name in in_full), " ".join(targets.get(name, [])), int(name in root_imports), importers.get(name, 0), len(info["imports"]),
                     ref_count.get(name, 0), info["lines"], info["decls"], info["sorry"], info["axioms"], info["mtime"],
                     info["namespace"], info["doc"]))
    db.executemany("insert into modules values(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)", rows)
    db.executemany("insert into edges values(?,?)", edges)
    db.executemany("insert into decls values(?,?,?,?)", decls)
    db.executemany("insert into refs values(?,?,?)", sorted(refs))
    db.executemany("insert into sources values(?,?,?,?,?,?,?)", sources)

    def words(identifier):
        return " ".join(re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+|\d+", identifier))

    decl_names = {}
    for name, _, module, _ in decls:
        decl_names.setdefault(module, []).append(name.rsplit(".", 1)[-1])
    search_rows = []
    for name, info in modules.items():
        base = info["path"].rsplit("/", 1)[-1][:-5]
        names = " ".join(decl_names.get(name, [])[:400])
        search_rows.append(("module", info["path"], f"{info['path']} {words(base)}", f"{info['doc']} {names} {words(names)[:4000]}"))
    for path, _, _, _, _, doc, component in sources:
        base = os.path.splitext(path.rsplit("/", 1)[-1])[0]
        search_rows.append(("source", path, f"{path} {base.replace('_', ' ')}", f"{doc} {component}"))
    for entry in areas.entries:
        search_rows.append(("area", entry.get("name", ""), f"{entry.get('name', '')} {entry.get('paths', '')}",
                            " ".join(str(entry.get(k, "")) for k in ("purpose", "add_here", "entry_points", "status"))))
    for entry in load_curated("findings.json"):
        search_rows.append(("finding", entry.get("paths", "")[:200], entry.get("paths", ""),
                            " ".join(str(entry.get(k, "")) for k in ("verdict", "action", "kind", "evidence", "references"))))
    db.executemany("insert into search values(?,?,?,?)", search_rows)
    head = git_lines("rev-parse", "--short", "HEAD")
    db.executemany("insert into meta values(?,?)", [
        ("built", time.strftime("%Y-%m-%d %H:%M:%S")), ("head", head[0] if head else ""),
        ("modules", str(len(modules))), ("in_root_build", str(len(in_root))), ("in_full_build", str(len(in_full))),
        ("lines", str(sum(i["lines"] for i in modules.values())))])
    db.commit()
    db.close()
    for attempt in range(40):
        try:
            os.replace(temporary, DB)
            break
        except PermissionError:  # Windows: another process has the index open
            time.sleep(0.5)
    else:
        raise RuntimeError(f"index is held open by another process; the new index is at {temporary}")
    if verbose:
        print(f"codemap: {len(modules)} modules ({len(in_root)} in the root build), {len(decls)} declarations, "
              f"{len(refs)} outside references, {len(sources)} other sources; {time.time() - started:.0f} s -> {DB}")


# ---------------------------------------------------------------- queries

def stale():
    """The index is rebuilt when it is missing, when HEAD moved, or when it is more than six hours old."""
    if not os.path.exists(DB):
        return True
    if time.time() - os.path.getmtime(DB) > 6 * 3600:
        return True
    try:
        db = sqlite3.connect("file:" + DB.replace(chr(92), "/") + "?mode=ro", uri=True)
        head = db.execute("select value from meta where key='head'").fetchone()
        db.close()
    except sqlite3.Error:
        return True
    now = git_lines("rev-parse", "--short", "HEAD")
    return bool(now) and (head is None or head[0] != now[0])


def connect():
    if stale():
        try:
            build(verbose=False)
        except Exception:  # another session is rebuilding or holds the file: use the index that exists
            if not os.path.exists(DB):
                raise
    db = sqlite3.connect("file:" + DB.replace("\\", "/") + "?mode=ro", uri=True)
    db.row_factory = sqlite3.Row
    return db


def normalize(target):
    """Repo-relative path with forward slashes; "" is the repo root."""
    target = str(target).strip().strip('"').strip("'").replace("\\", "/")
    root = ROOT.replace("\\", "/")
    if target.lower().startswith(root.lower()):
        target = target[len(root):]
    target = re.sub(r"/+", "/", target).strip("/")
    while target.startswith("./"):
        target = target[2:]
    return "" if target == "." else target


def exists(path):
    return os.path.exists(os.path.join(ROOT, path))


def like(prefix):
    """LIKE pattern for everything under a directory, with the wildcards of the path escaped."""
    return prefix.replace("!", "!!").replace("%", "!%").replace("_", "!_") + "/%"


def owners_for(path):
    out = []
    for entry in load_curated("owners.json"):
        for glob in split_patterns(entry.get("paths", "")):
            if not path or glob_regex(glob).match(path) or glob.lower().startswith(path.lower() + "/"):
                out.append(entry)
                break
    return out


def findings_for(path):
    return PatternSet(load_curated("findings.json")).covering(path)


def fmt_finding(entry):
    line = f"  - [{entry.get('verdict', 'unchecked')}] {entry.get('action', '')}{' (' + entry['kind'] + ')' if entry.get('kind') else ''}: {entry.get('paths', '')[:300]}"
    if entry.get("evidence"):
        line += f"\n      why: {entry['evidence'][:500]}"
    if entry.get("references"):
        line += f"\n      checked: {entry['references'][:500]}"
    return line


def fmt_owner(entry):
    return f"  - {entry.get('session', '?')} ({entry.get('lane', '')}; {entry.get('since', '')}): {entry.get('rule', 'do not move or rename')}: {entry.get('paths', '')[:300]}"


def q_module(target):
    db = connect()
    target = normalize(target)
    if target in ("FormalRV.lean", "FormalRV"):
        count = db.execute("select count(*) from modules where root_import=1").fetchone()[0]
        return (f"FormalRV.lean is the root of the default `lake build` target: {count} direct imports. "
                "It is a registry, not a module of the index; see docs/maintenance/REPO_CLEANUP_PLAN_2026-10-02.md phase 3.")
    row = db.execute("select * from modules where path=? collate nocase or module=?", (target, target)).fetchone()
    if row is None and not target.endswith(".lean"):
        row = db.execute("select * from modules where path=?", (target.replace(".", "/") + ".lean",)).fetchone()
    if row is None:
        source = db.execute("select * from sources where path=?", (target,)).fetchone()
        if source is None:
            return f"No indexed file `{target}`. Try `search`, or `area` for a directory."
        out = [f"{source['path']}  [git {source['git']}{' tracked' if source['tracked'] else ' UNTRACKED (only copy)'}; modified {source['mtime']}]", f"  component: {source['component'] or '(none)'}",
               f"  doc: {source['doc'] or '(no header comment)'}"]
    else:
        alive = []
        if row["in_root_build"]:
            alive.append("in the default (core) `lake build` target" + (" (imported directly by FormalRV.lean)" if row["root_import"] else ""))
        elif row["in_full_build"]:
            alive.append("built by `lake build FormalRV.Targets.All` (targets: " + (row["targets"] or "?") + "), not by the default core target")
        else:
            alive.append("NOT in any build target: `lake build` does not check it")
        broken = known_failures().get(row["module"])
        out = [f"{row['module']}  ({row['path']})"]
        if broken:
            out.append(f"  BROKEN: failed in the last full build (failing since {broken[0]}): {broken[1]}")
        out += [
               f"  component: {row['component'] or '(none)'}  [{row['status'] or 'unclassified'}]",
               f"  state: {'; '.join(alive)}; git {row['git']}{' tracked' if row['tracked'] else ' UNTRACKED (only copy)'}; modified {row['mtime']}",
               f"  size: {row['lines']} lines, {row['decls']} declarations, sorry outside comments {row['sorry']}, axioms {row['axioms']}; namespace {row['namespace'] or '(none)'}",
               f"  doc: {row['doc'] or '(no module docstring)'}"]
        importers = [r[0] for r in db.execute("select src from edges where dst=? order by src", (row["module"],))]
        out.append(f"  imported by {len(importers)} modules" + (": " + ", ".join(importers[:12]) + (" ..." if len(importers) > 12 else "") if importers else ""))
        imports = [r[0] for r in db.execute("select dst from edges where src=? order by dst", (row["module"],))]
        out.append(f"  imports {len(imports)} project modules" + (": " + ", ".join(imports[:12]) + (" ..." if len(imports) > 12 else "") if imports else ""))
        refs = db.execute("select file, kind from refs where module=? order by file", (row["module"],)).fetchall()
        if refs:
            out.append(f"  named outside Lean imports by {len(refs)} files (a move or delete must update them): "
                       + ", ".join(f"{r['file']} ({r['kind']})" for r in refs[:10]) + (" ..." if len(refs) > 10 else ""))
        names = [r[0] for r in db.execute("select name from decls where module=? order by line limit 25", (row["module"],))]
        if names:
            out.append("  declarations: " + ", ".join(names) + (" ..." if row["decls"] > 25 else ""))
        target = row["path"]
    owners, findings = owners_for(target), findings_for(target)
    if owners:
        out.append("  IN FLIGHT:")
        out.extend("  " + fmt_owner(o) for o in owners)
    if findings:
        out.append("  cleanup findings:")
        out.extend("  " + fmt_finding(f) for f in findings[:6])
    return "\n".join(out)


def q_area(target):
    db = connect()
    target = normalize(target)
    if not os.path.isdir(os.path.join(ROOT, target)):
        return f"`{target}` is not a directory of the repository. Use `module` for a file."
    under = like(target)
    total = db.execute("select count(*), sum(lines), sum(in_root_build), sum(tracked), sum(importers=0 and root_import=0) "
                       "from modules where path like ? escape '!'", (under,)).fetchone()
    out = [f"{target}/: {total[0]} Lean modules, {total[1] or 0} lines; {total[2] or 0} in the default build, "
           f"{total[3] or 0} tracked in git, {total[4] or 0} imported by nothing"]
    flat = db.execute("select count(*) from modules where path like ? escape '!' and path not like ? escape '!'",
                      (under, under + "/%")).fetchone()[0]
    others = db.execute("select suffix, count(*) from sources where path like ? escape '!' group by suffix order by 2 desc", (under,)).fetchall()
    out.append(f"  Lean files directly in this directory: {flat}"
               + ("; other indexed sources below: " + ", ".join(f"{n} {x}" for x, n in others) if others else ""))
    subs = db.execute("select substr(path, ?, instr(substr(path, ?), '/') - 1) as sub, count(*), sum(lines), sum(in_root_build) "
                      "from modules where path like ? escape '!' group by sub order by 2 desc",
                      (len(target) + 2, len(target) + 2, under + "/%")).fetchall()
    if subs:
        out.append("  subdirectories (modules, lines, in build): " + "; ".join(f"{s[0]} ({s[1]}, {s[2]}, {s[3]})" for s in subs[:40]))
    components = PatternSet(load_curated("areas.json")).covering(target)
    if components:
        out.append("  components:")
        if len(components) > 60:
            out.append(f"    (showing 60 of {len(components)}; query a subdirectory for the rest)")
        for entry in components[:60]:
            out.append(f"  - {entry.get('name', '')} [{entry.get('status', '')}]: {entry.get('purpose', '')[:400]}")
            out.append(f"      paths: {entry.get('paths', '')[:300]}")
            if entry.get("entry_points"):
                out.append(f"      reuse: {entry['entry_points'][:300]}")
            if entry.get("add_here"):
                out.append(f"      new code: {entry['add_here'][:300]}")
    owners = owners_for(target)
    if owners:
        out.append("  IN FLIGHT:")
        out.extend(fmt_owner(o) for o in owners)
    findings = findings_for(target)
    if findings:
        out.append(f"  cleanup findings ({len(findings)}):")
        out.extend(fmt_finding(f) for f in findings[:25])
        if len(findings) > 25:
            out.append(f"  ... {len(findings) - 25} more; query a subdirectory or use `findings`")
    return "\n".join(out)


def fts_query(text):
    terms = re.findall(r"[A-Za-z0-9_]+", text)
    expanded = []
    for term in terms:
        parts = re.findall(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+|\d+", term)
        expanded.append(f'"{term}"*' if len(parts) <= 1 else "(" + " OR ".join([f'"{term}"*', "(" + " AND ".join(f'"{p}"*' for p in parts) + ")"]) + ")")
    return expanded


def q_search(text, kind=None, limit=20):
    db = connect()
    terms = fts_query(text)
    if not terms:
        return "Empty query."
    out = []
    exact = db.execute("select name, kind, module, line from decls where name=? or name like ? limit 8", (text.strip(), "%." + text.strip())).fetchall()
    for row in exact:
        out.append(f"[declaration] {row['kind']} {row['name']}  {row['module'].replace('.', '/')}.lean:{row['line']}")
    for joiner in (" AND ", " OR "):
        where = "search match ?" + (" and kind=?" if kind else "")
        args = [joiner.join(terms)] + ([kind] if kind else [])
        try:
            rows = db.execute(f"select kind, ref, snippet(search, 3, '', '', ' ... ', 18) as hit, bm25(search, 0, 0, 8.0, 1.0) as score "
                              f"from search where {where} order by score limit ?", args + [limit]).fetchall()
        except sqlite3.OperationalError as error:
            return f"Bad query: {error}"
        if rows:
            break
    for row in rows:
        if row["kind"] == "module":
            info = db.execute("select in_root_build, in_full_build, component, status, lines from modules where path=?", (row["ref"],)).fetchone()
            tag = f"{'core' if info['in_root_build'] else 'full-build' if info['in_full_build'] else 'off-build'}; {info['status'] or 'unclassified'}; {info['lines']} lines"
            if row["ref"][:-5].replace("/", ".") in known_failures():
                tag += "; BROKEN"
            out.append(f"[module] {row['ref']}  ({tag})  {info['component']}\n    {row['hit']}")
        else:
            out.append(f"[{row['kind']}] {row['ref']}\n    {row['hit']}")
    return "\n".join(out) if out else "No match."


def q_where(text):
    """Where does new code belong: curated components first, then the modules that already do it."""
    db = connect()
    areas = q_search(text, kind="area", limit=6)
    modules = q_search(text, kind="module", limit=8)
    sources = q_search(text, kind="source", limit=5)
    return ("Components whose purpose matches (put new code beside these, reuse their entry points):\n" + areas
            + "\n\nExisting Lean modules that already cover it (extend or reuse before writing a new file):\n" + modules
            + "\n\nCompiler / script / VM sources:\n" + sources)


def q_status(target):
    target = normalize(target)
    out = [f"{target or '(repo root)'}:" + ("" if exists(target) else "  (this path does not exist on disk)")]
    owners, findings = owners_for(target), findings_for(target) if target else []
    out.append("  IN FLIGHT, do not move, rename or delete:" if owners
               else "  in flight: nobody has claimed this path (check ListAgents before a move anyway)")
    out.extend(fmt_owner(o) for o in owners)
    if findings and owners:
        out.append("  cleanup findings (NOT ACTIONABLE while the path is claimed above):")
    else:
        out.append("  cleanup findings:" if findings else "  cleanup findings: none recorded; absence is not permission to delete")
    out.extend(fmt_finding(f) for f in findings[:30])
    if len(findings) > 30:
        out.append(f"  ... {len(findings) - 30} more; use `findings`")
    db = connect()
    row = db.execute("select count(*), sum(in_root_build), sum(tracked), sum(external_refs>0) from modules where path=? or path like ? escape '!'",
                     (target, like(target))).fetchone()
    if row[0]:
        out.append(f"  Lean modules here: {row[0]}; {row[1]} in the default build; {row[2]} tracked in git; {row[3]} named by scripts/OCaml/CI")
    db.close()
    return "\n".join(out)


def q_owners():
    entries = load_curated("owners.json")
    return "\n".join(fmt_owner(e) for e in entries) if entries else "No path is claimed."


def q_stats():
    db = connect()
    meta = dict(db.execute("select key, value from meta").fetchall())
    out = [f"index built {meta.get('built')} at {meta.get('head')}: {meta.get('modules')} Lean modules, {meta.get('lines')} lines, "
           f"{meta.get('in_root_build')} in the default (core) build, {meta.get('in_full_build')} in FormalRV.Targets.All"]
    for row in db.execute("select substr(path, 1, instr(substr(path, 10), '/') + 8) as top, count(*), sum(lines), sum(in_root_build), "
                          "sum(tracked) from modules group by top order by 2 desc"):
        out.append(f"  {row[0]:28s} {row[1]:5d} modules {row[2]:8d} lines {row[3]:5d} in build {row[4]:5d} tracked")
    return "\n".join(out)


def q_dependents(target, limit=40):
    """Everything that must be edited if `target` is moved, renamed or deleted. `--all` after the path lists everything."""
    full = False
    if target.strip().endswith("--all"):
        target, full = target.strip()[:-5], True
    db = connect()
    target = normalize(target)
    rows = db.execute("select module, path from modules where path=? or module=? or path=? or path like ? escape '!'",
                      (target, target, target.replace(".", "/") + ".lean" if not target.endswith(".lean") else target, like(target))).fetchall()
    if not rows:
        db.close()
        return (f"No Lean module at `{target}`. The index holds import and name references for Lean modules only; "
                "for OCaml, Python and script files search for the file name with Grep (dune stanzas, `open`, imports, CI).")
    inside = {r["module"] for r in rows}
    importers, refs, listed = set(), set(), 0
    for module in inside:
        importers.update(r[0] for r in db.execute("select src from edges where dst=?", (module,)) if r[0] not in inside)
        refs.update(r[0] for r in db.execute("select file from refs where module=?", (module,)))
        listed += db.execute("select root_import from modules where module=?", (module,)).fetchone()[0]
    db.close()
    broken = sorted(set(inside) & set(known_failures()))
    out = [f"{target}: {len(inside)} modules ({len(broken)} broken in the last full build); {len(importers)} Lean modules outside import them; {listed} are listed in FormalRV.lean; "
           f"{len(refs)} non-import files name them. References built from path pieces at run time are not detected."]
    for title, items in (("importers", sorted(importers)), ("named by", sorted(refs))):
        if full:
            out.append(f"  {title}:")
            out.extend("    " + item for item in items)
        else:
            out.append(f"  {title}: " + ", ".join(items[:limit]) + (f" ... ({len(items) - limit} more; add --all)" if len(items) > limit else ""))
    return "\n".join(out)


def q_findings(verdict=""):
    """Cleanup findings, optionally only one verdict: confirmed-safe, refuted-in-use, needs-owner, uncertain, unchecked."""
    verdict = verdict.strip().lower()
    entries = [e for e in load_curated("findings.json") if not verdict or e.get("verdict") == verdict]
    counts = {}
    for entry in load_curated("findings.json"):
        counts[entry.get("verdict", "unchecked")] = counts.get(entry.get("verdict", "unchecked"), 0) + 1
    head = "findings by verdict: " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items()))
    if verdict and not entries:
        return head + f"\n  no finding has verdict `{verdict}`"
    return "\n".join([head] + [fmt_finding(e) for e in entries])


def q_lint():
    """Curated entries whose paths yield no glob, or whose globs match nothing on disk."""
    import glob as globbing
    out = []
    for name in ("owners.json", "areas.json", "findings.json"):
        for index, entry in enumerate(load_curated(name)):
            globs = split_patterns(entry.get("paths", ""))
            if not globs:
                out.append(f"{name}[{index}]: no usable glob in `{entry.get('paths', '')[:120]}`")
                continue
            dead = [g for g in globs if not globbing.glob(os.path.join(ROOT, g), recursive=True)
                    and not globbing.glob(os.path.join(ROOT, g.rstrip("*").rstrip("/")))]
            if dead and (name == "owners.json" or len(dead) == len(globs)):
                out.append(f"{name}[{index}]: matches nothing on disk: {', '.join(dead[:6])}")
    out = ["\n".join(out) if out else "curated data: every entry matches something."]
    try:
        out.append(q_outside()[0].splitlines()[-1] + "  (details: `outside`)")
    except SystemExit as missing:
        out.append(str(missing))
    return "\n".join(out)


def q_outside(option=""):
    """The modules outside every build target against the frozen list docs/codemap/outside_targets.txt:
    (text, ok).  A module outside the targets that is not listed is new unbuilt code; a listed module that
    was deleted or has joined a target is a stale line.  `--prune` deletes the stale lines (the list only shrinks)."""
    import contextlib
    import io
    checks = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "checks"))
    if checks not in sys.path:
        sys.path.insert(0, checks)
    import ratchet                      # the baseline comparison every duplication guard shares
    imports = lean_imports()
    outside = outside_targets(imports)
    listed = [site for site, _note in ratchet.read_baseline(OUTSIDE_LIST)]
    new, stale = ratchet.compare(outside, listed)
    if option.strip() == "--prune" and stale:
        path = os.path.join(ROOT, OUTSIDE_LIST)
        with open(path, encoding="utf-8") as handle:
            kept = [line for line in handle if (line.split("#", 1)[0].split() or [""])[0] not in stale]
        with open(path, "w", encoding="utf-8", newline="\n") as handle:
            handle.writelines(kept)
        listed, stale = [m for m in listed if m not in stale], []
    where = {m: m.replace(".", "/") + ".lean" for m in new}
    buffer = io.StringIO()
    with contextlib.redirect_stdout(buffer):
        if new:
            print("No build target reaches these modules, so `lake build` does not check them.  Import each from a")
            print("module under FormalRV/Targets/ (or from the module that needs it), or delete it.")
        ok = ratchet.report("module outside every build target", new, stale, where, OUTSIDE_LIST,
                            gone="deleted, or reached by a build target now")
        ratchet.summary("modules outside targets", ok,
                        f"{len(outside)} of {len(imports)} modules outside FormalRV.lean and {FULL_TARGET}; list {len(listed)}")
    return buffer.getvalue().rstrip("\n"), ok


COMMANDS = {"search": q_search, "module": q_module, "area": q_area, "where": q_where, "status": q_status,
            "dependents": q_dependents}


def main(argv):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if len(argv) < 2 or argv[1] in ("-h", "--help"):
        print(__doc__)
        return 0
    command, rest = argv[1], " ".join(argv[2:])
    if command == "build":
        build()
    elif command == "owners":
        print(q_owners())
    elif command == "findings":
        print(q_findings(rest))
    elif command == "lint":
        print(q_lint())
    elif command == "outside":
        text, ok = q_outside(rest)
        print(text)
        return 0 if ok else 1
    elif command == "stats":
        print(q_stats())
    elif command in COMMANDS:
        if not rest:
            print(f"usage: codemap.py {command} <argument>")
            return 2
        print(COMMANDS[command](rest))
    else:
        print(f"unknown command `{command}`")
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
