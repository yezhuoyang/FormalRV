"""Pages that are documents of the repository, so that each text has one source.

A page of the site that consists of the line `<!-- document: PATH -->` is the Markdown file at PATH.
Its links lead to the page of the site that shows the target, or else to GitHub.  The line
`<!-- theorems -->` stands for the headline theorems, read from `FormalRVChallenge/Statements`.
"""

from __future__ import annotations

import posixpath
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
GITHUB = "https://github.com/yezhuoyang/FormalRV"
MARK = re.compile(r"(?m)^<!-- document: (\S+) -->$")
LINK = re.compile(r"(?<!\\)\]\(([^()\s]+)\)")
FENCE = re.compile(r"(?ms)^ *(`{3,}|~{3,}).*?^ *\1 *$")
THEOREMS = "<!-- theorems -->"
STATEMENTS = "FormalRVChallenge/Statements"
STATEMENT = re.compile(r"(?ms)^/-- ((?:(?!-/).)*?)-/\n(theorem (\S+).*?) :=\s*sorry")
FIRST = {
    "Core": "Logic, arithmetic, codes and schedules",
    "Compiler": "The compiler",
    "Shor": "Shor’s algorithm",
}
TITLE = re.compile(r"(?<=[a-z])(?=[A-Z0-9])")
NAVIGATION = re.compile(r"\A(# .+\n)\n\[[^\n]* · (?:[^\n]+\n)+")


def find(app) -> dict[str, str]:
    """The page of the site for each document, by its path in the repository."""
    found = {}
    for page in Path(app.srcdir).rglob("*.md"):
        if mark := MARK.search(page.read_text(encoding="utf-8")):
            found[mark[1]] = page.relative_to(app.srcdir).with_suffix("").as_posix()
    return found


def address(target: str, document: str, pages: dict[str, str]) -> str:
    """Where a link of `document` leads on the site."""
    if re.match(r"[a-z]+:|#", target):
        return target
    path, hash_, part = target.partition("#")
    path = posixpath.normpath(posixpath.join(posixpath.dirname(document), path))
    for name in (path, posixpath.join(path, "README.md")):
        if name in pages:
            return f"/{pages[name]}.md{hash_}{part}"
    if not (ROOT / path).exists():
        raise FileNotFoundError(f"{document} links to {target}, which does not exist")
    kind = "tree" if (ROOT / path).is_dir() else "blob"
    return f"{GITHUB}/{kind}/main/{path}{hash_}{part}"


def text_of(document: str, pages: dict[str, str]) -> str:
    """The document as a page: without its line of links, and with links that hold on the site."""
    text = (ROOT / document).read_text(encoding="utf-8")
    text = NAVIGATION.sub(r"\1", text, count=1)

    def outside(part: str) -> str:
        part = LINK.sub(lambda link: f"]({address(link[1], document, pages)})", part)
        return re.sub(r"\$`(.+?)`\$", r"$\1$", part)

    out, at = [], 0
    for fence in FENCE.finditer(text):
        out += [outside(text[at : fence.start()]), fence[0]]
        at = fence.end()
    return "".join([*out, outside(text[at:])])


def theorems() -> str:
    """Every headline theorem: its docstring, its statement, and where it stands."""
    files = sorted((ROOT / STATEMENTS).glob("*.lean"), key=lambda f: (f.stem not in FIRST, f.stem))
    out = []
    for file in files:
        text = file.read_text(encoding="utf-8")
        found = list(STATEMENT.finditer(text))
        if len(found) != len(re.findall(r"(?m)^theorem ", text)):
            raise ValueError(f"{file.name} has a theorem without a docstring or without `:= sorry`")
        out.append(f"## {FIRST.get(file.stem) or TITLE.sub(' ', file.stem)}\n")
        for theorem in found:
            line = text.count("\n", 0, theorem.start(2)) + 1
            place = f"{GITHUB}/blob/main/{STATEMENTS}/{file.name}#L{line}"
            out += [
                f"### `{theorem[3]}`\n",
                f"{theorem[1].strip()}\n",
                ":::{dropdown} Statement in Lean",
                f"```lean\n{theorem[2]}\n```\n[Source]({place})\n:::\n",
            ]
    return "\n".join(out)


def expand(app, page: str, source: list[str]) -> None:
    """Put the document in the place of its mark."""
    if mark := MARK.search(source[0]):
        app.env.note_dependency(str(ROOT / mark[1]), docname=page)
        source[0] = MARK.sub(lambda _: text_of(mark[1], app.config.documents_found), source[0])
    if THEOREMS in source[0]:
        for file in (ROOT / STATEMENTS).glob("*.lean"):
            app.env.note_dependency(str(file), docname=page)
        source[0] = source[0].replace(THEOREMS, theorems())


def edit_the_document(app, page: str, template, context: dict, doctree) -> None:
    """Let "Edit on GitHub" of such a page lead to the document."""
    documents = {shown: document for document, shown in app.config.documents_found.items()}
    if page in documents:
        link = f"{GITHUB}/edit/main/{documents[page]}"
        context["get_edit_provider_and_url"] = lambda: ("GitHub", link)


def setup(app) -> dict:
    """Register the two hooks."""
    app.add_config_value("documents_found", {}, "env", types=(dict,))
    app.connect("builder-inited", lambda app: setattr(app.config, "documents_found", find(app)))
    app.connect("source-read", expand)
    app.connect("html-page-context", edit_the_document, priority=900)
    return {"version": "1", "parallel_read_safe": True}
