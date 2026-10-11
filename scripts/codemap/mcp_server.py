"""MCP server (stdio, standard library only) exposing the FormalRV code map to every agent.

Registered in `.mcp.json` at the repo root as `formalrv-codemap`. The tools are read-only views of
scripts/codemap/codemap.py; `codemap_refresh` rebuilds the disposable index from the working tree.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import codemap  # noqa: E402

INSTRUCTIONS = (
    "Code map of the FormalRV repository. Before writing a new file call codemap_where (where does this belong, "
    "what already does it). Before moving, renaming or deleting anything call codemap_status and codemap_dependents "
    "(who owns it, what names it outside Lean imports). codemap_module explains one file; codemap_area one directory; "
    "codemap_search finds modules, declarations, OCaml/Python sources and components by words. Curated facts live in "
    "docs/codemap/{areas,findings,owners}.json: update them in the same change that moves code or claims a path."
)

TEXT = {"type": "string"}
TOOLS = [
    ("codemap_search", "Find Lean modules, declarations, OCaml/Python/script sources, components and cleanup findings by words "
     "(CamelCase names are split, prefixes match). Optional kind: module, source, area, finding.",
     {"query": TEXT, "kind": TEXT}, ["query"], lambda a: codemap.q_search(a["query"], a.get("kind") or None)),
    ("codemap_where", "Where new code of a given kind belongs: the matching components with their entry points, and the existing "
     "modules and sources that already cover it. Call before creating a file.",
     {"description": TEXT}, ["description"], lambda a: codemap.q_where(a["description"])),
    ("codemap_module", "Everything about one file (repo path or Lean module name): component, purpose, whether it is in the default "
     "build, tracked in git, its importers, the scripts/OCaml/CI files that name it, owners in flight, cleanup findings.",
     {"target": TEXT}, ["target"], lambda a: codemap.q_module(a["target"])),
    ("codemap_area", "One directory: counts, subdirectories, its components (purpose, reuse, where new code goes), owners in flight "
     "and cleanup findings.", {"path": TEXT}, ["path"], lambda a: codemap.q_area(a["path"])),
    ("codemap_status", "Is this path legacy, a duplicate or a delete candidate, what was checked, and is a live session working on it. "
     "Call before any move, rename or delete. No finding is not permission to delete.",
     {"path": TEXT}, ["path"], lambda a: codemap.q_status(a["path"])),
    ("codemap_dependents", "What must be edited if a Lean file or directory is moved, renamed or deleted (append --all for full lists): outside Lean importers, "
     "FormalRV.lean entries, and scripts/OCaml/CI files naming the modules.",
     {"path": TEXT}, ["path"], lambda a: codemap.q_dependents(a["path"])),
    ("codemap_findings", "Cleanup findings of the last inventory, optionally one verdict: confirmed-safe, refuted-in-use, needs-owner, "
     "uncertain, unchecked.", {"verdict": TEXT}, [], lambda a: codemap.q_findings(a.get("verdict") or "")),
    ("codemap_owners", "Paths claimed by live sessions (docs/codemap/owners.json).", {}, [], lambda a: codemap.q_owners()),
    ("codemap_lint", "Curated entries (areas, findings, owners) whose paths match nothing, and whether the frozen list of "
     "modules outside every build target is still true.", {}, [], lambda a: codemap.q_lint()),
    ("codemap_stats", "Index age and per-directory totals.", {}, [], lambda a: codemap.q_stats()),
    ("codemap_refresh", "Rebuild the index from the working tree (about 30 s; reads files only). Call after moving or adding files.",
     {}, [], lambda a: (codemap.build(verbose=False), codemap.q_stats())[1]),
]


SUPPORTED = ("2025-06-18", "2025-03-26", "2024-11-05")


def error(ident, code, text):
    return {"jsonrpc": "2.0", "id": ident, "error": {"code": code, "message": text}}


def handle(message):
    if not isinstance(message, dict):
        return error(None, -32600, "a request must be a JSON object")
    method, ident = message.get("method"), message.get("id")
    if not isinstance(method, str):
        return None  # a response or a malformed message: nothing to answer
    params = message.get("params")
    if params is None:
        params = {}
    if not isinstance(params, dict):
        return None if ident is None else error(ident, -32602, "params must be an object")
    if ident is None:
        return None  # notifications are never answered and never run a tool
    if method == "initialize":
        version = params.get("protocolVersion")
        return {"jsonrpc": "2.0", "id": ident, "result": {
            "protocolVersion": version if version in SUPPORTED else SUPPORTED[0], "capabilities": {"tools": {}},
            "serverInfo": {"name": "formalrv-codemap", "version": "1"}, "instructions": INSTRUCTIONS}}
    if method == "ping":
        return {"jsonrpc": "2.0", "id": ident, "result": {}}
    if method == "tools/list":
        return {"jsonrpc": "2.0", "id": ident, "result": {"tools": [
            {"name": name, "description": description,
             "inputSchema": {"type": "object", "properties": properties, "required": required}}
            for name, description, properties, required, _ in TOOLS]}}
    if method == "tools/call":
        for name, _, properties, required, run in TOOLS:
            if name == params.get("name"):
                arguments = params.get("arguments")
                if arguments is None:
                    arguments = {}
                if not isinstance(arguments, dict):
                    return error(ident, -32602, "arguments must be an object")
                bad = [key for key in properties if key in arguments and not isinstance(arguments[key], str)]
                missing = [key for key in required if not arguments.get(key)]
                try:
                    if bad:
                        text, failed = f"argument must be a string: {', '.join(bad)}", True
                    elif missing:
                        text, failed = f"missing argument: {', '.join(missing)}", True
                    else:
                        text, failed = run(arguments), False
                except Exception as problem:  # reported to the caller, the server keeps running
                    text, failed = f"{type(problem).__name__}: {problem}", True
                return {"jsonrpc": "2.0", "id": ident, "result": {"content": [{"type": "text", "text": text}], "isError": failed}}
        return error(ident, -32602, f"unknown tool {params.get('name')}")
    return error(ident, -32601, f"unknown method {method}")


def answer(line):
    try:
        message = json.loads(line)
    except json.JSONDecodeError:
        return error(None, -32700, "parse error")
    try:
        if isinstance(message, list):
            replies = [reply for reply in map(handle, message) if reply is not None]
            return replies or None
        return handle(message)
    except Exception as problem:
        return error(None, -32603, f"internal error: {type(problem).__name__}: {problem}")


def main():
    stdin = open(sys.stdin.fileno(), encoding="utf-8", newline="\n", closefd=False)
    stdout = open(sys.stdout.fileno(), "w", encoding="utf-8", newline="\n", closefd=False)
    for line in stdin:
        line = line.strip()
        if not line:
            continue
        reply = answer(line)
        if reply is not None:
            stdout.write(json.dumps(reply, ensure_ascii=False) + "\n")
            stdout.flush()


if __name__ == "__main__":
    main()
