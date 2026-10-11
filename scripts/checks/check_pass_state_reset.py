#!/usr/bin/env python3
"""A staged compile pass starts from fresh module state (owner decision 2026-10-10).

Sysc.compile_shared calls every sysc module's `reset` first thing (Sysc.reset_pass_state), so a pass
is a function of its arguments: the pass `local-rounds` runs after a helper keeps its routes is the
compile `keep-routes` names, byte for byte (compiler/test/pass_state.ml).  That holds only while
every counter, table and memo a module keeps at module level is restored by its `reset`.

This check reads compiler/lib/qec_to_sys/sysc*.ml and fails when a module-level `ref`, table or
array is neither named in its module's `reset` nor listed below with the reason it is kept.

usage: python scripts/checks/check_pass_state_reset.py [REPO_ROOT]
"""
import os
import re
import sys

ROOT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
DIR = os.path.join(ROOT, "compiler", "lib", "qec_to_sys")

# module-level state a pass keeps, and why
KEPT = {
    "sysc.ml": {"point": "the caller sets it before a compile"},
    "sysc_expand.ml": {
        "explicit_maintenance": "the caller sets it before a compile",
        "round_room": "a hook the driver assigns every pass",
    },
    "sysc_lin.ml": {
        "split_ref": "a hook wired at start-up",
        "lemmas_ref": "a hook wired at start-up",
        "monus_forms": "a hook wired at start-up",
        "facts_gen": "stamps memo entries: it must never repeat",
        "cert_seen": "the certificate export writes each certificate once per process",
    },
    "sysc_prove.ml": {
        "aux_ge": "a hook wired at start-up",
        "sum_bodies_equal": "a hook wired at start-up",
    },
    "sysc_machine.ml": {"factory_holds": "an option flag the driver assigns every pass"},
}

STATE = re.compile(
    r"(?:^let|\band)\s+([a-zA-Z_0-9']+)(\s*:[^=]*?)?\s*=\s*"
    r"(ref\b|Hashtbl\.create|[A-Z][A-Za-z_.]*\.create\b|Array\.make|Queue\.create|Stack\.create|Buffer\.create)"
)
RESET = re.compile(r"^let reset \(\) =\n((?:  .*\n?)+)", re.M)


def main() -> int:
    missing = []
    stale = []
    total = 0
    for name in sorted(os.listdir(DIR)):
        if not (name.startswith("sysc") and name.endswith(".ml")):
            continue
        with open(os.path.join(DIR, name), encoding="utf-8") as fh:
            src = fh.read().replace("\r\n", "\n")
        names = [m.group(1) for line in src.split("\n") if line.startswith("let ") for m in STATE.finditer(line)]
        found = RESET.search(src)
        body = found.group(1) if found else ""
        kept = KEPT.get(name, {})
        for n in names:
            total += 1
            in_reset = re.search(r"(?<![A-Za-z_0-9'.])" + re.escape(n) + r"(?![A-Za-z_0-9'])", body) is not None
            if not in_reset and n not in kept:
                missing.append(f"{name}: `{n}` is module-level state that `reset` does not restore")
        for n in kept:
            if n not in names:
                stale.append(f"{name}: `{n}` is listed as kept but is not module-level state of the file")
    for line in missing + stale:
        print(line)
    print(f"pass state: {total} module-level state items in sysc*.ml, {len(missing)} not reset, {len(stale)} stale entries")
    return 1 if missing or stale else 0


if __name__ == "__main__":
    sys.exit(main())
