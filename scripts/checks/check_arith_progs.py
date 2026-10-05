#!/usr/bin/env python3
"""check_arith_progs.py — EVERY `.prog` UNDER `FormalRV/Arithmetic/` PARSES AND CHECKS.

  ★ WHY THIS EXISTS.  The Arithmetic port writes `.prog` files next to the Lean they transcribe.
  A `.prog` is not a Lean dependency, so NOTHING builds it: it can be syntactically broken, or
  parse into a different circuit than it reads as, and every `lake build` stays green.  This runs
  the REAL readers over every one of them.

  ★ WHAT IT RUNS, and both halves matter:
      `prog_env`        — `Parser.parseChecked` + `checkFile`: the grammar AND the declaration
                          checks (wire bounds, call arity, the record discipline, `@map` mandatory).
      `qparmspec_defs`  — the SPEC column: the `define` table, and every `spec` block's five lines.
  A file that only satisfies the first is a program nobody has specified.

  ⚠⚠ IT MUST BE `lake env lean`, NOT `lake build`.  Lake's module trace is the source hash plus
  the imports' traces, with no input-file list, so a `.prog` edit does NOT invalidate an olean and
  `lake build` REPLAYS a stale verdict.  `touch` does not help either (lake hashes content).
  Direct elaboration has no olean to replay.  This is the same reason CI runs `ParserCheck.lean`
  through `lake env lean`.

  ⚠ THE FILE LIST IS A GLOB, DELIBERATELY.  `survey_basis_rows.py:29`,
  `check_gadget_body_scope.py:20` and `check_one_grammar.py` all carry HARDCODED lists, and a
  rename or an addition silently drops a file from those (`renames-silently-disable-check-scripts`).
  A port that adds files continuously cannot afford that, so this one discovers them.

  usage:  python scripts/checks/check_arith_progs.py
  exit 1 if any file is refused by either reader.
"""
import io, os, re, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # scripts/, home of program_sources
from program_sources import is_stage_folder

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ARITH = os.path.join(ROOT, "FormalRV", "Arithmetic")


def progs():
    """every `.prog` under FormalRV/Arithmetic/, EXCEPT other sessions' scratch trees.

    ⚠⚠ `_scratch_*` DIRECTORIES ARE TRANSIENT AND THEY RACE THIS SCRIPT.  Sessions working on a
    lane drop a scratch copy of a `.prog` under `FormalRV/Arithmetic/_scratch_<topic>/`, work on
    it, and delete it.  Measured 2026-08-24: the walk enumerated
    `_scratch_cuccaro-boundedreduce/cuccaro.prog`, the directory vanished before `lake env lean`
    ran, and the check failed with `no such .prog file` — a RED gate caused by nothing in the
    repository.  They also inflate every count: the spec-gap counter read `gap=9` off a scratch
    copy of a file whose real gap was 7.
    ★ Excluding them is not hiding work — a scratch copy is by construction a duplicate of a file
    already in the list, so nothing it contains goes unchecked."""
    out = []
    for dp, dirs, fs in os.walk(ARITH):
        out += [os.path.relpath(os.path.join(dp, d), ROOT).replace(os.sep, "/") for d in dirs
                if d.endswith(".prog") and is_stage_folder(os.path.join(dp, d))]
        dirs[:] = [d for d in dirs if not d.startswith("_scratch") and not is_stage_folder(os.path.join(dp, d))]
        for f in sorted(fs):
            if f.endswith(".prog"):
                out.append(os.path.relpath(os.path.join(dp, f), ROOT).replace(os.sep, "/"))
    return sorted(out)


def main():
    files = progs()
    if not files:
        print("check_arith_progs: no .prog files under FormalRV/Arithmetic/ — nothing checked.")
        print("  ⚠ That is a FINDING, not a pass: PLAN_ARITHMETIC_PORT.md owes ~130 gadgets here.")
        return 0

    lines = ["import FormalRV.QParamSpec.QParamFromProg",
             "import FormalRV.QParamSpec.FromProg", ""]
    for i, f in enumerate(files):
        lines.append('prog_env       ag%d from "%s"' % (i, f))
        lines.append('qparmspec_defs ad%d from "%s"' % (i, f))
    lines.append("")
    for i, f in enumerate(files):
        lines.append('#eval IO.println s!"  ok  %-52s {ag%d.length} gadgets, {ad%d.length} defines"'
                     % (f, i, i))
    src = "\n".join(lines) + "\n"

    # ⚠ the generated file lives in the REPO, not /tmp: `lake env lean` resolves the `.prog` paths
    #   relative to the working directory, and a temp file elsewhere would still work — but keeping
    #   it here makes a failure reproducible by hand with the exact same command.
    tmp = os.path.join(ROOT, ".arith_prog_check.lean")
    io.open(tmp, "w", encoding="utf-8", newline="\n").write(src)
    try:
        print("check_arith_progs — %d file(s), through `lake env lean` (no olean to replay)"
              % len(files))
        r = subprocess.run(["lake", "env", "lean", tmp], cwd=ROOT,
                           capture_output=True, text=True, encoding="utf-8", errors="replace")
        out = (r.stdout or "") + (r.stderr or "")
        # separate REFUSALS from Lean's ordinary noise, so a broken file is attributable
        refusals = [l for l in out.split("\n") if "REFUSED" in l or "error" in l.lower()]
        for l in out.split("\n"):
            if l.strip().startswith("ok "):
                print(l)
        if r.returncode != 0 or refusals:
            print()
            # ⚠⚠ THIS USED TO PRINT `len(files)` — the TOTAL — as if every file had failed, and it
            #   printed it even when `refusals` was EMPTY.  Measured 2026-08-24: a transient olean
            #   deletion under a concurrent `lake build` made this say "REFUSED — 18 file(s) did not
            #   survive both readers" with ZERO refusal lines under it, while the very next run of
            #   the same command was green.  Reading that as "my edit broke 18 files" is the natural
            #   mistake and it is the script's fault.  Report what actually happened: how many files
            #   the reader NAMED, and — separately — whether the harness itself fell over.
            ok_count = len([l for l in out.split("\n") if l.strip().startswith("ok ")])
            named = sorted({f for f in files if any(f in l for l in refusals)})
            if refusals:
                print("REFUSED — %d of %d file(s) named in an error; %d read ok:"
                      % (len(named) if named else len(refusals), len(files), ok_count))
                for l in refusals[:40]:
                    print("   " + l.strip()[:220])
            else:
                print("HARNESS FAILED — lean exited %d with NO error line, and %d of %d file(s)"
                      % (r.returncode, ok_count, len(files)))
                print("  still read ok.  This is NOT a refusal.  The usual cause is another")
                print("  session deleting an olean mid-run (`object file … does not exist`),")
                print("  which is indistinguishable from a real failure — RE-RUN against a")
                print("  settled build before believing it.")
            print()
            print("  reproduce with:  lake env lean %s" % os.path.basename(tmp))
            return 1
        print()
        print("all %d Arithmetic .prog file(s) parse, check, and carry a readable spec column"
              % len(files))
        return 0
    finally:
        if os.path.exists(tmp) and "--keep" not in sys.argv:
            os.remove(tmp)


if __name__ == "__main__":
    sys.exit(main())
