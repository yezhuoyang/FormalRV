#!/usr/bin/env python3
"""The duplication guards, all of them: one line per category, exit 1 if any fails.

The owner's rule is one syntax, one semantics, one Hoare logic, one resource evaluator, one
specification language and one lemma per concept.  Each category has a guard that is a ratchet
(`scripts/checks/ratchet.py`): it fails on a NEW copy that is not in its baseline, and on a
baseline entry that no longer exists, so a baseline can only shrink.  This script runs them and
prints the line each prints for its categories:

  category                 guard                                         baseline
  ------------------------ --------------------------------------------- ------------------------------------------
  syntaxes per layer       scripts/checks/check_one_syntax_per_layer.py  BASELINE in the script
  readers and printers     scripts/checks/check_one_grammar.py           READERS, PRINTERS in the script
  semantics per IR         scripts/checks/check_semantics_rails.py       FormalRV/QParam/SEMANTICS_ALLOWLIST.txt,
                                                                         FormalRV/QParamPPM/SEMANTICS_ALLOWLIST.txt
  consolidated concepts    scripts/checks/check_one_semantics.py         scripts/checks/one_semantics_baseline.txt
  Hoare triples            (the same)                                    (the same)
  cost functions per IR    (the same)                                    (the same)
  listing evaluators       (the same)                                    (the same)
  spec languages           scripts/checks/check_spec_one_home.py         PIECES in the script
  duplicate lemmas         scripts/check_duplicate_theorems.py --check   scripts/checks/duplicate_theorems_baseline.txt
  modules outside targets  scripts/codemap/codemap.py outside            docs/codemap/outside_targets.txt

The guards read source text only: no Lean build is needed, and the whole run takes well under a
minute.  A guard that exits 0 without printing its lines counts as failed, so a guard that stopped
checking cannot pass here.

    python3 scripts/check_duplication.py             # the table; the output of a failed guard follows it
    python3 scripts/check_duplication.py --verbose   # every guard's full output
"""
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "checks"))
import ratchet

# (script, arguments, the number of category lines it must print)
GUARDS = [
    ("scripts/checks/check_one_syntax_per_layer.py", [], 1),
    ("scripts/checks/check_one_grammar.py", [], 1),
    ("scripts/checks/check_semantics_rails.py", [], 1),
    ("scripts/checks/check_one_semantics.py", [], 4),
    ("scripts/checks/check_spec_one_home.py", [], 1),
    ("scripts/check_duplicate_theorems.py", ["--check"], 1),
    ("scripts/codemap/codemap.py", ["outside"], 1),
]


def main(argv):
    ratchet.utf8_stdout()
    verbose = "--verbose" in argv
    env = dict(os.environ, PYTHONIOENCODING="utf-8")
    started, failed, outputs, categories = time.time(), [], [], 0
    for script, arguments, expected in GUARDS:
        command = " ".join([script] + arguments)
        t0 = time.time()
        run = subprocess.run([sys.executable, os.path.join(ratchet.ROOT, script)] + arguments, cwd=ratchet.ROOT,
                             env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
        output = run.stdout + run.stderr
        lines = [line for line in output.splitlines() if line.startswith(ratchet.SUMMARY)]
        for line in lines:
            print(line)
        categories += len(lines)
        problem = ""
        if run.returncode != 0:
            problem = f"exit {run.returncode}"
        elif len(lines) != expected:
            problem = f"exit 0 but {len(lines)} of its {expected} category line(s)"
        if problem:
            failed.append(command)
            if len(lines) != expected:
                ratchet.summary(os.path.basename(script), False, f"{problem}: the guard did not report")
        if problem or verbose:
            outputs.append((command, f"{problem or 'exit 0'}, {time.time() - t0:.1f} s", output))
    for command, status, output in outputs:
        print(f"\n===== {command}  ({status})")
        print(output.rstrip("\n"))
    elapsed = time.time() - started
    if failed:
        print(f"\nduplication guards: FAILED ({len(failed)} of {len(GUARDS)}): {', '.join(failed)}  [{elapsed:.1f} s]")
        return 1
    print(f"\nduplication guards: {categories} categories from {len(GUARDS)} guards, all OK  [{elapsed:.1f} s]")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
