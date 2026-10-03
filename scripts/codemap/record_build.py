"""Record the failing modules of a lake build log into docs/codemap/known_failures.tsv.

Usage: python scripts/codemap/record_build.py <lake build log> [--date YYYY-MM-DD]
The code map shows these modules as BROKEN in `module`, `search` and `dependents` output. Run it after every
full build (`lake build FormalRV.Targets.All`) so the list stays current: a module that built green is dropped.
"""
import os, re, sys, time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
OUT = os.path.join(ROOT, "docs", "codemap", "known_failures.tsv")


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    date = argv[argv.index("--date") + 1] if "--date" in argv else time.strftime("%Y-%m-%d")
    log = open(argv[1], encoding="utf-8", errors="replace").read()
    failed = re.findall(r"^✖ \[\d+/\d+\] Building (\S+)", log, re.M)
    green = set(re.findall(r"^[✔⚠ℹ] \[\d+/\d+\] (?:Built|Replayed) (\S+)", log, re.M))
    old = {}
    if os.path.exists(OUT):
        for line in open(OUT, encoding="utf-8").read().splitlines()[1:]:
            parts = line.split("\t")
            if len(parts) >= 3:
                old[parts[0]] = parts
    rows = {}
    for module in failed:
        start = log.find("Building " + module)
        error = re.search(r"error: (\S+?):(\d+):\d+: (.{0,160})", log[start:start + 6000])
        first = f"{error.group(1)}:{error.group(2)}: {error.group(3).strip()}" if error else "(no error line found)"
        since = old[module][1] if module in old else date
        rows[module] = [module, since, first.replace("\t", " ")]
    for module, parts in old.items():
        if module not in rows and module not in green:
            rows[module] = parts  # not rebuilt by this log: keep the earlier record
    with open(OUT, "w", encoding="utf-8", newline="\n") as handle:
        handle.write("module\tfailing_since\tfirst_error\n")
        for module in sorted(rows):
            handle.write("\t".join(rows[module]) + "\n")
    print(f"{len(rows)} failing modules recorded ({len(failed)} in this log, {len(set(old) & green)} fixed since the last record) -> {OUT}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
