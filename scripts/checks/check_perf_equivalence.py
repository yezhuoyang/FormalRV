"""Equivalence checks for performance changes to the resource VM and the staged compiler.

A performance change must not change any verdict or any listing.  Each check runs a BASE binary
(built from the tree before the change) and a CAND binary (after it) on the same inputs and
requires the same answers:

  vm-corpus        every .sysprog program of the repository (stage folders through the shared
                   reader), under five VM configurations (default, measured services, abstract
                   table arguments, classical memory on, classical memory with measured services):
                   the same exit code and the same verdict JSON.
  vm-random        the generated cases of ftq_vm/differential (every generator, in its loop,
                   flat_calls and flat_inline forms, under every runner configuration).
  compiler-corpus  every FormalRV/Examples .qec with a .machine and .sysspec beside it, compiled by
                   qec_sys_staged under three option profiles: the same exit code, a byte-identical
                   listing, the same checker report and the same refusal line.

The verdict fields that are not results are dropped before comparing: `cpu_seconds`, `source`
and the VM's work counters (`summary_nodes_visited`, `cached_gadget_instances`,
`summary_cache_hits`; vm-corpus reports changes of these separately).  A paper listing is
checked the same way, one at a time, with the VM's own command (see docs/design/VM_COMPILER_PERFORMANCE.md).

usage (repository root):
  python scripts/checks/check_perf_equivalence.py vm-corpus BASE CAND [--jobs N] [--max-mb M]
  python scripts/checks/check_perf_equivalence.py vm-random BASE CAND [--count N] [--seed S] [--jobs N]
  python scripts/checks/check_perf_equivalence.py compiler-corpus BASE CAND [--jobs N]
Exit code 1 when any case differs.  Set FORMALRV_VM_CHECK_LIVENESS=1 to have a candidate VM also
cross-check its classical-memory liveness against the reference implementation on every frame.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT))
from program_sources import is_stage_folder, iter_programs, read_program_bytes  # noqa: E402

VOLATILE = {"cpu_seconds", "source"}
WORK = {"summary_nodes_visited", "cached_gadget_instances", "summary_cache_hits"}
VM_CONFIGS = {
    "default": ({}, []),
    "actual": ({"FORMALRV_VM_ACTUAL_SERVICES": "1"}, []),
    "actual_abs": ({"FORMALRV_VM_ACTUAL_SERVICES": "1", "FORMALRV_VM_ABSTRACT_TABLE_ARGS": "1"}, []),
    "cm": ({}, ["--output-records="]),
    "cm_actual": ({"FORMALRV_VM_ACTUAL_SERVICES": "1"}, ["--output-records="]),
}
GE_OPTS = ("pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,"
           "trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items")
COMPILER_PROFILES = {
    "plain": ["--maintenance", "none"],
    "paper": ["--maintenance", "background", "--opt", GE_OPTS + ",adaptive-pitch,independent-trips"],
    "g25": ["--maintenance", "background", "--opt", "pack-calls,unroll-small,pipeline-loops,colour-rounds,"
            "parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,actual-services,layered-rounds,"
            "pack-loops,late-items,min-arms,presence-split,dyadic-clocks,fan-ladders,reserve-maintenance,local-rounds"],
}
TIMING = re.compile(r"\d+\.\d+ s\b|heap \d+ MB|^\[sysc\]")


def results_only(r: dict) -> dict:
    return {k: v for k, v in r.items() if k not in VOLATILE and k not in WORK}


# ---- vm-corpus ----

def vm_run(exe, path, config, timeout):
    env_extra, args = VM_CONFIGS[config]
    env = dict(os.environ, **env_extra)
    for k in ("FORMALRV_VM_MEMPROF", "FORMALRV_VM_DIAG"):
        env.pop(k, None)
    try:
        r = subprocess.run([exe, str(path), "--json", "--validate-resources"] + args,
                           capture_output=True, env=env, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", {}
    out = r.stdout.decode("utf-8", "replace")
    try:
        return r.returncode, json.loads(out)
    except ValueError:
        return r.returncode, {"_raw": out.strip()[:4000], "_stderr": r.stderr.decode("utf-8", "replace")[-2000:]}


def vm_corpus(a) -> int:
    progs = []
    for p in iter_programs(ROOT, "*.sysprog"):
        rel = Path(p).relative_to(ROOT).as_posix()
        if "_scratch" in rel or "_build" in rel:
            continue
        data = read_program_bytes(p) if is_stage_folder(p) else Path(p).read_bytes()
        if len(data) <= a.max_mb * 2**20:
            progs.append((rel, data))
    with tempfile.TemporaryDirectory(prefix="perf-equivalence-") as tmp:
        cases = []
        for rel, data in progs:
            f = Path(tmp) / (hashlib.sha1(rel.encode()).hexdigest()[:16] + ".sysprog")
            f.write_bytes(data)
            cases += [(rel, f, c) for c in VM_CONFIGS]
        print(f"{len(progs)} programs x {len(VM_CONFIGS)} configurations = {len(cases)} cases", flush=True)

        def one(case):
            rel, f, c = case
            return rel, c, vm_run(a.base, f, c, a.timeout), vm_run(a.cand, f, c, a.timeout)

        diff, work, timeouts, statuses, same = [], 0, [], Counter(), 0
        with ThreadPoolExecutor(a.jobs) as ex:
            for rel, c, (eb, jb), (ec, jc) in ex.map(one, cases):
                statuses[jb.get("status", "?")] += 1
                if "TIMEOUT" in (eb, ec):
                    timeouts.append((rel, c))
                elif eb != ec or results_only(jb) != results_only(jc):
                    diff.append((rel, c, eb, ec))
                else:
                    same += 1
                    work += any(jb.get(k) != jc.get(k) for k in WORK)
    print(f"same {same}  DIFF {len(diff)}  work-counter changes {work}  timeouts {len(timeouts)}  {dict(statuses)}")
    for d in diff[:10]:
        print("DIFF", *d)
    return 1 if diff or timeouts else 0


# ---- vm-random ----

def vm_random(a) -> int:
    from ftq_vm.differential.generators import GENERATORS
    from ftq_vm.differential.runner import CONFIGS, WORK_FIELDS, run
    drop = set(WORK_FIELDS) | VOLATILE

    def norm(r):
        return {k: v for k, v in r.items() if k not in drop} if isinstance(r, dict) else r

    work = []
    for g in GENERATORS:
        for i, case in enumerate(itertools.islice(GENERATORS[g](random.Random(a.seed)), a.count)):
            for form, text in (("loop", case.loop()), ("flat_calls", case.flat_calls()), ("flat_inline", case.flat_inline())):
                work += [(g, i, form, cfg, text) for cfg, _, _ in CONFIGS]
    print(f"{len(work)} runs per binary", flush=True)

    def one(w):
        g, i, form, cfg, text = w
        return g, i, form, cfg, run(a.base, text, cfg), run(a.cand, text, cfg)

    diffs, verdicts = [], Counter()
    with ThreadPoolExecutor(a.jobs) as ex:
        for g, i, form, cfg, rb, rc in ex.map(one, work):
            verdicts[(rb.get("status"), rb.get("code")) if isinstance(rb, dict) else ("?", "?")] += 1
            if norm(rb) != norm(rc):
                diffs.append((g, i, form, cfg))
    print(f"DIFF {len(diffs)} of {len(work)}  verdicts {dict(verdicts.most_common(12))}")
    for d in diffs[:10]:
        print("DIFF", *d)
    return 1 if diffs else 0


# ---- compiler-corpus ----

def compile_once(exe, qec, machine, spec, profile, out, timeout):
    env = dict(os.environ, SYSC_CLEAN_MEMO="1")
    for k in ("SYSC_PROFILE", "SYSC_P6_ONLY"):
        env.pop(k, None)
    if out.exists():
        out.unlink()
    try:
        r = subprocess.run([exe, str(qec), "--machine", str(machine), "--system-spec", str(spec), "-o", str(out)]
                           + COMPILER_PROFILES[profile], capture_output=True, cwd=ROOT, env=env, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", "", "", None
    stdout = r.stdout.decode("utf-8", "replace").replace(str(out), "<OUT>")
    stderr = [l for l in r.stderr.decode("utf-8", "replace").splitlines() if l.strip() and not TIMING.search(l)]
    digest = hashlib.sha256(out.read_bytes()).hexdigest() if out.exists() else None
    if out.exists():
        out.unlink()
    return r.returncode, stdout, (stderr[-1] if stderr else ""), digest


def compiler_corpus(a) -> int:
    cases = []
    for qec in iter_programs(ROOT / "FormalRV/Examples", "*.qec"):
        qec = Path(qec)
        machine, spec = qec.with_suffix(".machine"), qec.with_suffix(".sysspec")
        if machine.exists() and spec.exists():
            cases += [(qec, machine, spec, p) for p in COMPILER_PROFILES]
    print(f"{len(cases)} cases", flush=True)
    with tempfile.TemporaryDirectory(prefix="perf-equivalence-") as tmp:
        def one(c):
            qec, machine, spec, p = c
            tag = hashlib.sha1(f"{qec}|{p}".encode()).hexdigest()[:12]
            rb = compile_once(a.base, qec, machine, spec, p, Path(tmp) / f"{tag}.base.sysprog", a.timeout)
            rc = compile_once(a.cand, qec, machine, spec, p, Path(tmp) / f"{tag}.cand.sysprog", a.timeout)
            return qec.relative_to(ROOT).as_posix(), p, rb, rc

        diff, same, exits = [], 0, Counter()
        with ThreadPoolExecutor(a.jobs) as ex:
            for rel, p, rb, rc in ex.map(one, cases):
                exits["ok" if rb[0] == 0 else "refused"] += 1
                if rb != rc:
                    diff.append((rel, p, rb[0], rc[0], rb[2][:120], rc[2][:120]))
                else:
                    same += 1
    print(f"same {same}  DIFF {len(diff)}  {dict(exits)}")
    for d in diff[:10]:
        print("DIFF", *d)
    return 1 if diff else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("vm-corpus", "vm-random", "compiler-corpus"):
        p = sub.add_parser(name)
        p.add_argument("base"); p.add_argument("cand")
        p.add_argument("--jobs", type=int, default=6)
        p.add_argument("--timeout", type=float, default=900)
        if name == "vm-corpus":
            p.add_argument("--max-mb", type=float, default=3.0)
        if name == "vm-random":
            p.add_argument("--count", type=int, default=150)
            p.add_argument("--seed", type=int, default=1)
    a = ap.parse_args()
    t0 = time.time()
    rc = {"vm-corpus": vm_corpus, "vm-random": vm_random, "compiler-corpus": compiler_corpus}[a.cmd](a)
    print(f"{a.cmd}: {'PASS' if rc == 0 else 'FAIL'} in {time.time() - t0:.0f} s")
    return rc


if __name__ == "__main__":
    sys.exit(main())
