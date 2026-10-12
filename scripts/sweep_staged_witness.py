"""Run the resource VM on staged listings at parameter points other than the listing's witness.

The VM checks a listing at its `witness` valuation only, so a span, width or address formula that
is right there and wrong elsewhere passes the corpus.  This compiles each parametric example once,
rewrites the `witness` line to each admissible point of a small grid, and runs the VM.

Only the OCaml VM (ftq_vm/ocaml, the evaluator of record) judges a point.  Until 2026-10-11 the
small examples were also run on the Python VM, and a point counted as bad when that VM refused it
or gave another end time; that comparison is gone with the Python VM.  The rules only it enforced
are the report-only counts of the OCaml verdict's `protocol_findings`: they are printed per
example and do not make a point bad.

usage: python scripts/sweep_staged_witness.py [filter]
  (`--no-py`, the old way to skip the Python VM, is accepted and does nothing)
  env SYSC_EXE, SYSC_OPT, SYSC_MAINTENANCE, SYSC_OUT as scripts/check_staged_corpus.py
"""
import itertools, json, os, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from program_sources import read_program

STAGED = ROOT / os.environ.get("SYSC_EXE", "compiler/_build/default/bin/qec_sys_staged.exe")
OVM = ROOT / "ftq_vm/ocaml/_build/default/resource_vm.exe"
OUT = ROOT / os.environ.get("SYSC_OUT", "compiler/_scratch/staged_sweep")
OUT.mkdir(parents=True, exist_ok=True)
EX = ROOT / "FormalRV/Examples"


def grid(**axes):
    names = list(axes)
    return [dict(zip(names, v)) for v in itertools.product(*axes.values())]


def prep_points(masked):
    """addBase + n <= dataBlocks, cst < 2^n; the control outside [addBase, addBase + n)."""
    out = []
    for n, blocks, add in [(1, 2, 1), (1, 3, 0), (2, 3, 1), (2, 4, 0), (3, 4, 1), (3, 6, 2), (4, 5, 0)]:
        for cst in sorted({0, 1, 2 ** n - 1, 2 ** (n - 1)}):
            if cst >= 2 ** n:
                continue
            p = {"addBase": add, "cst": cst, "n": n, "dataBlocks": blocks}
            if masked:
                for ctrl in range(blocks):
                    if ctrl < add or ctrl >= add + n:
                        out.append({"ctrlIdx": ctrl, **p})
            else:
                out.append(p)
    return out


def readout_points():
    """Blocks pBase + (numMults % 2)(wBase - pBase) + i, i < ceil(bits/gSep)(2 pieceLen + 1), in range."""
    out = []
    for bits, sep, piece in [(1, 1, 1), (2, 1, 1), (3, 2, 1), (4, 2, 2), (5, 5, 1)]:
        count = -(-bits // sep) * (2 * piece + 1)
        for mults, p, w in [(0, 0, 0), (0, 1, 0), (1, 0, 2), (1, 3, 1), (2, 2, 5)]:
            first = p + (mults % 2) * max(0, w - p)
            out.append({"bits": bits, "gSep": sep, "pieceLen": piece, "pBase": p, "wBase": w,
                        "numMults": mults, "cb": 0, "dataBlocks": first + count})
            out.append({"bits": bits, "gSep": sep, "pieceLen": piece, "pBase": p, "wBase": w,
                        "numMults": mults, "cb": 1, "dataBlocks": first + count + 2})
    return out


# example (relative, no extension) -> admissible points; big marks a d = 27 listing
CASES = {
    "QParamPPM/GadgetLoop": (grid(n=[1, 2, 3, 5], base=[0, 1, 3]), False),
    "QParamPPM/LoopMerge": (grid(n=[1, 2, 3, 5], base=[0, 1, 3]), False),
    "QParamPPM/ZZmerge": ([{"a": 0, "b": 1}, {"a": 1, "b": 0}], False),
    "QParamPPM/DJ": (grid(n=[1, 2, 4], rec=[0, 1, 2]), False),
    "ScalarScope/scope90": (grid(k=[1, 2, 3, 5]), False),
    "ScalarScope/scope170": (grid(k=[1, 2, 3, 5]), False),
    "ExtractionScope/four": (grid(rv_r=[0, 1, 2, 3, 5, 8]), False),
    "ExtractionScope/steane": (grid(rv_r=[0, 1, 2, 3, 5, 8]), False),
    **{f"SharedMaintenance/{b}_r{r}": (grid(rounds=[0, 1, 2, 3, 4, 5, 7]), False)
       for b in ("b2", "b64") for r in (0, 1, 3, 5)},
    "GE2021Const/cPrepConst": (prep_points(False), True),
    "GE2021Masked/cPrepMasked": (prep_points(True), True),
    "GE2021Readout/readout": (readout_points(), True),
}


def run(cmd, timeout=1800):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=ROOT)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "TIMEOUT"


NO_FINDINGS = "the VM printed no protocol_findings"


def verdict(cmd, time_key):
    """(status, code, message, end time) of a VM run, and the counts of its `protocol_findings`
    that are not zero, as `rule` -> n (`rule.field` for a rule's second count); report only."""
    code, out, err = run(cmd)
    try:
        j = json.loads(out)
        found = {}
        if "protocol_findings" not in j and j.get("status") != "ERROR":
            found[NO_FINDINGS] = 1  # a VM built before the counts: reported, not read as clean
        for rule, item in (j.get("protocol_findings") or {}).items():
            if isinstance(item, dict) and "count" in item:
                for k in ("count", "without_read", "patch_without_rounds"):
                    if isinstance(item.get(k), int) and item[k] != 0:
                        found[rule if k == "count" else f"{rule}.{k}"] = item[k]
        return (j.get("status"), j.get("code"), (j.get("message") or "")[:160], j.get(time_key)), found
    except Exception:
        return ("CRASH", None, (err or out)[-160:], None), {}


def loose_spec(qec, machine):
    text = machine.read_text()
    def cap(key):
        m = re.search(key + r": (\d+)", text)
        return int(m.group(1)) if m else 0
    fields = (f"gates: {cap('max_parallel_gates')} total, factories: {cap('factories')} total, "
              f"decoders: {cap('decoders')} total, classical_data_bandwidth: {cap('classical_data_bandwidth')} bits/us, "
              f"qubit_routing_bandwidth: {cap('qubit_routing_bandwidth')} qubits/us, "
              f"ancilla_bandwidth: {cap('ancilla_bandwidth')} qubits/us")
    lines = []
    for n in re.findall(r"^gadget (\w+)\[", read_program(qec), re.M):
        lines += [f"spec {n}:", f"  resource {{ qubits: {cap('qubits')} total, runtime: 1000000000 ns, {fields} }}"]
    lines += ["spec program:", "  resource { qubits_min: 1 total, qubits: 100000 total, runtime_min: 1 ns, runtime: 100000000000 ns }"]
    out = OUT / (qec.stem + ".loose.sysspec")
    out.write_text("\n".join(lines) + "\n")
    return out


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    want = args[0] if args else ""
    print("judged by the OCaml VM only (the comparison with the Python VM's verdict and end time "
          "was removed on 2026-10-11); protocol_findings are report-only counts", flush=True)
    bad = total = 0
    for name, (points, big) in CASES.items():
        if want not in name:
            continue
        qec = EX / (name + ".qec")
        machine, spec = qec.with_suffix(".machine"), qec.with_suffix(".sysspec")
        if not spec.exists():
            spec = loose_spec(qec, machine)
        tag = name.replace("/", "_")
        listing = OUT / (tag + ".sysprog")
        code, so, se = run([str(STAGED), str(qec), "--machine", str(machine), "--system-spec", str(spec),
                            "-o", str(listing), "--maintenance", os.environ.get("SYSC_MAINTENANCE", "explicit")]
                           + (["--opt", os.environ["SYSC_OPT"]] if os.environ.get("SYSC_OPT") else []))
        if code != 0:
            print(f"{name}: compile refused: {se.strip()[-200:]}")
            bad += 1
            continue
        text = listing.read_text(encoding="utf-8")
        m = re.search(r"^witness .*$", text, re.M)
        if not m:
            print(f"{name}: no witness line")
            continue
        counted = {}  # rule.field -> (points where it is not zero, its largest value)
        for point in points:
            total += 1
            line = "witness " + ", ".join(f"{k}={v}" for k, v in point.items())
            variant = OUT / (tag + ".point.sysprog")
            variant.write_text(text[:m.start()] + line + text[m.end():], encoding="utf-8")
            oc, found = verdict([str(OVM), str(variant), "--json"], "runtime_upper_bound_ns")
            for key, value in found.items():
                seen, largest = counted.get(key, (0, 0))
                counted[key] = (seen + 1, max(largest, value))
            if oc[0] != "RESOURCE_VALIDATED":
                bad += 1
                print(f"{name} @ {line[8:]}\n    oc: {oc}", flush=True)
        print(f"{name}: {len(points)} points", flush=True)
        if counted:
            print("    findings: " + ", ".join(
                f"{key} at {seen} points" + ("" if key == NO_FINDINGS else f" (largest {largest})")
                for key, (seen, largest) in sorted(counted.items())), flush=True)
    print(f"{total} points, {bad} not validated")


if __name__ == "__main__":
    main()
