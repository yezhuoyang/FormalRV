"""Compile every example with .qec + .machine + .sysspec through the staged
compiler, run both VMs, and compare with the R2 listing beside it.

usage: python scripts/check_staged_corpus.py [filter]
  env SYSC_EXE (default compiler/_build/default/bin/qec_sys_staged.exe), SYSC_OPT (an --opt list),
  SYSC_MAINTENANCE (default none), SYSC_OUT (default compiler/_scratch/staged_corpus),
  SYSC_PY_MAX_OPS (default 100000000: the Python VM's expansion limit is a checker resource bound,
  so it is raised past the largest example instead of counting as a refusal)
"""
import json, os, subprocess, sys, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from program_sources import iter_programs, read_program
STAGED = ROOT / os.environ.get("SYSC_EXE", "compiler/_build/default/bin/qec_sys_staged.exe")
OVM = ROOT / "ftq_vm/ocaml/_build/default/resource_vm.exe"
OUT = ROOT / os.environ.get("SYSC_OUT", "compiler/_scratch/staged_corpus")
OUT.mkdir(parents=True, exist_ok=True)

def loose_spec(qec, machine):
    """A spec for an example without one: every authored gadget at the machine's capacity
    (the round helpers' contracts are derived by the compiler), the program unbounded."""
    text = machine.read_text()
    def cap(key, default=0):
        m = re.search(key + r": (\d+)", text)
        return int(m.group(1)) if m else default
    fields = (f"gates: {cap('max_parallel_gates')} total, factories: {cap('factories')} total, "
              f"decoders: {cap('decoders')} total, classical_data_bandwidth: {cap('classical_data_bandwidth')} bits/us, "
              f"qubit_routing_bandwidth: {cap('qubit_routing_bandwidth')} qubits/us, "
              f"ancilla_bandwidth: {cap('ancilla_bandwidth')} qubits/us")
    names = re.findall(r"^gadget (\w+)\[", read_program(qec), re.M)
    lines = []
    for n in names:
        lines += [f"spec {n}:", f"  resource {{ qubits: {cap('qubits')} total, runtime: 1000000000 ns, {fields} }}"]
    lines += ["spec program:", "  resource { qubits_min: 1 total, qubits: 100000 total, runtime_min: 1 ns, runtime: 100000000000 ns }"]
    out = OUT / (qec.stem + ".loose.sysspec")
    out.write_text(chr(10).join(lines) + chr(10))
    return out

def cases(filter_):
    for qec in iter_programs(ROOT / "FormalRV/Examples", "*.qec"):
        m, s = qec.with_suffix(".machine"), qec.with_suffix(".sysspec")
        if not s.exists() and m.exists() and "QParamPPM" in str(qec):
            s = loose_spec(qec, m)
        if m.exists() and s.exists() and filter_ in str(qec):
            yield qec, m, s

def run(cmd, timeout=600):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=ROOT)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "TIMEOUT"

def pyvm(path):
    code, out, err = run([sys.executable, "-m", "ftq_vm", "run-sysprog", str(path), "--json",
                          "--max-ops", os.environ.get("SYSC_PY_MAX_OPS", "100000000")], timeout=3600)
    try:
        j = json.loads(out)
        return j.get("status"), j.get("code"), j.get("message"), j.get("final_time_ns"), j.get("peak_qubits")
    except Exception:
        return "CRASH", None, (err or out)[-300:], None, None

def ocvm(path):
    code, out, err = run([str(OVM), str(path), "--json"])
    try:
        j = json.loads(out)
        return j.get("status"), j.get("code"), j.get("message"), j.get("runtime_upper_bound_ns"), j.get("peak_qubits_upper_bound")
    except Exception:
        return "CRASH", None, (err or out)[-300:], None, None

CACHE = OUT / "r2_cache.json"
cache = json.load(open(CACHE)) if CACHE.exists() else {}
rows = []
for qec, m, s in cases(sys.argv[1] if len(sys.argv) > 1 else ""):
    rel = qec.relative_to(ROOT / "FormalRV/Examples")
    tag = str(rel).replace("\\", "_").replace("/", "_")[:-4]
    out = OUT / (tag + ".sysprog")
    code, so, se = run([str(STAGED), str(qec), "--machine", str(m), "--system-spec", str(s), "-o", str(out),
                        "--maintenance", os.environ.get("SYSC_MAINTENANCE", "none")]
                       + (["--opt", os.environ["SYSC_OPT"]] if os.environ.get("SYSC_OPT") else []))
    row = {"case": str(rel), "compile": "ok" if code == 0 else "refused", "why": se.strip()[-400:] if code else ""}
    if code == 0:
        row["pyvm"] = pyvm(out)
        row["ocvm"] = ocvm(out)
    r2 = qec.with_suffix(".sysprog")
    if r2.exists():
        k = str(rel)
        if k not in cache:
            cache[k] = {"py": pyvm(r2), "oc": ocvm(r2)}
            json.dump(cache, open(CACHE, "w"))
        row["r2_pyvm"] = cache[k]["py"]
        row["r2_ocvm"] = cache[k]["oc"]
    rows.append(row)
    def short(v):
        return "-" if v is None else f"{v[0]}{'/'+str(v[1]) if v[1] else ''} t={v[3]} q={v[4]}"
    print(f"{row['case']:55s} {row['compile']:8s} py:{short(row.get('pyvm')):40s} oc:{short(row.get('ocvm')):40s} "
          f"| R2 py:{short(row.get('r2_pyvm'))} oc:{short(row.get('r2_ocvm'))}", flush=True)
    if row["why"]:
        print("    why:", row["why"].replace("\n", " | ")[:300])
json.dump(rows, open(OUT / "summary.json", "w"), indent=1)
