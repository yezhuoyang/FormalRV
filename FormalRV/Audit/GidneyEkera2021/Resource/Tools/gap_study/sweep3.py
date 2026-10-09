"""Sensitivity sweep on the d1=15 baseline (user decision 2026-10-07), with the installed compiler and every option
(16 + presence-split,dyadic-clocks,min-arms,reserve-maintenance,derive-decoders,local-rounds,derive-contracts).
Each point rewrites fields of the canonical machine line of paper_title.machine (same field order, so the file stays
canonical) and the factories' latency for magic_state_latency_ns; no --system-spec (derive-contracts). Point
definitions: ../points_v2.json ("xF" = factor of the d1=15 value; a number = absolute value).
usage: python sweep3.py SLOTS [point ...]       results in <point>/{m.machine,out.sysprog,stdout,stderr,span.txt,done.json}
A compile starts only with >= 9 GB free. Finished points (done.json) are skipped."""
import json, os, pathlib, re, subprocess, sys, threading, time, hashlib
H = pathlib.Path(__file__).resolve().parent
G = H.parent
ROOT = G.parents[2]
IN = ROOT / "FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap"
BASE = (IN / "paper_title.machine").read_text(encoding="utf-8")
MLINE = BASE.split("\n", 1)[0]
FIELDS = []
for e in MLINE[MLINE.index("{") + 1:MLINE.rindex("}")].split(","):
    k, v = e.split(":", 1); FIELDS.append((k.strip(), int(v.split()[0]), v.split()[1]))
FV = {k: (v, u) for k, v, u in FIELDS}
EXE = G / "g3/qec_sys_staged_bigstack.exe"
OPTS = ("pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,"
        "actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms,"
        "reserve-maintenance,derive-decoders,local-rounds,derive-contracts")
POINTS = json.loads((G / "points_v2.json").read_text())
lock = threading.Lock()
def free_gb():
    o = subprocess.run(["powershell", "-NoProfile", "-c", "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory"], capture_output=True, text=True).stdout
    return int(o.strip() or 0) / 1048576
def machine(point):
    vals = {k: v for k, (v, u) in FV.items()}
    for k, v in point.items():
        keys = ["gate1q_ns", "gate2q_ns", "measure_ns", "reset_ns"] if k == "gate_scale" else [k]
        for kk in keys:
            if isinstance(v, str) and v.startswith("x"): vals[kk] = max(1, round(FV[kk][0] * float(v[1:])))
            elif k == "gate_scale": vals[kk] = max(1, round(FV[kk][0] * float(v)))
            else: vals[kk] = int(v)
    line = "machine { " + ", ".join(f"{k}: {vals[k]} {u}" for k, v, u in FIELDS) + " }"
    text = BASE.replace(MLINE, line)
    text = text.replace(f"latency: {FV['magic_state_latency_ns'][0]} ns", f"latency: {vals['magic_state_latency_ns']} ns")
    return text, vals
def run(name):
    d = H / name; d.mkdir(exist_ok=True)
    if (d / "done.json").exists(): return
    text, vals = machine(POINTS[name]); (d / "m.machine").write_text(text, encoding="utf-8", newline="\n")
    with lock:
        while free_gb() < 9: time.sleep(60)
        t0 = time.time()
        p = subprocess.Popen([str(EXE), str(ROOT / "FormalRV/Audit/GidneyEkera2021/GE2021.qec"), "--machine", str(d / "m.machine"),
                              "-o", str(d / "out.sysprog"), "--maintenance", "background", "--point", str(IN / "execution.inputs"),
                              "--report", str(d / "report.json"), "--opt", OPTS],
                             stdout=open(d / "stdout", "w"), stderr=open(d / "stderr", "w"), env=dict(os.environ, SYSC_CLEAN_MEMO="1"))
        time.sleep(240)   # let this compile reach its peak before the next one is admitted
    rc = p.wait()
    span = None
    if rc == 0 and (d / "out.sysprog").exists():
        sp = subprocess.run([sys.executable, str(G / "limits/fast_span.py"), str(d / "out.sysprog"), str(IN / "execution.inputs")], capture_output=True, text=True).stdout
        (d / "span.txt").write_text(sp)
        m = re.search(r"program end: ([\d,]+) ns", sp); span = int(m.group(1).replace(",", "")) if m else None
    tail = (d / "stderr").read_text(errors="replace").strip().splitlines()[-3:] + (d / "stdout").read_text(errors="replace").strip().splitlines()[-2:]
    json.dump({"name": name, "point": POINTS[name], "machine": vals, "rc": rc, "wall_s": round(time.time() - t0), "runtime_ns": span,
               "days": span / 8.64e13 if span else None, "md5": hashlib.md5((d / "out.sysprog").read_bytes()).hexdigest() if span else None,
               "log_tail": tail}, open(d / "done.json", "w"), indent=1)
if __name__ == "__main__":
    slots = int(sys.argv[1]); names = sys.argv[2:] or [n for n in POINTS if n != "base"]
    sem = threading.Semaphore(slots)
    def worker(n):
        with sem: run(n)
    ts = [threading.Thread(target=worker, args=(n,)) for n in names]
    for t in ts: t.start()
    for t in ts: t.join()
    print("DONE")
