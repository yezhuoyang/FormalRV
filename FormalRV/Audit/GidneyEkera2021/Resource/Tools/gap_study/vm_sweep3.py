"""VM verdicts for compiled sweep points, strict default mode (--require-specs, no --exact-footprints),
SLOTS at a time, each started with >= 9 GB free. Waits for <point>/done.json in ../sweep3; skips points
whose compile failed. Output <point>.json / .stderr / .watch here.
usage: python vm_sweep3.py SLOTS point ..."""
import json, os, pathlib, subprocess, sys, threading, time
H = pathlib.Path(__file__).resolve().parent; G = H.parent; ROOT = G.parents[2]
VM = pathlib.Path(os.environ.get("FORMALRV_VM_EXE", G / "rebase_20261006/pi/_build/default/resource_vm.exe"))   # the installed VM once A3 lands
INP = ROOT / "FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs"
lock = threading.Lock()
def free_gb():
    o = subprocess.run(["powershell", "-NoProfile", "-c", "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory"], capture_output=True, text=True).stdout
    return int(o.strip() or 0) / 1048576
def run(n):
    d = G / "sweep3" / n; out = H / f"{n}.json"
    if out.exists() and out.stat().st_size: return
    while not (d / "done.json").exists(): time.sleep(120)
    j = json.load(open(d / "done.json"))
    if j.get("rc") != 0 or not j.get("runtime_ns"): (H / f"{n}.watch").write_text("compile refused or failed: no VM run\n"); return
    with lock:
        while free_gb() < 9: time.sleep(60)
        t0 = time.time()
        env = dict(os.environ, FORMALRV_VM_STRUCTURE_LIMIT="40000000000"); env.pop("FORMALRV_VM_ACTUAL_SERVICES", None)
        p = subprocess.Popen([str(VM), str(d / "out.sysprog"), "--json", "--validate-resources", "--require-specs",
                              "--machine", str(d / "m.machine"), "--inputs", str(INP)],
                             stdout=open(out, "w"), stderr=open(H / f"{n}.stderr", "w"), env=env)
        time.sleep(180)
    rc = p.wait(); (H / f"{n}.watch").write_text(f"rc={rc} wall={round(time.time() - t0)}s\n")
if __name__ == "__main__":
    slots = int(sys.argv[1]); sem = threading.Semaphore(slots)
    def w(n):
        with sem: run(n)
    ts = [threading.Thread(target=w, args=(n,)) for n in sys.argv[2:]]
    for t in ts: t.start()
    for t in ts: t.join()
