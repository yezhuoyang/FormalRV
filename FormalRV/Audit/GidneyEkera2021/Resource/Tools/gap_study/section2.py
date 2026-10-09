"""The paper's section-2 example machine as one sweep point (sweep3/section2/m.machine already written).
Waits until fewer than 4 compiles of this sweep run and >= 9 GB is free; then compiles like sweep3.py."""
import json, os, subprocess, sys, time, re, hashlib, pathlib
import sweep3 as S
d = S.H / "section2"
def ncomp():
    o = subprocess.run(["powershell", "-NoProfile", "-c", "@(Get-CimInstance Win32_Process -Filter \"Name='qec_sys_staged_bigstack.exe'\").Count"], capture_output=True, text=True).stdout
    return int(o.strip() or 0)
while S.free_gb() < 9 or ncomp() >= 3: time.sleep(120)
t0 = time.time()
rc = subprocess.run([str(S.EXE), str(S.ROOT / "FormalRV/Audit/GidneyEkera2021/GE2021.qec"), "--machine", str(d / "m.machine"), "-o", str(d / "out.sysprog"),
                     "--maintenance", "background", "--point", str(S.IN / "execution.inputs"), "--report", str(d / "report.json"), "--opt", S.OPTS],
                    stdout=open(d / "stdout", "w"), stderr=open(d / "stderr", "w"), env=dict(os.environ, SYSC_CLEAN_MEMO="1")).returncode
span = None
if rc == 0:
    sp = subprocess.run([sys.executable, str(S.G / "limits/fast_span.py"), str(d / "out.sysprog"), str(S.IN / "execution.inputs")], capture_output=True, text=True).stdout
    (d / "span.txt").write_text(sp); m = re.search(r"program end: ([\d,]+) ns", sp); span = int(m.group(1).replace(",", "")) if m else None
json.dump({"name": "section2", "point": {"machine": "paper_route100.machine (section-2 example)"}, "rc": rc, "wall_s": round(time.time() - t0),
           "runtime_ns": span, "days": span / 8.64e13 if span else None, "md5": hashlib.md5((d / "out.sysprog").read_bytes()).hexdigest() if span else None,
           "log_tail": (d / "stderr").read_text(errors="replace").strip().splitlines()[-3:]}, open(d / "done.json", "w"), indent=1)
