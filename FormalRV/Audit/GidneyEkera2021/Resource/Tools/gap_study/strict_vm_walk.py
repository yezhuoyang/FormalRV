"""Strict VM walk of the S-ACCX GE2021 title-machine listing (md5 a65ecc9b; env GAP_LISTING) on the installed VM
(env FORMALRV_VM_EXE; e19f4c95, source 9a460e9e, or later): default mode, --require-specs, --machine, no --exact-footprints.
Starts only when the machine has >= 12 GB free; kills its own VM when the machine falls below 2.5 GB free or the
VM passes 14 GB private. Writes vm.json / vm.stderr / vm.diag / run.log here."""
import json, os, subprocess, time
from pathlib import Path
import psutil

ROOT = next(q for q in Path(__file__).resolve().parents if (q / 'lakefile.toml').is_file())
H = Path(os.environ.get('GAP_OUT', ROOT / 'compiler/_scratch/ge2021-gaps-20261002/g4')); H.mkdir(parents=True, exist_ok=True)
VM = Path(os.environ.get('FORMALRV_VM_EXE', ROOT / 'ftq_vm/ocaml/_build/default/resource_vm.exe'))   # e19f4c95 or later
LIST = Path(os.environ.get('GAP_LISTING', ROOT / 'compiler/_scratch/ge2021-gaps-20261002/g3/out.sysprog'))   # md5 a65ecc9b
MACH = ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_title.machine'
INP = ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs'


def say(*a):
    with open(H / 'run.log', 'a', encoding='utf-8') as f:
        f.write(time.strftime('[%m-%d %H:%M] ') + ' '.join(str(x) for x in a) + '\n')


def free_gb():
    return psutil.virtual_memory().available / 2 ** 30


say('waiting for >= 12 GB free; now', round(free_gb(), 1))
while free_gb() < 12:
    time.sleep(60)
env = dict(os.environ, FORMALRV_VM_STRUCTURE_LIMIT='40000000000', FORMALRV_VM_DIAG=str(H / 'vm.diag'))
env.pop('FORMALRV_VM_ACTUAL_SERVICES', None)
t0 = time.time()
p = subprocess.Popen([str(VM), str(LIST), '--json', '--validate-resources', '--require-specs', '--machine', str(MACH),
                      '--inputs', str(INP)], stdout=open(H / 'vm.json', 'wb'), stderr=open(H / 'vm.stderr', 'wb'), env=env)
say('VM started pid', p.pid, 'free', round(free_gb(), 1))
ps = psutil.Process(p.pid); peak = 0; why = None; last = 0
while p.poll() is None:
    try:
        priv = ps.memory_info().private / 2 ** 30 if hasattr(ps.memory_info(), 'private') else ps.memory_info().rss / 2 ** 30
        peak = max(peak, priv)
        if free_gb() < 2.5: why = 'MACHINE_LOW_MEMORY'; p.kill()
        elif priv > 14: why = 'VM_OVER_14GB'; p.kill()
    except psutil.Error:
        pass
    if time.time() - last > 3600:
        last = time.time(); say('running', round((time.time() - t0) / 3600, 2), 'h; peak', round(peak, 1), 'GB; free', round(free_gb(), 1))
    time.sleep(10)
say('VM exit rc', p.returncode, 'wall', round(time.time() - t0), 's; peak', round(peak, 1), 'GB', why or '')
try:
    j = json.loads((H / 'vm.json').read_text(encoding='utf-8', errors='replace').strip().split('\n')[-1])
    say('status', j.get('status'), j.get('code'), str(j.get('message'))[:300], 'cpu', j.get('cpu_seconds'),
        'runtime', j.get('runtime_upper_bound_ns'), 'peak_qubits', j.get('peak_qubits_upper_bound'))
except Exception as e:
    say('no JSON verdict', why or e)
