"""Profiled staged compile (SYSC_PROFILE=1) of the installed GE2021.qec (S-ACCX, 40992724) on the title machine with the
23 options, compiler from env SYSC_EXE (default: the tree build). Waits for >= 9 GB free. Writes into env GAP_OUT (default
$G/g3, where make_tables reads the baseline); the listing md5 must be a65ecc9b."""
import hashlib, os, subprocess, sys, time
from pathlib import Path
import psutil
ROOT = next(q for q in Path(__file__).resolve().parents if (q / 'lakefile.toml').is_file())
G = ROOT / 'compiler/_scratch/ge2021-gaps-20261002'
H = Path(os.environ.get('GAP_OUT', G / 'g3')); H.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(ROOT)); sys.path.insert(0, str(ROOT / 'scripts'))
from regenerate_paper_listings import big_stack_copy
exe = big_stack_copy(Path(os.environ.get('SYSC_EXE', ROOT / 'compiler/_build/default/bin/qec_sys_staged.exe')), H / 'qec_sys_staged_bigstack.exe')
IN = ROOT / 'FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap'
OPTS = ("pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,"
        "actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms,"
        "reserve-maintenance,derive-decoders,local-rounds,derive-contracts")
def say(*a):
    with open(H / 'run.log', 'a') as f: f.write(time.strftime('[%m-%d %H:%M] ') + ' '.join(map(str, a)) + '\n')
while psutil.virtual_memory().available / 2 ** 30 < 9: time.sleep(60)
say('compile start')
t0 = time.time()
env = dict(os.environ, SYSC_CLEAN_MEMO='1', SYSC_PROFILE='1')
p = subprocess.Popen([str(exe), str(ROOT / 'FormalRV/Audit/GidneyEkera2021/GE2021.qec'), '--machine', str(IN / 'paper_title.machine'),
                      '-o', str(H / 'out.sysprog'), '--maintenance', 'background', '--point', str(IN / 'execution.inputs'),
                      '--report', str(H / 'report.json'), '--opt', OPTS], stdout=open(H / 'compile.stdout', 'w'), stderr=open(H / 'compile.stderr', 'w'), env=env)
ps = psutil.Process(p.pid); peak = 0
while p.poll() is None:
    try: peak = max(peak, ps.memory_info().rss)
    except psutil.Error: pass
    time.sleep(5)
say('rc', p.returncode, 'wall', round(time.time() - t0), 's peak', round(peak / 2 ** 30, 2), 'GB')
md5 = lambda f: hashlib.md5(open(f, 'rb').read()).hexdigest()[:8]
if (H / 'out.sysprog').exists(): say('listing md5', md5(H / 'out.sysprog'), '(expected a65ecc9b)')
