"""Run selected existing read-only guards; preserve complete logs and exit codes."""
import concurrent.futures
import json
import pathlib
import subprocess
import sys

OUT = pathlib.Path(__file__).resolve().parent
ROOT = OUT.parents[2]
NAMES = ['check_layering', 'check_closure', 'check_claims', 'check_system_ledger',
         'check_semantics_rails', 'check_prog_sole_source',
         'check_duplicate_theorems']
# scripts/ subfolder of each guard; check_duplicate_theorems stays at scripts/.
FOLDER = {n: 'checks' for n in NAMES if n != 'check_duplicate_theorems'}

def run(name):
    try:
        p = subprocess.run([sys.executable, str(ROOT/'scripts'/FOLDER.get(name, '.')/f'{name}.py')], cwd=ROOT,
                           capture_output=True, text=True, encoding='utf-8', errors='replace',
                           timeout=60, env={**__import__('os').environ, 'PYTHONIOENCODING':'utf-8'})
        log = p.stdout + p.stderr
        result = {'check':name, 'exit_code':p.returncode, 'lines':len(log.splitlines())}
    except subprocess.TimeoutExpired as e:
        log = str(e)
        result = {'check':name, 'timeout_seconds':60}
    (OUT/f'{name}.log').write_text(log,encoding='utf-8')
    return result

with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    results = list(pool.map(run,NAMES))
(OUT/'Checks.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf-8')
print(json.dumps(results,indent=2))
