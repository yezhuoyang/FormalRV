"""Measure capacity specialization from saved proofs, including fresh Lean imports."""
from datetime import datetime, timezone
import json
from pathlib import Path
import shutil
import subprocess
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.system_resource_audit import BAD, CLEAN, ProofInputs


def main():
    started = perf_counter()
    logs = json.loads((HERE / 'proofs.json').read_text(encoding='utf-8'))
    data = json.loads((HERE / 'inputs.json').read_text(encoding='utf-8'))
    inputs = ProofInputs(ROOT, data)
    inputs.watched.update([Path(__file__), HERE / 'proofs.json', HERE / 'inputs.json'])
    for module, log in logs.items():
        inputs.checked(module, ROOT / log)
    before = inputs.snapshot()
    freshness_seconds = perf_counter() - started
    started = perf_counter()
    resolved = subprocess.run(['lake', 'env', sys.executable, '-c',
        'import json,os; print(json.dumps(dict(os.environ)))'], cwd=ROOT,
        text=True, encoding='utf-8', capture_output=True, timeout=120, check=True)
    environment = json.loads(resolved.stdout)
    environment['LEAN_NUM_THREADS'] = '1'
    lean = shutil.which('lean', path=environment['PATH'])
    assert lean
    environment_seconds = perf_counter() - started
    scratch = ROOT / 'compiler/_scratch/resource-review'
    baseline = scratch / 'GE2021CapacityImportBenchmark.lean'
    baseline.write_text('import FormalRV.Examples.GE2021Readout.ActivePrefixCertificate\n',
                        encoding='utf-8')
    observations = {}
    for label, source, count in [
            ('import_only', baseline, 0), ('capacity_suite', HERE / 'CapacityInstances.lean', 8)]:
        print(f'Checking {label} in a fresh Lean process.', flush=True)
        started = perf_counter()
        result = subprocess.run([lean, '--tstack=65536', '-M4000', str(source)], cwd=ROOT,
                                env=environment, text=True, encoding='utf-8',
                                capture_output=True, timeout=300)
        elapsed = perf_counter() - started
        output = result.stdout + result.stderr
        assert result.returncode == 0 and not BAD.search(output), output[-6000:]
        assert len(CLEAN.findall(output)) == count, output
        (scratch / f'ge2021-capacity-benchmark-{label}.log').write_text(
            output + '\nExitCode=0\n', encoding='utf-8')
        observations[label] = dict(seconds=elapsed, clean_checks=count)
    assert before == inputs.snapshot(), 'proof inputs changed during benchmark'
    report = dict(status='PASS', measured_at=datetime.now(timezone.utc).isoformat(),
                  scope='saved source prefix proof; capacity changes at fixed primitive latencies',
                  includes_compiler_rescheduling=False, includes_vm=False,
                  includes_full_shor_proof=False, freshness_seconds=freshness_seconds,
                  environment_seconds=environment_seconds, observations=observations,
                  suite=['all six service inequalities at two capacity points',
                         'inhabited exact-source execution at tight capacities',
                         'admission at enlarged capacities',
                         'scheduling-independent resident qubit lower bound',
                         'rejection below routing capacity 12',
                         'rescheduling-independent lower bound',
                         'million-round service instantiation'],
                  watched_sha256=before)
    (HERE / 'CAPACITY_REUSE_BENCHMARK.json').write_text(json.dumps(report, indent=2) + '\n',
                                                       encoding='utf-8')
    print(json.dumps({key: report[key] for key in
        ('status', 'scope', 'freshness_seconds', 'environment_seconds', 'observations')}, indent=2))


if __name__ == '__main__':
    main()
