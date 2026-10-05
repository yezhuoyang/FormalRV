"""Regenerate small port/extraction programs, run the VM, and reimport saved Lean proofs."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
BIN = ROOT / 'compiler/_build_resource_review/default/test'
sys.path.insert(0, str(ROOT))
from scripts.program_sources import is_stage_folder, read_program_bytes
from ftq_vm.decode_response import compare
from ftq_vm.sysprog import execute, parse_source

CLEAN = re.compile(r'verifier ACCEPTS `([^`]+)`')
SHARED = re.compile(r'sharing ACCEPTS `([^`]+)` via `([^`]+)`: (\d+) nodes')
BAD = re.compile(r'error:|error\(|PANIC|verifier REJECTS|sorryAx')
MODULES = [('FormalRV.QParamSpecSys.Decode.DecodeResponsePorts', 'decoder-ports-lean.log', 9),
           ('FormalRV.Examples.DecoderPorts.Local', 'decoder-ports-local.log', 13)]
FIXTURES = ['lp2_one', 'lp2_two', 'lp2_slow', 'lp2_parallel', 'lp2_serial',
            'steane_one', 'steane_two', 'steane_slow']
EXTRA = [f'FormalRV.Examples.ScheduledExtraction.{module}.{theorem}'
         for module in FIXTURES for theorem in ['hand_observation', 'all_machine_services']] + [
         'FormalRV.Examples.ScheduledExtraction.Bounds.every_parallel_machine_schedule',
         'FormalRV.Examples.ScheduledExtraction.Bounds.every_serial_machine_schedule',
         'FormalRV.Examples.ScheduledExtraction.Bounds.every_parallel_machine_qubits']


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def stage_mtime_ns(path):
    """A stage folder's own mtime misses in-place member edits: take the newest member."""
    return max(p.stat().st_mtime_ns for p in [path, *(path.iterdir() if path.is_dir() else [])])


def run(command, timeout=180):
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                            encoding='utf-8', timeout=timeout,
                            env=dict(os.environ, LEAN_NUM_THREADS='1'))
    output = result.stdout + result.stderr
    assert result.returncode == 0, output[-6000:]
    return output


def main():
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  scope='Output response contracts and finite regressions; no paper certificate.',
                  compiler_tests={}, nested_vm={}, proof_modules={})
    watched = {Path(__file__), ROOT / 'lean-toolchain'}
    watched.update((ROOT / 'compiler/lib').rglob('*.ml'))
    watched.add(ROOT / 'compiler/test/dune')
    tests = ['decoder_ports', 'decode_response', 'scheduled_extraction',
             'guarded_resource_schedule', 'compact_frames', 'decode_batch']
    for test in tests:
        source = ROOT / f'compiler/test/{test}.ml'
        executable = BIN / f'{test}.exe'
        assert executable.stat().st_mtime_ns >= max(source.stat().st_mtime_ns,
            (ROOT / 'compiler/lib/legacy_r2/resource_schedule.ml').stat().st_mtime_ns)
        watched.update([source, executable])
    watched.update(HERE.glob('*.sysprog'))
    extraction = ROOT / 'FormalRV/Examples/ScheduledExtraction'
    watched.update(extraction.iterdir())
    watched = {path for path in watched if path.is_file() or is_stage_folder(path)}
    watched.update((ROOT / 'ftq_vm').glob('*.py'))
    declarations, sharing = [], []
    for module, log, count in MODULES:
        relative = Path(*module.split('.'))
        source = ROOT / relative.with_suffix('.lean')
        artifact = ROOT / '.lake/build/lib/lean' / relative.with_suffix('.olean')
        logfile = SCRATCH / log
        text = logfile.read_text(encoding='utf-8')
        assert 'ExitCode=0' in text and not BAD.search(text), text[-5000:]
        assert artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns
        assert all(len(line) <= 100 for line in source.read_text(encoding='utf-8').splitlines())
        found = CLEAN.findall(text)
        assert len(set(found)) == len(found) == count
        declarations.extend(found)
        sharing.extend(SHARED.findall(text))
        watched.update([source, artifact, logfile])
        report['proof_modules'][module] = dict(bytes=artifact.stat().st_size,
                                              declarations=found)
    for module in FIXTURES + ['Bounds']:
        artifact = ROOT / f'.lake/build/lib/lean/FormalRV/Examples/ScheduledExtraction/{module}.olean'
        logfile = SCRATCH / f'decoder-ports-extraction-{module}.log'
        text = logfile.read_text(encoding='utf-8')
        assert 'ExitCode=0' in text and not BAD.search(text), text[-5000:]
        source = extraction / f'{module}.lean'
        assert artifact.stat().st_mtime_ns >= source.stat().st_mtime_ns
        if module != 'Bounds':
            assert artifact.stat().st_mtime_ns >= stage_mtime_ns(extraction / f'{module}.sysprog')
        watched.update([artifact, logfile])
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    with tempfile.TemporaryDirectory() as temporary:
        output = Path(temporary)
        for test in tests:
            destination = output / test
            destination.mkdir()
            report['compiler_tests'][test] = run([str(BIN / f'{test}.exe'), str(destination)])
        produced = list((output / 'decoder_ports').iterdir())
        assert len(produced) == 7
        for path in produced:
            assert path.read_bytes() == read_program_bytes(HERE / path.name), path.name
        extracted = list((output / 'scheduled_extraction').iterdir())
        assert len(extracted) == 29
        for path in extracted:
            assert path.read_bytes() == read_program_bytes(extraction / path.name), path.name
        report['regenerated_identical_files'] = len(produced) + len(extracted)
    for latency, finish in [(1000, 3500), (1700, 4200)]:
        result = compare(parse_source(HERE / f'nested_{latency}_source.sysprog'),
                         parse_source(HERE / f'nested_{latency}_checked.sysprog'))
        assert result['scheduled_time_ns'] == finish and result['peak_qubits'] == 2
        report['nested_vm'][str(latency)] = result
    report['nested_vm']['queued'] = compare(parse_source(HERE / 'queued_source.sysprog'),
                                            parse_source(HERE / 'queued_checked.sysprog'))
    assert report['nested_vm']['queued']['scheduled_time_ns'] == 5500
    report['extraction_vm'] = {}
    for name, finish, peak in [('parallel', 17400, 14), ('serial', 32800, 13)]:
        result = execute(parse_source(extraction / f'lp2_{name}.sysprog'))
        assert result['final_time_ns'] == finish and result['peak_qubits'] == peak
        report['extraction_vm'][name] = dict(time_ns=finish, peak_qubits=peak)
    text = run([sys.executable, '-X', 'utf8', '-m', 'unittest',
                'ftq_vm.test_decoder_ports', 'ftq_vm.test_decode_response',
                'ftq_vm.test_scheduled_extraction'])
    report['vm_unit_tests'] = int(re.search(r'Ran (\d+) tests', text)[1])
    imported = SCRATCH / 'DecoderPortsImport.lean'
    imported.write_text('\n'.join([f'import {module}' for module, _, _ in MODULES] +
        [f'import FormalRV.Examples.ScheduledExtraction.{module}'
         for module in FIXTURES + ['Bounds']] +
        ['set_option maxHeartbeats 8000000', 'set_option Elab.async false'] +
        [f'#verify_clean {name}' for name in declarations + EXTRA] +
        [f'#verify_shared {name} via {family} within {count}'
         for name, family, count in sharing]) + '\n', encoding='utf-8')
    text = run(['lake', 'env', 'lean', '--tstack=65536', '-M4000', str(imported)])
    assert not BAD.search(text) and CLEAN.findall(text) == declarations + EXTRA
    assert SHARED.findall(text) == sharing
    logfile = SCRATCH / 'decoder-ports-import.log'
    logfile.write_text(text + '\nExitCode=0\n', encoding='utf-8')
    after = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    assert before == after, 'input changed during audit'
    report.update(clean_check_invocations=2 * len(declarations) + len(EXTRA),
                  proof_sharing_checks=2 * len(sharing),
                  proof_nodes={name.rsplit('.', 1)[-1]: int(count) for name, _, count in sharing},
                  import_log_sha256=digest(logfile), watched_sha256=after,
                  nested_text_has_full_lean_resource_certificate=False,
                  complete_paper_certificates=0)
    (HERE / 'AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f"PASS: {report['clean_check_invocations']} clean checks, "
          f"{report['vm_unit_tests']} VM tests, 36 identical regenerated files, 6 compiler tests.")


if __name__ == '__main__':
    main()
