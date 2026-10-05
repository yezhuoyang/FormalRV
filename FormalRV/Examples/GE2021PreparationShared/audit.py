"""Recompile the shared paper preparation and audit its public boundary with ftq_vm."""
from collections import Counter
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SMALL = HERE.parent / 'SharedPreparation'
BIN = ROOT / 'compiler/_build_guard_schedule/default'
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, execute, expand, parse_source
from scripts.system_resource_audit import ProofInputs, digest
from scripts.program_sources import read_program_bytes
from FormalRV.Examples.GE2021Preparation.audit import quantum_audit


def native_environment():
    env = dict(os.environ)
    env['PATH'] = 'C:/Users/yezhu/AppData/Local/opam/4.14.1/bin' + os.pathsep + env['PATH']
    return env


def native(args):
    result = subprocess.run(list(map(str, args)), cwd=ROOT, env=native_environment(), capture_output=True,
                            encoding='utf-8', timeout=120)
    assert result.returncode == 0, (result.stdout + result.stderr)[-4000:]
    return result.stdout.strip()


def observation(result):
    return {key: result[key] for key in ('operations', 'peak_qubits', 'final_time_ns',
        'reserved_peak_qubits', 'reserved_until_ns', 'service_peaks', 'lower_bound_evidence')}


def main():
    started = time.monotonic()
    inputs = {}
    logs = {}
    manifests = set()
    for directory, manifest in [(SMALL, 'proofs.json'),
        (HERE.parent / 'GE2021Round', 'public_boundary_proofs.json')]:
        inputs.update(json.loads((directory / 'inputs.json').read_text(encoding='utf-8')))
        logs.update(json.loads((directory / manifest).read_text(encoding='utf-8')))
        manifests.update([directory / 'inputs.json', directory / manifest])
    assert set(logs) == {'FormalRV.Examples.SharedPreparation.Surface',
        'FormalRV.Examples.SharedPreparation.Binding',
        'FormalRV.QParamSpecSys.Public.PublicRoutingFromProtocol',
        'FormalRV.Examples.GE2021Round.LeafPublicRouting'}
    proofs = ProofInputs(ROOT, inputs)
    for module, log in logs.items():
        proofs.checked(module, ROOT / log)
    proofs.bind_text('FormalRV.Examples.SharedPreparation.Binding.resource_source_text',
                    'FormalRV/Examples/SharedPreparation/Surface_baseline.sysprog')
    watched = {Path(__file__), ROOT / 'compiler/test/dune',
        HERE.parent / 'GE2021Preparation/audit.py', HERE.parent / 'GE2021Preparation/input.qec'}
    watched.update(manifests)
    library = list((ROOT / 'compiler/lib').rglob('*.ml')) + list((ROOT / 'compiler/lib').rglob('*.mli'))
    watched.update(library)
    watched.update((ROOT / 'ftq_vm').glob('*.py'))
    for name in ('shared_preparation', 'extraction_targets', 'y_encoder_routing'):
        source = ROOT / f'compiler/test/{name}.ml'
        exe = BIN / f'test/{name}.exe'
        assert exe.stat().st_mtime_ns >= max(p.stat().st_mtime_ns for p in library + [source])
        watched.update([source, exe])
    compiler = BIN / 'bin/qec_sys.exe'
    driver = ROOT / 'compiler/bin/qec_sys.ml'
    assert compiler.stat().st_mtime_ns >= max(p.stat().st_mtime_ns for p in library + [driver])
    watched.update([compiler, driver])
    for directory in (HERE, SMALL):
        for suffix in ('*.qec', '*.machine', '*.sysspec', '*.sysprog'):
            watched.update(directory.glob(suffix))
    baseline = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine'
    watched.add(baseline)
    assert (HERE / 'input.machine').read_bytes() == baseline.read_bytes()
    assert read_program_bytes(HERE / 'input.qec') == read_program_bytes(HERE.parent / 'GE2021Preparation/input.qec')
    proofs.watched.update(watched)
    before = proofs.snapshot()
    report = {'status': 'PASS', 'checked_at': datetime.now(timezone.utc).isoformat(),
        'scope': 'Shared encoded Y+ preparation fragment and small complete resource controls.',
        'full_GE2021_resource_theorem': False, 'large_preparation_resource_theorem': False,
        'compiler_tests': {}, 'small': {}, 'rejections': {}}
    with tempfile.TemporaryDirectory(prefix='shared_preparation_audit_') as folder:
        folder = Path(folder)
        small = folder / 'small'
        small.mkdir()
        report['compiler_tests']['shared_preparation'] = native([BIN / 'test/shared_preparation.exe', small])
        for name in ('extraction_targets', 'y_encoder_routing'):
            report['compiler_tests'][name] = native([BIN / f'test/{name}.exe'])
        for path in small.iterdir():
            assert path.read_bytes() == read_program_bytes(SMALL / path.name), path.name
        expected = {
            'Steane_baseline': (13, 60400), 'Steane_slow_prepare': (12, 63400),
            'Steane_slow_route': (13, 101200), 'Steane_slow_decode': (13, 61400),
            'Surface_baseline': (17, 57900), 'Surface_slow_prepare': (15, 63100),
            'Surface_slow_route': (17, 100500), 'Surface_slow_decode': (17, 58900)}
        for name, expected_result in expected.items():
            result = execute(parse_source(small / (name + '.sysprog')))
            assert (result['peak_qubits'], result['final_time_ns']) == expected_result
            report['small'][name] = observation(result)
        print('PASS: eight regenerated small programs and three compiler regressions', flush=True)
        out = folder / 'paper.sysprog'
        begin = time.monotonic()
        report['compile'] = native([compiler, HERE / 'input.qec', '--machine',
            HERE / 'input.machine', '--system-spec', HERE / 'input.sysspec', '-o', out])
        report['compile_seconds'] = time.monotonic() - begin
        assert out.read_bytes() == read_program_bytes(HERE / 'input.sysprog')
        source = parse_source(out)
        assert set(source.interfaces) == set(source.gadgets)
        result = execute(source)
        assert (result['operations'], result['peak_qubits'], result['final_time_ns'],
                result['reserved_peak_qubits'], result['reserved_until_ns']) == (
                    166868, 1358, 11396320, 1358, 11396320)
        assert not result['missing_public_interfaces']
        report['paper_fragment'] = observation(result)
        ops, calls = expand(source)
        assert len(calls) == 27 and all(call.name == 'surfaceRoundLogicalAncilla' for call in calls)
        counts = Counter(op.kind for op in ops)
        assert counts['decode_syndrome'] == 9 and counts['measure'] == 27 * 728
        report['encoder'] = quantum_audit(ops)
        text = out.read_text(encoding='utf-8')
        root = text.split('\nprogram[', 1)[1]
        assert root.count('call surfaceRoundLogicalAncilla') == 1 and root.count('for ') == 4
        report['structure'] = {'static_extraction_call_sites': 1, 'dynamic_calls': 27,
            'root_loops': 4, 'bytes': out.stat().st_size}
        print('PASS: distance-27 preparation, 27 opaque calls, public interfaces and encoder audit', flush=True)
        # Check missing production contracts before emission; preserve an existing destination.
        absent = folder / 'missing.sysspec'
        absent.write_text(text[text.index('spec program:'):text.index('\nparams ')], encoding='utf-8')
        protected = folder / 'protected.sysprog'
        protected.write_text('previous artifact\n', encoding='utf-8')
        rejected = subprocess.run([str(compiler), str(HERE / 'input.qec'), '--machine',
            str(HERE / 'input.machine'), '--system-spec', str(absent), '-o', str(protected)],
            cwd=ROOT, env=native_environment(), capture_output=True, encoding='utf-8', timeout=120)
        assert rejected.returncode != 0 and 'surfaceRound' in rejected.stderr + rejected.stdout
        assert protected.read_text(encoding='utf-8') == 'previous artifact\n'
        report['missing_helper_contract_refused_atomically'] = True
        # Cheap isolated supply mutations on the small caller exercise all used services.
        small_text = (small / 'Surface_baseline.sysprog').read_text(encoding='utf-8')
        mutations = [
            ('physical_qubits', small_text.replace('qubits: 32 total', 'qubits: 16 total', 1)),
            ('gate_slots', small_text.replace('max_parallel_gates: 2 total', 'max_parallel_gates: 1 total')),
            ('decoder_slots', small_text.replace('decoders: 1 total', 'decoders: 0 total', 1)),
            ('classical_bandwidth', small_text.replace('classical_data_bandwidth: 8 bits/us',
                                                      'classical_data_bandwidth: 1 bits/us', 1)),
            ('routing_bandwidth', small_text.replace('qubit_routing_bandwidth: 5 qubits/us',
                                                    'qubit_routing_bandwidth: 4 qubits/us', 1)),
            ('ancilla_bandwidth', small_text.replace('ancilla_bandwidth: 2 qubits/us',
                                                    'ancilla_bandwidth: 1 qubits/us', 1)),
            ('missing_decode', '\n'.join(line for line in small_text.splitlines()
                                         if 'decode_syndrome  rounds=' not in line) + '\n'),
            ('private_reservation', text.replace('private_qubits: 629 total', 'private_qubits: 628 total'))]
        for name, altered in mutations:
            negative = folder / (name + '.sysprog')
            negative.write_text(altered, encoding='utf-8')
            try:
                execute(parse_source(negative))
            except VMError as error:
                report['rejections'][name] = error.info
            else:
                raise AssertionError('invalid mutation accepted: ' + name)
            print('PASS: rejected ' + name, flush=True)
    independent = ROOT / 'compiler/_scratch/resource-review/shared-preparation-independent.lean'
    begin = time.monotonic()
    report['clean_check_invocations'] = proofs.independent_import(independent)
    report['independent_import_seconds'] = time.monotonic() - begin
    assert proofs.snapshot() == before, 'watched inputs changed during audit'
    report['proofs'] = proofs.modules
    report['inputs_sha256'] = before
    report['wall_seconds'] = time.monotonic() - started
    (HERE / 'AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: independent Lean import and live-text binding; full GE2021 remains unproved', flush=True)


if __name__ == '__main__':
    main()
