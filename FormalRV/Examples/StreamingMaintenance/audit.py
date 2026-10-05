"""Reproduce compiler output and audit it with the unchanged independent VM."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from ftq_vm.sysprog import VMError
from ftq_vm.test_streaming_maintenance import CASES, DEST, decoded_ages, observation


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    watched = [ROOT / 'compiler/lib/legacy_r2/rules2.ml', ROOT / 'compiler/test/maintenance_scope.ml',
               ROOT / 'compiler/lib/qec_to_sys/decode_batch.ml', ROOT / 'ftq_vm/sysprog.py',
               ROOT / 'ftq_vm/ownership.py', ROOT / 'ftq_vm/test_streaming_maintenance.py']
    watched = sorted(set(watched) | set((ROOT / 'compiler/lib').rglob('*.ml')) |
                     {ROOT / 'compiler/test/decode_batch.ml', Path(__file__)})
    before = {str(p.relative_to(ROOT)): digest(p) for p in watched}
    env = dict(os.environ)
    switch = Path('C:/Users/yezhu/AppData/Local/opam/4.14.1')
    env['PATH'] = str(switch / 'bin') + os.pathsep + env['PATH']
    env['OPAM_SWITCH_PREFIX'] = str(switch)
    env['CAML_LD_LIBRARY_PATH'] = ';'.join(str(switch / p) for p in
                                         ('lib/stublibs', 'lib/ocaml/stublibs', 'lib/ocaml'))
    with tempfile.TemporaryDirectory() as folder:
        ran = subprocess.run(['dune', 'exec', '--build-dir', '_build_guard_schedule',
                              './test/maintenance_scope.exe', '--', folder],
                             cwd=ROOT / 'compiler', env=env, text=True,
                             encoding='utf-8', capture_output=True, check=True)
        for name, *_ in CASES:
            assert (Path(folder) / f'{name}.sysprog').read_bytes() == read_program_bytes(
                DEST / f'{name}.sysprog'), name
        schedule_run = subprocess.run(
            ['dune', 'exec', '--build-dir', '_build_guard_schedule', './test/decode_batch.exe',
             '--', '--export', str(Path(folder) / 'bounded_decode.sysprog')],
            cwd=ROOT / 'compiler', env=env, text=True, encoding='utf-8',
            capture_output=True, check=True)
        scheduled = Path(folder) / 'bounded_decode_scheduled.sysprog'
        reference = ROOT / 'FormalRV/Examples/IdleMaintenance/bounded_decode_scheduled.sysprog'
        assert scheduled.read_bytes() == read_program_bytes(reference)
        result, ops = observation(scheduled.read_text(encoding='utf-8'))
        assert (result['final_time_ns'], result['peak_qubits']) == (40500, 5)
        optimized_age = max(decoded_ages(ops, 1000, 2000))
        assert optimized_age <= 17400
        optimized = dict(finish_ns=40500, peak_qubits=5, response_ns=optimized_age,
                         byte_identical_to=str(reference.relative_to(ROOT)),
                         sha256=digest(scheduled), compiler_checks=schedule_run.stdout)
    instances, controls = [], {}
    for name, latency, capacity, finish, age in CASES:
        text = read_program(DEST / f'{name}.sysprog').replace('\r\n', '\n')
        for rounds in range(31):
            result, ops = observation(text.replace(f'witness {name}=5',
                                                   f'witness {name}={rounds}'))
            jobs = (rounds + capacity - 1) // capacity
            delay = max(decoded_ages(ops, 1000, latency), default=0)
            assert result['final_time_ns'] == rounds * 7700 + jobs * latency
            assert result['peak_qubits'] == (5 if rounds else 4)
            assert delay <= capacity * 7700 + latency
            if rounds == 5:
                assert (result['final_time_ns'], delay) == (finish, age)
            instances.append(dict(machine=name, rounds=rounds, jobs=jobs,
                                  peak_qubits=result['peak_qubits'],
                                  finish_ns=result['final_time_ns'], response_ns=delay,
                                  response_bound_ns=capacity * 7700 + latency))
    text = read_program(DEST / 'rv_maint_decode.sysprog').replace('\r\n', '\n')
    mutations = {
        'qubits': text.replace('qubits: 5 total', 'qubits: 4 total', 1),
        'decoders': text.replace('decoders: 1 total', 'decoders: 0 total', 1),
        'gates': text.replace('max_parallel_gates: 1 total', 'max_parallel_gates: 0 total', 1),
        'classical': text.replace('classical_data_bandwidth: 2 bits/us',
                                  'classical_data_bandwidth: 1 bits/us', 1),
        'routing': text.replace('qubit_routing_bandwidth: 5 qubits/us',
                                'qubit_routing_bandwidth: 4 qubits/us', 1),
        'ancilla': text.replace('ancilla_bandwidth: 1 qubits/us',
                                'ancilla_bandwidth: 0 qubits/us', 1),
        'missing_decode': re.sub(r'^.*decode_syndrome  rounds=.*\n', '', text, flags=re.M),
        'missing_release': re.sub(r'^.*release_ancilla.*\n', '', text, flags=re.M),
        'missing_route': re.sub(r'^.* ns  route .*\n', '', text, flags=re.M),
        'early_decode': re.sub(r'@[^\n]* ns  (syndrome\[[^\n]*decode_syndrome)',
                               r'@0 ns  \1', text),
        'decoder_latency': text.replace('decoder_latency_ns: 2000 ns',
                                         'decoder_latency_ns: 2001 ns').replace(
            'decode_syndrome=2000', 'decode_syndrome=2001').replace('react=2000', 'react=2001')}
    for parameter, hold, latency in (
            ('gate1q_ns', 'gate1q', 100), ('gate2q_ns', 'gate2q', 200),
            ('measure_ns', 'measure', 1000), ('reset_ns', 'request_ancilla', 1000),
            ('route_latency_ns', 'transit', 1000)):
        mutations[parameter] = text.replace(f'{parameter}: {latency} ns',
                                            f'{parameter}: {latency + 1} ns').replace(
            f'{hold}={latency}', f'{hold}={latency + 1}')
    for name, variant in mutations.items():
        try:
            observation(variant)
        except VMError as error:
            controls[name] = error.info
        else:
            raise AssertionError('invalid resource/protocol control admitted: ' + name)
    tested = subprocess.run([sys.executable, '-X', 'utf8', '-m', 'unittest',
                             'ftq_vm.test_streaming_maintenance', 'ftq_vm.test_decode_batching',
                             'ftq_vm.test_maintenance_scope', '-v'],
                            cwd=ROOT, text=True, encoding='utf-8', capture_output=True, check=True)
    after = {str(p.relative_to(ROOT)): digest(p) for p in watched}
    assert before == after, 'audit inputs changed during execution'
    report = dict(checked_at=datetime.now(timezone.utc).isoformat(), status='PASS',
                  scope='Compiler-owned bounded maintenance batches; finite VM and ideal quantum audit.',
                  compiler_output_reproduced=True, instances=instances,
                  optimized_schedule=optimized,
                  rejection_controls=controls, source_sha256=before,
                  compiler_checks=ran.stdout, python_tests=tested.stderr,
                  outputs={f'{name}.sysprog': digest(DEST / f'{name}.sysprog')
                           for name, *_ in CASES},
                  continuous_whole_program_coverage=False,
                  universal_compiler_quantum_correctness=False)
    (DEST / 'VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'PASS: {len(instances)} fresh VM instances; {len(controls)} rejected controls; '
          '16 regression methods; 3 byte-identical compiler outputs.')


if __name__ == '__main__':
    main()
