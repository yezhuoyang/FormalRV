"""Regenerate routes and shared maintenance; audit small proofs and the actual GE2021 readout."""
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
BIN = ROOT / 'compiler/_build_resource_review/default'
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from scripts.system_resource_audit import ProofInputs, digest, run
from ftq_vm.sysprog import execute, parse_source, VMError


def main():
    inputs = ProofInputs(ROOT)
    for module, logfile in [
        ('FormalRV.QParamSpecSys.Machine.RoutingLadder', 'routing-lemma.log'),
        ('FormalRV.Examples.RoutingLadder.Resource', 'routing-resource.log'),
        ('FormalRV.Examples.SharedMaintenance.Resource', 'shared-maintenance-resource.log'),
    ]:
        inputs.checked(module, SCRATCH / logfile)
    inputs.watched.add(Path(__file__))
    for folder in ['compiler/lib', 'ftq_vm']:
        inputs.watched.update((ROOT / folder).glob('*.ml' if 'compiler' in folder else '*.py'))
    readout = HERE.parent / 'GE2021Readout'
    shared = HERE.parent / 'SharedMaintenance'
    for folder in [HERE, shared, readout]:
        for suffix in ['*.sysprog', '*.qec', '*.machine', '*.sysspec']:
            inputs.watched.update(folder.glob(suffix))
    tests = ['routing_ladder', 'shared_maintenance', 'stabilizer_extraction', 'surgery_semantics',
             'explicit_maintenance', 'maintenance_scope', 'idle_scope', 'maintenance_window']
    for name in tests:
        source = ROOT / f'compiler/test/{name}.ml'
        executable = BIN / f'test/{name}.exe'
        assert executable.stat().st_mtime_ns >= max(source.stat().st_mtime_ns,
            *(path.stat().st_mtime_ns for path in (ROOT / 'compiler/lib').rglob('*.ml')))
        inputs.watched.update([source, executable])
    inputs.watched.update([ROOT / 'compiler/test/dune', BIN / 'bin/qec_sys.exe'])
    paper = ROOT / 'FormalRV/Audit/Resource/PaperInputs/GE2021/program.qec'
    fixed_machine = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine'
    inputs.watched.update([paper, fixed_machine, ROOT / 'compiler/test/ge2021_component.ml',
                           BIN / 'test/ge2021_component.exe', ROOT / 'compiler/bin/qec_sys.ml'])
    assert fixed_machine.read_bytes() == (readout / 'readout.machine').read_bytes()
    before = inputs.snapshot()
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  complete_paper_resource_certificates=0, compiler_tests={}, small_vm={},
                  full_readout_lean_certificate=False, proofs=inputs.modules)
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        for name in tests:
            output = folder / name
            output.mkdir()
            report['compiler_tests'][name] = run(ROOT, [BIN / f'test/{name}.exe', output]).strip()
        for name, saved in [('routing_ladder', HERE), ('shared_maintenance', shared)]:
            for path in (folder / name).iterdir():
                assert path.read_bytes() == read_program_bytes(saved / path.name), path.name
        for path in [*HERE.glob('*.sysprog'), *shared.glob('*.sysprog')]:
            result = execute(parse_source(path))
            report['small_vm'][path.stem] = {key: result[key] for key in
                ['final_time_ns', 'reserved_until_ns', 'peak_qubits', 'lower_bound_evidence']}
            if path.parent == shared:
                compiled = folder / path.name
                run(ROOT, [BIN / 'bin/qec_sys.exe', path.with_suffix('.qec'), '--machine',
                    path.with_suffix('.machine'), '--system-spec', path.with_suffix('.sysspec'),
                    '-o', compiled])
                assert compiled.read_bytes() == read_program_bytes(path), path.name
        source = read_program(HERE / 'ge2021.sysprog').replace('\r\n', '\n')
        controls = [
            ('bandwidth', source.replace('qubit_routing_bandwidth: 12 qubits/us',
                'qubit_routing_bandwidth: 11 qubits/us'), 'SERVICE_CAPACITY'),
            ('missing_route', source.replace('  @0 ns  route  data[0:17]\n', ''), 'ROUTE_REQUIRED'),
            ('invalidated_route', source[:source.index('program[')] +
                'program[data: 28, ancilla: 0, c: 0, syndrome: 0]:\n'
                '  @0 ns  route  data[0:1]\n  @1500 ns  route  data[0], data[2]\n'
                '  @3000 ns  CNOT  data[0:1]\n', 'ROUTE_REQUIRED'),
        ]
        report['negative_controls'] = {}
        for name, text, code in controls:
            path = folder / (name + '.sysprog')
            path.write_text(text, encoding='utf-8')
            try:
                execute(parse_source(path))
                raise AssertionError('invalid route accepted')
            except VMError as error:
                assert error.info['code'] == code, error.info
                report['negative_controls'][name] = error.info
        compiled = folder / 'readout.sysprog'
        run(ROOT, [BIN / 'test/ge2021_component.exe', 'readout', paper, fixed_machine, folder])
        for suffix in ['.qec', '.machine', '.sysspec']:
            assert compiled.with_suffix(suffix).read_bytes() == read_program_bytes(readout / ('readout' + suffix))
        run(ROOT, [BIN / 'bin/qec_sys.exe', readout / 'readout.qec', '--machine',
            readout / 'readout.machine', '--system-spec', readout / 'readout.sysspec', '-o', compiled])
        assert compiled.read_bytes() == read_program_bytes(readout / 'readout.sysprog')
        result = execute(parse_source(compiled), max_ops=2000000)
        assert (result['final_time_ns'], result['reserved_until_ns'], result['peak_qubits'],
                result['operations']) == (107127345, 116787945, 2871, 1481505)
        report['full_readout_vm'] = result
        report['full_readout_vm']['path'] = str(readout.relative_to(ROOT) / 'readout.sysprog')
        report['full_readout_admitted'] = True
    output = run(ROOT, [sys.executable, '-X', 'utf8', '-m', 'unittest',
        'ftq_vm.test_sized_decode', 'ftq_vm.test_scheduled_extraction',
        'ftq_vm.test_parametric_call_scopes', 'ftq_vm.test_idle_maintenance',
        'ftq_vm.test_ownership_sweep'])
    report['vm_unit_tests'] = int(re.search(r'Ran (\d+) tests', output)[1])
    report['clean_check_invocations'] = inputs.independent_import(SCRATCH / 'RoutingImport.lean')
    after = inputs.snapshot()
    assert before == after, 'input changed during audit'
    report['watched_sha256'] = after
    (HERE / 'AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'full_readout_admitted',
        'full_readout_lean_certificate', 'clean_check_invocations', 'vm_unit_tests',
        'complete_paper_resource_certificates']}, indent=2))


if __name__ == '__main__':
    main()
