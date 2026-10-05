"""Source-derived GE2021 component checks; VM evidence is independent of Lean proofs."""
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
BIN = ROOT / 'compiler/_build_resource_review/default'
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import execute, parse_source, VMError
from scripts.program_sources import read_program, read_program_bytes


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def run(args, expected=0, timeout=180):
    result = subprocess.run([str(arg) for arg in args], cwd=ROOT, capture_output=True,
                            text=True, encoding='utf-8', timeout=timeout,
                            env=dict(os.environ, LEAN_NUM_THREADS='1'))
    assert result.returncode == expected, (result.stdout + result.stderr)[-5000:]
    return result.stdout + result.stderr


def main():
    watched = [Path(__file__), ROOT / 'compiler/test/ge2021_component.ml',
               ROOT / 'FormalRV/Audit/Resource/PaperInputs/GE2021/program.qec',
               ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine']
    watched += list((ROOT / 'compiler/lib').rglob('*.ml')) + list((ROOT / 'ftq_vm').glob('*.py'))
    watched += [BIN / 'test/ge2021_component.exe', BIN / 'bin/qec_sys.exe']
    watched += list(HERE.glob('cPrepConst.*'))
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  complete_paper_resource_certificates=0, vm_cases=0, controls={})
    with tempfile.TemporaryDirectory() as temp:
        output = Path(temp)
        for name in ['cPrepConst', 'readout']:
            report[name + '_source'] = run([BIN / 'test/ge2021_component.exe', name,
                ROOT / 'FormalRV/Audit/Resource/PaperInputs/GE2021/program.qec',
                ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine',
                output]).strip()
        base = output / 'cPrepConst'
        run([BIN / 'bin/qec_sys.exe', base.with_suffix('.qec'), '--machine',
             base.with_suffix('.machine'), '--system-spec', base.with_suffix('.sysspec'),
             '-o', base.with_suffix('.sysprog')])
        for suffix in ['.qec', '.machine', '.sysspec', '.sysprog']:
            assert base.with_suffix(suffix).read_bytes() == read_program_bytes(HERE / ('cPrepConst' + suffix))
        source = read_program(HERE / 'cPrepConst.sysprog').replace('\r\n', '\n')
        fixture = output / 'case.sysprog'
        for n in range(7):
            for cst in range(1 << n):
                for add_base in [0, 2]:
                    witness = f'witness addBase={add_base}, cst={cst}, n={n}, dataBlocks={add_base+n}'
                    fixture.write_text(re.sub(r'^witness .*$', witness, source, flags=re.M),
                                       encoding='utf-8')
                    result = execute(parse_source(fixture))
                    assert result['operations'] == cst.bit_count()
                    assert result['final_time_ns'] == cst.bit_length() * 40
                    assert result['peak_qubits'] == (add_base + n) * 729
                    assert result['reserved_until_ns'] == n * 40
                    assert not any(result['service_peaks'].values())
                    report['vm_cases'] += 1
        report['printed_witness'] = execute(parse_source(HERE / 'cPrepConst.sysprog'))
        for label, changed in [
            ('qubit_capacity', source.replace('qubits: 20000000 total', 'qubits: 2186 total')),
            ('gadget_time', source.replace('runtime: n * 40 ns', 'runtime: n * 39 ns', 1)),
            ('frame_latency', source.replace('pauli_frame_update=40', 'pauli_frame_update=65')
                .replace('pauli_frame_update_ns: 40 ns', 'pauli_frame_update_ns: 65 ns')),
        ]:
            fixture.write_text(changed, encoding='utf-8')
            try:
                execute(parse_source(fixture))
                raise AssertionError(f'{label}: invalid mutation accepted')
            except VMError as error:
                report['controls'][label] = str(error)
        # Compilation now preserves one atomic job with explicit input service.
        old = output / 'readout.sysprog'
        run([BIN / 'bin/qec_sys.exe', output / 'readout.qec', '--machine',
            output / 'readout.machine', '--system-spec', output / 'readout.sysspec', '-o', old])
        listing = old.read_text(encoding='utf-8')
        sized = [line for line in listing.splitlines() if 'input_ns=' in line]
        assert len(sized) == 1 and 'rounds=27  input_ns=102375 ns' in sized[0]
        report['readout_compiled'] = True
        report['readout_pending'] = 'Routing and shared-maintenance VM admission pass separately; complete gadget resource proof remains open.'
        # A genuinely impossible machine must still preserve preexisting output on refusal.
        impossible = output / 'zero-classical.machine'
        impossible.write_text((output / 'readout.machine').read_text().replace(
            'classical_data_bandwidth: 192 bits/us', 'classical_data_bandwidth: 0 bits/us'))
        old.write_text('preserve this existing output\n', encoding='utf-8')
        refusal = run([BIN / 'bin/qec_sys.exe', output / 'readout.qec', '--machine',
            impossible, '--system-spec', output / 'readout.sysspec', '-o', old],
            expected=1)
        assert old.read_text() == 'preserve this existing output\n'
        report['controls']['zero_classical_compiler'] = refusal.strip()
    after = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    assert before == after, 'source or executable changed during audit'
    report['hashes'] = before
    (HERE / 'VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'vm_cases', 'controls',
                                                 'complete_paper_resource_certificates']}, indent=2))


if __name__ == '__main__':
    main()
