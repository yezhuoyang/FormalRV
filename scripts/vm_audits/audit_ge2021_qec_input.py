"""Audit the regenerated GE2021 input and its direct QEC text entry path.

This is translation testing and independent resource simulation, not a paper theorem.
Canonical paper inputs are read-only. All trial compiler outputs use a temporary folder.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.vm_audits.paper_factory_reference import ge2021_factory
from scripts.program_sources import read_program_bytes

DEST = ROOT / 'FormalRV/Audit/Resource/PaperInputs/GE2021'
QPPM = ROOT / 'FormalRV/Audit/GidneyEkera2021/GE2021.qppm'
QEC = DEST / 'program.qec'
COMPONENT = DEST.parent / 'components/GE2021Surface27'


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    watched = [QPPM, QEC, Path(__file__), COMPONENT / 'input.machine',
               COMPONENT / 'one.sysspec', ROOT / 'compiler/bin/prepare_qec.ml',
               ROOT / 'compiler/bin/qec_sys.ml', ROOT / 'compiler/test/qec_canonical_text.ml',
               ROOT / 'compiler/test/lowering_ledger.ml', ROOT / 'ftq_vm/sysprog.py',
               ROOT / 'ftq_vm/ownership.py'] + list((ROOT / 'compiler/lib').rglob('*.ml'))
    before = {str(p.relative_to(ROOT)): digest(p) for p in watched}
    env = dict(os.environ)
    switch = Path('C:/Users/yezhu/AppData/Local/opam/4.14.1')
    env['PATH'] = str(switch / 'bin') + os.pathsep + env['PATH']
    env['OPAM_SWITCH_PREFIX'] = str(switch)
    env['CAML_LD_LIBRARY_PATH'] = ';'.join(str(switch / p) for p in
                                        ('lib/stublibs', 'lib/ocaml/stublibs', 'lib/ocaml'))

    def compiler(name, *args, success=True):
        ran = subprocess.run(['dune', 'exec', '--build-dir', '_build_guard_schedule',
                              f'./{name}.exe', '--', *map(str, args)],
                             cwd=ROOT / 'compiler', env=env, encoding='utf-8',
                             capture_output=True, timeout=120)
        if (ran.returncode == 0) != success:
            raise AssertionError(ran.stdout + ran.stderr)
        return ran.stdout + ran.stderr

    text = read_program_bytes(QEC).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')
    names = re.findall(r'^gadget ([^\s\[]+)\[', text, re.M)
    assert len(names) == len(set(names)) == 33
    assert 'Surface [[729,1,27]]:' in text and 'rounds=3 ' not in text
    assert '#' not in text, 'QEC artifacts must be comment-free'
    results, controls = [], {}
    with tempfile.TemporaryDirectory(prefix='ge2021_qec_audit_') as folder:
        folder = Path(folder)
        prepared = folder / 'program.qec'
        preparation = compiler('bin/prepare_qec', QPPM, '--code', 'surface',
                               '--distance', '27', '-o', prepared)
        obligations = re.findall(r'^# layout .+$', preparation, re.M)
        assert len(obligations) == 94
        assert prepared.read_bytes() == read_program_bytes(QEC), 'regenerated paper QEC differs'
        tests = compiler('test/qec_canonical_text', '--paper', prepared, '--export', folder)
        assert '33 gadgets, 134 parameters, 4 product templates' in tests
        for reference in sorted(folder.glob('*.sysprog')):
            compiled = reference.with_name(reference.stem + '_direct.sysprog')
            compiler('bin/qec_sys', reference.with_suffix('.qec'), '--machine',
                     reference.with_suffix('.machine'), '--system-spec',
                     reference.with_suffix('.sysspec'), '-o', compiled)
            assert compiled.read_bytes() == reference.read_bytes(), reference.name
            result = execute(parse_source(compiled))
            results.append(dict(case=reference.stem,
                                compiled_sha256=digest(compiled),
                                **{k: result[k] for k in ('final_time_ns', 'peak_qubits',
                                   'operations', 'reserved_peak_qubits', 'service_peaks',
                                   'reserved_service_peaks', 'lower_bound_evidence')}))
        assert len(results) == 6
        by_name = {row['case']: row for row in results}
        for code in ('Surface', 'Steane', 'FiveQubit'):
            fast, slow = (by_name[f'{code}_{t}'] for t in (700, 1900))
            assert slow['final_time_ns'] - fast['final_time_ns'] == 2 * (1900 - 700)
            assert slow['peak_qubits'] == fast['peak_qubits']

        # Each control independently tightens a real machine constraint.
        original = (folder / 'Surface_700.sysprog').read_text(encoding='utf-8')
        for field, old, new in [('ancilla_bandwidth', '1000 qubits/us', '1 qubits/us'),
                                ('qubit_routing_bandwidth', '1000 qubits/us', '1 qubits/us'),
                                ('classical_data_bandwidth', '1000 bits/us', '1 bits/us'),
                                ('decoders', '1 total', '0 total'),
                                ('max_parallel_gates', '1 total', '0 total'),
                                ('qubits', '10000 total', '27 total')]:
            assert f'{field}: {old}' in original
            trial = folder / f'bad_{field}.sysprog'
            trial.write_text(original.replace(f'{field}: {old}', f'{field}: {new}', 1),
                             encoding='utf-8')
            try:
                execute(parse_source(trial))
            except VMError as error:
                controls[field] = error.info
            else:
                raise AssertionError(f'VM accepted tightened {field}')

        # Failure must preserve a previously generated target, including when
        # a valid paper file is paired with incomplete local component contracts.
        sentinel = (folder / 'Surface_700.sysprog').read_bytes()
        failed_target = folder / 'refused.sysprog'
        failed_target.write_bytes(sentinel)
        preflight = compiler('bin/qec_sys', prepared, '--machine', COMPONENT / 'input.machine',
                             '--system-spec', COMPONENT / 'one.sysspec', '-o', failed_target,
                             success=False)
        assert 'missing system resource contracts for 33 source gadgets:' in preflight
        assert all(name in preflight for name in names)
        assert failed_target.read_bytes() == sentinel
        old = prepared.read_bytes()
        for distance in ('0', '-1'):
            compiler('bin/prepare_qec', QPPM, '--code', 'surface', '--distance', distance,
                     '-o', prepared, success=False)
            assert prepared.read_bytes() == old
        invalid = folder / 'invalid.qppm'
        invalid.write_text('unexpected source declaration\n', encoding='utf-8')
        compiler('bin/prepare_qec', invalid, '--code', 'surface', '--distance', '27',
                 '-o', prepared, success=False)
        assert prepared.read_bytes() == old

    # The old unsplit request was impossible. The same R2 allocation branch now
    # partitions the physical block into fixed-duration requests; this local input
    # does not yet include the paper's encoded-state preparation or arithmetic.
    allocation = next(line.strip() for line in text.splitlines()
                      if line.strip() == 'alloc LogicalAncilla[i*3,i*3 + 1)')
    machine_text = (COMPONENT / 'input.machine').read_text(encoding='utf-8')
    reset = int(re.search(r'reset_ns:\s*(\d+) ns', machine_text)[1])
    bandwidth = int(re.search(r'ancilla_bandwidth:\s*(\d+) qubits/us', machine_text)[1])
    needed = (729 * 1000 + reset - 1) // reset
    assert (reset, bandwidth, needed) == (400, 20, 1823)
    block = ROOT / 'FormalRV/Examples/AncillaPreparation/ge2021_block.sysprog'
    block_result = execute(parse_source(block))
    capacity = bandwidth * reset // 1000
    jobs = (729 + capacity - 1) // capacity
    assert (capacity, jobs, block_result['final_time_ns'], block_result['peak_qubits']) == (
        8, 92, 36800, 729)
    assert before == {str(p.relative_to(ROOT)): digest(p) for p in watched}, 'sources changed'
    report = dict(
        status='GE2021_QEC_TEXT_READY_LOCAL_VM_TESTS_PASS_FULL_RESOURCE_PROOF_PENDING',
        checked_at=datetime.now(timezone.utc).isoformat(), sources=before,
        code=dict(name='Surface', n=729, k=1, d=27), source_gadgets=names,
        scalar_parameters=134, canonical_product_templates=4,
        layout_obligations=obligations, paper_factory_reference=ge2021_factory(),
        preparation_output=preparation, text_test_output=tests,
        direct_cli_byte_equal_cases=len(results), independent_vm=results,
        machine_negative_controls=controls,
        unchanged_target_negative_controls=4, missing_contract_preflight=preflight,
        encoded_preparation_bandwidth=dict(
            source_instruction=allocation, physical_qubits_per_block=729,
            reset_ns=reset, current_qubits_per_us=bandwidth,
            unsplit_required_qubits_per_us=needed, batch_capacity=capacity, batches=jobs,
            allocation_finish_ns=block_result['final_time_ns'],
            allocation_peak_qubits=block_result['peak_qubits'],
            local_compiled_sha256=digest(block),
            scope='Bandwidth-aware physical allocation is admitted; encoded-state preparation '
                  'and whole-paper resource conclusions remain separate obligations'),
        open_obligations=[
            'Author and prove all 33 paper gadget contracts, then the program contract.',
            'Supply complete scalar/table witnesses for the selected arithmetic instance.',
            'Discharge recorded layout and symbolic commuting-factor obligations.',
            'Supply an admitted timed factory implementation for the distance-27/15 profile.',
            'Admit complete encoded-state preparation and whole-program idle maintenance.',
            'Compile and admit the complete schedule; prove its upper and causal lower bounds.'],
        universal_compiler_correctness=False, complete_paper_resource_proofs=0)
    (DEST / 'QEC_INPUT_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: full GE2021 distance-27 QEC; 6 direct compilations/VM audits; '
          '6 capacity controls; 4 unchanged-target controls. Full paper theorem remains open.')


if __name__ == '__main__':
    main()
