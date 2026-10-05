"""Reproduce the complete paper gadget and check its actual schedule independently.

This is a compiler/resource diagnostic, not a complete gadget or paper Lean certificate.
A successful saved VM result may be reused only for exactly the same source and VM code.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BIN = ROOT / 'compiler/_build_guard_schedule/default'
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.system_resource_audit import ProofInputs
from scripts.program_sources import read_program_bytes


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def checked_vm_evidence(evidence, source_hash, vm_inputs):
    assert evidence.get('format') == 'FormalRV.vm-execution.v1', 'VM cache lacks execution provenance'
    assert evidence['vm_inputs_sha256'] == vm_inputs, 'VM implementation changed since cached execution'
    result = evidence['result']
    assert result['status'] == 'PASS'
    assert result['source_sha256'] == source_hash, 'cached execution belongs to another source'
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cache = parser.add_mutually_exclusive_group()
    cache.add_argument('--vm-report', type=Path)
    cache.add_argument('--save-vm-report', type=Path)
    args = parser.parse_args()
    start = time.monotonic()
    paper = ROOT / 'FormalRV/Audit/Resource/PaperInputs/GE2021/program.qec'
    machine = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine'
    manifest = HERE / 'proofs.json'
    proof = ProofInputs(ROOT, {},
        HERE.parent / 'GE2021PreparationShared/EXECUTION_AUDIT.json')
    for module, log in json.loads(manifest.read_text(encoding='utf-8')).items():
        proof.checked(module, ROOT / log)
    proof.watched.update([Path(__file__), paper, machine, manifest,
        ROOT / 'compiler/test/ge2021_component.ml', ROOT / 'compiler/test/index_equivalence.ml',
        ROOT / 'compiler/bin/qec_sys.ml', ROOT / 'compiler/test/dune'])
    proof.watched.update((ROOT / 'compiler/lib').rglob('*.ml'))
    proof.watched.update((ROOT / 'ftq_vm').glob('*.py'))
    proof.watched.update(HERE.glob('cPrepMasked.*'))
    for name in ['test/ge2021_component.exe', 'test/index_equivalence.exe',
                 'test/extraction_targets.exe', 'bin/qec_sys.exe']:
        proof.watched.add(BIN / name)
    before = proof.snapshot()
    vm_inputs = {str(path.relative_to(ROOT)): digest(path)
                 for path in sorted((ROOT / 'ftq_vm').glob('*.py'))}
    env = dict(os.environ)
    env['PATH'] = 'C:/Users/yezhu/AppData/Local/opam/4.14.1/bin;' + env['PATH']

    def run(name, *values):
        result = subprocess.run([str(BIN / name), *map(str, values)], cwd=ROOT, env=env,
            capture_output=True, encoding='utf-8', timeout=180)
        assert result.returncode == 0, (result.stdout + result.stderr)[-4000:]
        return result.stdout.strip()

    report = dict(checked_at=datetime.now(timezone.utc).isoformat(),
        full_GE2021_resource_theorem=False, complete_cPrepMasked_lean_certificate=False,
        scope='Unchanged complete cPrepMasked body, distance 27, one active-bit witness; '
              'parametric loops retained. Contracts are admission candidates.')
    report['arithmetic_regression'] = run('test/index_equivalence.exe')
    report['extraction_regression'] = run('test/extraction_targets.exe')
    print('PASS: arithmetic and extraction regressions', flush=True)
    with tempfile.TemporaryDirectory(prefix='ge2021_masked_') as folder:
        folder = Path(folder)
        report['source_binding'] = run('test/ge2021_component.exe', 'cPrepMasked',
                                       paper, machine, folder)
        for extension in ['qec', 'machine', 'sysspec']:
            assert (folder / f'cPrepMasked.{extension}').read_bytes() == read_program_bytes(
                HERE / f'cPrepMasked.{extension}')
        out = folder / 'cPrepMasked.sysprog'
        report['compilation'] = run('bin/qec_sys.exe', folder / 'cPrepMasked.qec',
            '--machine', machine, '--system-spec', folder / 'cPrepMasked.sysspec', '-o', out)
        assert out.read_bytes() == read_program_bytes(HERE / 'cPrepMasked.sysprog')
        report['compiled_source_sha256'] = digest(out)
        # Alter the real first extraction width, rather than only testing an
        # arithmetic helper. A bad request must not replace a previous artifact.
        text = (folder / 'cPrepMasked.qec').read_text(encoding='utf-8')
        first = next(line for line in text.splitlines()
                     if line.lstrip().startswith('extract '))
        assert first.endswith(')') and ' -> syndrome[' in first
        wrong = first[:-1] + ' + 1)'
        bad = folder / 'wrong-count.qec'
        old_decode = 'decode rounds=27 ' + first.split(' -> ', 1)[1]
        new_decode = 'decode rounds=27 ' + wrong.split(' -> ', 1)[1]
        assert old_decode in text
        bad.write_text(text.replace(first, wrong, 1).replace(old_decode, new_decode, 1),
                       encoding='utf-8')
        protected = folder / 'protected.sysprog'
        protected.write_text('previous artifact\n', encoding='utf-8')
        refused = subprocess.run([str(BIN / 'bin/qec_sys.exe'), str(bad), '--machine',
            str(machine), '--system-spec', str(folder / 'cPrepMasked.sysspec'), '-o',
            str(protected)], cwd=ROOT, env=env, capture_output=True, encoding='utf-8', timeout=180)
        refused_message = refused.stdout + refused.stderr
        assert refused.returncode != 0 and 'extraction syndrome band must name exactly' in (
            refused_message), refused_message[-3000:]
        assert protected.read_text(encoding='utf-8') == 'previous artifact\n'
        report['wrong_source_band_refused_atomically'] = True
        print('PASS: unchanged paper gadget and byte-identical production compilation', flush=True)
    report['clean_checks'] = proof.independent_import(
        ROOT / 'compiler/_scratch/resource-review/masked-import.lean')
    report['arithmetic_declarations'] = proof.modules
    print('PASS: independently imported arithmetic theorems', flush=True)
    try:
        if args.vm_report:
            result = checked_vm_evidence(json.loads(args.vm_report.read_text(encoding='utf-8-sig')),
                                         report['compiled_source_sha256'], vm_inputs)
            report['vm_evidence'] = 'Saved independent execution; exact source and VM code matched'
            proof.watched.add(args.vm_report.resolve())
            before.update({str(args.vm_report.resolve().relative_to(ROOT)): digest(args.vm_report)})
        else:
            print('Running the independent VM on the complete gadget', flush=True)
            result = execute(parse_source(HERE / 'cPrepMasked.sysprog'), max_ops=6000000)
            report['vm_evidence'] = 'Fresh independent execution'
            if args.save_vm_report:
                assert before == proof.snapshot(), 'inputs changed during VM execution'
                assert vm_inputs == {str(path.relative_to(ROOT)): digest(path)
                    for path in sorted((ROOT / 'ftq_vm').glob('*.py'))}, 'VM input set changed'
                cache_path = args.save_vm_report.resolve()
                cache_path.relative_to(ROOT)
                cache_path.parent.mkdir(parents=True, exist_ok=True)
                with cache_path.open('w', encoding='utf-8') as output:
                    json.dump(dict(format='FormalRV.vm-execution.v1', result=result,
                        vm_inputs_sha256=vm_inputs, max_ops=6000000), output)
                    output.write('\n')
                proof.watched.add(cache_path)
                before[str(cache_path.relative_to(ROOT))] = digest(cache_path)
        report['vm'] = {key: value for key, value in result.items() if key != 'calls'}
        report['dynamic_calls'] = len(result['calls'])
        report['status'] = 'PASS'
    except VMError as error:
        report.update(status='BLOCKED', vm_error=error.info)
    assert before == proof.snapshot(), 'inputs changed during audit'
    report.update(inputs_sha256=before, elapsed_seconds=round(time.monotonic()-start, 3))
    (HERE / 'COMPILATION_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n',
                                               encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'elapsed_seconds']}), flush=True)


if __name__ == '__main__':
    main()
