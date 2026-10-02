"""Independently audit preparation outlining, with optional complete masked execution.

The compiler matcher is symbolic. VM comparisons below are finite tests, and are
reported separately from Lean's allocation-translation laws and the paper theorem.
"""
import argparse
from dataclasses import fields, replace
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import Op, _expand, execute, parse_source
from scripts.system_resource_audit import ProofInputs, digest

COMPARED = [field.name for field in fields(Op)
            if field.name not in {'line', 'stack', 'frames', 'uid', 'order'}]


def compare_ops(left, right):
    assert len(left) == len(right), (len(left), len(right))
    for index, (a, b) in enumerate(zip(left, right)):
        assert tuple(getattr(a, key) for key in COMPARED) == tuple(
            getattr(b, key) for key in COMPARED), (index, a.line, b.line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--vm-report', type=Path)
    args = parser.parse_args()
    started = time.monotonic()
    controls = ROOT / 'compiler/_scratch/resource-review/preparation-outline-controls'
    compiler_report = json.loads((HERE / 'OUTLINE_COMPILATION.json').read_text(encoding='utf-8'))
    assert compiler_report['status'] == 'PASS'
    assert compiler_report['output_sha256'] == digest(HERE / 'outlined.sysprog')
    watched = [Path(__file__), HERE / 'outlined.sysprog', HERE / 'outlined.sysspec',
        HERE / 'OUTLINE_COMPILATION.json', HERE.parent / 'GE2021PreparationShared/relocated.sysprog',
        *(ROOT / 'ftq_vm').glob('*.py'), *controls.glob('*.sysprog')]
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    # Compilation provenance describes the compiler that produced these bytes.
    # The VM audit is bound to those bytes and its own implementation. An unrelated
    # compiler edit after compilation must not discard a completed VM execution.
    # QEC, machine, and authored-contract inputs must still be the reviewed inputs.
    for path, value in compiler_report['inputs_sha256'].items():
        if Path(path).suffix in {'.qec', '.machine', '.sysspec', '.sysprog'}:
            assert digest(ROOT / path) == value, ('changed compilation input', path)
            before[path] = value
    proof = ProofInputs(ROOT, json.loads((HERE / 'helper_inputs.json').read_text(encoding='utf-8')),
                        HERE / 'HELPER_PROOF_AUDIT.json')
    for module, log in json.loads((HERE / 'outline_proofs.json').read_text(encoding='utf-8')).items():
        proof.checked(module, ROOT / log)
    proof.watched.update([HERE / 'outline_proofs.json', HERE / 'helper_inputs.json'])
    proof_before = proof.snapshot()
    clean = proof.independent_import(ROOT / 'compiler/_scratch/resource-review/outline-import.lean')
    cases = []
    for path in sorted(controls.glob('*.inline.sysprog')):
        other = path.with_name(path.name.replace('.inline.', '.outlined.'))
        inline, outlined = parse_source(path), parse_source(other)
        original, _ = _expand(inline, 100000)
        replacement, _ = _expand(outlined, 100000)
        compare_ops(original, replacement)
        old_result = execute(inline, max_ops=100000)
        new_result = execute(outlined, max_ops=100000)
        assert old_result['status'] == new_result['status'] == 'PASS'
        cases.append(dict(name=path.stem, operations=len(original),
                          inline=old_result, outlined=new_result))
        print('PASS: exact instruction comparison and both VM executions: ' + path.stem, flush=True)
    assert len(cases) == 8
    actual = parse_source(HERE / 'outlined.sysprog')
    saved = parse_source(HERE.parent / 'GE2021PreparationShared/relocated.sysprog')
    helper_checks = []
    # Compare the new generated implementation with the already proved returning
    # implementation at all three real positions. This is not a parametric proof.
    for abase, sbase, epoch in [(0, 2696922, 0), (177743, 2795204, 70201300),
                               (375142, 2932798, 159590065)]:
        entry = replace(saved.body[0], text=f'@{epoch} ns  call prepareYReturn({abase}, {sbase})')
        old_ops, _ = _expand(replace(saved, body=[entry]), 200000)
        new_ops, _ = _expand(replace(actual, body=[entry]), 200000)
        compare_ops(old_ops, new_ops)
        helper_checks.append(dict(ancilla_base=abase, syndrome_base=sbase, entry_ns=epoch,
                                  operations=len(new_ops)))
        print(f'PASS: saved preparation implementation at base {abase}', flush=True)
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='Finite execution equivalence controls, allocation translation laws, and '
              + ('full one-active-bit cPrepMasked VM audit' if args.full else 'no full caller execution'),
        full_GE2021_resource_theorem=False, complete_cPrepMasked_lean_certificate=False,
        generated_preparation_source_lean_certificate=False,
        compiler_provenance=compiler_report,
        compiled_source_sha256=actual.sha256, compared_fields=COMPARED,
        controls=cases, helper_checks=helper_checks, proofs=proof.modules, clean_checks=clean)
    assert proof_before == proof.snapshot(), 'Lean inputs changed during controls'
    assert all(digest(ROOT / path) == value for path, value in before.items()), 'control inputs changed'
    report['inputs_sha256'] = {**proof_before, **before}
    report['elapsed_seconds'] = time.monotonic() - started
    control_report = {**report, 'scope': 'Finite execution equivalence controls and allocation '
                      'translation laws; no full caller execution'}
    (HERE / 'OUTLINE_CONTROLS.json').write_text(json.dumps(control_report, indent=2) + '\n',
                                             encoding='utf-8')
    if args.full:
        print('Running complete outlined cPrepMasked in the independent VM...', flush=True)
        vm_inputs = {str(path.relative_to(ROOT)): digest(path)
                     for path in sorted((ROOT / 'ftq_vm').glob('*.py'))}
        if args.vm_report:
            evidence = json.loads(args.vm_report.read_text(encoding='utf-8'))
            assert evidence.get('format') == 'FormalRV.vm-execution.v1'
            assert evidence['vm_inputs_sha256'] == vm_inputs
            assert evidence['result']['source_sha256'] == actual.sha256
            assert evidence['result']['status'] == 'PASS'
            report['vm'] = evidence['result']
        else:
            report['vm'] = execute(actual, max_ops=6000000)
            assert vm_inputs == {str(path.relative_to(ROOT)): digest(path)
                                for path in sorted((ROOT / 'ftq_vm').glob('*.py'))}
            assert digest(HERE / 'outlined.sysprog') == actual.sha256
            # Save execution evidence before unrelated proof/provenance checks.
            # Reuse still requires exact source and VM-code hashes.
            evidence = dict(format='FormalRV.vm-execution.v1', vm_inputs_sha256=vm_inputs,
                            result=report['vm'], max_ops=6000000)
            (ROOT / 'compiler/_scratch/resource-review/masked-outline-vm-verified.json').write_text(
                json.dumps(evidence, indent=2) + '\n', encoding='utf-8')
        assert report['vm']['status'] == 'PASS'
        assert report['vm']['missing_public_interfaces'] == ['cPrepMasked']
    assert proof_before == proof.snapshot(), 'Lean inputs changed during audit'
    assert all(digest(ROOT / path) == value for path, value in before.items()), 'audit inputs changed'
    report['inputs_sha256'] = {**proof_before, **before}
    report['compiler_inputs_current'] = all((ROOT / path).exists() and
        digest(ROOT / path) == value for path, value in compiler_report['inputs_sha256'].items())
    report['elapsed_seconds'] = time.monotonic() - started
    target = HERE / ('OUTLINE_AUDIT.json' if args.full else 'OUTLINE_CONTROLS.json')
    target.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'clean_checks', 'elapsed_seconds']}))


if __name__ == '__main__':
    main()
