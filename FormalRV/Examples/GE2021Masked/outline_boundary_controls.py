"""Negative VM controls for the new preparation's explicit returning boundary."""
from datetime import datetime, timezone
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.system_resource_audit import digest


def main():
    original = ROOT / 'compiler/_scratch/resource-review/preparation-outline-controls/Surface_baseline.outlined.sysprog'
    text = original.read_text(encoding='utf-8')
    before, helper = text.split('gadget prepareYReturn[', 1)
    helper, caller = helper.split('program[', 1)
    lines = helper.splitlines()
    route = next(i for i, line in enumerate(lines) if '  route  ' in line)
    decode = next(i for i, line in enumerate(lines) if 'decode_syndrome' in line)

    def without(index):
        return before + 'gadget prepareYReturn[' + '\n'.join(
            line for i, line in enumerate(lines) if i != index) + '\nprogram[' + caller

    changes = {
        'wrong_returned_range': text.replace(
            'returns: ancilla[prep_abase:prep_abase+8]',
            'returns: ancilla[prep_abase:prep_abase+7]', 1),
        'private_reservation_too_small': text.replace('private_qubits: 40 total',
                                                       'private_qubits: 8 total', 1),
        'encoder_route_removed': without(route),
        'preparation_decode_removed': without(decode),
    }
    watched = [original, Path(__file__), *(ROOT / 'ftq_vm').glob('*.py')]
    hashes = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    baseline = execute(parse_source(original), max_ops=100000)
    assert baseline['status'] == 'PASS'
    cases = []
    with tempfile.TemporaryDirectory(prefix='ge2021_outline_boundary_') as temporary:
        for name, source in changes.items():
            assert source != text, name
            path = Path(temporary) / (name + '.sysprog')
            path.write_text(source, encoding='utf-8')
            try:
                execute(parse_source(path), max_ops=100000)
            except VMError as error:
                cases.append(dict(name=name, **error.info))
            else:
                raise AssertionError(('invalid boundary accepted', name))
    assert hashes == {str(path.relative_to(ROOT)): digest(path) for path in watched}
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='One admitted returning preparation and four independently rejected mutations',
        baseline=baseline, cases=cases, inputs_sha256=hashes)
    (HERE / 'OUTLINE_BOUNDARY_CONTROLS.json').write_text(json.dumps(report, indent=2) + '\n',
                                                      encoding='utf-8')
    print(json.dumps(dict(status='PASS', cases=cases), indent=2))


if __name__ == '__main__':
    main()
