"""Hash-linked ideal quantum/control audit. Guarded resource admission must still refuse."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, execute, parse_source
from ftq_vm.test_guarded_instrument import ideal_control, ROOT as EXAMPLES
from ftq_vm.test_channel_schedule import complex_input, max_error
from ftq_vm.test_maintenance_quantum import norm2, primitive
from ftq_vm.test_split_binding import project


def audit():
    cases = []
    for name, width in (('branching', 4), ('calls', 5)):
        path = EXAMPLES / f'{name}.sysprog'
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        source = parse_source(path)
        initial = complex_input(width)
        branches = ideal_control(source, initial, fuel=2)
        if name == 'branching':
            reference = [
                project(initial, 0, False),
                primitive(project(project(initial, 0, True), 1, False), 'H', [2]),
                primitive(primitive(project(project(initial, 0, True), 1, True), 'X', [2]), 'H', [2]),
            ]
        else:
            reference = [project(initial, 0, False),
                         primitive(primitive(project(initial, 0, True), 'H', [2]), 'H', [3])]
        assert len(branches) == len(reference)
        expected_starts = ([[0, 100], [0, 100, 300, 400, 700],
                            [0, 100, 300, 400, 600, 700]] if name == 'branching'
                           else [[0, 100], [0, 100, 350, 850]])
        assert [[event[2] for event in branch.events] for branch in branches] == expected_starts
        comparisons = []
        for branch, expected in zip(branches, reference):
            error = max_error(branch.quantum, expected)
            assert error < 1e-12
            comparisons.append(dict(probability=norm2(branch.quantum), max_amplitude_error=error,
                                    written_records={f'{r}[{i}]': b for (r, i), b
                                                     in branch.records.items()}, events=branch.events))
        total = sum(row['probability'] for row in comparisons)
        assert abs(total - 1) < 1e-12
        try:
            execute(source)
        except VMError as error:
            refusal = error.info['code']
            assert refusal == 'UNSUPPORTED_CONTROL'
        else:
            raise AssertionError('guarded resource admission unexpectedly succeeded')
        assert digest == hashlib.sha256(path.read_bytes()).hexdigest(), 'concurrent artifact change'
        cases.append(dict(path=path.relative_to(ROOT).as_posix(), sha256=digest,
                          resource_admitted=False, resource_refusal=refusal,
                          probability_sum=total, branches=comparisons))
    return dict(scope='Independent ideal quantum/control audit; no guarded resource conclusion, '
                'no noisy-decoder claim, and no Lean proof premise.', cases=cases)


if __name__ == '__main__':
    output = json.dumps(audit(), indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(output, encoding='utf-8')
    else:
        print(output, end='')
