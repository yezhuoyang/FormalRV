"""Emit untrusted bounded numerical candidates; Lean checks every value against its own model."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
DEST = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import expand, parse_source, rates
from FormalRV.Examples.GE2021Preparation.audit_resource_bounds import digest


def main():
    path = DEST / 'input.sysprog'
    ops, calls = expand(parse_source(path))
    assert not calls and len(ops) == 166868
    chunks = [ops[start:start + 64] for start in range(0, len(ops), 64)] + [[]]
    axes = dict(gates='max_parallel_gates', factories='factories', decoders='decoders',
                classical='classical_data_bandwidth', routing='qubit_routing_bandwidth',
                ancilla='ancilla_bandwidth')
    candidates = {name: [sum(rates(op, {})[key] * op.duration for op in chunk)
                         for chunk in chunks] for name, key in axes.items()}
    candidates['completion'] = [max((op.start + op.duration for op in chunk), default=0)
                                for chunk in chunks]
    assert sum(candidates['routing']) == 116922000 and max(candidates['completion']) == 9813580
    lines = ['import FormalRV.QParamSpecSys.Certificate.ResourceReflection', '',
             '/-! Generated candidate data, not a proof. Work.lean checks every local value',
             'against the exact source-linked operations using the canonical Lean resource model. -/',
             f'-- input.sysprog SHA256: {digest(path)}',
             'namespace FormalRV.Examples.GE2021Preparation.WorkCandidates',
             'set_option maxRecDepth 100000', '']
    for name, values in candidates.items():
        lines.append(f'def {name} : List Nat := [')
        for index in range(0, len(values), 8):
            row = ', '.join(map(str, values[index:index + 8]))
            lines.append('  ' + row + (',' if index + 8 < len(values) else ']'))
        lines.append('')
    lines.append('end FormalRV.Examples.GE2021Preparation.WorkCandidates')
    (DEST / 'WorkCandidates.lean').write_text('\n'.join(lines) + '\n', encoding='utf-8')
    print(f'Generated {len(chunks)} candidate values per observation; no proof is claimed.')


if __name__ == '__main__':
    main()
