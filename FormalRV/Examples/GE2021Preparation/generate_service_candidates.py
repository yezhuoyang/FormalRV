"""Candidate sweep cursors only; each transition and capacity check is replayed by Lean."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[3]
DEST = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import expand, parse_source, rates
from FormalRV.Examples.GE2021Preparation.audit_resource_bounds import digest


def main():
    path = DEST / 'input.sysprog'
    ops, calls = expand(parse_source(path))
    assert len(ops) == 166868 and not calls
    chunks = [ops[start:start + 64] for start in range(0, len(ops), 64)] + [[]]
    axes = dict(gates='max_parallel_gates', factories='factories', decoders='decoders',
                classical='classical_data_bandwidth', routing='qubit_routing_bandwidth',
                ancilla='ancilla_bandwidth')
    lines = ['import FormalRV.QParamSpecSys.Services.ServiceSweepChunks', '',
             '/-! Generated candidate states only. Services.lean checks every transition',
             'and capacity against the canonical sweep on exact source-linked instructions. -/',
             f'-- input.sysprog SHA256: {digest(path)}',
             'namespace FormalRV.Examples.GE2021Preparation.ServiceCandidates',
             'open FormalRV.QParamSpecSys.Services.ServiceSweepChunks',
             'set_option maxRecDepth 100000', '']
    for name, key in axes.items():
        cursor = 0
        active = []
        states = []
        profiles = []
        for chunk in chunks:
            profile = []
            for op in chunk:
                amount = rates(op, {})[key]
                if amount:
                    profile.append([op.start, op.start + op.duration, amount])
                    cursor = op.start
                    active = [(op.start + op.duration, amount)] + active
                    active = [(finish, value) for finish, value in active if cursor < finish]
            states.append((cursor, active.copy()))
            profiles.append(profile)
        profile_dir = DEST / 'ServiceProfiles'
        profile_dir.mkdir(exist_ok=True)
        (profile_dir / f'{name}.json').write_text(json.dumps(profiles) + '\n', encoding='utf-8')
        if all(state == (0, []) for state in states):
            lines += [f'def {name} : List Cursor := List.replicate {len(states)} (0, [])', '']
            continue
        lines.append(f'def {name} : List Cursor := [')
        for index, (cursor, holdings) in enumerate(states):
            lines.append(f'  ({cursor}, [')
            for offset in range(0, len(holdings), 3):
                row = ', '.join(f'({finish}, {amount})' for finish, amount in holdings[offset:offset+3])
                lines.append('    ' + row + (',' if offset + 3 < len(holdings) else ''))
            lines.append('  ])' + (',' if index + 1 < len(states) else ']'))
        lines.append('')
    lines.append('end FormalRV.Examples.GE2021Preparation.ServiceCandidates')
    assert all(len(line) <= 100 for line in lines)
    (DEST / 'ServiceCandidates.lean').write_text('\n'.join(lines) + '\n', encoding='utf-8')
    print(f'Generated {len(chunks)} cursor candidates per axis; no proof is claimed.')


if __name__ == '__main__':
    main()
