"""Audit historical SSA on all potential writes, without enumerating guard choices.

This is a static name audit, not execution or resource admission. Reuse the VM's strict
parser, lexical call/loop expansion and checked arithmetic. Visit every guard body; no
decision about physical outcomes is made. Retired allocations and factory workspace
remain in the history. Resource/protocol checks must still use actual paths/contracts.
"""
from ftq_vm.sysprog import _expand, fail


def audit_potential_ssa(source, max_ops=1000000):
    if max_ops < 1:
        fail('EXECUTION_LIMIT', 'max_ops must be positive')
    ops, calls = _expand(source, max_ops, lambda *_: True)
    allocations, records = {}, {}
    for op in ops:
        acquired = (op.qubits if op.kind == 'request_ancilla' else ()) + op.work
        for history, keys, code in ((allocations, acquired, 'SSA_POTENTIAL_ALLOCATION'),
                                    (records, op.writes, 'SSA_POTENTIAL_RECORD')):
            for key in keys:
                if key in history:
                    first = history[key]
                    fail(code, f'{key} repeats a potential identity first declared at '
                         f'line {first.line}', op.line, stack=op.stack,
                         first_line=first.line, first_stack=first.stack)
                history[key] = op
    return {'source_sha256': source.sha256, 'ssa_checked': True,
            'resource_admitted': False, 'potential_operations': len(ops),
            'call_instances': len(calls), 'allocation_identities': len(allocations),
            'record_identities': len(records)}


if __name__ == '__main__':
    import argparse
    import json
    import sys
    from ftq_vm.sysprog import VMError, parse_source

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sysprog')
    parser.add_argument('--max-ops', type=int, default=1000000)
    args = parser.parse_args()
    try:
        print(json.dumps(audit_potential_ssa(parse_source(args.sysprog), args.max_ops)))
    except VMError as error:
        print(json.dumps(error.info), file=sys.stderr)
        sys.exit(1)
