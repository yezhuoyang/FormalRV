"""Bounded reference audit of every dynamic syntactic path in a small SysProg.

Each path is executed by the unchanged VM, with its own allocation/SSA/protocol state.
This intentionally over-approximates record-dependent choices. It is an audit oracle, not
the scalable proof strategy or a quantum simulator. Each reached loop/call occurrence chooses
independently; inactive subtrees contribute no choices. No guard syntax is deleted or cloned.
"""
from ftq_vm.guard_dependencies import audit_guard_dependencies
from ftq_vm.sysprog import (VMError, _expand, _execute, _call_ports, call_spec,
                           _check_lower_claims_on_trace, fail)


class _NeedChoice(Exception):
    """The canonical source traversal has reached the end of this decision prefix."""


def audit_guard_paths(source, max_paths=256, max_ops=1000000):
    if max_paths < 1:
        fail('EXECUTION_LIMIT', 'max_paths must be positive')
    dependency = audit_guard_dependencies(source, max_ops)

    paths, pending, interfaces = [], [()], {}
    while pending:
        prefix = pending.pop()
        decisions, occurrences = [], []

        def choose(node, scope, offset, stack):
            index = len(decisions)
            if index == len(prefix):
                raise _NeedChoice
            decision = prefix[index]
            decisions.append((node.line, decision))
            occurrences.append({'line': node.line, 'choice': decision, 'scope': dict(scope),
                                'offset_ns': offset, 'call_stack': list(stack)})
            return decision

        try:
            _, calls = _expand(source, max_ops, choose)
        except _NeedChoice:
            if len(paths) + len(pending) + 2 > max_paths:
                fail('EXECUTION_LIMIT', 'guard path count exceeds reference audit limit')
            pending.extend((prefix + (True,), prefix + (False,)))
            continue
        except VMError as error:
            error.info['guard_choices'] = decisions
            error.info['guard_occurrences'] = occurrences
            raise
        if len(decisions) != len(prefix):
            fail('GUARD_PATH_INTERNAL', 'unused decisions in a completed source traversal')
        for call in calls:
            private, borrowed = _call_ports(call)
            interface = interfaces.setdefault(call.interface_key,
                                               {'borrowed': set(), 'private': set(),
                                                'qubits': call_spec(source, call)['qubits']})
            interface['borrowed'].update(borrowed)
            interface['private'].update(private)
        paths.append((prefix, decisions, occurrences))

    for key, interface in interfaces.items():
        if interface['borrowed'] & interface['private']:
            fail('GADGET_INTERFACE', f'{key[0]}: a port is both borrowed and private across branches',
                 key[3])
        slots = interface['qubits'] - len(interface['borrowed'])
        if slots < 0:
            fail('GADGET_INTERFACE', f'{key[0]}: borrowed interface exceeds declared qubit budget',
                 key[3])
        interface['slots'] = slots

    results = []
    for prefix, decisions, occurrences in paths:
        choices = iter(prefix)
        try:
            result = _execute(source, max_ops, lambda *_: next(choices), interfaces,
                              _lower_claim_checker=_check_lower_claims_on_trace)
        except VMError as error:
            error.info['guard_choices'] = decisions
            error.info['guard_occurrences'] = occurrences
            raise
        results.append({'guard_choices': decisions, 'guard_occurrences': occurrences,
                        'final_time_ns': result['final_time_ns'],
                        'peak_qubits': result['peak_qubits'],
                        'reserved_until_ns': result['reserved_until_ns'],
                        'reserved_peak_qubits': result['reserved_peak_qubits'],
                        'lower_bound_evidence': result['lower_bound_evidence']})
    lower_evidence = None
    if results[0]['lower_bound_evidence'] is not None:
        # Every path and every reached gadget call has already checked its own claim.
        # Take the minimum of per-path schedule-independent floors, never the observed time.
        lower_evidence = {
            'qubits': min(item['lower_bound_evidence']['qubits'] for item in results),
            'time_ns': min(item['lower_bound_evidence']['time_ns'] for item in results),
            'semantics': 'minimum schedule-independent evidence over all dynamic syntactic paths; '
                         'not a Lean proof'}
    return {'source_sha256': source.sha256, 'resource_admitted': True,
            'method': 'all dynamic syntactic paths, canonical VM, bounded reference audit',
            'paths_checked': len(results), 'guards_checked': dependency['guards_checked'],
            'fixed_call_interfaces': len(interfaces),
            'maximum_path_time_ns': max(result['final_time_ns'] for result in results),
            'maximum_path_qubits': max(result['peak_qubits'] for result in results),
            'maximum_reserved_until_ns': max(result['reserved_until_ns'] for result in results),
            'maximum_reserved_qubits': max(result['reserved_peak_qubits'] for result in results),
            'lower_bound_evidence': lower_evidence,
            'paths': results}


if __name__ == '__main__':
    import argparse
    import json
    import sys
    from ftq_vm.sysprog import parse_source

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sysprog')
    parser.add_argument('--max-paths', type=int, default=256)
    parser.add_argument('--max-ops', type=int, default=1000000)
    args = parser.parse_args()
    try:
        print(json.dumps(audit_guard_paths(parse_source(args.sysprog),
                                           args.max_paths, args.max_ops)))
    except VMError as error:
        print(json.dumps(error.info), file=sys.stderr)
        sys.exit(1)
