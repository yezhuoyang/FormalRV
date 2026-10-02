"""Independent comparison of source-derived syndrome response bounds.

Both inputs must first pass the ordinary physical VM. This additional audit checks
every decoder read, including repeated reads. It is not a logical error-rate model.
"""
from collections import Counter, defaultdict
import argparse
import json
from pathlib import Path

from ftq_vm.sysprog import VMError, execute, expand, parse_source, register_widths


def instruction(op):
    return (op.kind, op.duration, op.qubits, op.work, op.reads, op.writes,
            op.arg, op.adaptive)


def responses(ops):
    produced, counts, result = {}, defaultdict(int), {}
    for op in ops:
        identity = instruction(op)
        occurrence = counts[identity]
        counts[identity] += 1
        if op.kind == 'measure':
            for key in op.writes:
                if key[0] != 'syndrome':
                    continue
                if key in produced:
                    raise VMError('RESPONSE_DUPLICATE', f'Duplicate syndrome producer: {key}',
                                  op.line)
                produced[key] = op.end
        if op.kind == 'decode_syndrome':
            for key in op.reads:
                if key[0] != 'syndrome':
                    continue
                if key not in produced:
                    raise VMError('RESPONSE_PRODUCER', f'Missing syndrome measurement: {key}',
                                  op.line)
                if op.start < produced[key]:
                    raise VMError('RESPONSE_ORDER', f'Decoder starts before {key} is ready',
                                  op.line)
                result[identity, occurrence, key] = (op.end - produced[key], op.line)
    return result


def compare(source, candidate):
    if (source.machine != candidate.machine or
            source.specs.get('factory', {}) != candidate.specs.get('factory', {}) or
            register_widths(source.widths, source.witness) !=
            register_widths(candidate.widths, candidate.witness)):
        raise VMError('RESPONSE_INPUTS', 'Retiming changed machine, factory, or register inputs')
    source_result, candidate_result = execute(source), execute(candidate)
    original, scheduled = expand(source)[0], expand(candidate)[0]
    if Counter(map(instruction, original)) != Counter(map(instruction, scheduled)):
        raise VMError('RESPONSE_INSTRUCTIONS', 'Retiming changed physical instructions or costs')
    before, after = responses(original), responses(scheduled)
    if before.keys() != after.keys():
        raise VMError('RESPONSE_COVERAGE', 'Retiming changed syndrome dependency occurrences')
    for edge, (age, line) in after.items():
        allowance = before[edge][0]
        if age > allowance:
            raise VMError('RESPONSE_BOUND',
                          f'{edge[2]} decoding delay {age} ns exceeds source bound {allowance} ns',
                          line, source_bound_ns=allowance, actual_response_ns=age)
    return dict(status='PASS', dependencies=len(before),
                source_time_ns=source_result['final_time_ns'],
                scheduled_time_ns=candidate_result['final_time_ns'],
                peak_qubits=candidate_result['peak_qubits'],
                maximum_response_ns=max((age for age, _ in after.values()), default=0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('candidate', type=Path)
    args = parser.parse_args()
    try:
        result = compare(parse_source(args.source), parse_source(args.candidate))
    except VMError as error:
        print(json.dumps(error.info, indent=2))
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
