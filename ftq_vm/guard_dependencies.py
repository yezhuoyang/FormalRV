"""Independent guard-dependency audit; this is not full guarded resource admission.

Selector services must immediately precede their guards. Every primitive or opaque call in
the body starts after the selector completes. Callee guards are checked in local coordinates,
once per argument instance, so caller checks do not repeatedly expand gadget implementations.
"""
import re
from collections import Counter

from ftq_vm.sysprog import expr, fail, parse_op, sites, split, time_expr


LOOP = re.compile(r'for\s+(.+?)\s*(?:<=|≤)\s*(\w+)\s*<\s*(.+?)\s+every\s+(.+):')
TIMED = re.compile(r'@(.+?\s+(?:ns|us|µs|ms|s))\s+(.+)')
CALL = re.compile(r'call\s+([^\s:\[\](),]+)\((.*)\)')


def audit_guard_dependencies(source, max_visits=1000000):
    visits = guards = 0
    checked, active = set(), set()

    def visit(node):
        nonlocal visits
        visits += 1
        if visits > max_visits:
            fail('EXECUTION_LIMIT', 'guard dependency traversal limit', node.line)

    def iterations(match, scope, offset, node):
        lo, hi = expr(match[1], scope, node.line), expr(match[3], scope, node.line)
        if hi-lo > max_visits or not node.children:
            fail('EXECUTION_LIMIT', 'invalid or excessive guard loop', node.line)
        period = time_expr(match[4], scope, node.line)
        for index in range(lo, hi):
            yield {**scope, match[2]: index}, offset+(index-lo)*period

    def timed(node, scope, offset):
        match = TIMED.fullmatch(node.text)
        if not match or node.children:
            fail('UNSUPPORTED_CONTROL', node.text, node.line)
        return offset+time_expr(match[1], scope, node.line), match[2]

    def floor(nodes, scope, offset, cut):
        for node in nodes:
            visit(node)
            if node.text == 'skip' and not node.children:
                continue
            if node.text.startswith('when ') and node.text.endswith(':'):
                floor(node.children, scope, offset, cut)
            elif match := LOOP.fullmatch(node.text):
                for local, base in iterations(match, scope, offset, node):
                    floor(node.children, local, base, cut)
            else:
                start, _ = timed(node, scope, offset)
                if start < cut:
                    fail('GUARD_NOT_READY',
                         f'guarded operation/call starts at {start} ns before selector '
                         f'completion at {cut} ns', node.line, time=start, ready_at=cut)

    def walk(nodes, scope, offset, previous=None):
        nonlocal guards
        previous = [] if previous is None else previous
        for node in nodes:
            visit(node)
            if node.text == 'skip' and not node.children:
                previous = []
            elif node.text.startswith('when ') and node.text.endswith(':'):
                if not node.children:
                    fail('EMPTY_BODY', 'guard requires a body', node.line)
                groups = [sites(band, scope, node.line, records=True, allow_empty=True)
                          for band in split(node.text[5:-1])]
                if not groups:
                    fail('OPERAND', 'empty guard selector', node.line)
                expected = Counter(key for group in groups for key in group)
                actual, selector = Counter(), []
                # Read-only transfers may split/reorder groups. Keep multiplicities:
                # overlapping groups are separate traffic, not a set of unique bits.
                for op in reversed(previous):
                    selector.append(op)
                    actual.update(op.reads)
                    if actual == expected or not actual <= expected:
                        break
                if not selector or actual != expected:
                    fail('GUARD_SELECTOR_SERVICE',
                         'guard needs preceding classical-only reads of every selector group',
                         node.line)
                guards += 1
                floor(node.children, scope, offset, max(op.end for op in selector))
                walk(node.children, scope, offset)
                previous = []
            elif match := LOOP.fullmatch(node.text):
                for local, base in iterations(match, scope, offset, node):
                    previous = walk(node.children, local, base, previous)
            else:
                start, text = timed(node, scope, offset)
                if call := CALL.fullmatch(text):
                    name = call[1]
                    if name not in source.gadgets:
                        fail('UNKNOWN_GADGET', name, node.line)
                    gadget = source.gadgets[name]
                    args = tuple(expr(arg, scope, node.line) for arg in split(call[2]))
                    if len(args) != len(gadget.formals):
                        fail('ARITY', name, node.line)
                    key = (name, args)
                    if key in active or len(active) >= 64:
                        fail('EXECUTION_LIMIT', 'recursive guard contract needs a proof', node.line)
                    if key not in checked:
                        active.add(key)
                        walk(gadget.body, {**source.witness, **dict(zip(gadget.formals, args))}, 0)
                        active.remove(key)
                        checked.add(key)
                    previous = []
                else:
                    op = parse_op(text, start, source, scope, node, (), (), visits)
                    if (op.kind == 'pauli_frame_update' and not op.qubits
                            and not op.work and not op.writes):
                        previous.append(op)
                    else:
                        previous = []
        return previous
    walk(source.body, source.witness, 0)
    return {'guards_checked': guards, 'gadget_instances_checked': len(checked),
            'visited_nodes': visits, 'resource_admitted': False}


if __name__ == '__main__':
    import argparse
    import json
    import sys
    from ftq_vm.sysprog import VMError, parse_source

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sysprog')
    parser.add_argument('--max-visits', type=int, default=1000000)
    args = parser.parse_args()
    try:
        print(json.dumps(audit_guard_dependencies(parse_source(args.sysprog), args.max_visits)))
    except VMError as error:
        print(json.dumps(error.info), file=sys.stderr)
        sys.exit(1)
