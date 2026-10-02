"""Sweep physical ownership intervals without comparing every call with every operation.

Opaque call footprints stay reserved for the complete call span. Endpoints are half-open;
zero-duration instructions retain the emitted boundary-release convention. This module uses
only expanded VM objects and the VM's diagnostic callback, never compiler/Lean evidence.
"""


def check_call_ownership(ops, calls, fail):
    if not calls:
        return
    footprints = {call.uid: ({key for op in call.ops for key in op.qubits + op.work}
                            | set(getattr(call, 'borrowed_interface', ()))
                            | set(getattr(call, 'private_interface', ())))
                  for call in calls}
    events = []
    for call in calls:
        if call.start < call.end:
            events.extend(((call.start, 1, call.uid, 'call', call),
                           (call.end, 0, call.uid, 'call_end', call)))
    for op in ops:
        if not op.qubits and not op.work:
            continue
        events.append((op.start, 2, op.uid, 'op', op))
        if op.duration:
            events.append((op.end, 0, op.uid, 'op_end', op))

    active_calls, active_ops = {}, {}

    def candidates(index, keys):
        return {uid: item for key in keys for uid, item in index.get(key, {}).items()}

    def add(index, keys, item):
        for key in keys:
            index.setdefault(key, {})[item.uid] = item

    def remove(index, keys, item):
        for key in keys:
            bucket = index[key]
            del bucket[item.uid]
            if not bucket:
                del index[key]

    def call_op(call, op):
        if call.uid in op.frames:
            return
        if (not op.duration and op.start == call.start and call.ops
                and op.uid < call.ops[0].uid):
            return
        overlap = footprints[call.uid].intersection(op.qubits + op.work)
        fail('CALL_OWNERSHIP', f'call {call.name} owns {sorted(overlap)} until {call.end} ns',
             op.line, time=op.start, stack=op.stack, call_line=call.line)

    # kind disambiguates an operation and a call with the same numeric uid at an endpoint.
    for _, _, _, kind, item in sorted(events, key=lambda event: event[:4]):
        if kind == 'call_end':
            remove(active_calls, footprints[item.uid], item)
        elif kind == 'op_end':
            remove(active_ops, set(item.qubits + item.work), item)
        elif kind == 'call':
            keys = footprints[item.uid]
            for other in candidates(active_calls, keys).values():
                if other.uid in item.parents or item.uid in other.parents:
                    continue
                overlap = keys & footprints[other.uid]
                fail('CALL_OWNERSHIP', f'overlapping calls {other.name} and {item.name} '
                     f'share {sorted(overlap)}', item.line, time=item.start)
            for op in candidates(active_ops, keys).values():
                call_op(item, op)
            add(active_calls, keys, item)
        else:
            keys = set(item.qubits + item.work)
            for call in candidates(active_calls, keys).values():
                call_op(call, item)
            if item.duration:
                add(active_ops, keys, item)
