"""Locate the three actual preparations and compare them with the saved implementation.

This is an independent finite-witness source comparison, not a parametric Lean theorem.
The full compiled file is unchanged; temporary source views are used only for expansion.
"""
from dataclasses import fields, replace
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import Op, _expand, parse_source
from scripts.program_sources import read_program_bytes


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    actual_path = HERE / 'cPrepMasked.sysprog'
    saved_path = HERE.parent / 'GE2021PreparationShared/relocated.sysprog'
    watched = [actual_path, saved_path, Path(__file__), *(ROOT / 'ftq_vm').glob('*.py')]
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    actual, saved = parse_source(actual_path), parse_source(saved_path)
    assert actual.machine == saved.machine
    assert actual.witness == dict(ctrlIdx=0, addBase=1, cst=1, n=1, dataBlocks=2)
    caller = actual.gadgets['cPrepMasked']
    outer = caller.body[0]
    active = outer.children[0]
    assert outer.text.startswith('for 0 <= i < n every ')
    assert active.text.startswith('for 0 <= rv_g0 < cst/2^i%2 every ')
    # Diagnostics and dynamic call ancestry differ. All execution fields, in
    # original source order, must match, including streamed-decoder input time.
    compared = [field.name for field in fields(Op)
                if field.name not in {'line', 'stack', 'frames', 'uid', 'order'}]
    starts = [i for i, node in enumerate(active.children)
              if node.text.startswith('for 0 <= rv_prepare_batch < 92 every 400 ns:')]
    assert len(starts) == 3
    preparations = []
    for start in starts:
        end = next(i for i in range(start, len(active.children))
                   if active.children[i].text.startswith(
                       'for 0 <= rv_maint_decode < 9 every 1073400 ns:'))
        prefix = active.children[start:end + 1]
        assert len(prefix) == 2500
        selected = replace(caller,
            body=[replace(outer, children=[replace(active, children=prefix)])])
        actual_view = replace(actual, gadgets={**actual.gadgets, 'cPrepMasked': selected})
        actual_ops, calls = _expand(actual_view, 200000)
        first_extraction = next(call for call in calls if call.name == 'surfaceRoundLogicalAncilla')
        abase, sbase = first_extraction.env['dbase'], first_extraction.env['cbase']
        epoch = actual_ops[0].start
        saved_view = replace(saved, body=[replace(saved.body[0],
            text=f'@{epoch} ns  call prepareYReturn({abase}, {sbase})')])
        saved_ops, _ = _expand(saved_view, 200000)
        assert len(actual_ops) == len(saved_ops)
        fingerprint = hashlib.sha256()
        for index, (left, right) in enumerate(zip(actual_ops, saved_ops)):
            a = tuple(getattr(left, key) for key in compared)
            b = tuple(getattr(right, key) for key in compared)
            assert a == b, (index, left.line, right.line, a, b)
            fingerprint.update(repr(a).encode('utf-8'))
            fingerprint.update(b'\n')
        horizon = max(op.end for op in actual_ops)
        assert horizon - epoch == 11396320
        preparations.append(dict(source_node_count=len(prefix), operations=len(actual_ops),
            completion_ns=horizon, ancilla_base=abase, syndrome_base=sbase, entry_ns=epoch,
            execution_fields_sha256=fingerprint.hexdigest()))
    assert before == {str(path.relative_to(ROOT)): digest(path) for path in watched}
    result = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='All three actual masked preparations, one-active-bit witness, compared with '
              'relocated prepareYReturn; not a parametric source or whole-caller resource proof',
        compiled_source_sha256=actual.sha256, reference_source_sha256=saved.sha256,
        preparations=preparations, compared_fields=compared,
        inputs_sha256=before)
    (HERE / 'PREPARATION_BINDING.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', preparations=preparations), indent=2))


if __name__ == '__main__':
    main()
