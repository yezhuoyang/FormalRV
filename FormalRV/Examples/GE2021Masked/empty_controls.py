"""Independent zero-trip/inactive-branch controls of the actual compiled paper gadget."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import execute, parse_source
from scripts.program_sources import read_program_bytes


def main():
    source = HERE / 'cPrepMasked.sysprog'
    raw = read_program_bytes(source)
    text = raw.decode('utf-8')
    old = 'witness ctrlIdx=0, addBase=1, cst=1, n=1, dataBlocks=2'
    assert text.count(old) == 1
    observations = []
    with tempfile.TemporaryDirectory(prefix='ge2021_masked_empty_') as folder:
        for name, value, blocks in [('zero_trips', 'cst=1, n=0', 2),
                                   ('inactive_bit', 'cst=0, n=1', 2),
                                   ('inactive_repeated', 'cst=0, n=2', 3)]:
            path = Path(folder) / (name + '.sysprog')
            new = f'witness ctrlIdx=0, addBase=1, {value}, dataBlocks={blocks}'
            path.write_text(text.replace(old, new), encoding='utf-8')
            result = execute(parse_source(path))
            assert result['operations'] == 0 and result['peak_qubits'] == blocks * 729
            assert result['final_time_ns'] == 0
            # A black-box call reserves its declared upper horizon. The current
            # general loop bound can retain that reservation even for cst=0.
            if name == 'zero_trips':
                assert result['reserved_until_ns'] == 0
            observations.append(dict(name=name, source_sha256=result['source_sha256'],
                operations=0, peak_qubits=blocks * 729, final_time_ns=0,
                reserved_until_ns=result['reserved_until_ns']))
            print(f'PASS {name}: {blocks * 729} data qubits; no instructions; '
                  f"call reservation {result['reserved_until_ns']} ns", flush=True)
    assert read_program_bytes(source) == raw
    report = dict(status='PASS', full_GE2021_resource_theorem=False,
        compiled_source_sha256=hashlib.sha256(raw).hexdigest(), cases=observations)
    (HERE / 'EMPTY_CONTROLS.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
