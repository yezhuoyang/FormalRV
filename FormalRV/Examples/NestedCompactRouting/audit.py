"""Run the independent VM on a large instance of each exact compiler output."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import execute, parse_source


def main():
    examples = Path(__file__).resolve().parent
    report = {'checked_at': datetime.now(timezone.utc).isoformat(), 'instances': {}}
    for name, period, floor in [('fast', 1200, 1000), ('slow', 2000, 2000)]:
        source = read_program_bytes(examples / f'{name}.sysprog')
        n, m = 200, 200
        text = re.sub(r'witness n=\d+, m=\d+', f'witness n={n}, m={m}',
                      source.decode('utf-8'))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / f'{name}.sysprog'
            path.write_text(text, encoding='utf-8')
            start = perf_counter()
            result = execute(parse_source(path))
            seconds = perf_counter() - start
        assert result['operations'] == 3 * n * m
        assert len(result['calls']) == n * m
        assert result['final_time_ns'] == period * n * m
        assert result['reserved_until_ns'] == period * n * m
        assert result['peak_qubits'] == result['reserved_peak_qubits'] == 4
        assert result['lower_bound_evidence']['time_ns'] >= floor * n * m
        item = {
            'source_sha256': hashlib.sha256(source).hexdigest(),
            'compact_source_lines': len(source.splitlines()),
            'witness': {'n': n, 'm': m},
            'operations': result['operations'],
            'calls': len(result['calls']),
            'peak_qubits': result['peak_qubits'],
            'reserved_peak_qubits': result['reserved_peak_qubits'],
            'final_time_ns': result['final_time_ns'],
            'written_lower_time_ns': floor * n * m,
            'vm_lower_time_ns': result['lower_bound_evidence']['time_ns'],
            'audit_wall_seconds': seconds,
        }
        report['instances'][name] = item
        print(json.dumps({name: item}), flush=True)
    report['vm_sha256'] = hashlib.sha256((ROOT / 'ftq_vm/sysprog.py').read_bytes()).hexdigest()
    report['scope'] = 'Finite independent VM audit; universal Lean proof is recorded separately.'
    (examples / 'VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
