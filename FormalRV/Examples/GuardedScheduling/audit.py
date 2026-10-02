"""Independently execute every dynamic syntactic path of the emitted small examples."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.guard_paths import audit_guard_paths
from ftq_vm.sysprog import parse_source


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    examples = Path(__file__).resolve().parent
    report = {
        'checked_at': datetime.now(timezone.utc).isoformat(),
        'scope': 'Finite independent VM audit; universal Lean proofs are recorded separately.',
        'vm_sources': {name: digest(ROOT / 'ftq_vm' / name)
                       for name in ['sysprog.py', 'guard_paths.py', 'guard_dependencies.py']},
        'instances': {},
    }
    for name, paths, upper, peak in [
        ('fast', 4, 2500, 4), ('gates_one', 4, 3500, 4),
        ('decoder_one', 4, 3200, 4), ('classical_four', 4, 2800, 4),
        ('closed_private', 2, 3500, 5), ('nested', 3, 3000, 4), ('opaque', 4, 2500, 4),
    ]:
        path = examples / f'{name}.sysprog'
        result = audit_guard_paths(parse_source(path))
        assert result['resource_admitted'] and result['source_sha256'] == digest(path)
        assert result['paths_checked'] == paths
        assert result['maximum_path_time_ns'] == upper
        assert result['maximum_path_qubits'] == peak
        assert result['lower_bound_evidence']['qubits'] >= 4
        assert result['lower_bound_evidence']['time_ns'] >= 700
        report['instances'][name] = result
        print(f'{name}: {paths} paths, {upper} ns, peak {peak} qubits', flush=True)
    (examples / 'VM_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
