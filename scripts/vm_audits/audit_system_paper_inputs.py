"""Strict text-VM input readiness, not execution or a paper resource proof.

Audit exact byte snapshots: no default machine, legacy parser, or unbound-value fallback.
The default targets are the three paper SysProg artifacts. Optional paths allow the same
check to be reproduced on a regenerated artifact. A refusal exits with status 1.
"""
from pathlib import Path
import argparse
import hashlib
import json
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, parse_source
from scripts.program_sources import is_stage_folder, read_program_bytes

PAPERS = (
    'FormalRV/Audit/GidneyEkera2021/GE2021.sysprog',
    'FormalRV/Audit/Gidney2025/Resource/Inputs/Counterfactual_q2M/Gidney2025.sysprog',  # the paper-root hot listing was deleted 2026-10-09
    'FormalRV/Audit/CainXu2026/CainXu2026.sysprog',
)


def inspect(path):
    if not (path.is_file() or is_stage_folder(path)):
        return {'path': str(path.resolve()), 'status': 'REFUSED',
                'sha256': None, 'bytes': 0,
                'error': {'code': 'MISSING_ARTIFACT',
                          'message': 'No paper-faithful full SysProg is available; obsolete surrogate removed.'}}
    data = read_program_bytes(path)
    result = {'path': str(path.resolve()), 'bytes': len(data),
              'sha256': hashlib.sha256(data).hexdigest()}
    # Hash and parse the same snapshot even if another compiler is updating the source.
    with tempfile.TemporaryDirectory(prefix='formalrv_paper_input_') as directory:
        snapshot = Path(directory) / path.name
        snapshot.write_bytes(data)
        try:
            parse_source(snapshot)
        except VMError as error:
            result.update(status='REFUSED', error=error.info)
        else:
            result.update(status='PARSE_ACCEPTED')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths', nargs='*', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    observations = [inspect(path) for path in
                    (args.paths or [ROOT / path for path in PAPERS])]
    refused = any(item['status'] == 'REFUSED' for item in observations)
    report = {
        'scope': 'strict parse readiness only; no execution or resource proof',
        'status': 'REFUSED' if refused else 'PARSE_ACCEPTED',
        'inputs': observations,
    }
    rendered = json.dumps(report, indent=2) + '\n'
    if args.output:
        args.output.write_text(rendered, encoding='utf-8')
    print(rendered, end='')
    return int(refused)


if __name__ == '__main__':
    sys.exit(main())
