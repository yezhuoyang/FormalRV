"""Compile the unchanged GE2021 masked body with a shared returning preparation.

This produces a separate candidate, preserving the currently audited inline file.
The public helper claim is copied from the existing human-readable, proved contract.
No fresh bound is inferred from the candidate's measured execution.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    reference = HERE.parent / 'GE2021PreparationShared/relocated.sysprog'
    text = read_program(reference).replace('\r\n', '\n')
    lines = text.splitlines()
    start = lines.index('spec prepareYReturn:')
    contract = '\n'.join(lines[start:start + 3]) + '\n'
    assert lines[start + 3].startswith('gadget prepareYReturn[')
    specs = HERE / 'outlined.sysspec'
    output = HERE / 'outlined.sysprog'
    specs.write_text((HERE / 'cPrepMasked.sysspec').read_text(encoding='utf-8') + contract,
                     encoding='utf-8')
    compiler = ROOT / 'compiler/_build_guard_schedule/default/bin/qec_sys.exe'
    watched = [reference, specs, HERE / 'cPrepMasked.qec', HERE / 'cPrepMasked.machine',
               Path(__file__), compiler, ROOT / 'compiler/bin/qec_sys.ml',
               ROOT / 'compiler/test/preparation_outline.ml', ROOT / 'compiler/test/dune',
               *(ROOT / 'compiler/lib').rglob('*.ml')]
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    env = dict(os.environ)
    env['PATH'] = 'C:/Users/yezhu/AppData/Local/opam/4.14.1/bin;' + env['PATH']
    started = time.monotonic()
    result = subprocess.run([str(compiler), str(HERE / 'cPrepMasked.qec'), '--machine',
        str(HERE / 'cPrepMasked.machine'), '--system-spec', str(specs), '-o', str(output),
        '--outline-preparations'], cwd=ROOT, env=env, capture_output=True,
        encoding='utf-8', timeout=240)
    assert result.returncode == 0, result.stdout + result.stderr
    assert before == {str(path.relative_to(ROOT)): digest(path) for path in watched}
    contents = read_program(output).replace('\r\n', '\n')
    assert contents.count('gadget prepareYReturn[') == 1
    assert contents.count('  call prepareYReturn(') == 3
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='Production compiler outlining only; VM and Lean certification remain separate',
        compilation_seconds=time.monotonic() - started, inputs_sha256=before,
        output_sha256=digest(output), inline_bytes=len(read_program_bytes(HERE / 'cPrepMasked.sysprog')),
        outlined_bytes=len(read_program_bytes(output)), preparation_calls=3,
        complete_cPrepMasked_lean_certificate=False, full_GE2021_resource_theorem=False)
    (HERE / 'OUTLINE_COMPILATION.json').write_text(json.dumps(report, indent=2) + '\n',
                                                encoding='utf-8')
    print(json.dumps({key: value for key, value in report.items() if key != 'inputs_sha256'}, indent=2))


if __name__ == '__main__':
    main()
