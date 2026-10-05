"""Reproduce the compiler/VM counterexample and verify fresh, independently imported Lean proofs."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
DEST = Path(__file__).resolve().parent
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.decode_response import compare
from ftq_vm.sysprog import VMError, execute, parse_source
from ftq_vm.lean_modules import module_path

MODULES = [
    (module_path('FormalRV.QParamSpecSys', 'DecodeResponseBounds'), 'decode-response-bounds'),
    (module_path('FormalRV.QParamSpecSys', 'ServiceSeparation'), 'service-separation'),
    ('FormalRV/Examples/DecodeResponse/Artifacts', 'decode-response-artifacts'),
    ('FormalRV/Examples/DecodeResponse/Admission', 'decode-response-admission'),
    ('FormalRV/Examples/DecodeResponse/Bounds', 'decode-response-example-bounds'),
]
IMPORT = SCRATCH / 'DecodeResponseImport.lean'


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def names_in(log):
    text = log.read_text(encoding='utf-8-sig')
    assert 'ExitCode=0' in text and 'error:' not in text, log
    return re.findall(r'verifier ACCEPTS `([^`]+)`', text)


def main():
    watched = sorted(set((ROOT / 'compiler/lib').rglob('*.ml')) | set(DEST.glob('*.sysprog')) |
                     set(DEST.glob('*.lean')) | {Path(__file__), DEST / 'README.md',
                     ROOT / 'compiler/test/decode_response.ml', ROOT / 'ftq_vm/sysprog.py',
                     ROOT / 'ftq_vm/ownership.py', ROOT / 'ftq_vm/decode_response.py',
                     ROOT / 'ftq_vm/test_decode_response.py'} |
                     {ROOT / f'{module}.lean' for module, _ in MODULES})
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    env = dict(os.environ)
    switch = Path('C:/Users/yezhu/AppData/Local/opam/4.14.1')
    env['PATH'] = str(switch / 'bin') + os.pathsep + env['PATH']
    env['OPAM_SWITCH_PREFIX'] = str(switch)
    env['CAML_LD_LIBRARY_PATH'] = ';'.join(str(switch / part) for part in
                                        ('lib/stublibs', 'lib/ocaml/stublibs', 'lib/ocaml'))
    with tempfile.TemporaryDirectory() as folder:
        compiler = subprocess.run(['dune', 'exec', '--build-dir', '_build_guard_schedule',
                                   './test/decode_response.exe', '--', folder],
                                  cwd=ROOT / 'compiler', env=env, capture_output=True,
                                  encoding='utf-8', check=True)
        for path in DEST.glob('*.sysprog'):
            assert read_program_bytes(path) == (Path(folder) / path.name).read_bytes(), path
    tests = subprocess.run([sys.executable, '-X', 'utf8', '-m', 'unittest',
                            'ftq_vm.test_decode_response', '-v'], cwd=ROOT,
                           capture_output=True, encoding='utf-8', check=True)
    results = []
    for name in ('queued', 'parallel'):
        results.append(compare(parse_source(DEST / f'{name}_source.sysprog'),
                               parse_source(DEST / f'{name}_checked.sysprog')))
    negative = parse_source(DEST / 'queued_unsafe.sysprog')
    assert execute(negative)['final_time_ns'] == 5000
    try:
        compare(parse_source(DEST / 'queued_source.sysprog'), negative)
    except VMError as error:
        rejection = error.info
        assert rejection['code'] == 'RESPONSE_BOUND', rejection
    else:
        raise AssertionError('unsafe response was accepted')
    names, artifacts = [], []
    for module, label in MODULES:
        source = ROOT / f'{module}.lean'
        artifact = ROOT / f'.lake/build/lib/lean/{module}.olean'
        log = SCRATCH / f'{label}.log'
        content = source.read_text(encoding='utf-8')
        assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', content), source
        assert max(map(len, content.splitlines())) <= 100, source
        assert artifact.stat().st_mtime >= source.stat().st_mtime, source
        if module.endswith('/Artifacts'):
            assert artifact.stat().st_mtime >= max(q.stat().st_mtime for p in DEST.glob('*.sysprog')
                                                  for q in [p, *(p.iterdir() if p.is_dir() else [])])
        checked = names_in(log)
        assert checked, log
        names.extend(checked)
        artifacts.append(dict(module=module.replace('/', '.'), source_sha256=digest(source),
                              artifact_sha256=digest(artifact), log_sha256=digest(log),
                              clean_checks=len(checked)))
    assert len(names) == len(set(names))
    expected = 'import FormalRV.Examples.DecodeResponse.Bounds\n\n' + ''.join(
        f'#verify_clean {name}\n' for name in names)
    if '--prepare' in sys.argv:
        IMPORT.write_text(expected, encoding='utf-8')
        print(f'Prepared independent import for {len(names)} clean declarations: {IMPORT}')
        return
    assert IMPORT.read_text(encoding='utf-8') == expected
    assert set(names_in(SCRATCH / 'decode-response-import.log')) == set(names)
    assert IMPORT.with_suffix('.olean').stat().st_mtime >= max(
        (ROOT / f'.lake/build/lib/lean/{module}.olean').stat().st_mtime for module, _ in MODULES)
    assert before == {str(path.relative_to(ROOT)): digest(path) for path in watched}, 'inputs changed'
    result = dict(checked_at=datetime.now(timezone.utc).isoformat(),
                  status='SOURCE_RESPONSE_PRESERVATION_AND_SHARP_SMALL_MACHINE_BOUNDS',
                  sources=before, artifacts=artifacts, clean_checks=2 * len(names),
                  independent_import_checks=len(names), comparisons=results,
                  negative_control=rejection, compiler_output=compiler.stdout,
                  vm_tests=tests.stderr, inference_stress_events=100000,
                  scope=dict(source_linked_fixture_retimings=True,
                             exact_declared_upper_and_lower_bounds=True,
                             all_machine_resource_axes_in_canonical_admission=True,
                             gadget_translation_and_boundary_composition_rules=True,
                             automatic_arbitrary_response_port_contracts=False,
                             continuous_whole_program_maintenance=False,
                             universal_executable_compiler_correctness=False,
                             complete_paper_resource_proofs=0))
    target = DEST / 'AUDIT.json'
    target.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    aggregate_path = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/SCALABILITY_AUDIT.json'
    old = aggregate_path.read_bytes()
    aggregate = json.loads(old)
    aggregate['decode_response_preservation'] = dict(
        artifact=str(target.relative_to(ROOT)), sha256=digest(target), status=result['status'],
        clean_checks=result['clean_checks'], universal_compiler_correctness=False)
    assert aggregate_path.read_bytes() == old, 'audit aggregate changed concurrently'
    aggregate_path.write_text(json.dumps(aggregate, indent=2) + '\n', encoding='utf-8')
    print(f'PASS: {result["clean_checks"]} clean checks; exact 5000/3000 ns bounds; unsafe response rejected.')


if __name__ == '__main__':
    main()
