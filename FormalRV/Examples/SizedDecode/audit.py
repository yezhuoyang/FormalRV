"""Bind decoder proofs to regenerated compiler output and independent VM observations."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
BIN = ROOT / 'compiler/_build_resource_review/default'
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program_bytes
from ftq_vm.sysprog import VMError, execute, parse_source

CLEAN = re.compile(r'verifier ACCEPTS `([^`]+)`')
BAD = re.compile(r'error:|error\(|PANIC|verifier REJECTS|sorryAx|failed to write')
MODULES = [
    'FormalRV.QParamSpecSys.Decode.SizedDecode',
    'FormalRV.Examples.SizedDecode.Resource',
    'FormalRV.QParamSpecSys.Services.BandwidthVolume',
    'FormalRV.QParamSpecSys.Decode.DecodeResponsePorts',
    'FormalRV.QParamSpecSys.SSA.ProtocolSSA',
    'FormalRV.QParamSpecSys.LowerBounds.ProtocolCausalBounds',
    'FormalRV.QParamSpecSys.Execution.ProtocolInterleaving',
    'FormalRV.QParamSpecSys.LowerBounds.ServiceWork',
]
TESTS = ['sized_decode', 'atomic_decode', 'decode_batch', 'decoder_ports', 'compact_frames']


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def run(args, timeout=240):
    result = subprocess.run([str(arg) for arg in args], cwd=ROOT, capture_output=True,
                            text=True, encoding='utf-8', timeout=timeout,
                            env=dict(os.environ, LEAN_NUM_THREADS='1'))
    output = result.stdout + result.stderr
    assert result.returncode == 0 and not BAD.search(output), output[-6000:]
    return output


def main():
    watched = {Path(__file__), ROOT / 'lean-toolchain'}
    watched.update((ROOT / 'compiler/lib').rglob('*.ml'))
    watched.update((ROOT / 'ftq_vm').glob('*.py'))
    watched.update(HERE.glob('*.sysprog'))
    for test in TESTS:
        source = ROOT / f'compiler/test/{test}.ml'
        executable = BIN / f'test/{test}.exe'
        assert executable.stat().st_mtime_ns >= max(source.stat().st_mtime_ns,
            *(path.stat().st_mtime_ns for path in (ROOT / 'compiler/lib').rglob('*.ml')))
        watched.update([source, executable])
    watched.update([ROOT / 'compiler/test/dune', BIN / 'bin/qec_sys.exe'])
    readout = HERE.parent / 'GE2021Readout'
    watched.update(readout.glob('readout.*'))
    declarations = []
    checked = {}
    # Check the complete local dependency closure, including proof artifacts, for freshness.
    visited = {}

    def dependency(module):
        if module in visited:
            return visited[module]
        relative = Path(*module.split('.'))
        source = ROOT / relative.with_suffix('.lean')
        artifact = ROOT / '.lake/build/lib/lean' / relative.with_suffix('.olean')
        latest_source = source.stat().st_mtime_ns
        watched.update([source, artifact])
        for line in source.read_text(encoding='utf-8-sig').splitlines():
            if line.startswith('import '):
                for child in line[7:].split():
                    if child.startswith('FormalRV.'):
                        latest_source = max(latest_source, dependency(child))
        # A dependency can be rebuilt later from unchanged source. Require freshness against
        # the full source closure, not the timestamps of such unrelated rebuilds.
        assert artifact.stat().st_mtime_ns >= latest_source, module
        visited[module] = latest_source
        return latest_source

    for module in MODULES:
        dependency(module)
        logfile = SCRATCH / ('sized-' + module.replace('.', '-') + '.log')
        output = logfile.read_text(encoding='utf-8')
        assert 'ExitCode=0' in output and not BAD.search(output), output[-5000:]
        found = CLEAN.findall(output)
        assert found and len(found) == len(set(found)), module
        declarations.extend(found)
        watched.add(logfile)
        checked[module] = found
    dependency('FormalRV.Examples.SizedDecode.Parser')
    assert len(declarations) == len(set(declarations))
    before = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='Explicit atomic decoder input; small full certificates and real readout compilation.',
        complete_paper_resource_certificates=0, compiler_tests={}, small_vm={}, proofs=checked)
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        for test in TESTS:
            output = folder / test
            output.mkdir()
            report['compiler_tests'][test] = run([BIN / f'test/{test}.exe', output]).strip()
        produced = list((folder / 'sized_decode').glob('*.sysprog'))
        assert len(produced) == 5
        for path in produced:
            assert path.read_bytes() == read_program_bytes(HERE / path.name), path.name
        report['regenerated_identical_files'] = len(produced)
        compiled = folder / 'readout.sysprog'
        run([BIN / 'bin/qec_sys.exe', readout / 'readout.qec', '--machine',
             readout / 'readout.machine', '--system-spec', readout / 'readout.sysspec',
             '-o', compiled])
        assert compiled.read_bytes() == read_program_bytes(readout / 'readout.sysprog')
        source = compiled.read_text(encoding='utf-8')
        sized = [line for line in source.splitlines() if 'input_ns=' in line]
        assert len(sized) == 1 and 'rounds=27  input_ns=102375 ns' in sized[0]
        # Decoder-specific integration control; the routing audit also runs the full witness.
        witness = ('witness bits=1, gSep=1, pieceLen=0, pBase=0, wBase=0, '
                   'numMults=0, cb=0, dataBlocks=1')
        compiled.write_text(re.sub(r'^witness .*$', witness, source, flags=re.M), encoding='utf-8')
        result = execute(parse_source(compiled))
        assert (result['final_time_ns'], result['peak_qubits']) == (9947515, 1413)
        report['readout_single_iteration'] = {key: result[key] for key in
            ['source_sha256', 'final_time_ns', 'peak_qubits', 'operations']}
        report['readout_compiles'] = True
        report['readout_admitted'] = True
        report['readout_admitted_scope'] = 'One nonempty iteration; no complete Lean readout proof.'
    for name, finish, peak in [('fast', 5200, 3), ('slow', 7300, 3),
                              ('fast_scheduled', 4200, 3), ('slow_scheduled', 7300, 3),
                              ('parallel', 6700, 6)]:
        result = execute(parse_source(HERE / f'{name}.sysprog'))
        assert (result['final_time_ns'], result['peak_qubits']) == (finish, peak)
        expected_lower = 7300 if name.startswith('slow') else 6700 if name == 'parallel' else 3700
        assert result['lower_bound_evidence']['time_ns'] == expected_lower
        cli = json.loads(run([sys.executable, '-X', 'utf8', '-m', 'ftq_vm', 'run-sysprog',
                              HERE / f'{name}.sysprog', '--json']))
        assert (cli['final_time_ns'], cli['peak_qubits']) == (finish, peak)
        report['small_vm'][name] = result
    tests = run([sys.executable, '-X', 'utf8', '-m', 'unittest', 'ftq_vm.test_sized_decode',
                 'ftq_vm.test_decoder_ports', 'ftq_vm.test_decode_response',
                 'ftq_vm.test_scheduled_extraction'])
    report['vm_unit_tests'] = int(re.search(r'Ran (\d+) tests', tests)[1])
    (SCRATCH / 'sized-decode-vm-all.log').write_text(tests, encoding='utf-8')
    parser = run(['lake', 'env', 'lean', '--tstack=65536', '-M4000', HERE / 'Parser.lean'])
    assert 'PASS: decoder parser roundtrip, two unit refusals, and retained operands' in parser
    report['lean_parser_runtime_checks'] = 4
    imported = SCRATCH / 'SizedDecodeImport.lean'
    imported.write_text('\n'.join([f'import {module}' for module in MODULES] +
        ['set_option maxHeartbeats 8000000', 'set_option Elab.async false'] +
        [f'#verify_clean {name}' for name in declarations]) + '\n', encoding='utf-8')
    output = run(['lake', 'env', 'lean', '--tstack=65536', '-M4000', imported])
    assert CLEAN.findall(output) == declarations
    logfile = SCRATCH / 'sized-decode-import.log'
    logfile.write_text(output + '\nExitCode=0\n', encoding='utf-8')
    after = {str(path.relative_to(ROOT)): digest(path) for path in watched}
    assert before == after, 'input or proof artifact changed during audit'
    report.update(clean_check_invocations=2 * len(declarations),
                  watched_sha256=after, import_log_sha256=digest(logfile))
    (HERE / 'AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'regenerated_identical_files',
        'vm_unit_tests', 'clean_check_invocations', 'readout_compiles', 'readout_admitted',
        'complete_paper_resource_certificates']}, indent=2))


if __name__ == '__main__':
    main()
