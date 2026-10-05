"""Source-linked necessary memory check on the full GE2021 QEC program.

This is an early rejection test, not SysProg execution or a runtime estimate.
The native probe follows an actual unconditional path without unrolling loops.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.vm_audits.audit_resource_paper_scale import ge2021_scale
from scripts.check_paper_generation import source_closure
from scripts.program_sources import read_program_bytes

DEST = ROOT / 'FormalRV/Audit/Resource/PaperInputs/GE2021/FullDataCapacity'
SOURCE = ROOT / 'FormalRV/Audit/GidneyEkera2021/GE2021.prog'
MACHINE = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine'
COMPILER = ROOT / 'compiler'
BUILD = '_build_resource_audit_fast'
CALL_PATH = 'gModExpIdealLoaded,gMultiplicationRwLoaded,gMultiplyAddRwLoaded,gLaRwAtLoaded,copyWindowTo'


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    env = os.environ.copy()
    dune = shutil.which('dune')
    if not dune or not shutil.which('ocamlc'):
        candidates = sorted((Path(env.get('LOCALAPPDATA', '')) / 'opam').glob('*/bin/dune.exe'))
        if not candidates:
            raise RuntimeError('activate an OCaml/opam installation')
        dune = str(candidates[-1])
        env['PATH'] = str(Path(dune).parent) + os.pathsep + env['PATH']
    subprocess.run([dune, 'build', '--build-dir', BUILD,
                    'bin/prepare_qppm.exe', 'bin/prepare_qec.exe', 'bin/qec_data_probe.exe'],
                   cwd=COMPILER, env=env, capture_output=True, check=True, timeout=120)
    binary = COMPILER / BUILD / 'default/bin'
    before = source_closure(SOURCE)
    DEST.mkdir(parents=True, exist_ok=True)
    qec = DEST / 'program.qec'
    with tempfile.TemporaryDirectory(prefix='ge2021_current_source_') as directory:
        qppm = Path(directory) / 'program.qppm'
        generated = subprocess.run([str(binary / 'prepare_qppm.exe'), 'GE2021', '-o', str(qppm)],
                                   cwd=ROOT, capture_output=True, text=True, encoding='utf-8', timeout=120)
        if generated.returncode:
            raise RuntimeError(generated.stdout + generated.stderr)
        qppm_hash = digest(qppm)
        source_gadgets = re.findall(r'^gadget ([^\[(\s]+)', qppm.read_text(encoding='utf-8'), re.M)
        prepared = subprocess.run([str(binary / 'prepare_qec.exe'), str(qppm),
                                   '--code', 'surface', '--distance', '27', '-o', str(qec)],
                                  capture_output=True, text=True, encoding='utf-8', timeout=120)
    if prepared.returncode:
        raise RuntimeError(prepared.stdout + prepared.stderr)
    if source_closure(SOURCE) != before:
        raise RuntimeError('source changed during preparation; rerun on a stable input')
    source_text = read_program_bytes(qec).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')
    qec_gadgets = re.findall(r'^gadget ([^\[(\s]+)', source_text, re.M)
    if sorted(qec_gadgets) != sorted(source_gadgets):
        raise RuntimeError('QEC generation did not preserve the complete source gadget set')
    scale = ge2021_scale()
    values = {k: scale[k] for k in ('bits', 'cm', 'wExp', 'wMul', 'gSep', 'pieceLen', 'numMults')}
    values['numWinMul'] = (scale['logical_register_bits'] + scale['wMul'] - 1) // scale['wMul']
    witness = ''.join(f'{k}={v}\n' for k, v in values.items())
    (DEST / 'parameters.witness').write_text(witness, encoding='utf-8')
    machine = MACHINE.read_text(encoding='utf-8')
    (DEST / 'input.machine').write_text(machine, encoding='utf-8')

    def probe(witness_text, machine_text, path=CALL_PATH):
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            w, m = folder / 'parameters.witness', folder / 'input.machine'
            w.write_text(witness_text, encoding='utf-8')
            m.write_text(machine_text, encoding='utf-8')
            start = time.perf_counter()
            run = subprocess.run([str(binary / 'qec_data_probe.exe'), str(qec), str(m),
                                  str(w), '--path', path], capture_output=True,
                                 text=True, encoding='utf-8', timeout=30)
            result = json.loads(run.stdout) if run.stdout else {'refusal': run.stderr.strip()}
            return result, run.returncode, round(time.perf_counter() - start, 6)

    result, code, seconds = probe(witness, machine)
    # Independent arithmetic for the actual source-derived path, including its
    # last copy destination. This is a necessary memory bound, never a peak upper.
    address_bits = values['wExp'] + values['wMul']
    stride = 2 * address_bits + 2**(address_bits//2) + 2**(address_bits-address_bits//2)
    expected = ((values['numWinMul']-1)*stride + values['wExp']) * 27**2
    assert code == 2 and result['status'] == 'RESOURCE_VIOLATION', result
    assert result['initial_data_qubits_required_at_least'] == expected == 25967709, result
    assert result['reachable_logical_index'] == 'addrZone + 35620', result
    controls = []
    for cap, status in [(expected-1, 'RESOURCE_VIOLATION'),
                        (expected, 'PREFLIGHT_ONLY'), (expected+1, 'PREFLIGHT_ONLY')]:
        changed, n = re.subn(r'qubits: 20000000 total', f'qubits: {cap} total', machine)
        assert n == 1
        answer, exit_code, _ = probe(witness, changed)
        assert answer['status'] == status and exit_code == (2 if cap < expected else 0), answer
        controls.append(dict(control='capacity boundary', qubits=cap, result=status))
    tiny = witness.replace('numWinMul=425', 'numWinMul=1').replace('numMults=606', 'numMults=1')
    answer, exit_code, _ = probe(tiny, machine)
    assert exit_code == 0 and answer['initial_data_qubits_required_at_least'] == 5*729, answer
    controls.append(dict(control='single-window control only, not a paper result', result=answer))
    for name, w, path in [('empty loop', witness.replace('numWinMul=425', 'numWinMul=0'), CALL_PATH),
                          ('negative parameter', witness.replace('wExp=5', 'wExp=-5'), CALL_PATH),
                          ('unreachable call path', witness, CALL_PATH + ',missing')]:
        answer, exit_code, _ = probe(w, machine, path)
        assert exit_code == 1 and 'refusal' in answer, answer
        controls.append(dict(control=name, result=answer))
    watched = [*before, MACHINE, Path(__file__), COMPILER / 'bin/qec_data_probe.ml',
               COMPILER / 'bin/prepare_qppm.ml', COMPILER / 'bin/prepare_qec.ml', qec] + sorted((COMPILER / 'lib').rglob('*.ml'))
    report = dict(status='RESOURCE_VIOLATION', generated_at=datetime.now(timezone.utc).isoformat(),
                  scope='Necessary dense resident-data capacity for the existing full source at paper workload scale; not SysProg execution',
                  whole_program_upper_bound=None, whole_program_runtime_ns=None,
                  paper_runtime_gap_factor=None, source_scale=scale, supplied_parameters=values,
                  generation=dict(origin='current authored .prog and transitive uses',
                                  source_qppm_sha256=qppm_hash, complete_gadgets=qec_gadgets,
                                  stored_qppm_used=False,
                                  compiler_sha256={name: digest(binary/name) for name in
                                                  ['prepare_qppm.exe', 'prepare_qec.exe', 'qec_data_probe.exe']}),
                  native_result=result, evaluator_wall_seconds=seconds,
                  data_capacity_ratio_to_fixed_machine=expected / result['machine_qubits'],
                  manual_cross_check=dict(zone_stride=stride, last_window=values['numWinMul']-1,
                                          last_copy_bit=values['wExp']-1, physical_per_block=729),
                  controls=controls,
                  source_hashes={str(p.relative_to(ROOT)): digest(p) for p in watched})
    (DEST / 'AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({k: v for k, v in report.items() if k != 'source_hashes'}, indent=2))


if __name__ == '__main__':
    main()
