"""Exercise the generic PPM transfer with actual LP24/BB18 declarations.

This is a compiler experiment, not the paper's bridge or a full-paper audit.
Only PPM is constructed here; both later program stages are OCaml output.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from ftq_vm.symbolic import build, run
from scripts.program_sources import read_program_bytes


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler-dir', type=Path, required=True,
                        help='directory containing prepare_qec.exe and qec_sys.exe')
    parser.add_argument('--output', type=Path,
                        default=ROOT / 'compiler/_scratch/transfer_actual_codes')
    parser.add_argument('--inline', action='store_true', help='expand the two PPM gadgets before compilation')
    parser.add_argument('--profile', action='store_true', help='keep compiler timing diagnostics in the local logs')
    parser.add_argument('--compile-timeout', type=int, default=600)
    parser.add_argument('--vm-timeout', type=int, default=300)
    args = parser.parse_args()
    if args.compile_timeout <= 0 or args.vm_timeout <= 0:
        parser.error('timeouts must be positive')
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    source_root = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes'
    sources = [source_root / name / 'extraction.qec' for name in ('LP24', 'BB18')]
    example = Path(__file__).with_name('transfer.qppm')
    machine_input = source_root / 'LP24/input.machine'
    compilers = [args.compiler_dir.resolve() / name for name in ('prepare_qec.exe', 'qec_sys.exe')]
    inputs = sources + [path.with_name('AUDIT.json') for path in sources] + [
        Path(__file__).resolve(), ROOT / 'ftq_vm/symbolic.py', example, machine_input] + compilers
    hashes = {str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path): digest(path)
              for path in inputs}
    for path in sources:
        audited = json.loads(path.with_name('AUDIT.json').read_text(encoding='utf-8'))
        if digest(path) != audited['qec_sha256']:
            raise ValueError('code declaration no longer matches the extraction audit: ' + str(path))
    declarations = []
    for path, header in zip(sources, ('  LP24 [[5278,1480,24]]:', '  BB18 [[248,10,18]]:')):
        text = read_program_bytes(path).decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')
        declaration = text.split('codes:\n', 1)[1].split('\nprogram[', 1)[0].rstrip()
        if declaration.splitlines()[0] != header:
            raise ValueError('actual code dimensions changed: ' + str(path))
        declarations.append(declaration)
    body = example.read_text(encoding='utf-8').split('\n', 1)[1]
    body = body.replace('data[2]', 'data[1480]').replace('program[q: 3,', 'program[q: 1490,')
    if args.inline:
        outgoing, rest = body.split('gadget memoryToProcessor():\n', 1)[1].split('gadget processorToMemory():\n', 1)
        returning = rest.split('program[', 1)[0]
        returning = re.sub(r'c\[([012])\]', lambda m: f'c[{int(m[1]) + 3}]', returning)
        body = ('program[q: 1490, c: 6]:\n' + outgoing +
                '  frame X data[1480]\n' + returning)
    ppm = output / 'transfer.qppm'
    ppm.write_text('code BB18 d=18\ncodes:\n' + '\n'.join(declarations) + '\n' + body,
                   encoding='utf-8')
    layout = output / 'transfer.layout'
    layout.write_text('Memory LP24 d=24 wires=[0,1480)\nProcessor BB18 d=18 wires=[1480,1490)\n',
                      encoding='utf-8')
    machine = output / 'transfer.machine'
    machine.write_bytes(machine_input.read_bytes())
    spec = output / 'transfer.sysspec'
    caps = ('qubits: 11033 total, runtime: 1000000000000000 ns, gates: 16 total, '
            'factories: 1 total, decoders: 4 total, classical_data_bandwidth: 1 bits/us, '
            'qubit_routing_bandwidth: 1 qubits/us, ancilla_bandwidth: 1 qubits/us')
    helpers = ['surfaceRound__LP24', 'surfaceRound__BB18', 'surfaceRoundLogicalAncilla__BB18']
    if not args.inline:
        helpers += ['memoryToProcessor', 'processorToMemory']
    spec.write_text('spec program:\n  resource { qubits_min: 0 total, qubits: 11033 total, '
                    'runtime_min: 0 ns, runtime: 1000000000000000 ns }\n' +
                    ''.join(f'spec {name}:\n  resource {{ {caps} }}\n' for name in helpers),
                    encoding='utf-8')
    qec, system = output / 'transfer.qec', output / 'transfer.sysprog'
    commands = [[str(compilers[0]), str(ppm), '--code', 'BB18', '--distance', '18',
                 '--layout', str(layout), '-o', str(qec)],
                [str(compilers[1]), str(qec), '--machine', str(machine),
                 '--system-spec', str(spec), '-o', str(system)]]
    environment = os.environ.copy()
    if args.profile:
        environment['FORMALRV_PROFILE'] = '1'
    for number, command in enumerate(commands):
        with (output / f'compile_{number}.log').open('w', encoding='utf-8') as log:
            try:
                result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT,
                                        env=environment, timeout=args.compile_timeout)
            except subprocess.TimeoutExpired:
                failure = dict(status='COMPILATION_TIMEOUT', stage=number, full_paper=False,
                               timeout_seconds=args.compile_timeout, inline=args.inline,
                               inputs=hashes, ppm_sha256=digest(ppm),
                               qec_sha256=digest(qec) if number else None)
                (output / 'RESULT.json').write_text(json.dumps(failure, indent=2) + '\n', encoding='utf-8')
                raise RuntimeError(f'compiler stage {number} timed out; no resource result') from None
        if result.returncode:
            raise RuntimeError(f'compiler stage {number} failed; see {output / f"compile_{number}.log"}')
    vm = build()
    report, status = run(system, vm, validate_resources=True, timeout=args.vm_timeout)
    if status != 0 or report['status'] != 'RESOURCE_VALIDATED':
        raise RuntimeError(report)
    if report['initial_data_qubits'] != 5526:
        raise ValueError('expected exactly one LP24 block and one BB18 block')
    original = system.read_text(encoding='utf-8')
    evidence = dict(status='RESOURCE_VALIDATED_CONTROLS_PENDING', full_paper=False, inline=args.inline,
                    fault_tolerance_validated=False, formal_proof=False,
                    scope='Generic canonical parity, already encoded LP24/BB18 data; destination discarded; '
                          'transfer, logical X, return. Not the paper bridge, cold-storage schedule or RSA workload.',
                    inputs=hashes, artifacts={path.name: digest(path) for path in
                                             (ppm, layout, machine, spec, qec, system)},
                    resource_report=report, rejected_controls=[])
    result_path = output / 'RESULT.json'
    result_path.write_text(json.dumps(evidence, indent=2) + '\n', encoding='utf-8')
    controls = []
    for name, changed in (
        ('missing_data', original.replace('program[data: 5526,', 'program[data: 5525,', 1)),
        ('insufficient_qubits', original.replace('qubits: 11033 total', 'qubits: 5525 total', 1)),
        ('no_decoder', original.replace('decoders: 4 total', 'decoders: 0 total', 1)),
    ):
        if changed == original:
            raise ValueError('control did not change input: ' + name)
        control = output / (name + '.sysprog')
        control.write_text(changed, encoding='utf-8')
        try:
            rejection, code = run(control, vm, validate_resources=True, timeout=args.vm_timeout)
        except subprocess.TimeoutExpired:
            evidence.update(status='RESOURCE_VALIDATED_CONTROL_TIMEOUT', rejected_controls=controls,
                            timed_out_control=name, vm_timeout_seconds=args.vm_timeout)
            result_path.write_text(json.dumps(evidence, indent=2) + '\n', encoding='utf-8')
            raise RuntimeError(f'{name} control timed out; it is not counted as rejected') from None
        if code == 0 or rejection['status'] != 'ERROR':
            raise ValueError('invalid resource input accepted: ' + name)
        controls.append(dict(name=name, code=rejection['code'], source_sha256=digest(control)))
    for path in inputs:
        key = str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path)
        if hashes[key] != digest(path):
            raise ValueError('input/compiler changed during the check: ' + str(path))
    evidence.update(status='GENERIC_TRANSFER_COMPONENT_VALIDATED', rejected_controls=controls)
    result_path.write_text(json.dumps(evidence, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(dict(status=evidence['status'], data_qubits=report['initial_data_qubits'],
                          peak_qubits=report['peak_qubits_upper_bound'],
                          runtime_ns=report['runtime_upper_bound_ns'], rejected_controls=len(controls),
                          report=str(output / 'RESULT.json'))))


if __name__ == '__main__':
    main()
