"""Isolate the actual paper extraction helper and audit repeated frame placement.

The wrapper's hand-authored contract is a diagnostic harness, not a paper resource claim.
No paper bytes are changed. The entire actual helper body is retained and hashed.
"""
from pathlib import Path
import hashlib
import json
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.vm_audits.audit_system_paper_inputs import PAPERS


def wrapper(text, repetitions):
    lines = text.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith('gadget surfaceRound['))
    end = start + 1
    while end < len(lines) and (not lines[end].strip() or lines[end].startswith(' ')):
        end += 1
    helper = '\n'.join(lines[start:end]).strip() + '\n'
    header = '\n'.join(line for line in lines if line.startswith(
        ('# schedule ', '# holds ', 'machine {')))
    # Four X rows: 2*1925 + 2*2025; four Z rows: 2*1900 + 2*2000 = 15700 ns.
    # The stored helper reserves 15725 ns. Eight syndrome bits then decode for 10000 ns.
    contract = '''spec surfaceRound:
  resource { qubits: 10 total, runtime: 15725 ns, gates: 1 total, factories: 0 total, decoders: 0 total, classical_data_bandwidth: 2 bits/us, qubit_routing_bandwidth: 5 qubits/us, ancilla_bandwidth: 4 qubits/us }
'''
    program = (f'spec program:\n  resource {{ qubits: 10 total, runtime: {repetitions*25725} ns }}\n'
               f'program[data: 9, ancilla: {repetitions*8}, c: 0, syndrome: {repetitions*8}]:\n')
    for i in range(repetitions):
        program += f'  @{i*25725} ns  call surfaceRound(0, {i*8}, {i*8})\n'
        program += (f'  @{i*25725+15725} ns  syndrome[{i*8}:{i*8+7}] -> '
                    'decode_syndrome  rounds=1\n')
    return header + '\n' + contract + helper + program, helper


def run_text(text):
    with tempfile.TemporaryDirectory(prefix='paper_local_frames_') as directory:
        path = Path(directory) / 'local.sysprog'
        path.write_text(text, encoding='utf-8')
        return execute(parse_source(path))


def inspect(path):
    data = path.read_bytes()
    text = data.decode('utf-8')
    output = {'path': str(path), 'sha256': hashlib.sha256(data).hexdigest(), 'cases': []}
    for repetitions in (1, 2):
        local, helper = wrapper(text, repetitions)
        output['helper_sha256'] = hashlib.sha256(helper.encode()).hexdigest()
        case = {'calls': repetitions}
        try:
            result = run_text(local)
        except VMError as error:
            case.update(status='REFUSED', error=error.info)
        else:
            case.update(status='PASS', final_time_ns=result['final_time_ns'],
                        peak_qubits=result['peak_qubits'])
        output['cases'].append(case)
    return output


if __name__ == '__main__':
    report = {'scope': 'local diagnostic wrappers only; no paper resource theorem',
              'inputs': [inspect(ROOT / name) for name in PAPERS]}
    print(json.dumps(report, indent=2))
