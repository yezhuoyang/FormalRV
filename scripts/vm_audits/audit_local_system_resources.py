"""Generate small compiler fixtures and execute them with the independent text VM.

Run after building resource_schedule.exe, explicit_maintenance.exe,
local_gadget_scaling.exe, index_cancellation.exe and local_clock_scaling.exe in the selected Dune build.
The larger nested fixture is checked for byte stability, not executed or certified.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ftq_vm.sysprog import execute, parse_source
from scripts.program_sources import read_program_bytes


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build-dir', default='_build_call_scope')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    build = ROOT / 'compiler' / args.build_dir / 'default'
    suffix = '.exe'  # Dune executable targets have this suffix on both supported hosts.
    names = ['resource_schedule', 'explicit_maintenance', 'local_gadget_scaling',
             'index_cancellation', 'local_clock_scaling']
    binaries = {name: build / 'test' / (name + suffix) for name in names}
    binary_hashes = {name: digest(path) for name, path in binaries.items()}
    observations = {}
    maintenance = {
        'family_0': (0, 0), 'family_1': (6, 10700), 'family_2': (10, 20400),
        'rounds_0': (8, 0), 'rounds_1': (9, 19400), 'rounds_3': (9, 50200),
        'rounds_5': (9, 81000),
    }
    with tempfile.TemporaryDirectory(prefix='formalrv_local_audit_') as temporary:
        base = Path(temporary)
        for category, executable, flags in [
            ('scheduler', 'resource_schedule', []),
            ('maintenance', 'explicit_maintenance', ['--export']),
            ('nested', 'local_gadget_scaling', ['--export']),
        ]:
            destination = base / category
            destination.mkdir()
            subprocess.run([str(binaries[executable]), *flags, str(destination)],
                           check=True, capture_output=True, text=True, timeout=60)
            if category == 'scheduler':
                expected = json.loads((destination / 'expected.json').read_text())
            elif category == 'maintenance':
                expected = {name: {'peak_qubits': qubits, 'final_time_ns': time}
                            for name, (qubits, time) in maintenance.items()}
            else:
                expected = {'nested_pair': {'peak_qubits': 2, 'final_time_ns': 1600}}
                for name in ['nested_pair.sysprog', 'large_nested_pair.sysprog']:
                    checked = ROOT / 'FormalRV/Examples/LocalGadgetScaling' / name
                    if (destination / name).read_bytes() != read_program_bytes(checked):
                        raise AssertionError(f'compiler fixture changed: {name}')
            for name, wanted in expected.items():
                observed = execute(parse_source(destination / (name + '.sysprog')))
                for key, value in wanted.items():
                    if observed[key] != value:
                        raise AssertionError((category, name, key, value, observed[key]))
                observations[category + '/' + name] = observed
        proof = base / 'IndexCancellation.lean'
        subprocess.run([str(binaries['index_cancellation']), '--export', str(proof)],
                       check=True, capture_output=True, text=True, timeout=60)
        checked = ROOT / 'FormalRV/Examples/LocalGadgetScaling/IndexCancellation.lean'
        if proof.read_bytes() != checked.read_bytes():
            raise AssertionError('checked cancellation proof differs from compiler output')
        release_proof = base / 'LastUseOutputs.lean'
        subprocess.run([str(binaries['local_clock_scaling']), '--export', str(release_proof)],
                       check=True, capture_output=True, text=True, timeout=60)
        checked_release = ROOT / 'FormalRV/Examples/LocalGadgetScaling/LastUseOutputs.lean'
        if release_proof.read_bytes() != checked_release.read_bytes():
            raise AssertionError('checked release-search proof differs from compiler output')
    if binary_hashes != {name: digest(path) for name, path in binaries.items()}:
        raise RuntimeError('compiler binaries changed during the audit; rerun after the build')
    report = {
        'status': 'PASS', 'cases': len(observations), 'binary_sha256': binary_hashes,
        'compiler_build_source_sha256': {
            str(path.relative_to(build)): digest(path) for path in sorted((build / 'lib').rglob('*.ml'))
        },
        'large_fixture_checked_for_byte_stability_only': True,
        'generated_cancellation_proof_matches': True,
        'generated_release_search_proof_matches': True, 'observations': observations,
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2, default=str), encoding='utf-8')
    print(f"PASS: {len(observations)} fresh VM cases; nested artifacts and both Lean exports unchanged")


if __name__ == '__main__':
    main()
