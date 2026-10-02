"""Thin launcher for the independent OCaml resource-only SysProg evaluator.

Python handles build discovery and SHA-256 provenance only. Parsing, arithmetic,
loop/call summaries, events, and capacity admission all run in OCaml.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
OCAML = HERE / 'ocaml'
EXE = OCAML / '_build/default/resource_vm.exe'


def build():
    env = os.environ.copy()
    dune = shutil.which('dune')
    if (not dune or not shutil.which('ocamlc')) and os.name == 'nt':
        root = Path(env.get('LOCALAPPDATA', '')) / 'opam'
        candidates = sorted(root.glob('*/bin/dune.exe'))
        if candidates:
            dune = str(candidates[-1])
            env['PATH'] = str(Path(dune).parent) + os.pathsep + env.get('PATH', '')
    if not dune:
        raise RuntimeError('OCaml and dune are required; activate an opam switch first.')
    result = subprocess.run([dune, 'build', '--root', str(OCAML), './resource_vm.exe'],
                            env=env, capture_output=True, text=True, timeout=120)
    if result.returncode:
        raise RuntimeError('OCaml build failed:\n' + result.stderr[-8000:])
    return EXE


def file_sha256(path):
    from scripts.program_sources import is_stage_folder, read_program_bytes
    if is_stage_folder(path):
        return hashlib.sha256(read_program_bytes(path)).hexdigest()
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
    return digest.hexdigest()


def run(path: Path, executable=EXE, *, validate_resources=False, timeout=120,
        inputs: Path | None = None):
    """Run a prebuilt evaluator; return its report and process status."""
    path = path.resolve()
    before = file_sha256(path)
    engine = file_sha256(executable)
    inputs = inputs.resolve() if inputs is not None else None
    input_hash = file_sha256(inputs) if inputs is not None else None
    start = time.perf_counter()
    result = subprocess.run([str(executable), str(path), '--json'] +
                            (['--validate-resources'] if validate_resources else ['--bounds-only']) +
                            (['--inputs', str(inputs)] if inputs is not None else []),
                            capture_output=True, text=True, encoding='utf-8', timeout=timeout)
    elapsed = time.perf_counter() - start
    after = file_sha256(path)
    if (before != after or engine != file_sha256(executable) or
            (inputs is not None and input_hash != file_sha256(inputs))):
        return dict(status='ERROR', code='SOURCE_CHANGED', source=str(path),
                    message='The input or evaluator changed during evaluation; rerun on a stable snapshot.'), 2
    try:
        report = json.loads(result.stdout)
    except json.JSONDecodeError:
        raise RuntimeError('OCaml evaluator did not return JSON: ' +
                           (result.stderr or result.stdout)[-4000:]) from None
    report.update(source_sha256=before, evaluator_sha256=engine,
                  evaluator_wall_seconds=round(elapsed, 6))
    if inputs is not None:
        report.update(execution_inputs=str(inputs), execution_inputs_sha256=input_hash)
    return report, result.returncode


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('--json', action='store_true')
    parser.add_argument('--inputs', type=Path,
                        help='explicit execution values: name=natural or table=[natural,...]')
    parser.add_argument('--bounds-only', action='store_true',
                        help='compute conditional envelopes without allocation admission (not a validated execution)')
    parser.add_argument('--paper-profile', help='require matching paper code and workload before computing a paper result')
    parser.add_argument('--qec', type=Path, help='QEC input associated with --paper-profile')
    parser.add_argument('--compilation-receipt', type=Path, help='hash-bound build provenance for the complete paper program')
    args = parser.parse_args(argv)
    try:
        if args.paper_profile:
            from ftq_vm.paper_inputs import inspect, profiles
            if args.paper_profile not in profiles() or args.qec is None:
                raise RuntimeError('--paper-profile requires a known profile ID and --qec FILE.qec')
            eligibility = inspect(args.paper_profile, args.qec, args.path, args.compilation_receipt)
            if not eligibility['input_requirements_satisfied']:
                report = dict(status='ERROR', code='PAPER_INPUT_MISMATCH',
                              message='Paper code/workload/implementation inputs are not ready.',
                              paper_input_check=eligibility)
                print(json.dumps(report, ensure_ascii=False, indent=2))
                return 2
        report, code = run(args.path, build(), validate_resources=not args.bounds_only,
                           inputs=args.inputs)
        if args.paper_profile and not code and not report.get('full_resource_validation', False):
            report = dict(status='ERROR', code='RESOURCE_VALIDATION_INCOMPLETE',
                          message='Input matching does not establish complete resource admission.',
                          conditional_resource_bound=report)
            code = 2
    except (RuntimeError, OSError, subprocess.TimeoutExpired) as error:
        report, code = dict(status='ERROR', code='LAUNCHER', message=str(error)), 2
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    elif code:
        print(f"{report['code']} (line {report.get('line', 0)}): {report['message']}")
    else:
        print(f"{report['status']} — resource upper bound: {report['peak_qubits_upper_bound']:,} qubits; "
              f"{report['runtime_upper_bound_ns']:,} ns")
        print(f"{report['dynamic_instruction_count']:,} instructions summarized through "
              f"{report['summary_nodes_visited']:,} visited nodes.")
        print(report['scope'])
    return code


if __name__ == '__main__':
    raise SystemExit(main())
