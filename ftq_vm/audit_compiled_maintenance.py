"""Reproduce R2 artifacts, check them independently, and freshly elaborate their Lean proofs."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

from ftq_vm.audit import ROOT, digest
from ftq_vm.audit_boundary import local_imports
from ftq_vm.sysprog import execute, parse_source
from scripts.program_sources import iter_programs, read_program_bytes

DEST = ROOT / 'FormalRV/Examples/CompiledMaintenance'


def audit(lean, proof_files=None):
    default_proofs = [DEST / 'Proofs.lean', DEST / 'Families.lean', DEST / 'ZeroRounds.lean',
                   DEST / 'ParametricSSA.lean',
                   ROOT / 'FormalRV/Examples/MixedSystemCalls/SourcePlans.lean',
                   ROOT / 'FormalRV/Examples/MixedSystemCalls/BoundaryPlan.lean',
                   ROOT / 'FormalRV/Examples/MixedSystemCalls/ConstructedExecution.lean',
                   ROOT / 'FormalRV/Examples/CallerExecution/Constructed.lean',
                   ROOT / 'FormalRV/Examples/CallMemory/Constructed.lean',
                   ROOT / 'FormalRV/QParamSpecSys/Materialize/ParameterScope.lean',
                   ROOT / 'FormalRV/QParamSpecSys/SSA/SSAFrames.lean',
                   ROOT / 'FormalRV/QParamSpecSys/Materialize/MaterializeDeterminism.lean',
                   ROOT / 'FormalRV/QParamSpecSys/SourceAssembly/MixedSourcePlan.lean',
                   ROOT / 'FormalRV/QParamSpecSys/CallExecution/CallLocalProgress.lean',
                   ROOT / 'FormalRV/QParamSpecSys/CallExecution/CallMixedExecution.lean',
                   ROOT / 'FormalRV/QParamSpecSys/CallExecution/CallSourceContracts.lean',
                   ROOT / 'FormalRV/QParamSpecSys/CallExecution/CallPlanAssembly.lean',
                   ROOT / 'FormalRV/QParamSpecSys/Execution/MixedProtocolExecution.lean',
                   ROOT / 'FormalRV/Examples/CallMemory/Automatic.lean',
                   ROOT / 'FormalRV/Examples/MixedSystemCalls/AutomaticComposition.lean',
                   ROOT / 'FormalRV/Examples/MixedSystemCalls/ClassicalReturn.lean',
                   ROOT / 'FormalRV/QParamSpecSys/Core/StableSort.lean',
                   ROOT / 'FormalRV/QParamSpecSys/Execution/ProtocolInterfaces.lean',
                   ROOT / 'FormalRV/QParamSpecSys/CallExecution/SourceProtocolInterfaces.lean',
                   ROOT / 'FormalRV/QParamSpecSys/CallExecution/AutomaticSourceExecution.lean',
                   ROOT / 'FormalRV/Examples/MixedSystemCalls/AutomaticInterfaces.lean',
                   ROOT / 'FormalRV/Examples/MixedSystemCalls/AutomaticInterfacesMixed.lean',
                   ROOT / 'FormalRV/QParamSpecSys/Services/IterationResources.lean',
                   ROOT / 'FormalRV/QParamSpecSys/Materialize/MaterializeLoopComposition.lean',
                   ROOT / 'FormalRV/Examples/CallMemory/SymbolicPrepare.lean',
                   ROOT / 'FormalRV/Examples/CallMemory/SymbolicPrepareScale.lean',
                   ROOT / 'FormalRV/QParamSpecSys/LowerBounds/ServiceWork.lean',
                   ROOT / 'FormalRV/QParamSpecSys/LowerBounds/MachineSensitivity.lean',
                   ROOT / 'FormalRV/Examples/MixedSystemCalls/MachineSensitivity.lean',
                   ROOT / 'FormalRV/Examples/MachineParameters/Proofs.lean',
                   ROOT / 'FormalRV/Examples/MachineParameters/Controls.lean',
                   ROOT / 'FormalRV/QParamSpecSys/SSA/ProtocolSSA.lean',
                   ROOT / 'FormalRV/QParamSpecSys/SSA/TraversalIntegrity.lean',
                   ROOT / 'FormalRV/Examples/CompilerSSAIntegrity/Proofs.lean',
                   ROOT / 'FormalRV/Compile/Source/CallScopeBoundary.lean',
                   ROOT / 'FormalRV/Examples/CallScopeIntegrity/Proofs.lean',
                   ROOT / 'FormalRV/Compile/Source/LoopRenaming.lean',
                   ROOT / 'FormalRV/Examples/AutomaticRenaming/Proofs.lean',
                   ROOT / 'FormalRV/Examples/AutomaticRenaming/RenamingEvidence.lean']
    proof_files = default_proofs if proof_files is None else proof_files
    proof_files = [(ROOT / path).resolve() for path in proof_files]
    if not proof_files or any(not path.is_relative_to((ROOT / 'FormalRV').resolve())
                             or path.suffix != '.lean' or not path.is_file()
                             for path in proof_files):
        raise ValueError('proof roots must be existing Lean files inside FormalRV')
    examples = sorted(DEST.glob('*.sysprog'))
    for suite in ('MixedSystemCalls', 'IdleMaintenance', 'CallerExecution', 'MachineParameters'):
        examples.extend(sorted((ROOT / 'FormalRV/Examples' / suite).glob('*.sysprog')))
    examples.append(ROOT / 'FormalRV/Examples/CallMemory/borrowed_private.sysprog')
    examples.append(ROOT / 'FormalRV/Examples/CallMemory/loop.sysprog')
    examples.append(ROOT / 'FormalRV/Examples/CallMemory/symbolic_prepare.sysprog')
    examples.append(ROOT / 'FormalRV/Examples/CompilerSSAIntegrity/distinct.sysprog')
    examples.append(ROOT / 'FormalRV/Examples/CallScopeIntegrity/global_and_explicit.sysprog')
    examples.append(ROOT / 'FormalRV/Examples/AutomaticRenaming/nested.sysprog')
    watched = local_imports(proof_files)
    watched.update(examples)
    watched.update(DEST.glob('*.qec'))
    # Python corpus tests read beyond the selected simulation/proof roots. A concurrent
    # regeneration of those inputs must invalidate this checkpoint as well.
    for suffix in ('*.sysprog', '*.qec', '*.qppm', '*.machine'):
        watched.update(iter_programs(ROOT / 'FormalRV/Examples', suffix) if suffix != '*.machine'
                       else (ROOT / 'FormalRV/Examples').rglob(suffix))
    watched.update((ROOT / 'compiler/lib').rglob('*.ml'))
    watched.update((ROOT / 'compiler/test').glob('*.ml'))
    watched.update((ROOT / 'ftq_vm').glob('*.py'))
    watched.update((ROOT / 'scripts/tests').glob('*.py'))
    watched.update(ROOT / name for name in ('compiler/test/dune', 'compiler/lib/dune',
                                           'lakefile.toml', 'lean-toolchain'))
    before = {str(path.relative_to(ROOT)): digest(path) for path in sorted(watched)}
    logs = []

    def run(command, cwd=ROOT):
        print('Checking ' + ' '.join(map(str, command)), file=sys.stderr, flush=True)
        started = time.perf_counter()
        result = subprocess.run(command, cwd=cwd, env={**os.environ, 'LEAN_NUM_THREADS': '2'},
                                capture_output=True, text=True, encoding='utf-8', errors='replace')
        output = result.stdout + result.stderr
        logs.append(dict(command=list(map(str, command)), exit_code=result.returncode, output=output,
                         seconds=time.perf_counter() - started))
        if result.returncode:
            raise RuntimeError(output)
        return output

    with tempfile.TemporaryDirectory() as directory:
        run(['dune', 'exec', '--build-dir', '_build_causal_schedule', '-j', '2',
             './test/explicit_maintenance.exe', '--', '--export', directory], ROOT / 'compiler')
        regenerated = sorted(Path(directory).iterdir())
        for path in regenerated:
            if path.read_bytes() != read_program_bytes(DEST / path.name):
                raise RuntimeError('stale compiler artifact: ' + path.name)

    with tempfile.TemporaryDirectory() as directory:
        run(['dune', 'exec', '--build-dir', '_build_causal_schedule', '-j', '2',
             './test/compiled_renaming.exe', '--', '--export', directory], ROOT / 'compiler')
        renamed_artifacts = sorted(Path(directory).iterdir())
        for path in renamed_artifacts:
            target = ROOT / 'FormalRV/Examples/AutomaticRenaming' / path.name
            if path.read_bytes() != read_program_bytes(target):
                raise RuntimeError('stale renaming artifact: ' + path.name)

    simulations = [execute(parse_source(path)) for path in examples]
    tests = 0
    for directory in ('ftq_vm', 'scripts/tests'):
        output = run([sys.executable, '-m', 'unittest', 'discover', '-s', directory,
                      '-p', 'test_*.py'])
        count = re.search(r'Ran (\d+) tests? in ', output)
        if not count:
            raise RuntimeError('missing test count: ' + directory)
        tests += int(count[1])
    clean = []
    if lean:
        # Direct elaboration can otherwise read stale local .olean dependencies. Build every
        # direct local import first; Lake checks the transitive dependency graph. Keep the
        # root elaborations below so text-read commands re-read their current .sysprog inputs.
        dependencies = sorted({module
                               for path in proof_files
                               for line in path.read_text(encoding='utf-8').splitlines()
                               if line.startswith('import ')
                               for module in line.split()[1:]
                               if module.startswith('FormalRV.')})
        run(['lake', 'build', *dependencies])
        for path in proof_files:
            output = run(['lake', 'env', 'lean', '-M8000', str(path.relative_to(ROOT))])
            if 'verifier REJECTS' in output or 'sorryAx' in output:
                raise RuntimeError('proof cleanliness failure')
            declarations = re.findall(r'verifier ACCEPTS `([^`]+)`', output)
            if not declarations:
                raise RuntimeError('missing cleanliness gates: ' + str(path))
            clean.extend(declarations)
    after = {str(path.relative_to(ROOT)): digest(path) for path in sorted(watched)}
    changed = [name for name in before if before[name] != after[name]]
    return dict(status='PASS' if not changed else 'FAIL', goal_complete=False,
                scope='Source admission retains computational callee contracts. Checked automatic '
                      'ordering-plan assembly constructs physical execution; local protocol '
                      'continuations compose through exact token transfers. Two nested mixed-loop '
                      'examples construct the canonical full resource certificate from those rules; '
                      'automatic actual-token interfaces also handle decoded records between '
                      'loop calls, with a canonical whole-file certificate and retiming lower bound. '
                      'Reducible stable merge sort is proved equivalent to the prior ordering. '
                      'Compiler endpoint compaction and explicit call-frame export have finite VM '
                      'and SSA regression evidence. Universal QEC quantum/channel refinement and '
                      'all-rule compiler SSA preservation are not established; interior maintenance '
                      'holes, general symbolic certificate-family generation, and more general '
                      'optimization opportunities remain. Symbolic iteration admission and source '
                      'materialization support the indexed preparation example without unrolling '
                      'its global execution. Only the explicitly listed proof roots are freshly '
                      'elaborated in this run; separate benchmark reports identify VM scaling.',
                proof_roots=[str(path.relative_to(ROOT)) for path in proof_files] if lean else [],
                reproduced_artifacts=[path.name for path in regenerated],
                reproduced_renaming_artifacts=[path.name for path in renamed_artifacts],
                simulations=simulations, python_tests=tests, clean_declarations=clean,
                source_sha256=before, changed_during_audit=changed, logs=logs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--proof-file', type=Path, action='append',
                        help='Freshly check only these Lean roots (repeatable; requires --lean)')
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    if args.proof_file and not args.lean:
        parser.error('--proof-file requires --lean')
    result = audit(args.lean, args.proof_file)
    args.report.write_text(json.dumps(result, indent=2), encoding='utf-8')
    print(f"{result['status']}: {len(result['simulations'])} VM cases, "
          f"{result['python_tests']} Python tests, {len(result['clean_declarations'])} clean declarations")
    return 0 if result['status'] == 'PASS' else 1


if __name__ == '__main__':
    raise SystemExit(main())
