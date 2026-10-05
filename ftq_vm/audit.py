"""Compare hand expectations, independent text execution, and optional fresh Lean verification.

Run from any working directory: python -m ftq_vm.audit --lean --report audit.json
The report is evidence of a check run, never a Lean certificate or a quantum-correctness proof.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from ftq_vm.lean_modules import module_file
from ftq_vm.sysprog import VMError, execute, parse_source
from scripts.program_sources import read_program_bytes

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / 'FormalRV/Examples/SystemAudit'
PROOFS = EXAMPLES / 'Proofs.lean'


def digest(path):
    return hashlib.sha256(read_program_bytes(path)).hexdigest()


def audit(lean=False, suite='SystemAudit'):
    examples = ROOT / 'FormalRV/Examples' / suite
    proofs = examples / 'Proofs.lean'
    manifest = examples / 'expected.json'
    rows = json.loads(manifest.read_text(encoding='utf-8'))
    if isinstance(rows, dict):
        rows = [dict(name=name, **values) for name, values in rows.items()]
    sources = [examples / (row['name'] + '.sysprog') for row in rows]
    watched = sources + [manifest, proofs, Path(__file__), ROOT / 'ftq_vm/sysprog.py',
                         ROOT / 'FormalRV/QParamSpecSys/Certificate/TextResourceAudit.lean']
    watched += [module_file('FormalRV.QParamSpecSys.' + name) for name in (
        'ResourceCertificateCommand', 'ResourceReflection', 'ProgramResourceBounds',
        'Materialize', 'Lifetimes', 'Protocol', 'VerifiedResources', 'MachineContract',
        'AuthoredResourceSpec', 'StructuredResources', 'ScheduledResources', 'IndexedSchedule',
        'HeaderTiming', 'Spec', 'NamedResourceSpec', 'MachineUnits', 'SourceCompletion',
        'SourceOwnership', 'LifetimeFrame', 'SourceServices', 'ReservationAdmission',
        'GadgetServices', 'GadgetServiceSpec', 'GadgetServiceComposition', 'CallServiceContract',
        'CallLifetimeContract', 'LifetimeFraming', 'CallMemory', 'CallBorrowedPreservation',
        'CallMemoryRefinement', 'CallMemoryReturn', 'LifetimeInterleaving')]
    watched += [ROOT / 'FormalRV/QParamSys/Parser.lean', ROOT / 'FormalRV/System/SysProg.lean',
                ROOT / 'lean-toolchain', ROOT / 'lakefile.toml']
    if suite == 'SystemScheduling':
        watched += [ROOT / path for path in (
            'FormalRV/QParamSpecSys/LowerBounds/CausalLowerBounds.lean',
            'FormalRV/QParamSpecSys/LowerBounds/SourceScheduleBounds.lean',
            'FormalRV/QParamSpecSys/Execution/LifetimeFrame.lean',
            'compiler/lib/legacy_r2/resource_schedule.ml', 'compiler/lib/legacy_r2/rules2.ml',
            'compiler/test/resource_schedule.ml', 'ftq_vm/test_scheduling_audit.py',
            'FormalRV/Examples/SystemScheduling/ParametricLoop.lean')]
        watched += list(examples.glob('*.qec'))
        watched += list(examples.glob('*.machine'))
    if suite == 'GadgetServices':
        watched += [ROOT / path for path in (
            'FormalRV/QParamSpecSys/Services/GadgetServices.lean',
            'FormalRV/QParamSpecSys/Services/GadgetServiceSpec.lean',
            'FormalRV/QParamSpecSys/Services/CallServiceContract.lean',
            'FormalRV/QParamSpecSys/Services/GadgetServiceComposition.lean',
            'FormalRV/QParamSpecSys/Tests/GadgetServiceControls.lean',
            'ftq_vm/gadget_service_cases.py', 'ftq_vm/test_gadget_services.py',
            'FormalRV/Examples/GadgetServices/ServiceAdmissionControls.lean',
            'compiler/lib/legacy_r2/resource_schedule.ml', 'compiler/test/resource_schedule.ml')]
    if suite == 'LifetimeFraming':
        watched += [module_file('FormalRV.QParamSpecSys.' + name) for name in (
            'LifetimeFrame', 'LifetimeFraming', 'CallServiceContract', 'GadgetServices',
            'GadgetServiceSpec')]
        watched += [ROOT / 'ftq_vm' / name for name in (
            'lifetime_frame_cases.py', 'test_lifetime_framing.py', 'gadget_service_cases.py')]
    if suite == 'LifetimeInterleaving':
        watched += [examples / 'Controls.lean']
        watched += [module_file('FormalRV.QParamSpecSys.' + name) for name in (
            'LifetimeFraming', 'LifetimeInterleaving', 'CallServiceContract',
            'GadgetServices', 'GadgetServiceSpec')]
        watched += [ROOT / 'ftq_vm' / name for name in (
            'lifetime_interleaving_cases.py', 'test_lifetime_interleaving.py',
            'gadget_service_cases.py')]
    if suite == 'CallStorage':
        watched += [examples / 'Controls.lean'] + list((examples / 'controls').glob('*.sysprog'))
        watched += [ROOT / 'ftq_vm' / name for name in (
            'call_storage_cases.py', 'test_call_storage.py', 'gadget_service_cases.py')]
    if suite == 'LeaseTransfer':
        watched += [module_file('FormalRV.QParamSpecSys.' + name) for name in (
            'LifetimeReadiness', 'CallEntryReadiness', 'LifetimeLeaseRefinement',
            'CallLeaseRefinement')]
        watched += [ROOT / 'ftq_vm/lease_transfer_cases.py',
                    ROOT / 'ftq_vm/test_lease_transfer.py', ROOT / 'ftq_vm/gadget_service_cases.py']
    if suite in ('CallReadiness', 'LeaseTransfer', 'CallReturn'):
        watched += [module_file('FormalRV.QParamSpecSys.' + name) for name in (
            'LifetimeReadiness', 'CallEntryReadiness', 'LifetimeLeaseRefinement',
            'CallLeaseRefinement', 'CallMemorySeparation', 'CallBorrowedView',
            'CallBorrowedLocks', 'CallInternalSnapshot')]
    if suite == 'CallReadiness':
        watched += [module_file('FormalRV.QParamSpecSys.' + name) for name in (
            'LifetimeReadiness', 'CallEntryReadiness')]
        watched += [ROOT / 'ftq_vm/call_readiness_cases.py',
                    ROOT / 'ftq_vm/test_call_readiness.py', ROOT / 'ftq_vm/gadget_service_cases.py']
    if suite == 'CallReturn':
        watched += [ROOT / 'ftq_vm/call_return_cases.py', ROOT / 'ftq_vm/test_call_return.py',
                    ROOT / 'ftq_vm/gadget_service_cases.py']
    if suite == 'CallMemory':
        watched += [ROOT / 'ftq_vm/call_memory_cases.py', ROOT / 'ftq_vm/test_call_memory.py',
                    ROOT / 'ftq_vm/gadget_service_cases.py']
    if suite == 'CallCompletion':
        watched += [ROOT / 'ftq_vm/call_completion_cases.py', ROOT / 'ftq_vm/test_call_completion.py',
                    examples / 'ParametricCalls.lean',
                    ROOT / 'FormalRV/QParamSpecSys/SourceChecks/ProgramCompletion.lean']
    before = {str(p.relative_to(ROOT)): digest(p) for p in watched}
    proof_text = proofs.read_text(encoding='utf-8')
    observed = []
    for row, path in zip(rows, sources):
        name = row['name']
        declaration = re.search(r'namespace ' + re.escape(name) + r'\b(.*?)\nend ' +
                                re.escape(name) + r'\b', proof_text, re.S)
        expected = (row['peak_qubits'], row['final_time_ns'])
        pair = re.search(r'hand_observation\s*:\s*(?:\w+\.)*(?:Scheduled)?Matches certificate (\d+) (\d+)',
                         declaration[1] if declaration else '')
        if not pair or tuple(map(int, pair.groups())) != expected:
            raise ValueError(f'{name}: hand manifest and authored Lean observation disagree')
        source_path = f'FormalRV/Examples/{suite}/{name}.sysprog'
        source_command = (r'\bsys_certify_(?:scheduled_)?resources\s+from\s+"' +
                          re.escape(source_path) + '"')
        if not re.search(source_command, declaration[1]):
            raise ValueError(f'{name}: Lean certificate must read the actual source')
        result = execute(parse_source(path))
        if (result['peak_qubits'], result['final_time_ns']) != expected:
            raise ValueError(f'{name}: VM disagrees with hand expectation {expected}: {result}')
        if suite in ('CallMemory', 'CallReturn', 'CallReadiness', 'LeaseTransfer'):
            memory = re.search(r'memory_observation\s*:\s*source_services\.memory\.final\.peak = (\d+)', declaration[1])
            if (not memory or int(memory[1]) != row['reserved_peak_qubits'] or
                    result['reserved_peak_qubits'] != row['reserved_peak_qubits'] or
                    result['reserved_until_ns'] != row['reserved_until_ns']):
                raise ValueError(f'{name}: private reservation hand/VM/Lean disagreement')
        if suite in ('CallReadiness', 'LeaseTransfer'):
            local = re.search(r'local_observation\s*:\s*storage\.ledger\.peak = (\d+)', declaration[1])
            if not local or int(local[1]) != row['local_peak']:
                raise ValueError(f'{name}: callee peak disagrees with hand expectation')
        if suite == 'LeaseTransfer':
            returned = re.search(r'storage\.returned = (\d+)', declaration[1])
            call = next(call for call in result['calls'] if call['name'] == 'work')
            if (not returned or int(returned[1]) != row['returned_qubits'] or
                    call['returned_ancilla_qubits'] != row['returned_qubits']):
                raise ValueError(f'{name}: returned leases disagree with hand expectation')
        if suite == 'CallReturn':
            returning = re.search(r'return_observation\s*:\s*(?:\w+\.)*demand beforeReturn = (\d+)'
                                  r'\s*∧\s*(?:\w+\.)*demand afterReturn = (\d+)', declaration[1])
            if not returning or tuple(map(int, returning.groups())) != (
                    row['demand_before'], row['demand_after']):
                raise ValueError(f'{name}: authored return observation disagrees')
        if suite == 'GadgetServices':
            if not result['gadget_service_profiles_complete']:
                raise ValueError(f'{name}: missing complete gadget service profiles')
            if (result['reserved_until_ns'] != row['reserved_until_ns'] or
                    result['reserved_service_peaks']['max_parallel_gates'] != row['reserved_gates']):
                raise ValueError(f'{name}: full call reservations disagree with hand expectations')
        if suite == 'LifetimeFraming':
            if (result['reserved_until_ns'] != row['reserved_until_ns'] or
                    result['calls'][0]['peak_qubits'] != row['local_peak_qubits']):
                raise ValueError(f'{name}: local peak or return horizon disagrees with expectation')
            local = re.search(r'local_peak\s*:\s*afterLocal\.peak = (\d+)', declaration[1])
            if not local or int(local[1]) != row['local_peak_qubits']:
                raise ValueError(f'{name}: Lean local peak disagrees with hand expectation')
        if suite == 'LifetimeInterleaving':
            if (result['reserved_until_ns'] != row['reserved_until_ns'] or
                    [call['peak_qubits'] for call in result['calls']] != row['local_peaks']):
                raise ValueError(f'{name}: local peaks or return horizon disagree with expectation')
            local = re.search(r'local_peaks\s*:\s*leftFinal\.peak = (\d+).*?'
                              r'rightFinal\.peak = (\d+)', declaration[1], re.S)
            if not local or list(map(int, local.groups())) != row['local_peaks']:
                raise ValueError(f'{name}: Lean local peaks disagree with hand expectations')
        if suite == 'CallCompletion':
            if result['reserved_until_ns'] != row['reserved_until_ns']:
                raise ValueError(f'{name}: call return horizon disagrees with hand expectation')
            horizon = re.search(r'return_event\s*:.*?program\.body (\d+)\s*:=',
                                declaration[1], re.S)
            if not horizon or int(horizon[1]) != row['reserved_until_ns']:
                raise ValueError(f'{name}: Lean source return event disagrees with hand expectation')
        if suite == 'CallStorage':
            call = next(call for call in result['calls'] if call['name'] == row['callee'])
            if (call['peak_qubits'], call['returned_ancilla_qubits'], result['reserved_until_ns']) != (
                    row['local_peak'], row['returned_qubits'], row['reserved_until_ns']):
                raise ValueError(f'{name}: local budget or returned ownership disagrees')
            local = re.search(r'local_observation\s*:\s*storage\.ledger\.peak = (\d+)'
                              r'\s*∧ storage\.returned = (\d+)', declaration[1])
            if not local or tuple(map(int,local.groups())) != (row['local_peak'],row['returned_qubits']):
                raise ValueError(f'{name}: authored local Lean observation disagrees')
        observed.append(dict(name=name, **result))
    proof_status = dict(status='NOT_RUN')
    if lean:
        env = {**os.environ, 'LEAN_NUM_THREADS': '2'}
        commands = [
            ['lake', 'build', 'FormalRV.QParamSpecSys.Certificate.TextResourceAudit',
             'FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand'] +
                (['FormalRV.QParamSpecSys.LowerBounds.SourceScheduleBounds'] if suite == 'SystemScheduling' else
                 ['FormalRV.QParamSpecSys.Services.CallServiceContract',
                  'FormalRV.QParamSpecSys.Services.GadgetServiceComposition']
                 if suite == 'GadgetServices' else
                 ['FormalRV.QParamSpecSys.SourceChecks.ProgramCompletion'] if suite == 'CallCompletion' else
                 ['FormalRV.QParamSpecSys.Execution.LifetimeFraming',
                  'FormalRV.QParamSpecSys.Services.CallServiceContract'] if suite == 'LifetimeFraming' else
                 ['FormalRV.QParamSpecSys.Execution.LifetimeInterleaving',
                  'FormalRV.QParamSpecSys.Services.CallServiceContract'] if suite == 'LifetimeInterleaving' else
                 ['FormalRV.QParamSpecSys.CallExecution.CallInternalSnapshot']
                 if suite in ('CallReadiness', 'LeaseTransfer', 'CallReturn') else []),
            # Fresh elaboration is mandatory: Lake does not track external .sysprog inputs.
            ['lake', 'env', 'lean', '-M8000', str(proofs.relative_to(ROOT))],
        ]
        if suite == 'SystemScheduling':
            commands.append(['lake', 'env', 'lean', '-M8000',
                             str((examples / 'ParametricLoop.lean').relative_to(ROOT))])
        if suite == 'GadgetServices':
            commands.append(['lake', 'env', 'lean', '-M8000',
                             'FormalRV/QParamSpecSys/Tests/GadgetServiceControls.lean'])
            commands.append(['lake', 'env', 'lean', '-M8000',
                             str((examples / 'ServiceAdmissionControls.lean').relative_to(ROOT))])
        if suite == 'CallCompletion':
            commands.append(['lake', 'env', 'lean', '-M8000',
                             str((examples / 'ParametricCalls.lean').relative_to(ROOT))])
        if suite in ('LifetimeInterleaving', 'CallStorage'):
            commands.append(['lake', 'env', 'lean', '-M8000',
                             str((examples / 'Controls.lean').relative_to(ROOT))])
        logs = []
        for command in commands:
            result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True,
                                    encoding='utf-8', errors='replace')
            logs.append(dict(command=command, exit_code=result.returncode,
                             stdout=result.stdout, stderr=result.stderr))
            if result.returncode:
                return dict(status='FAIL', phase='Lean', logs=logs, observations=observed)
        obligations = ['certificate', 'hand_observation', 'source_completion', 'source_ownership',
                       'source_services']
        if suite in ('CallReadiness', 'LeaseTransfer', 'CallReturn'):
            obligations += ['every_reserved_prefix_separated', 'every_reserved_prefix_locked']
        if suite == 'CallReadiness':
            obligations += ['separated_before_entry', 'actual_entry_view']
        if suite == 'LeaseTransfer':
            obligations += ['memory_observation', 'caller_prefix', 'local_source',
                            'local_observation', 'inputs_permuted', 'construction', 'every_prefix',
                            'reference_finished', 'actual_return_frame', 'actual_outputs_ready',
                            'source_prefix_equation', 'constructed_source_prefix']
        if suite == 'CallReadiness':
            obligations += ['memory_observation', 'actual_caller_prefix', 'local_source',
                            'local_observation', 'execution_from_history', 'every_prefix',
                            'real_input_readiness', 'entrySnapshot', 'entry_admitted', 'entryOwnership',
                            'entry_implies_physical_readiness']
        if suite == 'CallReturn':
            obligations += ['memory_observation', 'left_finished', 'right_finished',
                            'actual_prefix_run', 'beforeSnapshot', 'unique_frame_ids',
                            'afterSnapshot', 'return_preserves_peak', 'return_observation',
                            'other_frame_retained', 'caller_use_allowed', 'other_call_use_refused',
                            'physical_readiness_is_insufficient', 'returned_borrowed_ready',
                            'second_return_refused',
                            'returned_source_capacity']
        if suite == 'CallMemory': obligations += ['memory_observation', 'every_prefix']
        if suite == 'SystemAudit': obligations += ['every_schedule_bounds']
        if suite == 'GadgetServices':
            obligations += ['full_reservations_fit', 'composed_machine_check', 'first_call_source']
        if suite == 'CallCompletion':
            obligations += ['return_event', 'source_return_bound', 'too_small_refused']
        if suite == 'CallStorage':
            obligations += ['local_source', 'local_observation', 'all_prefixes',
                            'disjoint', 'caller_frame', 'completed_contract',
                            'actual_callee_return_state', 'beforeSnapshot', 'unique_frame_ids',
                            'afterSnapshot', 'return_preserves_peak', 'return_observation',
                            'returned_outputs_usable', 'second_return_refused',
                            'returned_source_capacity']
        if suite == 'LifetimeFraming':
            obligations += ['local_run', 'local_peak', 'caller_disjoint', 'framed_run',
                            'caller_prefix', 'foreign_preserved', 'framed_peak', 'all_prefix_capacity']
        if suite == 'LifetimeInterleaving':
            obligations += ['local_runs', 'local_peaks', 'declared_local_budgets',
                            'disjoint_footprints', 'source_weave', 'composed_run', 'every_prefix',
                            'full_reservations_fit', 'composed_machine_admission']
        gate_output = '\n'.join(log['stdout'] for log in logs)
        clean_count = 0
        for row in rows:
            for name in obligations:
                qualified = f'FormalRV.Examples.{suite}.{row["name"]}.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing kernel cleanliness check: {qualified}')
                clean_count += 1
        if suite == 'GadgetServices':
            for name in ('nested.children_fit', 'nested.root_call_source',
                         'disjoint.one_slot_is_insufficient'):
                qualified = f'FormalRV.Examples.GadgetServices.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing compositional proof check: {qualified}')
                clean_count += 1
        if suite == 'GadgetServices':
            for name in ('primitive_check_misses_reservation_overlap', 'whole_call_overlap_refused',
                         'sufficient_capacity_accepted', 'absent_profile_refused',
                         'understated_profile_refused', 'nested_reservations_not_primitive_peaks',
                         'repeated_instances_accepted', 'touching_reservations_accepted',
                         'empty_callee_still_reserves', 'every_factory_axis_checked'):
                qualified = f'FormalRV.Examples.GadgetServices.ServiceAdmissionControls.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing mandatory service admission control: {qualified}')
                clean_count += 1
        if suite == 'CallCompletion':
            for name in ('nested_empty.child_event', 'nested_empty.child_outliving_parent_refused',
                         'parameter_span.callee_budget_refused', 'late_return.primitive_finish_is_insufficient',
                         'late_return.program_bounds',
                         'ParametricCalls.checked', 'ParametricCalls.source_expands',
                         'ParametricCalls.returns_by', 'ParametricCalls.last_return'):
                qualified = f'FormalRV.Examples.CallCompletion.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing source-return proof check: {qualified}')
                clean_count += 1
        if suite == 'SystemScheduling':
            additional = [f'{name}.every_schedule_lower' for name in (
                'compiled_prepare_two', 'dependency_chain', 'parallel_routing',
                'parallel_gates', 'gate_capacity', 'bounded_loop', 'ParametricLoop',
                'returned_preparation', 'returned_magic')]
            additional += [f'{name}.source_path' for name in (
                'compiled_prepare_two', 'dependency_chain', 'parallel_routing',
                'returned_preparation', 'returned_magic')]
            additional += ['ParametricLoop.source_expands']
            for name in additional:
                qualified = f'FormalRV.Examples.SystemScheduling.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing lower-bound proof check: {qualified}')
                clean_count += 1
        if suite == 'LifetimeFraming':
            for name in ('alias_locally_valid', 'alias_not_disjoint', 'alias_globally_refused'):
                qualified = f'FormalRV.Examples.LifetimeFraming.retained_frame.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing ownership rejection check: {qualified}')
                clean_count += 1
        if suite == 'LifetimeInterleaving':
            for name in ('primitive_admission_is_insufficient', 'overlapping_calls_refused',
                         'loop_alias_refused', 'loop_disjoint_accepted', 'nested_alias_refused',
                         'nested_disjoint_accepted', 'outside_use_refused',
                         'preceding_release_allowed', 'internal_release_refused',
                         'adjacent_calls_allowed'):
                qualified = f'FormalRV.Examples.LifetimeInterleaving.Controls.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing call ownership control: {qualified}')
                clean_count += 1
        if suite == 'CallStorage':
            qualified = 'FormalRV.Examples.CallStorage.returned_magic.workspace_must_be_released'
            if f'ACCEPTS `{qualified}`' not in gate_output:
                raise ValueError(f'missing factory return control: {qualified}')
            clean_count += 1
            for name in ('factory_local_budget_refused', 'undeclared_return_refused',
                         'incorrect_return_count_refused', 'correct_return_accepted',
                         'primitive_release_passes', 'primitive_reallocation_passes',
                         'borrowed_release_refused', 'borrowed_reallocation_refused'):
                qualified = f'FormalRV.Examples.CallStorage.Controls.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing local ownership control: {qualified}')
                clean_count += 1
        if suite == 'CallMemory':
            for name in ('private_bound_at_prefix', 'local_snapshot_observation',
                         'any_chronological_interleaving', 'actual_interleaving_exists',
                         'boundary_peak', 'larger_than_printed_physical_peak', 'snapshot_fits_source_machine'):
                qualified = f'FormalRV.Examples.CallMemory.borrowed_private.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing borrowed/private theorem: {qualified}')
                clean_count += 1
            for name in ('physical_peak_is_only_two', 'overlap_capacity_refused',
                         'program_budget_refused', 'nested_budget_refused'):
                qualified = f'FormalRV.Examples.CallMemory.Controls.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing memory rejection check: {qualified}')
                clean_count += 1
        if suite == 'CallReadiness':
            for name in ('after_gate.before_entry_normalization_is_insufficient',
                         'history_peak.historical_peak_retained', 'two_calls.source_weave',
                         'two_calls.actual_inputs_not_initial',
                         'two_calls.concurrent_execution_from_history',
                         'two_calls.activeSnapshot', 'two_calls.entry_with_other_call_active',
                         'two_calls.second_entry_implies_physical_readiness'):
                qualified = f'FormalRV.Examples.CallReadiness.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing entry readiness proof check: {qualified}')
                clean_count += 1
        if suite == 'LeaseTransfer':
            for name in ('reversed_inputs.input_order_differs', 'private_prefix.input_order_differs',
                         'private_prefix.private_leases_match_despite_borrowed_history',
                         'private_prefix.same_exported_summary', 'private_prefix.every_actual_snapshot',
                         'historical_peak.history_belongs_to_caller',
                         'private_prefix.source_step_requirements'):
                qualified = f'FormalRV.Examples.LeaseTransfer.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing private lease proof check: {qualified}')
                clean_count += 1
        if suite == 'CallReadiness':
            additional = ['both_entries_separated', 'borrowed_history_cannot_be_faked',
                          'simultaneous_private_ownership']
            additional += [f'physicalSnapshot{i}' for i in range(6)]
            additional += [f'internal_step_{i}' for i in range(6)]
            additional += ['both_entries_locked', 'evolving_agreements_0', 'evolving_coverage_0',
                           'evolving_bound_0', 'evolving_source_trace', 'firstReturnedSnapshot',
                           'secondReturnedSnapshot', 'completed_ownership_trace',
                           'caller_ready_after_constructed_returns', 'evolving_combined_rule']
            additional += [f'evolvingSnapshot{i}' for i in range(1, 7)]
            additional += [f'evolving_agreements_{i}' for i in range(1, 7)]
            additional += [f'evolving_coverage_{i}' for i in range(1, 7)]
            additional += [f'evolving_step_{i}' for i in range(6)]
            additional += [f'evolving_bound_{i}' for i in range(1, 7)]
            for name in additional:
                qualified = f'FormalRV.Examples.CallReadiness.two_calls.{name}'
                if f'ACCEPTS `{qualified}`' not in gate_output:
                    raise ValueError(f'missing internal execution proof check: {qualified}')
                clean_count += 1
        infrastructure_clean = 0
        core_names = ['SourceCompletion.check_sound', 'SourceCompletion.Certificate.all_events_finish',
                      'SourceOwnership.compatible_disjoint', 'SourceOwnership.Block.pairwise_disjoint',
                      'ReservationAdmission.fits_sound', 'ReservationAdmission.parentFits_sound',
                      'ReservationAdmission.composed', 'SourceServices.Certificate.services_fit',
                      'SourceServices.Certificate.machine_check',
                      'SourceServices.Certificate.memory_prefix']
        core_names += ['CallMemory.' + name for name in (
            'events_perm', 'step_peak_mono', 'step_demand_bound', 'run_peak_mono',
            'run_demand_bound', 'run_append', 'Certificate.prefix_bound',
            'Certificate.prefix_exists')]
        core_names += ['CallMemoryRefinement.' + name for name in (
            'private_at_prefix', 'borrowed_partition', 'private_sum_bound',
            'Snapshot.live_bound', 'run_two', 'source_machine_bound')]
        core_names += ['CallMemoryReturn.' + name for name in (
            'return_demand_le', 'return_peak_eq', 'returned_outputs_available',
            'ReadySnapshot.outside_available', 'other_ids', 'filter_return',
            'ReadySnapshot.leave', 'returned_outputs_owned', 'step_ids_unique',
            'run_ids_unique', 'initial_run_ids_unique', 'ReadySnapshot.toSnapshot',
            'of_contract_finish_finished', 'of_local_finish_finished', 'leave_shape')]
        core_names += ['CallBorrowedPreservation.' + name for name in (
            'step_preserves_key', 'run_preserves_key', 'borrowed_at_prefix',
            'private_length_bound', 'private_at_prefix')]
        core_names += ['CallLifetimeContract.' + name for name in (
            'ordered_perm', 'Certificate.prefix_bound', 'Certificate.framed',
            'Certificate.returned_ready', 'Certificate.borrowed_present',
            'Certificate.no_borrowed_release')]
        if suite == 'CallCompletion':
            core_names += ['ProgramCompletion.upper_bounds', 'ProgramCompletion.scheduled_upper_bounds']
        if suite == 'LifetimeFraming':
            core_names += ['LifetimeFraming.' + name for name in (
                'validStep_framed', 'advance_framed', 'step_framed', 'run_framed',
                'framed_unique', 'peak_bound', 'run_remembering', 'run_framed_with_history',
                'peak_bound_with_history', 'prefix_capacity_with_history')]
        if suite == 'LifetimeInterleaving':
            core_names += ['LifetimeInterleaving.' + name for name in (
                'advance_within', 'advance_live_perm', 'step_in_partition', 'Weave.perm', 'run_weave')]
        if suite in ('CallReadiness', 'LeaseTransfer'):
            core_names += ['LifetimeReadiness.' + name for name in (
                'normalize_initial', 'run_on_ready_inputs', 'available_normalize',
                'validStep_normalize', 'advance_normalize', 'run_of_normalize',
                'normalized_peak', 'normalized_keys')]
            core_names += ['CallLifetimeContract.Certificate.' + name for name in (
                'starts_after_entry', 'run_ready', 'ready_prefix')]
            core_names += ['CallEntryReadiness.' + name for name in (
                'initial_private_empty', 'initialSnapshot_empty', 'available_member_ready',
                'entry_shape', 'enter')]
            core_names += ['CallEntryReadiness.entry_borrowed_ready',
                           'CallEntryReadiness.entry_physical_ready',
                           'LifetimeInterleaving.run_weave']
        if suite == 'LeaseTransfer':
            core_names += ['LifetimeLeaseRefinement.' + name for name in (
                'Equivalent.valid', 'Equivalent.advance', 'run_related', 'related_initial',
                'private_advance', 'advance_private_equal', 'run_private_equal',
                'initial_private_from_keys', 'run_on_ready_permuted')]
            core_names += ['CallLeaseRefinement.' + name for name in (
                'rebase_private', 'rebase_actual', 'rebase_finished', 'actual_snapshot_prefix')]
            core_names += ['CallLifetimeContract.Certificate.run_ready_unordered',
                           'CallLifetimeContract.Certificate.ready_prefix_unordered']
        if suite in ('CallReadiness', 'LeaseTransfer', 'CallReturn'):
            core_names += ['CallMemorySeparation.' + name for name in (
                'initial_separated', 'unprotected_disjoint', 'valid_output_keys',
                'advance_separate', 'primitive_unprotected', 'enter_conditions',
                'leave_conditions', 'step_separated', 'run_separated', 'prefix_separated')]
            core_names += ['CallBorrowedView.' + name for name in (
                'physical_partition', 'foreign_separate', 'internal_step', 'run_live_origin',
                'private_prefix_covered', 'rebase_covered', 'local_prefix_covered',
                'selected_keys', 'entry_view')]
        if suite in ('CallReadiness', 'LeaseTransfer', 'CallReturn'):
            core_names += ['CallBorrowedLocks.' + name for name in (
                'initial_locked', 'untouched_lease', 'step_locked', 'run_locked', 'prefix_locked')]
            core_names += ['CallInternalSnapshot.' + name for name in (
                'refresh_key', 'filter_refresh', 'refresh_unchanged', 'borrowed_not_opened',
                'borrowed_step', 'agrees_after', 'outside_used_borrowed', 'foreign_outside_unchanged',
                'reassemble', 'update', 'other_agrees', 'all_agree_after', 'covered_after',
                'step_covered', 'source_step_obligations', 'step_preserves')]
        for name in core_names:
            qualified = f'FormalRV.QParamSpecSys.{name}'
            if f'ACCEPTS `{qualified}`' not in gate_output:
                raise ValueError(f'missing source completion infrastructure check: {qualified}')
            infrastructure_clean += 1
        if suite == 'GadgetServices':
            for namespace, names in (
                    ('GadgetServices', ('windows_within_parent', 'composeWithin',
                                        'parallel_load_bound', 'sequential_load_bound')),
                    ('GadgetServiceControls', ('complete_profile', 'wrong_scope',
                        'every_missing_axis_rejected', 'duplicate_profile_rejected',
                        'legacy_is_not_a_zero_profile'))):
                for name in names:
                    qualified = f'FormalRV.QParamSpecSys.{namespace}.{name}'
                    if f'ACCEPTS `{qualified}`' not in gate_output:
                        raise ValueError(f'missing service infrastructure check: {qualified}')
                    infrastructure_clean += 1
        proof_status = dict(status='PASS', files=len(rows),
                            infrastructure_clean_declarations=infrastructure_clean,
                            clean_declarations=clean_count, logs=logs)
    after = {str(p.relative_to(ROOT)): digest(p) for p in watched}
    if before != after:
        raise ValueError('audited inputs changed during verification; rerun on a stable snapshot')
    return dict(status='PASS', scope='physical resource/protocol admission; no quantum-state claim',
                observations=observed, lean=proof_status, input_sha256=before)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='also run fresh canonical Lean proofs')
    parser.add_argument('--suite', choices=['SystemAudit', 'SystemScheduling', 'GadgetServices',
                                          'CallCompletion', 'LifetimeFraming', 'LifetimeInterleaving', 'CallStorage', 'CallMemory', 'CallReturn', 'CallReadiness', 'LeaseTransfer'],
                        default='SystemAudit')
    parser.add_argument('--report', type=Path, help='write a JSON audit record')
    args = parser.parse_args(argv)
    try:
        result = audit(args.lean, args.suite)
    except (VMError, ValueError, OSError) as error:
        result = dict(status='FAIL', message=str(error))
        if isinstance(error, VMError): result.update(error.info)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({k: v for k, v in result.items()
                      if k not in ('observations', 'input_sha256', 'lean', 'logs')}, indent=2))
    if result['status'] == 'PASS':
        print(f'{len(result["observations"])} hand/VM pairs match; Lean: {result["lean"]["status"]}')
    return int(result['status'] != 'PASS')


if __name__ == '__main__':
    raise SystemExit(main())
