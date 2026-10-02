"""Audit readout source bindings, reusable extraction contracts and caller frames."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from scripts.system_resource_audit import ProofInputs
from ftq_vm.sysprog import execute, parse_source
from FormalRV.Examples.GE2021Readout.audit_caller_frame import check as caller_frame_checks
from FormalRV.Examples.GE2021Readout.audit_maintenance import check as maintenance_checks
from FormalRV.Examples.GE2021Readout.audit_maintenance_source import check as maintenance_source_checks
from FormalRV.Examples.GE2021Readout.audit_surgery_source import check as surgery_source_checks
from FormalRV.Examples.GE2021Readout.audit_preparation_source import check as preparation_checks
from FormalRV.Examples.GE2021Readout.audit_active_handoff import check as active_handoff_checks
from FormalRV.Examples.GE2021Readout.audit_capacity_reuse import check as capacity_reuse_checks
from FormalRV.Examples.GE2021Readout.audit_maintenance_chain import check as maintenance_chain_checks
from FormalRV.Examples.GE2021Readout.audit_finalization import check as finalization_checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', action='store_true')
    args = parser.parse_args()
    manifest, data_manifest = HERE / 'proofs.json', HERE / 'inputs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    data = json.loads(data_manifest.read_text(encoding='utf-8'))
    if args.build:
        from scripts.system_resource_build import refresh
        refresh(ROOT, logs, source_inputs=data)
    inputs = ProofInputs(ROOT, data)
    for module, log in logs.items():
        inputs.checked(module, ROOT / log)
    inputs.bind_text('FormalRV.Examples.GE2021Readout.Input.resource_source_text',
                     HERE / 'readout.sysprog')
    inputs.bind_text('FormalRV.Examples.GE2021Round.Resource.resource_source_text',
                     HERE.parent / 'GE2021Round/round.sysprog')
    inputs.bind_text('FormalRV.Examples.GE2021Round.RepetitionInput.source_text',
                     HERE.parent / 'GE2021Round/repetition.sysprog')
    inputs.watched.update([Path(__file__), HERE / 'audit_caller_frame.py',
                           HERE / 'audit_maintenance.py', HERE / 'audit_maintenance_source.py',
                           HERE / 'audit_surgery_source.py',
                           HERE / 'audit_preparation_source.py',
                           HERE / 'audit_active_handoff.py',
                           HERE / 'audit_capacity_reuse.py',
                           HERE / 'audit_maintenance_chain.py',
                           HERE / 'audit_finalization.py',
                           manifest, data_manifest,
                           ROOT / 'scripts/system_resource_build.py'])
    inputs.watched.update((ROOT / 'ftq_vm').glob('*.py'))
    before = inputs.snapshot()
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
        scope='readout source components and closed first frame including finalization',
        full_readout_resource_proved=False, complete_paper_resource_certificates=0,
        proofs=inputs.modules)
    report['maintenance_source_theorems'] = dict(
        exact_source_instructions=164277, batches=9, extraction_rounds=27,
        relative_start_ns=9820440, relative_completion_bound_ns=19481040,
        scheduled_interval_ns=9660600, fixed_routing_lower_bound_ns=9477000,
        routing_work=113724000, routing_supply_qubits_per_us=12,
        caller_execution_heartbeat_limit=100000,
        whole_readout_machine_admission=False)
    report['surgery_theorems'] = dict(
        local_instructions=37, iterations=27, composed_instructions=999,
        local_borrowed_data_qubits=27, retained_surgery_ancillas=55,
        local_peak_qubits=82, pending_output_records=54,
        scheduled_interval_ns=264600, preparation_offset_ns=3240,
        relative_completion_bound_ns=267840, routing_work=972000,
        fixed_routing_lower_bound_ns=81000, routing_supply_qubits_per_us=12,
        source_execution_frame='first coordinate frame, arbitrary enclosing epoch',
        preparation_entry_proved=True, whole_readout_machine_admission=False)
    report['preparation_theorems'] = dict(
        instructions=9, allocation_requests=8, prepared_ancillas=55,
        local_borrowed_data_qubits=27, local_peak_qubits=82,
        relative_completion_ns=3240, ancilla_service_work=55200,
        fixed_ancilla_lower_bound_ns=2760, ancilla_supply_qubits_per_us=20,
        returns_live_allocations=True, caller_records_preserved=True,
        composed_surgery_return_ns=267840, composed_pending_output_records=54,
        combined_source_machine_admission=True, combined_source_routing_work=972000,
        combined_source_routing_lower_bound_ns=81000, inhabited_start_proved=True,
        source_execution_frame='first coordinate frame, arbitrary enclosing epoch',
        whole_readout_machine_admission=False)
    report['resident_surgery_theorems'] = dict(
        resident_data_qubits='27+n', exact_peak_qubits='82+n',
        first_patch_peak_qubits=784, three_patch_peak_qubits=2242,
        return_ns=267840, pending_classical_records=54,
        arbitrary_resident_count_proved=True, canonical_machine_admission=True)
    report['active_handoff_theorems'] = dict(
        scope='exact source prefix through active extraction, with open outputs',
        positive_round_count='r', extra_resident_data_qubits='m',
        peak_qubits_upper='1413+m', return_ns='267840+353800*r',
        output_records='54+728*r', local_execution_replayed=False,
        three_patch_peak_qubits_upper=2871, three_patch_return_ns=9820440,
        three_patch_output_records=19710, actual_entry_state_proved=True,
        active_source_loop_identification_proved=True,
        combined_machine_admission_proved=True,
        supply_capacities_are_theorem_parameters=True,
        fixed_primitive_latencies=True,
        refined_service_profile=dict(gates=12, factories=0, decoders=0,
            classical_bits_per_us=12, routing_qubits_per_us=12, ancilla_qubits_per_us=20),
        authored_snapshot_profiles_still_conservative=True,
        actual_prefix_routing_work=114696000,
        actual_prefix_fixed_routing_lower_ns=9558000,
        whole_readout_resource_proved=False)
    report['connected_maintenance_theorems'] = dict(
        scope='saved zero syndrome frame; two exact source maintenance components',
        source_operations=493830, resident_data_qubits=2187,
        retained_surgery_ancillas=55, peak_qubits_upper=2871,
        completion_upper_ns=29141640, output_records=59022,
        routing_work=342144000, fixed_routing_lower_ns=28512000,
        actual_returned_states_composed=True, caller_records_preserved=True,
        maintenance_records_decoded=True, capacity_parameters_reusable=True,
        sufficient_profile=dict(gates=12, factories=0, decoders=1,
            classical_bits_per_us=182, routing_qubits_per_us=12, ancilla_qubits_per_us=20),
        whole_readout_witness_reconstructed=False, final_decode_release_proved=False)
    report['closed_first_frame_theorems'] = dict(
        scope='saved zero syndrome frame; enclosing caller transport remains open',
        source_operations=493835, resident_data_qubits=2187,
        peak_qubits_upper=2871, qubits_lower=2187, completion_upper_ns=29268715,
        routing_work=342144000, fixed_routing_lower_ns=28512000,
        exact_final_source_instructions=5, all_temporary_ancillas_released=True,
        all_syndrome_records_decoded=True, actual_returned_states_composed=True,
        sufficient_profile=dict(gates=12, factories=0, decoders=1,
            classical_bits_per_us=192, routing_qubits_per_us=12, ancilla_qubits_per_us=20),
        capacities_parameterized=True, primitive_latencies_fixed=True,
        whole_readout_witness_reconstructed=False)
    print('Checking retained caller allocations and historical peak in the independent VM.', flush=True)
    report['caller_frame_controls'] = caller_frame_checks()
    print('Checking maintenance batches, pending caller syndrome, and decoder capacity boundaries.',
          flush=True)
    report['maintenance_controls'] = maintenance_checks()
    print('Checking the verbatim compiled maintenance loop in different caller scopes.', flush=True)
    report['maintenance_source_controls'] = maintenance_source_checks()
    print('Checking actual preparation, live-output readiness and machine boundaries.', flush=True)
    report['preparation_source_controls'] = preparation_checks()
    print('Checking actual surgery prefix, relocated inputs, bandwidth and latency boundaries.',
          flush=True)
    report['surgery_source_controls'] = surgery_source_checks()
    print('Checking the actual preparation/surgery-to-extraction handoff and resident capacity.',
          flush=True)
    report['active_handoff_controls'] = active_handoff_checks()
    print('Checking refined opaque contracts, changed capacities and stale lower bounds.', flush=True)
    report['capacity_reuse_controls'] = capacity_reuse_checks()
    print('Checking connected active extraction and both other-patch maintenance calls.', flush=True)
    report['maintenance_chain_controls'] = maintenance_chain_checks()
    print('Checking the actual source finalization, closed records, releases and input bandwidth.',
          flush=True)
    report['finalization_controls'] = finalization_checks()
    print('Checking the complete default readout witness in the independent VM.', flush=True)
    observation = execute(parse_source(HERE / 'readout.sysprog'), max_ops=2000000)
    assert (observation['operations'], observation['peak_qubits'], observation['final_time_ns'],
            observation['reserved_until_ns']) == (1481505, 2871, 107127345, 116787945)
    report['vm'] = {key: observation[key] for key in [
        'operations', 'peak_qubits', 'final_time_ns', 'reserved_until_ns']}
    print('VM passed; independently importing source-link proofs.', flush=True)
    report['clean_check_invocations'] = inputs.independent_import(
        ROOT / 'compiler/_scratch/resource-review/GE2021ReadoutSourceImport.lean')
    after = inputs.snapshot()
    assert before == after, 'proof inputs changed during audit'
    report['watched_sha256'] = after
    (HERE / 'SOURCE_LINK_AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in [
        'status', 'scope', 'full_readout_resource_proved', 'vm', 'clean_check_invocations']}, indent=2))


if __name__ == '__main__':
    main()
