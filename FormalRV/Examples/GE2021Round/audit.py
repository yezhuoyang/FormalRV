"""Regenerate the actual d=27 extraction leaf and import its full resource certificate."""
from datetime import datetime, timezone
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCRATCH = ROOT / 'compiler/_scratch/resource-review'
BIN = ROOT / 'compiler/_build_resource_review/default'
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program, read_program_bytes
from scripts.system_resource_audit import ProofInputs, run
from ftq_vm.sysprog import execute, parse_source, VMError


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', action='store_true', help='rebuild stale proof dependencies first')
    args = parser.parse_args()
    manifest = HERE / 'proofs.json'
    logs = json.loads(manifest.read_text(encoding='utf-8'))
    source_manifest = HERE / 'inputs.json'
    source_inputs = json.loads(source_manifest.read_text(encoding='utf-8'))
    if args.build:
        from scripts.system_resource_build import refresh
        refresh(ROOT, logs, source_inputs=source_inputs)
    inputs = ProofInputs(ROOT, source_inputs)
    inputs.bind_text('FormalRV.Examples.GE2021Round.Resource.resource_source_text',
                     HERE / 'round.sysprog')
    inputs.bind_text('FormalRV.Examples.GE2021Round.RepetitionInput.source_text',
                     HERE / 'repetition.sysprog')
    for module, log in logs.items():
        inputs.checked(module, ROOT / log)
    paper = ROOT / 'FormalRV/Audit/Resource/PaperInputs/GE2021/program.qec'
    machine = ROOT / 'FormalRV/Audit/Resource/PaperInputs/components/GE2021Surface27/input.machine'
    readout_path = HERE.parent / 'GE2021Readout/readout.sysprog'
    inputs.watched.update([Path(__file__), manifest, source_manifest,
        ROOT / 'scripts/system_resource_build.py', HERE / 'repetition_fixture.py',
        paper, machine, readout_path,
        ROOT / 'compiler/test/ge2021_round.ml', ROOT / 'compiler/test/dune',
        ROOT / 'compiler/bin/qec_sys.ml', BIN / 'test/ge2021_round.exe', BIN / 'bin/qec_sys.exe'])
    for pattern in ['*.qec', '*.sysprog', '*.machine', '*.sysspec']:
        inputs.watched.update(HERE.glob(pattern))
    inputs.watched.update((ROOT / 'compiler/lib').rglob('*.ml'))
    inputs.watched.update((ROOT / 'ftq_vm').glob('*.py'))
    assert machine.read_bytes() == (HERE / 'round.machine').read_bytes()
    before = inputs.snapshot()
    report = dict(status='PASS', checked_at=datetime.now(timezone.utc).isoformat(),
                  scope='one fixed distance-27 extraction call plus its decoder',
                  complete_paper_resource_certificates=0, proofs=inputs.modules)
    local = parse_source(HERE / 'round.sysprog')
    from FormalRV.Examples.GE2021Round.repetition_fixture import render
    assert render() == read_program(HERE / 'repetition.sysprog').replace('\r\n', '\n')
    repeated = execute(parse_source(HERE / 'repetition.sysprog'))
    assert (repeated['operations'], repeated['peak_qubits'], repeated['final_time_ns']) == (
        164269, 1358, 9666975)
    report['parametric_repetition'] = dict(
        physical_resource_certificate=True, quantified_rounds='every n > 0',
        exact_source_resource_and_ssa=True, whole_call_ownership=True,
        full_vm_source_certificate=True,
        upper_qubits=1358, upper_ns='353800*n + ceil(728000*n/192) + 12000',
        lower_qubits=729, lower_ns='351000*n',
        default_witness=dict(rounds=27, **{key: repeated[key] for key in
            ['operations', 'peak_qubits', 'final_time_ns']}))
    readout = parse_source(readout_path)
    assert local.machine == readout.machine
    def body_shape(nodes):
        # Source line numbers differ; every instruction and nested source node must agree.
        return [(node.text, body_shape(node.children)) for node in nodes]
    report['readout_helper_matches'] = []
    for name in ['surfaceRound', 'surfaceRoundLogicalAncilla']:
        first, second = local.gadgets[name], readout.gadgets[name]
        assert (first.name, first.widths, first.formals, first.span, body_shape(first.body)) == (
            second.name, second.widths, second.formals, second.span, body_shape(second.body))
        report['readout_helper_matches'].append(name)
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        two_rounds = render().replace('witness n=27', 'witness n=2')
        report['repeated_scope_rejections'] = {}
        for name, changed, expected in [
            ('retired_ancilla_name', two_rounds.replace('call surfaceRound(0, 728*i, 728*i)',
                'call surfaceRound(0, 0, 728*i)'), 'SSA_REALLOCATION'),
            ('record_name', two_rounds.replace('call surfaceRound(0, 728*i, 728*i)',
                'call surfaceRound(0, 728*i, 0)'), 'RECORD_OVERWRITE'),
            ('one_ns_call_overlap', two_rounds.replace('every 353800 ns:',
                'every 353799 ns:'), 'CALL_OWNERSHIP'),
        ]:
            path = folder / (name + '.sysprog')
            path.write_text(changed, encoding='utf-8')
            try:
                execute(parse_source(path))
            except VMError as error:
                assert error.info['code'] == expected, error.info
                report['repeated_scope_rejections'][name] = error.info
            else:
                raise AssertionError('invalid repeated scope admitted: ' + name)
        one_round = render().replace('witness n=27', 'witness n=1')
        report['source_contract_rejections'] = {}
        for name, changed, expected in [
            ('short_ancilla_width', one_round.replace(
                'program[data: 729, ancilla: 728*n,',
                'program[data: 729, ancilla: 728*n-1,'), 'REGISTER_BOUNDS'),
            ('short_syndrome_width', one_round.replace(
                'program[data: 729, ancilla: 728*n, c: 728*n, syndrome: 728*n]:',
                'program[data: 729, ancilla: 728*n, c: 728*n, syndrome: 728*n-1]:'),
                'REGISTER_BOUNDS'),
            ('short_call_span', one_round.replace('spans 353800 ns:',
                'spans 353799 ns:', 1), 'CALL_SPAN'),
        ]:
            assert changed != one_round, name
            path = folder / (name + '.sysprog')
            path.write_text(changed, encoding='utf-8')
            try:
                execute(parse_source(path))
            except VMError as error:
                assert error.info['code'] == expected, error.info
                report['source_contract_rejections'][name] = error.info
            else:
                raise AssertionError('invalid source contract admitted: ' + name)
        report['sized_decoder_rejections'] = {}
        transfer_marker = 'input_ns=(728000*n + 191)/192 ns'
        for name, changed, expected in [
            ('bandwidth_191', one_round.replace('classical_data_bandwidth: 192 bits/us',
                'classical_data_bandwidth: 191 bits/us', 1), 'SERVICE_CAPACITY'),
            ('one_ns_short', one_round.replace(transfer_marker,
                'input_ns=((728000*n + 191)/192 - 1) ns'), 'SERVICE_CAPACITY'),
            ('no_decoder_slot', one_round.replace('decoders: 12 total',
                'decoders: 0 total', 1), 'SERVICE_CAPACITY'),
            ('zero_rounds', one_round.replace('witness n=1', 'witness n=0'), 'DECODE_INPUT_TIME'),
        ]:
            path = folder / (name + '.sysprog')
            path.write_text(changed, encoding='utf-8')
            try:
                execute(parse_source(path))
            except VMError as error:
                assert error.info['code'] == expected, error.info
                report['sized_decoder_rejections'][name] = error.info
            else:
                raise AssertionError('invalid sized decoder admitted: ' + name)
        slower = one_round.replace('classical_data_bandwidth: 192 bits/us',
            'classical_data_bandwidth: 96 bits/us', 1).replace(
            '(728000*n + 191)/192', '(728000*n + 95)/96').replace(
            '(728000*n+191)/192', '(728000*n+95)/96')
        path = folder / 'classical_96.sysprog'
        path.write_text(slower, encoding='utf-8')
        observation = execute(parse_source(path))
        assert (observation['operations'], observation['peak_qubits'],
                observation['final_time_ns']) == (6085, 1358, 373384)
        report['sized_decoder_bandwidth_96'] = {key: observation[key]
            for key in ['operations', 'peak_qubits', 'final_time_ns']}
        report['source_generator'] = run(ROOT, [BIN / 'test/ge2021_round.exe', paper, machine, folder]).strip()
        for suffix in ['.qec', '.machine', '.sysspec']:
            assert (folder / ('round' + suffix)).read_bytes() == read_program_bytes(HERE / ('round' + suffix))
        run(ROOT, [BIN / 'bin/qec_sys.exe', folder / 'round.qec', '--machine', folder / 'round.machine',
            '--system-spec', folder / 'round.sysspec', '-o', folder / 'round.sysprog'])
        assert (folder / 'round.sysprog').read_bytes() == read_program_bytes(HERE / 'round.sysprog')
        report['vm'] = execute(parse_source(folder / 'round.sysprog'))
        report['vm']['path'] = str((HERE / 'round.sysprog').relative_to(ROOT))
        assert (report['vm']['operations'], report['vm']['peak_qubits'],
                report['vm']['final_time_ns']) == (6085, 1358, 365800)
        source = read_program(HERE / 'round.sysprog').replace('\r\n', '\n')
        report['capacity_rejections'] = {}
        for key, old, new, unit in [
            ('qubits', 20000000, 1357, 'total'), ('decoders', 12, 0, 'total'),
            ('classical_data_bandwidth', 192, 60, 'bits/us'),
            ('qubit_routing_bandwidth', 12, 11, 'qubits/us'),
            ('ancilla_bandwidth', 20, 17, 'qubits/us'),
            ('max_parallel_gates', 96, 11, 'total'),
        ]:
            marker = f'{key}: {old} {unit}'
            assert marker in source
            path = folder / (key + '.sysprog')
            path.write_text(source.replace(marker, f'{key}: {new} {unit}', 1), encoding='utf-8')
            try:
                execute(parse_source(path))
            except VMError as error:
                report['capacity_rejections'][key] = error.info
            else:
                raise AssertionError('insufficient capacity accepted: ' + key)
        # Recompile the same QEC, so both the explicit machine and generated timing header
        # change together. The leaf does not decode; only the caller's single decoder changes.
        report['decoder_latency_sensitivity'] = {}
        baseline_machine = (HERE / 'round.machine').read_text(encoding='utf-8')
        marker = 'decoder_latency_ns: 12000 ns'
        assert marker in baseline_machine
        for latency in [6000, 24000]:
            machine_path = folder / f'decoder_{latency}.machine'
            machine_path.write_text(baseline_machine.replace(marker,
                f'decoder_latency_ns: {latency} ns', 1), encoding='utf-8')
            path = folder / f'decoder_{latency}.sysprog'
            run(ROOT, [BIN / 'bin/qec_sys.exe', folder / 'round.qec', '--machine', machine_path,
                '--system-spec', folder / 'round.sysspec', '-o', path])
            observation = execute(parse_source(path))
            assert (observation['operations'], observation['peak_qubits'],
                    observation['final_time_ns']) == (6085, 1358, 353800 + latency)
            report['decoder_latency_sensitivity'][str(latency)] = {
                key: observation[key] for key in ['operations', 'peak_qubits', 'final_time_ns']}
        report['relocated_calls'] = []
        body = ('program[data: 729, ancilla: 728, c: 728, syndrome: 728]:\n'
                '  @0 ns  call surfaceRound(0, 0, 0)\n'
                '  @353800 ns  syndrome[0:727] -> decode_syndrome  rounds=1')
        budget = ('qubits_min: 729 total, qubits: 1457 total, '
                  'runtime_min: 351000 ns, runtime: 400000 ns')
        assert source.count(body) == source.count(budget) == 1
        # Preserve the source loop and call interface. This VM check is independent of the
        # all-count Lean execution proof; it does not turn that partial interface into a
        # complete source/resource certificate for the repeated program.
        report['repeated_open_calls'] = []
        for count in [1, 2, 27]:
            bits = 728 * count
            transfer = (1000 * bits + 191) // 192
            finish = 353800 * count + transfer + 12000
            repeated_body = (
                f'program[data: 729, ancilla: {bits}, c: {bits}, syndrome: {bits}]:\n'
                f'  for 0 <= i < {count} every 353800 ns:\n'
                '    @0 ns  call surfaceRound(0, 728*i, 728*i)\n'
                f'  @{353800 * count} ns  syndrome[0:{bits - 1}] -> decode_syndrome  '
                f'rounds={count}  input_ns={transfer} ns')
            repeated_budget = (f'qubits_min: 729 total, qubits: 1457 total, '
                f'runtime_min: {351000 * count} ns, runtime: {finish} ns')
            path = folder / f'repeated_{count}.sysprog'
            path.write_text(source.replace(body, repeated_body).replace(budget, repeated_budget),
                            encoding='utf-8')
            observation = execute(parse_source(path))
            assert (observation['operations'], observation['peak_qubits'],
                    observation['final_time_ns']) == (6084 * count + 1, 1358, finish)
            report['repeated_open_calls'].append(dict(rounds=count, decoder_bits=bits,
                input_ns=transfer, **{key: observation[key]
                    for key in ['operations', 'peak_qubits', 'final_time_ns']}))
        for data_base, ancilla_base, record_base, entry in [
                (0, 1000000, 700000, 42), (100, 5000, 7000, 900)]:
            target_body = (f'program[data: {data_base + 729}, ancilla: {ancilla_base + 728}, '
                f'c: 728, syndrome: {record_base + 728}]:\n'
                f'  @{entry} ns  call surfaceRound({data_base}, {ancilla_base}, {record_base})\n'
                f'  @{entry + 353800} ns  syndrome[{record_base}:{record_base + 727}] '
                '-> decode_syndrome  rounds=1')
            target_budget = (f'qubits_min: {data_base + 729} total, '
                f'qubits: {data_base + 1457} total, runtime_min: 351000 ns, '
                f'runtime: {400000 + entry} ns')
            target = folder / f'relocated_{entry}.sysprog'
            target.write_text(source.replace(body, target_body).replace(budget, target_budget),
                              encoding='utf-8')
            observation = execute(parse_source(target))
            # Extra resident data below data_base stays allocated in the enclosing program;
            # virtual ancilla/record addresses never add physical qubits by themselves.
            assert (observation['operations'], observation['peak_qubits'],
                    observation['final_time_ns']) == (6085, 1358 + data_base, 365800 + entry)
            report['relocated_calls'].append(dict(data_base=data_base, ancilla_base=ancilla_base,
                record_base=record_base, entry_ns=entry,
                **{key: observation[key] for key in ['operations', 'peak_qubits', 'final_time_ns']}))
    report['bounds'] = dict(upper_qubits=1358, upper_ns=365800,
        authored_upper_qubits=1457, authored_upper_ns=400000,
        lower_qubits=729, lower_ns=351000,
        lower_scope='every admitted retiming and reordering of the same fixed instructions')
    # The final certificate traverses all its dependencies when collecting axioms. Rechecking
    # each intermediate proof independently would repeat that walk for every saved phase.
    # SSA and authored lower bounds are separate interfaces, so retain them explicitly here.
    report['independent_roots'] = ['FormalRV.Examples.GE2021Round.Resource.' + name for name in [
        'vm_certificate', 'upper', 'lower', 'source_ssa', 'realized', 'all_services',
        'within_five_percent', 'written_bounds', 'final_input_bound']]
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.LeafReuse.' + name for name in [
        'localProof', 'services', 'services_operations', 'peak', 'borrowed_count',
        'private_qubits', 'returns', 'service_profile']]
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.LeafExecution.' + name
        for name in ['saved', 'ready', 'pending']]
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.Repetition.' + name
        for name in ['all_counts', 'record_count']]
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.RepetitionDecode.all_counts']
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.RepetitionResource.' + name
        for name in ['certified', 'lower_every_machine', 'lower', 'realized']]
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.RepetitionBounds.' + name
        for name in ['written_budget', 'authored_upper', 'twenty_seven_bounds']]
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.RepetitionInput.' + name
        for name in ['machine_bound', 'fixed_machine', 'written_bounds', 'loop_preserved',
                     'unchanged_extraction']]
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.RepetitionSource.' + name
        for name in ['source', 'executable', 'normalized', 'operation_count', 'parsed_witness']]
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.RepetitionOwnership.' + name
        for name in ['certificate', 'whole_call_exclusion']]
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.RepetitionParsedResources.' + name
        for name in ['source_and_bounds', 'lower_every_machine', 'lower', 'machine_bound']]
    report['independent_roots'] += ['FormalRV.Examples.GE2021Round.RepetitionCertificate.' + name
        for name in ['certificate', 'parsed', 'same_source', 'reserved_peak', 'authored_qubits',
                     'authored_time',
                     'all_services', 'all_returns', 'every_schedule', 'lower_domain_nonempty',
                     'global_ssa']]
    report['independent_roots'] += [
        'FormalRV.Examples.GE2021Round.RepetitionAdmission.no_private_returns',
        'FormalRV.QParamSpecSys.ClosedCallerPrimitiveSuffix.certificate']
    report['clean_check_invocations'] = inputs.independent_import(
        SCRATCH / 'GE2021RoundImport.lean', report['independent_roots'])
    after = inputs.snapshot()
    assert before == after, 'proof inputs changed during audit'
    report['watched_sha256'] = after
    (HERE / 'AUDIT.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({key: report[key] for key in ['status', 'scope', 'bounds',
        'repeated_open_calls', 'parametric_repetition', 'clean_check_invocations',
        'complete_paper_resource_certificates']}, indent=2))


if __name__ == '__main__':
    main()
