"""Reproduce the fast OCaml audit without expanding paper loops or running Lean."""
from pathlib import Path
import argparse
from datetime import datetime, timezone
import hashlib
import json

from ftq_vm.symbolic import build, run
from ftq_vm.paper_inputs import inspect, profiles

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'FormalRV/Examples/SystemSymbolic/OCAML_AUDIT.json'
INPUTS = [
    'FormalRV/Examples/SystemSymbolic/trillion_nested.sysprog',
    'FormalRV/Examples/GE2021Readout/readout.sysprog',
    'FormalRV/Examples/GE2021Masked/contracted.sysprog',
]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=DEST)
    args = parser.parse_args(argv)
    exe = build()
    reports = [run(ROOT / name, exe, validate_resources=True)[0] for name in INPUTS]
    # Bind comparison to the existing full independent Python VM audit rather
    # than comparing a saved value from an unrelated source revision.
    reference_path = ROOT / 'FormalRV/Examples/GE2021Masked/CONTRACTED_VM_AUDIT.json'
    reference = json.loads(reference_path.read_text(encoding='utf-8'))
    observed = reports[2]
    saved = reference['vm']
    agreement = dict(
        same_source=observed.get('source_sha256') == saved['source_sha256'],
        same_peak=observed.get('peak_qubits_upper_bound') == saved['peak_qubits'],
        same_horizon=observed.get('runtime_upper_bound_ns') == saved['reserved_until_ns'],
        same_instruction_count=observed.get('dynamic_instruction_count') == saved['operations'],
        same_call_count=observed.get('dynamic_call_count') == sum(saved['dynamic_calls'].values()),
    )
    result = dict(
        status='PARTIAL',
        generated_at=datetime.now(timezone.utc).isoformat(),
        scope='Resource admission through allocation/service summaries; not a paper resource theorem.',
        reports=reports,
        paper_input_checks=[inspect(p['id'], ROOT / p['legacy_qec'], ROOT / p['legacy_sysprog'])
                            for p in profiles().values()],
        evaluator_sources_sha256={str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
                                  for path in [ROOT / 'ftq_vm/ocaml/resource_vm.ml', ROOT / 'ftq_vm/symbolic.py']},
        independent_masked_reference=str(reference_path.relative_to(ROOT)),
        independent_masked_reference_sha256=hashlib.sha256(reference_path.read_bytes()).hexdigest(),
        independent_masked_agreement=agreement,
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    for report in reports:
        name = Path(report['source']).parent.name
        if report['status'] == 'RESOURCE_VALIDATED':
            print(f"{name}: RESOURCE_VALIDATED, {report['peak_qubits_upper_bound']:,} qubits, "
                  f"{report['runtime_upper_bound_ns']:,} ns, "
                  f"{report['evaluator_wall_seconds']:.3f} seconds")
        else:
            print(f"{name}: {report['code']} at line {report['line']}: {report['message']}")
    print(f'Report: {args.output}')
    # This is a report generator: three paper errors remain explicit in JSON.
    return 0 if all(agreement.values()) else 2


if __name__ == '__main__':
    raise SystemExit(main())
