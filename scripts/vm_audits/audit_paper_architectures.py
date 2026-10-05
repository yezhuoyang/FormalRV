"""Compare paper architecture requirements with actual QEC/SysProg inputs.

This is source provenance and readiness checking, not compilation or a resource proof.
It reuses the independent text VM's strict parser. No missing service capacity or code
implementation is replaced with a surface-code default.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.vm_audits.audit_system_paper_inputs import inspect
from scripts.vm_audits.paper_factory_reference import ge2021_factory

PROFILES = ROOT / 'FormalRV/Audit/Resource/PaperInputs/profiles.json'


def snapshot(relative):
    if not (ROOT / relative).is_file():
        return '', {'path': relative, 'status': 'MISSING_ARTIFACT', 'sha256': None, 'bytes': 0}
    data = (ROOT / relative).read_bytes()
    return data.decode('utf-8-sig'), {
        'path': relative, 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}


def source_references(profile, text):
    refs = []
    for anchor in profile['anchors']:
        position = text.find(anchor)
        if position < 0:
            raise ValueError(f"{profile['id']}: Library source anchor missing: {anchor!r}")
        refs.append({'line': text.count('\n', 0, position) + 1, 'anchor': anchor})
    return refs


def code_inventory(text):
    # Inventory only: unknown distances and family names stay textual.
    return [{'name': match[1], 'parameters': match[2].strip(),
             'line': text.count('\n', 0, match.start()) + 1}
            for match in re.finditer(r'(?m)^\s*([\w]+)\s+\[\[([^\]\n]+)\]\]', text)]


def observe(profile):
    paper, provenance = snapshot(profile['source'])
    provenance['references'] = source_references(profile, paper)
    qec, legacy = snapshot(profile['legacy_qec'])
    legacy['codes'] = code_inventory(qec)
    candidates = []
    for path in profile['qec_candidates']:
        text, item = snapshot(path)
        item['codes'] = code_inventory(text)
        item['complete_semantics_checked'] = False
        candidates.append(item)
    sys_text, sys_snapshot = snapshot(profile['legacy_sysprog'])
    vm = inspect(ROOT / profile['legacy_sysprog'])
    # Use the inspected bytes' digest, so concurrent changes never become an asserted match.
    if vm['sha256'] != sys_snapshot['sha256']:
        raise ValueError(f"{profile['id']}: SysProg changed during audit; rerun")
    machine = re.search(r'(?m)^machine\s*\{([^}]*)\}', sys_text)
    observed_fields = {}
    if machine:
        for entry in machine[1].split(','):
            key, value = entry.split(':', 1)
            observed_fields[key.strip()] = value.strip()
    mismatches = list(profile['blockers'])
    if legacy.get('status') == 'MISSING_ARTIFACT' or sys_snapshot.get('status') == 'MISSING_ARTIFACT':
        mismatches.append('Obsolete physical surrogate removed; complete paper-faithful compilation is not available.')
    expected_qubits = f"{profile['physical_qubit_target']['value']} total"
    if observed_fields.get('qubits') != expected_qubits:
        mismatches.append(f"Snapshot qubits={observed_fields.get('qubits')}; "
                          f"selected paper target={expected_qubits}")
    if 'factories' in profile:
        expected = f"{profile['factories']} total"
        if observed_fields.get('factories') != expected:
            mismatches.append(f"Snapshot factories={observed_fields.get('factories')}; "
                              f"paper factory count={expected}")
    result = {'id': profile['id'], 'status': 'NOT_READY', 'paper_source': provenance,
            'architecture': profile['architecture'], 'required_codes': profile['codes'],
            'legacy_qec': legacy, 'qec_candidates': candidates,
            'legacy_machine': observed_fields, 'sysprog': vm,
            'blockers': mismatches, 'compiled_from_selected_qec': False,
            'resource_proven': False}
    if profile['id'] == 'gidneyekera2021_rsa2048':
        result['factory_reference'] = ge2021_factory()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    catalog = json.loads(PROFILES.read_text(encoding='utf-8'))
    result = {'scope': catalog['scope'], 'status': 'NOT_READY',
              'unresolved_machine_inputs': catalog['unresolved_machine_inputs'],
              'policy': catalog['policy'], 'profiles': [observe(p) for p in catalog['profiles']]}
    rendered = json.dumps(result, indent=2, ensure_ascii=False) + '\n'
    if args.output:
        args.output.write_text(rendered, encoding='utf-8')
    print(rendered, end='')
    return 1


if __name__ == '__main__':
    sys.exit(main())
