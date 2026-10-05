"""Source-backed code/scale gate. A resource number alone is not a paper audit."""
from pathlib import Path
import hashlib
import json
import re

from scripts.vm_audits.audit_paper_architectures import code_inventory, source_references
from scripts.program_sources import is_stage_folder, read_program_bytes

ROOT = Path(__file__).resolve().parents[1]
PROFILES = ROOT / 'FormalRV/Audit/Resource/PaperInputs/profiles.json'


def profiles():
    return {p['id']: p for p in json.loads(PROFILES.read_text(encoding='utf-8'))['profiles']}


def inspect(profile_id, qec_path, sysprog_path, receipt_path=None):
    profile = profiles()[profile_id]
    paper_path = ROOT / profile['source']
    paper = paper_path.read_text(encoding='utf-8')
    anchors = source_references(profile, paper)
    qec_path, sysprog_path = Path(qec_path), Path(sysprog_path)
    missing = [str(p) for p in [qec_path, sysprog_path] if not (p.is_file() or is_stage_folder(p))]
    qec = read_program_bytes(qec_path).decode('utf-8-sig').replace('\r\n', '\n') if str(qec_path) not in missing else ''
    text = read_program_bytes(sysprog_path).decode('utf-8-sig').replace('\r\n', '\n') if str(sysprog_path) not in missing else ''
    codes = code_inventory(qec)
    errors = ['Missing paper-faithful artifact: ' + name for name in missing]
    required = []
    for code in profile['codes']:
        if not all(k in code for k in ('n', 'k')):
            errors.append(f"{code['role']}: explicit {code['name']} implementation/packing provenance is missing")
            required.append(code)
            continue
        distance = code.get('distance', code.get('distance_upper_bound'))
        wanted = [code['n'], code['k'], distance]
        matches = [c for c in codes if re.sub(r'\s', '', c['parameters']) == ','.join(map(str, wanted))
                   and c['name'] == code['name']]
        required.append(dict(**code, matching_declaration=bool(matches)))
        if not matches:
            errors.append(f"{code['role']}: requires {code['name']} [[{','.join(map(str, wanted))}]]")
    if not profile['codes']:
        errors.append('The paper gives a rate/distance model but no concrete code blocks; an explicit realization is required')
    witness = {}
    for line in text.splitlines():
        if line.startswith('witness '):
            for key, value in re.findall(r'(\w+)\s*=\s*(\d+)', line):
                witness[key] = int(value)
    expected = dict(profile.get('algorithm_parameters', {}))
    # Deviation offset is an estimator setting, not a SysProg scalar. Its derived
    # padding and the full witness are recorded by the source-backed scale audit.
    expected.pop('deviation_offset', None)
    if profile['paper'] == 'GidneyEkera2021':
        from scripts.vm_audits.audit_resource_paper_scale import ge2021_scale
        scale = ge2021_scale()
        expected.update({k: scale[k] for k in ('cm', 'pieceLen', 'numMults')})
        eh_m = scale['bits'] // 2 - 1
        eh_l = (scale['exponent_bits'] - eh_m) // 2
        # The estimator's delta = m-l controls the exponent length. It is not
        # the program's ehD (an algorithm-instance value used in ehRootEq).
        # Resource scale constrains m/l, but cannot infer that semantic input.
        expected.update(ehM=eh_m, ehL=eh_l)
    if profile['paper'] == 'CainXu2026':
        expected.update(bits=2048)
    mismatch = {k: {'required': value, 'observed': witness.get(k)} for k, value in expected.items()
                if witness.get(k) != value}
    for key, pair in mismatch.items():
        errors.append(f"workload {key}: requires {pair['required']}, observed {pair['observed']}")
    if profile['paper'] == 'GidneyEkera2021' and witness.get('N', 0).bit_length() != 2048:
        errors.append('Full RSA-2048 workload requires a 2048-bit modulus N, not a small illustrative modulus')
    # A matching header cannot bind the physical text to that QEC input. This is
    # a build-provenance requirement, not a compiler correctness theorem.
    if receipt_path is None:
        errors.append('Missing full-program compilation receipt linking this QEC, SysProg and compiler executable')
    else:
        receipt = json.loads(Path(receipt_path).read_text(encoding='utf-8'))
        for field, path in [('qec_sha256', qec_path), ('sysprog_sha256', sysprog_path)]:
            if receipt.get(field) != hashlib.sha256(read_program_bytes(path)).hexdigest():
                errors.append(f'Compilation receipt does not match {field}')
        compiler = Path(receipt.get('compiler_executable', ''))
        if not compiler.is_file() or receipt.get('compiler_sha256') != hashlib.sha256(compiler.read_bytes()).hexdigest():
            errors.append('Compilation receipt does not bind an available compiler executable')
        if receipt.get('scope') != 'full_program':
            errors.append('Compilation receipt is not for the complete program')
    ready = not errors
    return dict(status='INPUTS_MATCH' if ready else 'NOT_READY', input_requirements_satisfied=ready,
                paper_comparison_allowed=False,
                resource_admission_established=False, profile=profile_id,
                paper_source=profile['source'], source_anchors=anchors,
                required_codes=required, observed_codes=codes,
                required_workload=expected, observed_witness=witness,
                workload_mismatches=mismatch, blockers=errors,
                inputs_sha256={str(p): hashlib.sha256(read_program_bytes(p)).hexdigest()
                               for p in [paper_path, qec_path, sysprog_path] if p.is_file() or is_stage_folder(p)})
