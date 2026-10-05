"""Replace only stale paper extraction templates with current, locally certified R2 output.

Check the declared source code and primitive timings, preserve all other body bytes, and
record the next strict admission refusal. This is not a full recompilation or paper proof.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.vm_audits.audit_system_paper_inputs import PAPERS
from ftq_vm.sysprog import parse_source, VMError
from scripts.program_sources import is_stage_folder, plan, read_program_bytes, stage_stem, write_program

NAMES = ('surfaceRound', 'surfaceRoundLogicalAncilla')
BEGIN = b'# BEGIN CURRENT EXTRACTION CONTRACTS\n'
END = b'# END CURRENT EXTRACTION CONTRACTS\n'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def block(data, keyword, name):
    pattern = rb'(?m)^' + keyword.encode() + b' ' + name.encode() + rb'(?=[:\[])'
    starts = list(re.finditer(pattern, data))
    if len(starts) != 1:
        raise ValueError(f'expected exactly one {keyword} {name}')
    start = starts[0].start()
    tail = re.search(rb'\n(?=[^ \r\n])', data[start:])
    end = len(data) if tail is None else start + tail.end()
    return start, end, data[start:end].rstrip(b'\r\n') + b'\n\n'


def source_code(data):
    match = re.search(rb'(?m)^  Surface \[\[9,1,3\]\]:\r?\n((?:    [^\n]*\n)+)', data)
    if not match:
        raise ValueError('missing exact Surface [[9,1,3]] declaration')
    return b'\n'.join(line.strip() for line in match[0].splitlines())


def outside_helpers(data):
    if BEGIN in data:
        a, rest = data.split(BEGIN, 1)
        _, b = rest.split(END, 1)
        data = a + b
    for name in NAMES:
        start, end, _ = block(data, 'gadget', name)
        data = data[:start] + data[end:]
    return data


def repair(path, reference, source, write):
    before = read_program_bytes(path)
    spec_path = path.with_suffix('.sysspec')
    spec_before = spec_path.read_bytes()
    qec_before = read_program_bytes(path.with_suffix('.qec'))
    if source_code(qec_before) != source_code(source):
        raise ValueError(f'{path}: source stabilizers or logical operators differ')
    holds = lambda data: re.search(rb'(?m)^# holds ([^\r\n]*)', data)[1]
    if holds(before) != holds(reference):
        raise ValueError(f'{path}: primitive timing mismatch requires recompilation')
    contracts = b''.join(block(reference, 'spec', name)[2] for name in NAMES)
    candidate = before
    if BEGIN in candidate:
        left, rest = candidate.split(BEGIN, 1)
        _, right = rest.split(END, 1)
        candidate = left + right
    for name in NAMES:
        start, end, _ = block(candidate, 'gadget', name)
        candidate = candidate[:start] + block(reference, 'gadget', name)[2] + candidate[end:]
    first, _, _ = block(candidate, 'gadget', NAMES[0])
    candidate = candidate[:first] + BEGIN + contracts + END + candidate[first:]
    assert outside_helpers(before) == outside_helpers(candidate), 'unrelated body changed'
    spec_after = spec_before
    if BEGIN in spec_after:
        left, rest = spec_after.split(BEGIN, 1)
        _, right = rest.split(END, 1)
        spec_after = left + right
    spec_after += BEGIN + contracts + END
    with tempfile.TemporaryDirectory(prefix='paper_helper_repair_') as directory:
        temporary = Path(directory) / path.name
        temporary.write_bytes(candidate)
        try:
            parse_source(temporary)
            refusal = None
        except VMError as error:
            if error.info['code'] not in ('MISSING_SPEC', 'WITNESS'):
                raise
            refusal = error.info
    if write:
        if read_program_bytes(path) != before or spec_path.read_bytes() != spec_before or \
                read_program_bytes(path.with_suffix('.qec')) != qec_before:
            raise ValueError(f'{path}: concurrent input change')
        if is_stage_folder(path):
            plan(candidate.decode('utf-8'), stage_stem(path))  # refuse before the .sysspec is written
        spec_path.write_bytes(spec_after)
        write_program(path, candidate.decode('utf-8'), newline='')
    return dict(path=str(path.relative_to(ROOT)), before_sha256=digest(before),
                after_sha256=digest(candidate), source_sha256=digest(qec_before),
                unchanged_body_sha256=digest(outside_helpers(before)),
                helper_sha256={name: digest(block(reference, 'gadget', name)[2]) for name in NAMES},
                next_refusal=refusal, fully_recompiled=False, paper_resources_proven=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    base = ROOT / 'FormalRV/Examples/PaperExtraction/one'
    reference = read_program_bytes(base.with_suffix('.sysprog'))
    source = read_program_bytes(base.with_suffix('.qec'))
    report = dict(scope='locally certified helpers only; complete paper admission still required',
                  written=args.write,
                  inputs=[repair(ROOT / path, reference, source, args.write) for path in PAPERS])
    args.output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(report, indent=2))
