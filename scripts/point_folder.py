"""A compiled machine point as one complete folder: install it, verify it, recover an interrupted install.

A point is one machine input and one execution input, the listing compiled for them, the compiler's report
and the independent VM's verdict.  Two forms (docs/design/PROGRAM_STAGE_FOLDERS.md, "Machine points"):

  sensitivity point   <paper>/Resource/Sensitivity/<point>/
      NAME.machine          the machine input of this point
      inputs.ref.json       {"path": <execution inputs, from the repository root>, "md5": ...}
      NAME.<ext>/           the stage folder in the machine layout; its member NAME.machine is byte-equal
                            to the file above
      compile.report.json   the compiler's report; {"status": "REFUSED", "message": ..., "md5": {machine,
                            point}} for a refused compile, and then the folder has no stage folder and no
                            vm.json
      vm.json               the VM's standard output (paths in it made relative at install)

  paper point         <paper>/Resource/Reports/PaperPoint/
      machine.ref.json, inputs.ref.json, listing.ref.json   {"path", "md5"}: the authored machine input, the
                            execution inputs, and the stage folder at the paper root
      compile.report.json, vm.json                          as above

WHAT THE CHECKS PROVE.  Three levels, from weakest to strongest:

  1. Folder consistency (`check_point`, also run by scripts/check_audit_layout.py), computed by this tool
     from the files, never read from a JSON:
       - the folder holds exactly the entries above; neither it nor its stage folder nor a member is a
         link or junction, and none resolves outside the paper's folder; the stage folder is the split the
         shared rule gives for its own text, in the machine layout, without `#`;
       - the machine member is byte-equal to the machine input; every referenced file has its recorded md5;
       - every spec is the full generated block: a gadget spec holds exactly qubits, runtime,
         service_window and the six services, the program spec exactly qubits and runtime, all literals;
       - a spec names a gadget, the program or a maintenance contract, and a gadget with a spec is
         syntactically called (a chain of `call` statements from the program or from a maintenance
         contract's `round_body`).  Which gadgets are reached is NOT decided here: it is the VM's finding.
  2. Verdict consistency (same function): the stored vm.json carries the provenance block the VM writes
     (PROVENANCE below); its three md5s equal the md5 this tool computes of the joined listing, of the
     machine member and of the execution-inputs file; mode is "default", require_specs is true, bounds_only
     and loc_count_only are false; the VM source hashes equal the sha1 of the VM sources in the tree
     (VM_SOURCES).  For RESOURCE_VALIDATED also: full_resource_validation true, inferred_gadget_specs empty,
     the VM's `machine` echo equal to the machine member field by field, the peak qubits and every service
     reservation within the machine member's values, and a gadget has a spec member exactly when the VM
     checked its contract (the keys of `contracts`; `unreached_gadgets` and the report's `unreached` are the
     rest).  No absolute path is stored.
     This level catches a verdict of another listing, machine, inputs, mode or VM source, and every
     careless edit.  It does NOT prove that a VM produced the file: someone who writes all the fields
     consistently by hand passes it.
  3. `verify --rerun VM_EXE`: the VM is first given a one-off listing holding a random number and must
     answer with that listing's md5 and with the source hashes of the tree (a program that replays a stored
     file fails here); then it is run on the folder (default mode, FORMALRV_* and V44_* variables removed,
     `--json --require-specs --machine M --inputs I`) and its JSON must equal the stored one apart from
     `cpu_seconds` and path strings.  Only this level re-executes anything.  It is as strong as VM_EXE is
     the binary built from the tree's sources: the binary reports its own source hash, the tool cannot
     derive it; the tool prints the sha1 of the binary it ran.

A verdict other than RESOURCE_VALIDATED (`ERROR <code>`, or `REFUSED` for a refused compile) is accepted only
when the caller passes it as the recorded verdict (the index of the points states it).  Nothing is compiled;
without --rerun no VM runs.  The tools never write a verdict.

INSTALLING.  `install-paper` builds the new stage folder and the new point folder beside their targets
(`.NAME.<ext>.installing/NAME.<ext>`, `.PaperPoint.installing`), checks them, writes the marker
`.NAME.<ext>.installing/SWAPPING`, moves the old folders aside (`.NAME.<ext>.replaced`, `.PaperPoint.replaced`)
and the new ones in, checks again, and only then removes the old ones.  A failure before the last check puts
everything back.  A failure while removing the old folders leaves the new ones installed and is reported as
`INSTALLED_WITH_LEFTOVER` (exit 3).  A run that was killed leaves dot-folders; the next `install-paper`, or
`recover`, reads them: without the marker nothing was moved and the staging folders are removed; with the
marker and both new folders in place and passing the check the install is completed (old folders removed);
otherwise the old folders are moved back.  Each action is printed.

exit status: 0 installed / verified / recovered; 1 refused, nothing changed; 3 installed, a leftover remains.

usage: python scripts/point_folder.py install OUT_DIR --name NAME --machine FILE --inputs FILE
                                      --compile-report FILE [--listing STAGE --vm-json FILE] [--accept-refusal]
       python scripts/point_folder.py install-paper OUT_DIR --stage PAPER_ROOT/NAME.<ext> --machine FILE
                                      --inputs FILE --listing STAGE --compile-report FILE --vm-json FILE
                                      [--accept-refusal] [--replace]
       python scripts/point_folder.py verify DIR [--paper] [--recorded VERDICT] [--rerun VM_EXE [--vm-arg ARG]...]
       python scripts/point_folder.py recover OUT_DIR [--stage PAPER_ROOT/NAME.<ext>]
   every command takes --root DIR (default: the repository this script is in) for the paths in *.ref.json
   and for the VM sources
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import secrets
import shutil
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

from program_sources import (MACHINE_SUFFIX, STAGE_EXTENSIONS, blocks, folder_layout, head_kind, is_stage_folder,
                             plan, read_program, stage_stem, write_program)

ROOT = Path(__file__).resolve().parents[1]
REPORT, VERDICT = 'compile.report.json', 'vm.json'
INPUTS_REF, MACHINE_REF, LISTING_REF = 'inputs.ref.json', 'machine.ref.json', 'listing.ref.json'
VALIDATED, REFUSED = 'RESOURCE_VALIDATED', 'REFUSED'
MARKER = 'SWAPPING'
# The block `"provenance"` the VM writes into its own JSON (always under --require-specs, also in a refusal).
# Every field is required; the values a point needs are given here, the three md5s are recomputed.
PROVENANCE = {'mode': 'default', 'require_specs': True, 'bounds_only': False, 'loc_count_only': False}
# --exact-footprints is recorded in provenance but not required: at paper size it ran over 7.5 h and 18 GB without a
# verdict (GE2021, 2026-10-07); a gadget's qubits contract is then checked against the VM's region bound, which is
# never below the per-instance footprint.
PROVENANCE_MD5 = ('listing_md5', 'machine_md5', 'inputs_md5')
# Which VM ran: the sha1 the binary carries of each source file it was built from, against the tree's file.
VM_SOURCES = {'vm_source_sha1': 'ftq_vm/ocaml/resource_vm.ml', 'vm_symsum_sha1': 'ftq_vm/ocaml/symsum.ml'}
SERVICES = ('gates', 'factories', 'decoders', 'classical_data_bandwidth', 'qubit_routing_bandwidth',
            'ancilla_bandwidth')
GADGET_SPEC = ('qubits', 'runtime', 'service_window') + SERVICES      # the generated block, DESIGN_v2 2.1
PROGRAM_SPEC = ('qubits', 'runtime')                                  # DESIGN_v2 2.3
# VM figure -> the machine field that bounds it (`service_reservations` uses the machine's names)
RESERVATIONS = ('max_parallel_gates', 'factories', 'decoders', 'classical_data_bandwidth',
                'qubit_routing_bandwidth', 'ancilla_bandwidth')
SCRIPTS = ('.py', '.pyw', '.bat', '.cmd', '.ps1', '.sh')
ABSOLUTE = re.compile(r'^(?:[A-Za-z]:[\\/]|[\\/])')
JSON_STRING = re.compile(r'"(?:[^"\\]|\\.)*"')
# `call g(...)`, and the VM's inverse form `call uncompute g(...)`; a gadget name is anything up to a blank
# or an opening bracket (the names the shared split rule reads in a `gadget` head)
CALL = re.compile(r"(?<![\w'.])call\s+(?:uncompute\s+)?([^\s(\[:,]+)")
ROUND_BODY = re.compile(r"^[ \t]+round_body\s+([^\s(\[:,]+)", re.M)
FIELD = re.compile(r'^\s*([A-Za-z_]\w*)\s*:\s*(\d+)\s*(\S+)\s*$')
LITERAL = re.compile(r'\d+\s+\S+')
WINDOW = re.compile(r'\d+\s*\.\.\s*\d+\s+ns')


def md5(data: bytes) -> str:
    return hashlib.md5(data).hexdigest()


def sha1(data: bytes) -> str:
    return hashlib.sha1(data).hexdigest()


# ── the listing ───────────────────────────────────────────────────────────────────────────────────────────

def braces(text: str) -> str | None:
    """The contents of the first `{ ... }` of `text`, or None when it does not close."""
    at = text.find('{')
    if at < 0:
        return None
    depth = 0
    for i in range(at, len(text)):
        depth += (text[i] == '{') - (text[i] == '}')
        if depth == 0:
            return text[at + 1:i]
    return None


def top_level_fields(body: str) -> list[str]:
    out, depth, start = [], 0, 0
    for i, c in enumerate(body):
        depth += (c in '([{') - (c in ')]}')
        if c == ',' and depth == 0:
            out.append(body[start:i])
            start = i + 1
    return [f for f in out + [body[start:]] if f.strip()]


def machine_fields(machine_text: str) -> dict[str, tuple[int, str]]:
    """The fields of the `machine { ... }` block that starts `machine_text`: key -> (literal value, unit).
    ValueError when the block is not a list of `key: <natural> <unit>`."""
    body = braces(machine_text.split('\n', 1)[0]) if machine_text.startswith('machine') else None
    if body is None:
        raise ValueError('no one-line `machine { ... }` block at the start')
    found: dict[str, tuple[int, str]] = {}
    for field in top_level_fields(body):
        m = FIELD.match(field)
        if not m or m.group(1) in found:
            raise ValueError(f'machine field {field.strip()!r} is not `key: <natural> <unit>`, or repeats')
        found[m.group(1)] = (int(m.group(2)), m.group(3))
    return found


def machine_identity(machine: bytes) -> object:
    """What makes two machine inputs the same machine: the parsed fields and the remaining text without
    its blanks (so a reordered or re-spaced copy is the same machine); the bytes when it does not parse."""
    try:
        text = machine.decode('utf-8')
        return (tuple(sorted(machine_fields(text).items())), ''.join(text.split('\n', 1)[1:]).split())
    except (ValueError, UnicodeDecodeError):
        return machine


def spec_fields(block: str) -> list[tuple[str, str]] | None:
    """(name, value text) of each field of the `resource { ... }` line of a spec block, in order; None
    without a closed one."""
    m = re.search(r'^[ \t]+resource\s*\{', block, re.M)
    body = braces(block[m.start():]) if m else None
    if body is None:
        return None
    return [tuple(part.strip() for part in f.split(':', 1)) if ':' in f else (f.strip(), '')
            for f in top_level_fields(body)]


def spec_shape_errors(name: str, block: str, wanted: tuple[str, ...] | None) -> list[str]:
    """A spec is the full generated block: exactly the fields `wanted`, each a literal (`wanted` None: any
    closed resource block, for a maintenance contract)."""
    fields = spec_fields(block)
    if fields is None:
        return [f'spec {name} has no closed `resource {{ ... }}` block']
    if wanted is None:
        return []
    names = [n for n, _ in fields]
    errors = []
    if sorted(names) != sorted(wanted):
        missing = [f for f in wanted if f not in names]
        extra = [f for f in names if f not in wanted or names.count(f) > 1]
        errors.append(f'spec {name} is not the generated block: lacks {missing}, has besides {sorted(set(extra))}')
    for field, value in fields:
        if field in wanted and not (WINDOW if field == 'service_window' else LITERAL).fullmatch(value):
            errors.append(f'spec {name}: {field} is {value!r}, not a literal')
    return errors


def listing_facts(text: str, stem: str, ext: str) -> tuple[list[str], dict]:
    """Errors of a listing as a point's listing, and its facts: the gadgets, those with a spec, and those a
    chain of `call` statements reaches.  Everything is computed from the text."""
    errors: list[str] = []
    bs = blocks(text)
    kinds = [head_kind(b) for b in bs]
    gadgets = [n for k, n in kinds if k == 'gadget']
    programs = {n for k, n in kinds if k == 'program' and n} | {'program'}
    try:
        n_machine = len(blocks(plan(text, stem, ext, 'machine')[0][1]))
    except ValueError:
        n_machine = 0
    specs: dict[str, str] = {}
    calls: dict[str, set[str]] = {'<program>': set()}
    for at, (b, (kind, name)) in enumerate(zip(bs, kinds)):
        if kind == 'spec' and at >= n_machine:
            specs[name] = b
            if name.startswith('maintenance'):      # the round call a maintenance contract is measured on
                calls['<program>'] |= set(ROUND_BODY.findall(b))
        elif kind in ('gadget', 'exit'):
            calls.setdefault(name, set()).update(CALL.findall(b))
        elif kind == 'program':
            calls['<program>'] |= set(CALL.findall(b))
    called, todo = set(), ['<program>']
    via: dict[str, str] = {}
    while todo:
        caller = todo.pop()
        for callee in sorted(calls.get(caller, ())):
            if callee not in called:
                called.add(callee)
                via[callee] = caller
                todo.append(callee)

    def chain(g: str) -> str:
        path = [g]
        while path[-1] in via:
            path.append(via[path[-1]])
        return ' <- '.join(path)

    for callee in sorted(called - set(gadgets)):
        errors.append(f'call of {callee}, which is no gadget of the listing ({chain(callee)})')
    for g in gadgets:
        if g in specs and g not in called:
            errors.append(f'spec {g}: no `call` statement reaches the gadget, so no VM run can check the contract')
    if not any(n in specs for n in programs):
        errors.append('the program has no spec')
    for name, block in specs.items():
        if name in gadgets:
            errors += spec_shape_errors(name, block, GADGET_SPEC)
        elif name in programs:
            errors += spec_shape_errors(name, block, PROGRAM_SPEC)
        elif name.startswith('maintenance'):
            errors += spec_shape_errors(name, block, None)
        else:
            errors.append(f'spec {name} names no gadget, no program and no maintenance contract')
    return errors, {'gadgets': gadgets, 'with_spec': sorted(g for g in gadgets if g in specs),
                    'without_spec': sorted(g for g in gadgets if g not in specs),
                    'called': sorted(g for g in gadgets if g in called)}


def is_link(path: Path) -> bool:
    return os.path.islink(path) or getattr(os.path, 'isjunction', lambda _: False)(path)


def paper_folder(path: Path) -> Path | None:
    """The paper's folder of a path below `<paper>/Resource/...` (by the names in the path), else None."""
    parts = Path(os.path.abspath(path)).parts
    for at in range(len(parts) - 1, 0, -1):
        if parts[at] == 'Resource':
            return Path(*parts[:at])
    return None


def containment_errors(paths: list[Path], home: Path | None) -> list[str]:
    """No link or junction among `paths`, and each resolves below `home` (the paper's folder)."""
    errors = []
    real_home = Path(os.path.realpath(home)) if home is not None else None
    for p in paths:
        if is_link(p):
            errors.append(f'{p.name}: is a link or junction; a point holds its own files')
        elif real_home is not None and real_home not in Path(os.path.realpath(p)).parents:
            errors.append(f'{p.name}: resolves outside the paper folder {home.name} ({os.path.realpath(p)})')
    return errors


def stage_facts(stage: Path) -> tuple[list[str], dict]:
    """Errors of a stage folder as a point's listing, and its facts: the joined text's md5, the machine
    member's bytes, and the facts of `listing_facts`."""
    errors: list[str] = []
    try:
        text = read_program(stage)
    except (SystemExit, OSError, UnicodeDecodeError) as e:
        return [f'unreadable stage folder: {e}'], {}
    stem, ext = stage_stem(stage), stage.suffix
    names = [l.strip() for l in (stage / 'sources').read_text(encoding='utf-8').splitlines() if l.strip()]
    facts: dict = {'listing_md5': md5(text.encode('utf-8')), 'machine': None}
    linked = [n for n in names + ['sources'] if is_link(stage / n)]
    if linked:
        errors.append(f'members that are links: {linked[:5]}')
    if '#' in text:
        errors.append('the listing holds a `#`')
    if folder_layout(stage) != 'machine':
        errors.append(f'not in the machine layout: `sources` does not start with {stem}{MACHINE_SUFFIX}')
        return errors, facts
    facts['machine'] = (stage / names[0]).read_bytes()
    try:
        runs = plan(text, stem, ext, 'machine')
    except ValueError as e:
        errors.append(f'the shared split rule refuses the text: {e}')
        return errors, facts
    if [n for n, _ in runs] != names:
        errors.append('`sources` is not the member list of the shared split rule '
                      f'(differs at {next((a for a, b in zip(names, [n for n, _ in runs]) if a != b), "the end")})')
    else:
        moved = [n for n, body in runs if (stage / n).read_bytes() != body.encode('utf-8')]
        if moved:
            errors.append(f'members do not hold the blocks the shared split rule gives them: {moved[:5]}')
    header = dict(runs).get(stem + ext, '')
    absorbed = [n for k, n in map(head_kind, blocks(header)) if k == 'spec']
    if absorbed:
        errors.append(f'specs stand in the header member, not beside their gadgets: {absorbed[:5]}')
    more, listing = listing_facts(text, stem, ext)
    facts.update(listing)
    return errors + more, facts


# ── the JSON files ────────────────────────────────────────────────────────────────────────────────────────

def read_json(path: Path, errors: list[str]) -> dict:
    try:
        value = json.loads(path.read_text(encoding='utf-8'))
    except (OSError, ValueError) as e:
        errors.append(f'{path.name}: not a JSON object ({e})')
        return {}
    if not isinstance(value, dict):
        errors.append(f'{path.name}: not a JSON object')
        return {}
    return value


def referenced(folder: Path, ref_name: str, root: Path, errors: list[str]) -> Path | None:
    """The path a `*.ref.json` names (below `root`), after checking the recorded md5 of a file."""
    ref = read_json(folder / ref_name, errors)
    rel = ref.get('path')
    if not isinstance(rel, str) or not rel or Path(rel).is_absolute() or '..' in Path(rel).parts or '\\' in rel:
        errors.append(f'{ref_name}: "path" must be a /-separated path from the repository root')
        return None
    target = root / rel
    if not target.exists():
        errors.append(f'{ref_name}: {rel} does not exist')
        return None
    if target.is_file() and ref.get('md5') != md5(target.read_bytes()):
        errors.append(f'{ref_name}: md5 of {rel} is {md5(target.read_bytes())}, recorded {ref.get("md5")}')
    return target


def vm_verdict(vm: dict) -> str:
    status = vm.get('status')
    return f'ERROR {vm.get("code")}' if status == 'ERROR' else str(status)


def absolute_strings(value, where: str = '') -> list[str]:
    """Where the JSON value holds a string that is an absolute local path."""
    if isinstance(value, str):
        return [where] if ABSOLUTE.match(value) else []
    if isinstance(value, dict):
        return [w for k, v in value.items() for w in absolute_strings(v, f'{where}.{k}' if where else str(k))]
    if isinstance(value, list):
        return [w for i, v in enumerate(value) for w in absolute_strings(v, f'{where}[{i}]')]
    return []


def without_local_paths(raw: str, source: str) -> str:
    """The VM's JSON text with every string that is an absolute local path replaced by the file's name (the
    top-level `"source"` by `source`, the stage folder's name).  Every other byte is kept."""
    try:
        top_source = json.loads(raw).get('source')
    except (ValueError, AttributeError):
        return raw
    done_source = False

    def replace(m: re.Match) -> str:
        nonlocal done_source
        try:
            value = json.loads(m.group(0))
        except ValueError:
            return m.group(0)
        if not ABSOLUTE.match(value):
            return m.group(0)
        if value == top_source and not done_source:
            done_source = True
            return json.dumps(source)
        return json.dumps(re.split(r'[\\/]', value.rstrip('\\/'))[-1])

    return JSON_STRING.sub(replace, raw)


def comparable(vm: dict) -> dict:
    """A verdict as two runs are compared: without the CPU time and without path strings."""
    def strip(value):
        if isinstance(value, dict):
            return {k: strip(v) for k, v in value.items() if k not in ('path',)}
        if isinstance(value, list):
            return [strip(v) for v in value]
        return value
    return strip({k: v for k, v in vm.items() if k not in ('cpu_seconds', 'source')})


def tree_vm_sources(root: Path) -> tuple[dict[str, str], list[str]]:
    """sha1 of each VM source file of the tree `root`, keyed by the provenance field that must equal it."""
    found, errors = {}, []
    for key, rel in VM_SOURCES.items():
        try:
            found[key] = sha1((root / rel).read_bytes())
        except OSError:
            errors.append(f'{rel} is missing below {root}: the VM that ran cannot be compared with the tree')
    return found, errors


def provenance_errors(vm: dict, root: Path, machine_md5: str | None, inputs_md5: str | None,
                      listing_md5: str | None, what: str = VERDICT) -> list[str]:
    errors: list[str] = []
    block = vm.get('provenance')
    if not isinstance(block, dict):
        return [f'{what}: no "provenance" block: not the output of a VM run with --require-specs']
    for key, want in zip(PROVENANCE_MD5, (listing_md5, machine_md5, inputs_md5)):
        if key not in block:
            errors.append(f'{what}: provenance lacks "{key}"')
        elif want is not None and block[key] != want:
            errors.append(f'{what}: provenance.{key} is {block[key]}; computed from the folder: {want}')
    for key, want in PROVENANCE.items():
        if key not in block:
            errors.append(f'{what}: provenance lacks "{key}"')
        elif type(block[key]) is not type(want) or block[key] != want:
            errors.append(f'{what}: provenance.{key} is {json.dumps(block[key])}, a point needs {json.dumps(want)}')
    in_tree, missing = tree_vm_sources(root)
    errors += [f'{what}: {m}' for m in missing]
    for key, rel in VM_SOURCES.items():
        if key not in block:
            errors.append(f'{what}: provenance lacks "{key}"')
        elif key in in_tree and block[key] != in_tree[key]:
            errors.append(f'{what}: provenance.{key} is {block[key]}; {rel} of the tree is {in_tree[key]}: '
                          'the verdict is not from the VM of this tree')
    return errors


def figure(value) -> int | None:
    return value if isinstance(value, int) and not isinstance(value, bool) else None


def validated_errors(vm: dict, member: bytes | None, facts: dict, stage_name: str) -> list[str]:
    """What a RESOURCE_VALIDATED verdict must say besides its provenance."""
    errors: list[str] = []
    if vm.get('full_resource_validation') is not True:
        errors.append(f'{VERDICT}: "full_resource_validation" is not true')
    if vm.get('inferred_gadget_specs') != []:
        errors.append(f'{VERDICT}: "inferred_gadget_specs" is {json.dumps(vm.get("inferred_gadget_specs"))}, '
                      'not []: the VM made up a contract')
    try:
        want = machine_fields(member.decode('utf-8')) if member is not None else None
    except (ValueError, UnicodeDecodeError) as e:
        errors.append(f'{stage_name}: machine member: {e}')
        want = None
    echo = vm.get('machine')
    if not isinstance(echo, dict):
        errors.append(f'{VERDICT}: no "machine" echo')
    elif want is not None:
        got = {k: (v.get('value'), v.get('unit')) if isinstance(v, dict) else v for k, v in echo.items()}
        for key in sorted(set(got) | set(want)):
            if got.get(key) != want.get(key):
                errors.append(f'{VERDICT}: machine echo {key} is {got.get(key)}, the machine member has {want.get(key)}')
    if want is not None:        # a validated figure cannot exceed the machine it was validated on
        reserved = vm.get('service_reservations') if isinstance(vm.get('service_reservations'), dict) else {}
        figures = [('peak_qubits_upper_bound', vm.get('peak_qubits_upper_bound'), 'qubits')]
        figures += [(f'service_reservations.{k}', reserved.get(k), k) for k in RESERVATIONS if k in want]
        for name, got, key in figures:
            if figure(got) is None:
                errors.append(f'{VERDICT}: "{name}" is {json.dumps(got)}, not a number')
            elif key in want and got > want[key][0]:
                errors.append(f'{VERDICT}: "{name}" is {got}, above the machine member\'s {key} {want[key][0]}: '
                              'not a validated run on this machine')
    return errors


def checked_gadgets(vm: dict, errors: list[str]) -> set[str] | None:
    """The gadgets whose contract check ran in the VM run: the keys of `contracts` (the VM prints one entry
    per checked gadget, with its instance count)."""
    contracts = vm.get('contracts')
    if not isinstance(contracts, dict):
        errors.append(f'{VERDICT}: no "contracts" object (the gadgets whose contract the VM checked)')
        return None
    return {g for g, entry in contracts.items()
            if not isinstance(entry, dict) or figure(entry.get('instances')) is None or entry['instances'] > 0}


def check_parts(machine: bytes | None, inputs: bytes | None, stage: Path | None, report: dict, vm: dict | None,
                recorded: str | None, root: Path = ROOT) -> list[str]:
    """The checks that tie one point's parts together.  `stage`/`vm` None: a refused compile."""
    errors: list[str] = []
    report_md5 = report.get('md5') if isinstance(report.get('md5'), dict) else {}

    def same(what: str, got, want: str | None) -> None:
        if want is not None and got != want:
            errors.append(f'{what} is {got}; computed from the folder: {want}')

    machine_md5 = md5(machine) if machine is not None else None
    inputs_md5 = md5(inputs) if inputs is not None else None
    if stage is None:
        if report.get('status') != REFUSED or not isinstance(report.get('message'), str):
            errors.append(f'{REPORT}: a point without a listing needs "status": "REFUSED" and a "message"')
        same(f'{REPORT} md5.machine', report_md5.get('machine'), machine_md5)
        same(f'{REPORT} md5.point', report_md5.get('point'), inputs_md5)
        actual = REFUSED
    else:
        stage_errors, facts = stage_facts(stage)
        errors += [f'{stage.name}: {e}' for e in stage_errors]
        if report.get('status') == REFUSED:
            errors.append(f'{REPORT}: status REFUSED beside a listing')
        member = facts.get('machine')
        if member is not None and machine is not None and member != machine:
            errors.append(f'{stage.name}: the machine member differs from the machine input '
                          f'(md5 {md5(member)} against {machine_md5})')
        listing_md5 = facts.get('listing_md5')
        for key, want in (('machine', machine_md5), ('point', inputs_md5), ('listing', listing_md5)):
            same(f'{REPORT} md5.{key}', report_md5.get(key), want)
        vm = vm or {}
        hidden = absolute_strings(vm)
        if hidden:
            errors.append(f'{VERDICT}: absolute local path stored at {hidden[:4]}')
        errors += provenance_errors(vm, root, md5(member) if member is not None else machine_md5, inputs_md5, listing_md5)
        actual = vm_verdict(vm)
        if actual != VALIDATED and vm.get('status') != 'ERROR':
            errors.append(f'{VERDICT}: status {actual} is neither {VALIDATED} nor a refusal')
        if 'gadgets' in facts:
            without = facts['without_spec']
            got = report.get('unreached')
            if not isinstance(got, list) or sorted(map(str, got)) != without:
                errors.append(f'{REPORT} "unreached" is {got}; the gadgets without a spec member are {without}')
            checked = checked_gadgets(vm, errors)
            if checked is not None:
                for g in sorted(checked - set(facts['with_spec'])):
                    errors.append(f'gadget {g}: the VM checked its contract and the folder has no spec member for it'
                                  if g in facts['gadgets'] else f'{VERDICT}: "contracts" names {g}, which is no gadget')
                for g in sorted(checked - set(facts['called'])):
                    errors.append(f'{VERDICT}: "contracts" names {g}, which no `call` statement of the listing reaches')
                if actual == VALIDATED:     # a refusal stops early: its `contracts` is what ran before it
                    for g in sorted(set(facts['with_spec']) - checked):
                        errors.append(f'spec {g}: the VM did not check this contract (not in "contracts"): '
                                      'a gadget has a spec member exactly when the VM checked it')
                    got = vm.get('unreached_gadgets')
                    if not isinstance(got, list) or sorted(map(str, got)) != without:
                        errors.append(f'{VERDICT} "unreached_gadgets" is {got}; the gadgets without a spec member are {without}')
        if actual == VALIDATED:
            errors += validated_errors(vm, member, facts, stage.name)
    if recorded is None:
        if actual != VALIDATED:
            errors.append(f'verdict {actual}: not {VALIDATED}, and no recorded verdict accepts it')
    elif actual != recorded:
        errors.append(f'verdict {actual}, recorded {recorded}')
    return errors


def point_parts(folder: Path, root: Path, paper: bool, errors: list[str], stage_at: Path | None = None):
    """(machine path, inputs path, stage folder or None) of a point folder; None when the entries are
    wrong (the error is appended).  `stage_at`: read the paper point's listing from this folder instead of
    the referenced one (an install checks the new listing before it is swapped in)."""
    home = paper_folder(folder)
    linked = containment_errors([folder], home)
    if linked:
        errors += linked
        return None
    present = {p.name for p in folder.iterdir()}
    if paper:
        expected = {MACHINE_REF, INPUTS_REF, LISTING_REF, REPORT, VERDICT}
        if present != expected:
            errors.append(f'entries {sorted(present)}; a paper point holds exactly {sorted(expected)}')
            return None
        machine_path = referenced(folder, MACHINE_REF, root, errors)
        ref = read_json(folder / LISTING_REF, [])
        stage = stage_at if stage_at is not None else referenced(folder, LISTING_REF, root, errors)
        if stage is not None and not is_stage_folder(stage):
            errors.append(f'{LISTING_REF}: not a stage folder')
            stage = None
        if stage is not None:
            linked = containment_errors([stage], home)
            if linked:
                errors += linked
                return None
            got = stage_facts(stage)[1].get('listing_md5')
            if ref.get('md5') != got:
                errors.append(f'{LISTING_REF}: md5 of the joined listing is {got}, recorded {ref.get("md5")}')
        if machine_path is None or stage is None:
            return None
        if not machine_path.is_file():
            errors.append(f'{MACHINE_REF}: not a file')
            return None
    else:
        machines = sorted(n for n in present if n.endswith(MACHINE_SUFFIX) and (folder / n).is_file())
        if len(machines) != 1:
            errors.append(f'entries {sorted(present)}; a point holds exactly one NAME{MACHINE_SUFFIX}')
            return None
        name = machines[0][: -len(MACHINE_SUFFIX)]
        stages = sorted(n for n in present if is_stage_folder(folder / n) and stage_stem(folder / n) == name)
        compiled = {machines[0], INPUTS_REF, REPORT, VERDICT, stages[0]} if len(stages) == 1 else None
        refused = {machines[0], INPUTS_REF, REPORT}
        if present != compiled and present != refused:
            errors.append(f'entries {sorted(present)}; a point holds exactly {name}{MACHINE_SUFFIX}, {INPUTS_REF}, '
                          f'{REPORT}, and (unless the compile was refused) one stage folder {name}.<ext> and {VERDICT}')
            return None
        linked = containment_errors([folder / n for n in sorted(present)], home)
        if linked:
            errors += linked
            return None
        stage = folder / stages[0] if present == compiled else None
        machine_path = folder / machines[0]
    inputs_path = referenced(folder, INPUTS_REF, root, errors)
    if inputs_path is None or not inputs_path.is_file():
        errors.append('the execution inputs must be a file')
        return None
    return machine_path, inputs_path, stage


def check_point(folder: Path, root: Path = ROOT, recorded: str | None = None, paper: bool = False,
                stage_at: Path | None = None) -> list[str]:
    """Every defect of the point folder `folder` (empty: complete and consistent; levels 1 and 2 above)."""
    folder = Path(folder)
    errors: list[str] = []
    if not folder.is_dir():
        return [f'{folder}: no such folder']
    parts = point_parts(folder, root, paper, errors, stage_at)
    if parts is None:
        return errors
    machine_path, inputs_path, stage = parts
    report = read_json(folder / REPORT, errors)
    vm = read_json(folder / VERDICT, errors) if stage is not None else None
    return errors + check_parts(machine_path.read_bytes(), inputs_path.read_bytes(), stage, report, vm, recorded, root)


def point_machine(folder: Path, root: Path, paper: bool = False) -> bytes | None:
    """The machine input of a point folder, or None when it cannot be found."""
    try:
        if paper:
            rel = read_json(folder / MACHINE_REF, []).get('path')
            return (root / rel).read_bytes() if isinstance(rel, str) else None
        machines = [p for p in folder.iterdir() if p.name.endswith(MACHINE_SUFFIX) and p.is_file()]
        return machines[0].read_bytes() if len(machines) == 1 else None
    except OSError:
        return None


def neighbour_errors(folder: Path, root: Path, machine: bytes | None = None) -> list[str]:
    """A sensitivity point stands under `<paper>/Resource/Sensitivity/`, beside an installed paper point
    (`<paper>/Resource/Reports/PaperPoint`), and its machine differs from the paper point's and from every
    other point's: a point that changes nothing is no sensitivity point."""
    folder = Path(folder)
    sensitivity = folder.parent
    if sensitivity.name != 'Sensitivity' or sensitivity.parent.name != 'Resource':
        return [f'{folder}: a sensitivity point is a folder <paper>/Resource/Sensitivity/<point>']
    paper_point = sensitivity.parent / 'Reports' / 'PaperPoint'
    if not paper_point.is_dir():
        return [f'no paper point ({paper_point.name} under {paper_point.parent}): sensitivity points are '
                'variations of an installed paper point']
    machine = machine if machine is not None else point_machine(folder, root)
    if machine is None:
        return []
    mine = machine_identity(machine)
    errors = []
    other = point_machine(paper_point, root, paper=True)
    if other is not None and machine_identity(other) == mine:
        errors.append("the machine equals the paper point's: the point changes nothing")
    for sibling in sorted(sensitivity.iterdir()) if sensitivity.is_dir() else []:
        if sibling.is_dir() and sibling.name != folder.name and not sibling.name.startswith('.'):
            other = point_machine(sibling, root)
            if other is not None and machine_identity(other) == mine:
                errors.append(f'the machine equals the machine of the point {sibling.name}')
    return errors


def index_verdicts(readme: Path) -> dict[str, str]:
    """The recorded verdict of each point: the rows of the first Markdown table of `readme` whose header has
    the columns `point` and `verdict` (backquotes around a cell are dropped)."""
    if not readme.is_file():
        return {}
    cells = lambda line: [c.strip().strip('`').strip() for c in line.strip().strip('|').split('|')]
    lines = readme.read_text(encoding='utf-8').splitlines()
    for at, line in enumerate(lines):
        head = [c.lower() for c in cells(line)] if line.lstrip().startswith('|') else []
        if 'point' in head and 'verdict' in head:
            found = {}
            for row in lines[at + 1:]:
                if not row.lstrip().startswith('|'):
                    break
                row_cells = cells(row)
                if len(row_cells) == len(head) and not re.fullmatch(r'[-: ]*', row_cells[0]):
                    found[row_cells[head.index('point')]] = row_cells[head.index('verdict')]
            return found
    return {}


# ── running the VM again ──────────────────────────────────────────────────────────────────────────────────

def vm_environment() -> dict[str, str]:
    """The caller's environment without the variables the VM reads (mode switches, limits, traces)."""
    return {k: v for k, v in os.environ.items() if not k.upper().startswith(('FORMALRV_', 'V44_'))}


def run_vm(exe: Path, cwd: Path, listing: str, machine: Path, inputs: Path, vm_args: list[str]):
    run = subprocess.run([str(exe.resolve()), listing, '--json', '--require-specs', '--machine', str(machine),
                          '--inputs', str(inputs), *vm_args], cwd=cwd, env=vm_environment(), capture_output=True)
    try:
        value = json.loads(run.stdout.decode('utf-8'))
        return (value if isinstance(value, dict) else None), run
    except (ValueError, UnicodeDecodeError):
        return None, run


def challenge(exe: Path, root: Path) -> list[str]:
    """Is `exe` a VM, and the VM of this tree?  It is given a listing it has never seen (a random number in
    the machine block) and must report that listing's md5, default mode, and the tree's source hashes.  A
    program that prints a stored verdict cannot answer."""
    with tempfile.TemporaryDirectory(prefix='point_folder_challenge_') as tmp:
        number = 10 ** 9 + secrets.randbelow(10 ** 9)
        machine = f'machine {{ qubits: {number} total }}\n'.encode()
        text = machine + b'program:\n  skip\n'
        (Path(tmp) / 'c.sysprog').write_bytes(text)
        (Path(tmp) / 'c.machine').write_bytes(machine)
        (Path(tmp) / 'c.inputs').write_bytes(b'')
        answer, run = run_vm(exe, Path(tmp), 'c.sysprog', Path(tmp) / 'c.machine', Path(tmp) / 'c.inputs', [])
    if answer is None:
        return [f'the executable printed no JSON object for a fresh listing (exit {run.returncode}): not the VM']
    return provenance_errors(answer, root, md5(machine), md5(b''), md5(text), what='answer of the executable to a fresh listing')


def rerun(folder: Path, root: Path, paper: bool, vm_exe: str, vm_args: list[str]) -> tuple[list[str], dict]:
    """Run the VM on the point and compare its JSON with the stored verdict (level 3)."""
    errors: list[str] = []
    parts = point_parts(Path(folder), root, paper, errors)
    if parts is None or parts[2] is None:
        return errors + ['nothing to run: the point has no listing'], {}
    machine_path, inputs_path, stage = parts
    exe = Path(vm_exe)
    if not exe.is_file():
        return [f'{vm_exe}: no such VM executable'], {}
    if exe.suffix.lower() in SCRIPTS:
        return [f'{vm_exe}: a script is not the VM; give the binary built from {VM_SOURCES["vm_source_sha1"]}'], {}
    info = {'vm_binary_sha1': sha1(exe.read_bytes()),
            'vm_arguments': [stage.name, '--json', '--require-specs', '--machine', machine_path.name,
                             '--inputs', inputs_path.name, *vm_args]}
    errors += challenge(exe, root)
    if errors:
        return errors, info
    fresh, run = run_vm(exe, stage.resolve().parent, stage.name, machine_path.resolve(), inputs_path.resolve(), vm_args)
    info['vm_exit'] = run.returncode
    if fresh is None:
        return [f'the VM printed no JSON object (exit {run.returncode}): '
                f'{(run.stdout + run.stderr).decode("utf-8", "replace")[:300]}'], info
    stored = read_json(Path(folder) / VERDICT, errors)
    a, b = comparable(stored), comparable(fresh)
    if a != b:
        keys = sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k))
        shown = '; '.join(f'{k}: stored {json.dumps(a.get(k))[:80]}, fresh {json.dumps(b.get(k))[:80]}' for k in keys[:4])
        errors.append(f'{VERDICT} is not what the VM prints now ({len(keys)} fields differ: {shown})')
    return errors, info


# ── installing ────────────────────────────────────────────────────────────────────────────────────────────

class Refused(Exception):
    """An install that must not happen; nothing was changed."""


def reference(path: Path, root: Path, digest: str) -> bytes:
    try:
        rel = path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        raise Refused(f'{path}: not below the repository root {root}')
    return (json.dumps({'path': rel, 'md5': digest}, indent=2) + '\n').encode('utf-8')


def write_stage(stage: Path, text: str) -> None:
    """Write `text` as the stage folder `stage` in the machine layout (the shared writer, so the split rule
    and the join check are the shared ones)."""
    if not stage.exists():
        stage.mkdir(parents=True)
    write_program(stage, text, newline='', layout='machine')


def listing_text(listing: Path) -> str:
    if listing.suffix not in STAGE_EXTENSIONS:
        raise Refused(f'{listing}: a listing is a program stage NAME{"|".join(STAGE_EXTENSIONS)}')
    return read_program(listing)


def beside(target: Path, tag: str) -> Path:
    return target.parent / f'.{target.name}.{tag}'


def make_folder(path: Path, made: list[Path]) -> None:
    """Create the folder `path`; `made` receives the topmost folder this creates, so that a failed install
    removes even the parents it made."""
    top = path
    while not top.parent.exists():
        top = top.parent
    made.append(top)
    path.mkdir(parents=True)


def rename(src: Path, dst: Path) -> None:
    """The one place a folder is moved (a gate replaces it to make a move fail)."""
    src.rename(dst)


def remove_tree(path: Path) -> str | None:
    """Remove a folder, read-only files included.  The error text when something of it remains."""
    def retry(function, name, _):
        os.chmod(name, stat.S_IWRITE)
        function(name)
    try:
        if path.exists():
            shutil.rmtree(path, **({'onexc': retry} if sys.version_info >= (3, 12) else {'onerror': retry}))
        return None
    except OSError as e:
        return f'{path}: {e}'


def stated_verdict(vm_file: Path | None) -> str:
    return REFUSED if vm_file is None else vm_verdict(read_json(vm_file, []))


def recover_point(out: Path) -> list[str]:
    """An interrupted `install` of a sensitivity point: it makes one move, so its staging folder was never
    installed and is removed."""
    staged = beside(out, 'installing')
    if not staged.exists():
        return []
    failed = remove_tree(staged)
    if failed:
        raise Refused(f'leftover of an interrupted install could not be removed: {failed}')
    return [f'removed {staged.name} (an interrupted install; nothing had been installed)']


def recover_paper(out: Path, stage: Path, root: Path) -> list[str]:
    """Finish or undo an interrupted `install-paper`, from the dot-folders it left (module docstring,
    INSTALLING).  The actions taken, for the caller to print; Refused when the state is not one an
    interrupted run leaves."""
    new_home, new_point = beside(stage, 'installing'), beside(out, 'installing')
    old_stage, old_point = beside(stage, 'replaced'), beside(out, 'replaced')
    if not any(p.exists() for p in (new_home, new_point, old_stage, old_point)):
        return []
    actions: list[str] = []

    def remove(path: Path, why: str) -> None:
        if path.exists():
            failed = remove_tree(path)
            if failed:
                raise Refused(f'recovery stopped, {why} could not be removed: {failed}; done so far: {actions}')
            actions.append(f'removed {path.name} ({why})')

    def back(old: Path, target: Path) -> None:
        rename(old, target)
        actions.append(f'moved {old.name} back to {target.name}')

    marker = new_home / MARKER
    if not marker.is_file():
        if old_stage.exists() or old_point.exists():
            raise Refused(f'{old_stage if old_stage.exists() else old_point} exists without the marker '
                          f'{marker}: not a state an interrupted install leaves; inspect it')
        remove(new_home, 'staged listing; the swap had not begun')
        remove(new_point, 'staged point folder; the swap had not begun')
        return actions
    plan_ = read_json(marker, [])
    waiting = (new_home / stage.name).exists()
    if not waiting and not new_point.exists() and stage.is_dir() and out.is_dir():
        errors = check_point(out, root, recorded=stated_verdict(out / VERDICT), paper=True)
        if errors:
            raise Refused(f'both new folders are in place but the point does not pass its check ({errors[0]}); '
                          f'the replaced folders are {old_stage.name} and {old_point.name}; nothing was changed')
        actions.append('the swap was complete and the installed point passes its check: completing the install')
        remove(old_stage, 'the replaced listing')
        remove(old_point, 'the replaced point folder')
        remove(new_home, 'empty staging folder')
        return actions
    actions.append('the swap was interrupted: rolling back to the folders that were installed before')
    if plan_.get('had_old_point'):
        if old_point.exists():
            remove(out, 'the new point folder')
            back(old_point, out)
    elif out.exists() and not new_point.exists():
        remove(out, 'the new point folder; there was none before')
    if plan_.get('had_old_stage'):
        if old_stage.exists():
            remove(stage, 'the new listing')
            back(old_stage, stage)
    elif stage.exists() and not waiting:
        remove(stage, 'the new listing; there was none before')
    remove(new_point, 'staged point folder')
    remove(new_home, 'staged listing')
    return actions


def finish(out: Path, verdict: str, recovered: list[str], leftovers: list[str] = ()) -> None:
    validated = verdict == VALIDATED
    status = ('INSTALLED' if validated else 'INSTALLED_NOT_VALIDATED') + ('_WITH_LEFTOVER' if leftovers else '')
    result = {'status': status, 'folder': str(out), 'verdict': verdict,
              'evidence': 'consistency of the stored files (levels 1 and 2); run `verify --rerun VM_EXE` '
                          'for the VM itself'}
    if recovered:
        result['recovered_first'] = recovered
    if leftovers:
        result['leftover'] = list(leftovers)
    print(json.dumps(result, indent=2))
    if not validated:
        print(f'NOT VALIDATED: {out} holds the verdict {verdict}; record it in the index of the points',
              file=sys.stderr)
    if leftovers:
        print(f'INSTALLED, WITH LEFTOVER: the new folders are in place; remove by hand or run `recover`: {list(leftovers)}',
              file=sys.stderr)
        sys.exit(3)


def not_installed(errors: list[str], recovered: list[str] = ()) -> None:
    result = {'status': 'NOT_INSTALLED', 'errors': errors}
    if recovered:
        result['recovered_first'] = list(recovered)
    raise SystemExit(json.dumps(result, indent=2))


def fill_point(staged: Path, name: str, args, root: Path) -> None:
    """The files of a sensitivity point, written into the new folder `staged`."""
    machine = Path(args.machine).read_bytes()
    (staged / f'{name}{MACHINE_SUFFIX}').write_bytes(machine)
    inputs = Path(args.inputs)
    (staged / INPUTS_REF).write_bytes(reference(inputs, root, md5(inputs.read_bytes())))
    (staged / REPORT).write_bytes(Path(args.compile_report).read_bytes())
    if args.listing:
        listing = Path(args.listing)
        stage = staged / f'{name}{listing.suffix}'
        write_stage(stage, listing_text(listing))
        raw = Path(args.vm_json).read_bytes().decode('utf-8')
        (staged / VERDICT).write_bytes(without_local_paths(raw, stage.name).encode('utf-8'))


def install(args) -> None:
    out, root = Path(args.out), Path(args.root)
    made: list[Path] = []
    errors: list[str] = []
    recovered: list[str] = []
    verdict = ''
    try:
        if bool(args.listing) != bool(args.vm_json):
            raise Refused('give --listing and --vm-json together (a refused compile has neither)')
        recovered = recover_point(out)
        if out.exists():
            raise Refused(f'{out} exists: a point folder is installed once; remove it to reinstall')
        verdict = stated_verdict(Path(args.vm_json) if args.vm_json else None)
        if verdict != VALIDATED and not args.accept_refusal:
            raise Refused(f'the verdict is {verdict}, not {VALIDATED}: a refused point is installed only with '
                          '--accept-refusal, and is then recorded as refused in the index of the points')
        near = neighbour_errors(out, root, Path(args.machine).read_bytes())
        if near:
            raise Refused('\n'.join(near))
        staged = beside(out, 'installing')
        make_folder(staged, made)
        fill_point(staged, args.name, args, root)
        errors = check_point(staged, root, recorded=verdict)
        if not errors:
            rename(staged, out)
    except (Refused, ValueError, OSError, SystemExit) as e:
        errors = str(e).split('\n')
    finally:
        for path in made:
            if path.exists() and (errors or path.name.endswith('.installing')):
                remove_tree(path)
    if errors:
        not_installed(errors, recovered)
    finish(out, verdict, recovered)


def install_paper(args) -> None:
    """Atomic up to the last check (module docstring, INSTALLING)."""
    out, root, stage = Path(args.out), Path(args.root), Path(args.stage)
    made: list[Path] = []                    # folders this run creates before the swap
    moved: list[tuple[Path, Path]] = []      # (now at, was at): undone in reverse on a failure
    errors: list[str] = []
    recovered: list[str] = []
    verdict = ''
    new_home, new_point = beside(stage, 'installing'), beside(out, 'installing')
    old_stage, old_point = beside(stage, 'replaced'), beside(out, 'replaced')
    try:
        if stage.suffix not in STAGE_EXTENSIONS:
            raise Refused(f'{stage}: a stage folder is named NAME{"|".join(STAGE_EXTENSIONS)}')
        recovered = recover_paper(out, stage, root)
        if stage.exists() and (not is_stage_folder(stage) or is_link(stage)):
            raise Refused(f'{stage}: exists and is not a stage folder of its own')
        if out.exists() and not args.replace:
            raise Refused(f'{out} exists: give --replace to install a new paper point over it')
        machine_path, inputs_path = Path(args.machine), Path(args.inputs)
        machine, inputs = machine_path.read_bytes(), inputs_path.read_bytes()
        text = listing_text(Path(args.listing))
        verdict = stated_verdict(Path(args.vm_json))
        if verdict != VALIDATED and not args.accept_refusal:
            raise Refused(f'the verdict is {verdict}, not {VALIDATED}: a refused paper point is installed only '
                          'with --accept-refusal')
        refs = {MACHINE_REF: reference(machine_path, root, md5(machine)),
                INPUTS_REF: reference(inputs_path, root, md5(inputs)),
                LISTING_REF: reference(stage, root, md5(text.encode('utf-8')))}
        new_stage = new_home / stage.name
        make_folder(new_stage, made)
        write_stage(new_stage, text)
        make_folder(new_point, made)
        for name, data in refs.items():
            (new_point / name).write_bytes(data)
        (new_point / REPORT).write_bytes(Path(args.compile_report).read_bytes())
        raw = Path(args.vm_json).read_bytes().decode('utf-8')
        (new_point / VERDICT).write_bytes(without_local_paths(raw, stage.name).encode('utf-8'))
        errors = check_point(new_point, root, recorded=verdict, paper=True, stage_at=new_stage)
        if errors:
            raise Refused('\n'.join(errors))
        (new_home / MARKER).write_text(json.dumps({'had_old_stage': stage.exists(), 'had_old_point': out.exists()}))
        for target, old, new in ((stage, old_stage, new_stage), (out, old_point, new_point)):
            if target.exists():
                rename(target, old)
                moved.append((old, target))
            rename(new, target)
            moved.append((target, new))
        errors = check_point(out, root, recorded=verdict, paper=True)
        if errors:
            raise Refused('\n'.join(errors))
    except (Refused, ValueError, OSError, SystemExit) as e:
        for now, was in reversed(moved):
            if now.exists():
                now.rename(was)
        errors = str(e).split('\n')
    finally:
        if errors:
            for path in made:
                remove_tree(path)
    if errors:
        not_installed(errors, recovered)
    # The new folders are installed and checked.  What follows only tidies up and never undoes the install.
    leftovers = [failed for failed in map(remove_tree, (old_stage, old_point)) if failed]
    if not leftovers:       # the marker stays with a leftover, so that `recover` can finish the tidying
        leftovers = [failed for failed in [remove_tree(new_home)] if failed]
    finish(out, verdict, recovered, leftovers)


def recover(args) -> None:
    out, root = Path(args.out), Path(args.root)
    try:
        actions = recover_paper(out, Path(args.stage), root) if args.stage else recover_point(out)
    except (Refused, OSError) as e:
        raise SystemExit(json.dumps({'status': 'NOT_RECOVERED', 'errors': str(e).split('\n')}, indent=2))
    print(json.dumps({'status': 'RECOVERED' if actions else 'NOTHING_TO_RECOVER', 'actions': actions}, indent=2))


def verify(args) -> None:
    folder, root = Path(args.dir), Path(args.root)
    errors = check_point(folder, root, recorded=args.recorded, paper=args.paper)
    if not args.paper and folder.is_dir():
        errors += neighbour_errors(folder, root)
    result = {'status': '', 'folder': args.dir, 'verdict': args.recorded or VALIDATED,
              'evidence': 'consistency of the stored files (levels 1 and 2): does not show that a VM wrote vm.json'}
    if args.rerun and not errors:
        more, info = rerun(folder, root, args.paper, args.rerun, args.vm_arg or [])
        errors += more
        result.update(info)
        result['evidence'] = ('the VM was run again and printed the stored verdict (level 3)' if not more else
                              'the VM run did NOT reproduce the stored verdict')
    result['status'] = 'FAIL' if errors else 'PASS'
    result['errors'] = errors
    print(json.dumps(result, indent=2))
    sys.exit(bool(errors))


def main(argv: list[str]) -> None:
    parser = argparse.ArgumentParser(description='Install, verify or recover a compiled machine point folder.')
    commands = parser.add_subparsers(dest='command', required=True)
    for name, run in (('install', install), ('install-paper', install_paper)):
        p = commands.add_parser(name)
        p.add_argument('out')
        p.add_argument('--machine', required=True)
        p.add_argument('--inputs', required=True)
        p.add_argument('--compile-report', required=True)
        p.add_argument('--listing', required=name == 'install-paper')
        p.add_argument('--vm-json', required=name == 'install-paper')
        p.add_argument('--name' if name == 'install' else '--stage', required=True)
        p.add_argument('--accept-refusal', action='store_true')
        if name == 'install-paper':
            p.add_argument('--replace', action='store_true')
        p.add_argument('--root', default=str(ROOT))
        p.set_defaults(run=run)
    p = commands.add_parser('verify')
    p.add_argument('dir')
    p.add_argument('--paper', action='store_true')
    p.add_argument('--recorded')
    p.add_argument('--rerun', metavar='VM_EXE')
    p.add_argument('--vm-arg', action='append')
    p.add_argument('--root', default=str(ROOT))
    p.set_defaults(run=verify)
    p = commands.add_parser('recover')
    p.add_argument('out')
    p.add_argument('--stage')
    p.add_argument('--root', default=str(ROOT))
    p.set_defaults(run=recover)
    args = parser.parse_args(argv)
    args.run(args)


if __name__ == '__main__':
    main(sys.argv[1:])
