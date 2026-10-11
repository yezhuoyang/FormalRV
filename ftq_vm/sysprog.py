"""Role: test oracle, not the evaluator of record. The OCaml VM (ftq_vm/ocaml/resource_vm.ml) admits; this module is retired once its rules are ported there.
Independent interpreter for current, physical, nanosecond .sysprog resource traces.
No compiler/Lean parser, evaluator, resource checker or VM legacy cost model is imported.
All arithmetic, name resolution, event simulation and diagnostic evidence live here.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import hashlib
import heapq
import json
from pathlib import Path
import re
import sys
from ftq_vm.ownership import check_call_ownership
from ftq_vm import public_interface
from scripts.program_sources import read_program_bytes


TIMINGS = dict(zip(
    ('H S X Z Sdg', 'CNOT CZ CY', 'measure', 'request_ancilla', 'route',
     'decode_syndrome', 'request_magic', 'pauli_frame_update parity'),
    ('gate1q_ns', 'gate2q_ns', 'measure_ns', 'reset_ns', 'route_latency_ns',
     'decoder_latency_ns', 'magic_state_latency_ns', 'pauli_frame_update_ns')))
HOLD_KEYS = dict(zip(('gate1q', 'gate2q', 'measure', 'request_ancilla', 'transit',
                     'decode_syndrome', 'request_magic', 'pauli_frame_update'), TIMINGS.values()))
CAPACITIES = ('qubits', 'factories', 'max_parallel_gates', 'decoders',
              'classical_data_bandwidth', 'qubit_routing_bandwidth', 'ancilla_bandwidth')
UNITS = {**{k: 'ns' for k in TIMINGS.values()},
         **{k: 'total' for k in CAPACITIES[:4]}, 'classical_data_bandwidth': 'bits/us',
         'qubit_routing_bandwidth': 'qubits/us', 'ancilla_bandwidth': 'qubits/us'}
# Optional machine fields (owner decision 2026-10-02): parsed and carried; this VM has no rule for them.
OPTIONAL_UNITS = {'classical_memory': 'bits', 'decoder_window_rounds': 'total'}
FACTORY_UNITS = {'output_qubits': 'total', 'workspace_qubits': 'total', 'latency': 'ns',
                 'gates': 'total', 'decoders': 'total', 'classical_data_bandwidth': 'bits/us',
                 'qubit_routing_bandwidth': 'qubits/us'}
SPEC_UNITS = {'qubits': 'total', 'runtime': 'ns', 'qubits_min': 'total', 'runtime_min': 'ns', 'pending_syndrome_bits': 'total',
              'returned_ancilla_qubits': 'total', 'classical_memory': 'bits'}
GADGET_SERVICES = {'gates': 'max_parallel_gates', 'factories': 'factories', 'decoders': 'decoders',
                  'classical_data_bandwidth': 'classical_data_bandwidth',
                  'qubit_routing_bandwidth': 'qubit_routing_bandwidth',
                  'ancilla_bandwidth': 'ancilla_bandwidth'}
GADGET_SPEC_UNITS = {**SPEC_UNITS, **{key: UNITS[value] for key, value in GADGET_SERVICES.items()}}
# The declared service window of a gadget contract, `service_window: <lo> .. <hi> ns` (owner decision
# 2026-10-05). This reader accepts and checks its form; it has no rule for it, so no verdict changes.
WINDOW_FIELD = 'service_window'
SCALES = {'ns': 1, 'us': 1000, 'µs': 1000, 'ms': 1000000, 's': 1000000000}
REGS = {'data': 'data', 'd': 'data', 'ancilla': 'ancilla', 'a': 'ancilla',
        'c': 'c', 'syndrome': 'syndrome', 's': 'syndrome'}
# The source record register: one mutable cell per source record index. It is
# classical memory in source coordinates, not a declared register, so it has no
# width, and a store may overwrite a cell.
SOURCE_REGS = {'c': 'source c', 'm': 'source m'}


class VMError(Exception):
    def __init__(self, code, message, line=0, time=None, stack=(), **details):
        super().__init__(message)
        self.info = dict(code=code, message=message, line=line, time_ns=time,
                         call_stack=list(stack), **details)


def fail(code, message, line=0, **details):
    raise VMError(code, message, line, **details)


def split(text, delimiter=','):
    """Split only at nesting depth zero, rejecting mismatched delimiters."""
    parts, start, brackets = [], 0, []
    for i, char in enumerate(text):
        if char in '[(':
            brackets.append(char)
        elif char in '])':
            if not brackets or brackets.pop() != {']': '[', ')': '('}[char]:
                fail('SYNTAX', 'unbalanced delimiters')
        elif char == delimiter and not brackets:
            parts.append(text[start:i].strip())
            start = i + 1
    if brackets:
        fail('SYNTAX', 'unclosed delimiter')
    return parts + [text[start:].strip()] if text.strip() else []


def expr(text, env, line=0):
    """A bounded Pratt evaluator for natural arithmetic; never Python eval."""
    text = text.replace('·', '*')
    tokens = re.findall(r"\d+|[A-Za-z_][A-Za-z_0-9']*|[()+*/%^\-]|\S", text)
    pos = 0
    def parse(minimum=0):
        nonlocal pos
        if pos == len(tokens):
            fail('EXPRESSION', f'incomplete expression: {text}', line)
        token = tokens[pos]
        pos += 1
        if token == '(':
            value = parse()
            if pos == len(tokens) or tokens[pos] != ')':
                fail('EXPRESSION', f'missing closing parenthesis: {text}', line)
            pos += 1
        elif token.isdecimal():
            value = int(token)
        elif token in env:
            value = env[token]
        else:
            fail('UNBOUND_PARAMETER', f'unbound or unsupported expression token {token!r}', line)
        while pos < len(tokens) and tokens[pos] in ('+', '-', '*', '/', '%', '^'):
            op = tokens[pos]
            precedence = {'+': 1, '-': 1, '*': 2, '/': 2, '%': 2, '^': 3}[op]
            if precedence < minimum:
                break
            pos += 1
            rhs = parse(precedence if op == '^' else precedence + 1)
            if op == '+': value += rhs
            elif op == '-': value = max(0, value - rhs)
            elif op == '*': value *= rhs
            elif op == '/': value = value // rhs if rhs else 0
            elif op == '%': value = value % rhs if rhs else value
            else:
                if value > 1 and rhs * value.bit_length() > 65536:
                    fail('EXECUTION_LIMIT', 'exponent exceeds evaluator bit limit', line)
                value **= rhs
            if value.bit_length() > 65536:
                fail('EXECUTION_LIMIT', 'expression exceeds evaluator bit limit', line)
        return value
    result = parse()
    if pos != len(tokens):
        fail('EXPRESSION', f'unparsed expression suffix: {text}', line)
    return result


def quantity(text, unit, line):
    match = re.fullmatch(r'(\d+)\s+(\S+)', text.strip())
    if not match:
        fail('UNIT', f'expected an integer with explicit unit {unit}: {text}', line)
    value, actual = int(match[1]), match[2]
    if actual == unit:
        return value
    if unit == 'ns' and actual in ('us', 'µs'):
        return value * 1000
    fail('UNIT', f'expected {unit}, found {actual}', line)


@dataclass(frozen=True)
class ResourceQuantity:
    expression: str
    scale: int
    line: int

    def names(self):
        return set(re.findall(r"[A-Za-z_][A-Za-z_0-9']*", self.expression))

    def evaluate(self, env):
        return self.scale * expr(self.expression, env, self.line)


def resource_quantity(text, unit, line):
    match = re.fullmatch(r'(.+?)\s+(\S+)', text.strip())
    if not match:
        fail('UNIT', f'expected resource expression and explicit unit {unit}', line)
    scale = quantity('1 ' + match[2], unit, line)
    value = ResourceQuantity(match[1], scale, line)
    value.evaluate(dict.fromkeys(value.names(), 0))
    return value if value.names() else value.evaluate({})


def resolve_spec(spec, env):
    return {key: value.evaluate(env) if isinstance(value, ResourceQuantity) else value
            for key, value in spec.items()}


def call_spec(source, call):
    return resolve_spec(source.specs[call.name], {**source.witness, **call.env})


def fields(text, units, required, line, symbolic=False):
    result, seen = {}, set()
    for entry in split(text):
        pair = entry.split(':', 1)
        if len(pair) == 2 and pair[0].strip() == WINDOW_FIELD and units is GADGET_SPEC_UNITS:
            ends = pair[1].split('..')
            if WINDOW_FIELD in seen:
                fail('DUPLICATE_FIELD', f'duplicate field {WINDOW_FIELD}', line)
            if len(ends) != 2 or not ends[0].strip() or len(ends[1].split()) < 2:
                fail('SPEC_SYNTAX', 'service_window is <lo> .. <hi> ns', line)
            unit = ends[1].split()[-1]
            resource_quantity(ends[0].strip() + ' ' + unit, 'ns', line)
            resource_quantity(ends[1], 'ns', line)
            seen.add(WINDOW_FIELD)
            continue
        if len(pair) != 2 or pair[0].strip() not in units:
            fail('SPEC_FIELD', f'unknown or malformed specification field: {entry}', line)
        name = pair[0].strip()
        if name in result:
            fail('DUPLICATE_FIELD', f'duplicate field {name}', line)
        result[name] = (resource_quantity if symbolic else quantity)(pair[1], units[name], line)
    missing = set(required) - result.keys()
    if missing:
        fail('MISSING_SPEC', f'missing fields: {", ".join(sorted(missing))}', line)
    return result


@dataclass
class Node:
    text: str
    line: int
    children: list = field(default_factory=list)


@dataclass
class Gadget:
    name: str
    widths: str
    formals: list
    span: str
    body: list
    line: int


@dataclass
class Source:
    path: str
    sha256: str
    machine: dict
    specs: dict
    params: list
    witness: dict
    widths: str
    gadgets: dict
    body: list
    interfaces: dict = field(default_factory=dict)


def parse_source(path):
    raw = read_program_bytes(path)  # a stage folder's listed sources joined, or the file
    source = raw.decode('utf-8-sig')
    lines = []
    holds, schedule = {}, {}
    for number, raw_line in enumerate(source.splitlines(), 1):
        if raw_line.startswith('# holds '):
            for token in raw_line[8:].split():
                match = re.fullmatch(r'(\w+)=(\d+)', token)
                if not match or match[1] in holds or match[1] not in HOLD_KEYS:
                    fail('HEADER', 'unknown, duplicate or malformed hold', number)
                holds[match[1]] = int(match[2])
        if raw_line.startswith('# cycle'):
            fail('HEADER', 'independent QEC cycle declarations are forbidden', number)
        if raw_line.startswith('# schedule '):
            for token in raw_line[11:].split():
                pair = token.split('=', 1)
                if len(pair) != 2:
                    fail('HEADER', 'expected schedule field=value', number)
                name, value = pair
                if name in schedule or not value.isdecimal():
                    fail('HEADER', 'duplicate or malformed schedule field', number)
                schedule[name] = int(value)
        line = raw_line.split('#', 1)[0].rstrip()
        if line:
            if '\t' in line[:len(line) - len(line.lstrip())]:
                fail('INDENTATION', 'use spaces for indentation', number)
            lines.append((len(line) - len(line.lstrip()), line.strip(), number))
    machine, specs, gadgets, params, witness, body, widths = {}, {}, {}, [], {}, None, ''
    interfaces = {}
    i = 0
    def block(index, parent):
        nodes = []
        indent = lines[index][0] if index < len(lines) else parent
        while index < len(lines) and lines[index][0] > parent:
            depth, text, line = lines[index]
            if depth != indent:
                fail('INDENTATION', 'inconsistent statement indentation', line)
            index += 1
            children = []
            if index < len(lines) and lines[index][0] > depth:
                children, index = block(index, depth)
            nodes.append(Node(text, line, children))
        return nodes, index
    while i < len(lines):
        indent, text, line = lines[i]
        i += 1
        if indent:
            fail('INDENTATION', 'unexpected top-level indentation', line)
        if text.startswith('machine '):
            while '}' not in text and i < len(lines):
                text += ' ' + lines[i][1]
                i += 1
            match = re.fullmatch(r'machine\s*\{(.*)\}', text)
            if machine or not match:
                fail('MACHINE', 'expected exactly one closed machine block', line)
            machine = fields(match[1], {**UNITS, **OPTIONAL_UNITS}, UNITS, line)
        elif text.startswith('spec '):
            match = re.fullmatch(r'spec\s+([^\s:\[\](),]+):', text)
            if not match or match[1] in specs or i == len(lines) or lines[i][0] == 0:
                fail('SPEC', 'expected unique spec name and indented resource clause', line)
            name = match[1]
            resource = lines[i][1]
            i += 1
            while '}' not in resource and i < len(lines) and lines[i][0] > 0:
                resource += ' ' + lines[i][1]
                i += 1
            match = re.fullmatch(r'resource\s*\{(.*)\}', resource)
            if not match:
                fail('SPEC', 'expected closed resource clause', line)
            is_factory = name in FACTORY_SPECS
            units = ({**FACTORY_UNITS, 'classical_memory': 'bits'} if is_factory else
                     SPEC_UNITS if name == 'program' else GADGET_SPEC_UNITS)
            specs[name] = fields(match[1], units, FACTORY_UNITS if is_factory else ('qubits', 'runtime'),
                                 line, symbolic=not is_factory)
            if i < len(lines) and lines[i][0] > 0 and lines[i][1].startswith('resource_interface'):
                if name == 'program' or name in FACTORY_SPECS:
                    fail('GADGET_INTERFACE', 'resource_interface belongs to a gadget spec', line)
                interfaces[name] = public_interface.parse(lines[i][1], fail, lines[i][2])
                i += 1
            # `round_body <gadget>(<literal arguments>)` under a maintenance contract: accepted, not read here.
            if i < len(lines) and lines[i][0] > 0 and lines[i][1].startswith('round_body '):
                if not re.fullmatch(r'maintenance([.@].*)?', name):
                    fail('SPEC_SYNTAX', 'round_body belongs to a maintenance contract', lines[i][2])
                i += 1
            if name != 'program' and name not in FACTORY_SPECS and GADGET_SERVICES.keys() & specs[name].keys():
                missing = GADGET_SERVICES.keys() - specs[name].keys()
                if missing:
                    fail('GADGET_PROFILE', f'{name}: incomplete service profile; missing '
                         f'{sorted(missing)}', line)
        elif re.fullmatch(r'maintenance\s+(background|none|explicit(\s+\w+\(.*\))?)', text):
            # the maintenance mode declaration: accepted; this reader has no maintenance rule
            pass
        elif text.startswith('params '):
            if params:
                fail('PARAMETER', 'duplicate params declaration', line)
            params = split(text[7:])
            if len(params) != len(set(params)):
                fail('PARAMETER', 'duplicate parameter name', line)
        elif text.startswith('witness '):
            for item in split(text[8:]):
                match = re.fullmatch(r'(\w+)\s*=\s*(\d+)', item)
                if not match or match[1] in witness:
                    fail('WITNESS', 'expected unique parameter=natural witness', line)
                witness[match[1]] = int(match[2])
        elif text.startswith('gadget '):
            match = re.fullmatch(r'gadget\s+([^\s:\[\](),]+)\[(.*)\]\((.*)\)\s+spans\s+(.+):', text)
            if not match or match[1] in gadgets:
                fail('GADGET', 'expected unique gadget with widths, formals and span', line)
            nodes, i = block(i, 0)
            formals = split(match[3])
            if len(formals) != len(set(formals)) or not nodes:
                fail('GADGET', 'duplicate formals or empty gadget body', line)
            gadgets[match[1]] = Gadget(match[1], match[2], formals, match[4], nodes, line)
        elif text.startswith('program['):
            match = re.fullmatch(r'program\[(.*)\]:', text)
            if body is not None or not match:
                fail('PROGRAM', 'expected exactly one program declaration', line)
            widths = match[1]
            body, i = block(i, 0)
        elif re.fullmatch(r'resource\s*\{.*\}', text):
            # Compiler opcode census is descriptive metadata, never a resource contract.
            continue
        else:
            fail('SYNTAX', f'unknown top-level construct: {text[:100]}', line)
    missing = []
    if not machine:
        missing.append('machine')
    if body is None or not body:
        missing.append('nonempty program body')
    if 'program' not in specs:
        missing.append('spec program')
    if missing:
        fail('MISSING_SPEC', 'missing required declarations: ' + ', '.join(missing))
    if set(witness) != set(params):
        fail('WITNESS', 'witness must bind exactly the declared parameters')
    for name in gadgets:
        if name not in specs:
            fail('MISSING_SPEC', f'missing spec {name}', gadgets[name].line)
    if set(specs) - {'program', *FACTORY_SPECS} - gadgets.keys():
        fail('SPEC', 'specification names a nonexistent gadget')
    for name, spec in specs.items():
        scope = set(params) | (set(gadgets[name].formals) if name in gadgets else set())
        if name in interfaces:
            for value in interfaces[name].values():
                names = set(re.findall(r"[A-Za-z_][A-Za-z_0-9']*", value))
                unknown = names - scope - {'none', 'total', 'data', 'ancilla', 'c', 'syndrome', 'local'}
                if unknown:
                    fail('UNBOUND_PARAMETER', f'{name}: undeclared interface parameters {sorted(unknown)}')
        for value in spec.values():
            if isinstance(value, ResourceQuantity) and value.names() - scope:
                fail('UNBOUND_PARAMETER', f'{name}: undeclared resource parameters '
                     f'{sorted(value.names() - scope)}', value.line)
    for key in TIMINGS.values():
        if machine[key] == 0:
            fail('DURATION', f'{key} must be positive')
    for key, value in holds.items():
        if value != machine[HOLD_KEYS[key]]:
            fail('HEADER_MISMATCH', f'hold {key}={value} disagrees with machine')
    for key, machine_key in (('react', 'decoder_latency_ns'), ('factories', 'factories')):
        if key in schedule and schedule[key] != machine[machine_key]:
            fail('HEADER_MISMATCH', f'schedule {key} disagrees with machine')
    return Source(str(path), hashlib.sha256(raw).hexdigest(), machine, specs, params,
                  witness, widths, gadgets, body, interfaces)


def time_expr(text, env, line):
    match = re.fullmatch(r'(.+?)\s+(ns|us|µs|ms|s)', text.strip())
    if not match:
        fail('UNIT', f'expected explicit time unit: {text}', line)
    return expr(match[1], env, line) * SCALES[match[2]]


def register_widths(text, env, line=0):
    widths = {}
    for entry in split(text):
        if ':' not in entry:
            fail('DECLARATION', f'malformed register declaration: {entry}', line)
        name, value = entry.split(':', 1)
        name = name.strip()
        if name not in ('data', 'ancilla', 'c', 'syndrome') or name in widths:
            fail('DECLARATION', 'unknown or duplicate register declaration', line)
        widths[name] = expr(value, env, line)
    if set(widths) != {'data', 'ancilla', 'c', 'syndrome'}:
        fail('DECLARATION', 'declare data, ancilla, c and syndrome register sizes', line)
    return widths


def sites(text, env, line, fallback=1, records=False, limit=1000000, allow_empty=False):
    result = []
    for item in split(text):
        match = re.fullmatch(r'(?:([XYZ]|source)\s+)?([A-Za-z]+)\[(.*)\]', item)
        names = SOURCE_REGS if match and match[1] == 'source' else REGS
        if not match or match[2] not in names:
            fail('OPERAND', f'invalid register operand: {item}', line)
        reg = names[match[2]]
        if (reg in ('c', 'syndrome') or reg in SOURCE_REGS.values()) != records:
            fail('OPERAND', f'wrong register kind: {item}', line)
        indices = split(match[3], ':')
        if len(indices) not in (1, 2):
            fail('OPERAND', f'invalid range: {item}', line)
        lo = expr(indices[0], env, line)
        hi = expr(indices[1], env, line) if len(indices) == 2 else lo + fallback - 1
        if hi < lo:
            if allow_empty:
                continue
            fail('EMPTY_RANGE', f'reversed or empty range: {item}', line)
        if hi - lo + 1 > limit:
            fail('EXECUTION_LIMIT', 'operand expansion exceeds limit', line)
        result += [(reg, i) for i in range(lo, hi + 1)]
    if len(result) != len(set(result)):
        fail('DUPLICATE_OPERAND', f'duplicate physical identity in {text}', line)
    return tuple(result)


@dataclass
class Op:
    kind: str
    start: int
    duration: int
    qubits: tuple
    work: tuple
    reads: tuple
    writes: tuple
    arg: int | str | None
    adaptive: bool
    line: int
    stack: tuple
    frames: tuple
    uid: int
    order: int = 0
    input_ns: int | None = None

    @property
    def end(self): return self.start + self.duration


@dataclass
class Call:
    uid: int
    name: str
    start: int
    end: int
    line: int
    parents: tuple
    ops: list
    order: int = 0
    interface_key: tuple = ()
    borrowed_interface: tuple = ()
    private_interface: tuple = ()
    private_slots: object = None
    env: dict = field(default_factory=dict)


def _call_ports(call):
    introduced, borrowed = set(), set()
    for op in sorted(call.ops, key=lambda o: (o.start, o.uid)):
        uses = () if op.kind == 'request_ancilla' else op.qubits
        borrowed.update(set(uses) - introduced)
        introduced.update(op.qubits if op.kind == 'request_ancilla' else op.work)
    return introduced, borrowed


def parse_op(text, start, source, env, node, stack, frames, uid):
    reads, writes, work, pre = (), (), (), ''
    if text.startswith(('c[', 'syndrome[', 's[', 'source ')) and '->' in text:
        prefix, text = text.split('->', 1)
        reads = sites(prefix.strip(), env, node.line, records=True)
        text = text.strip()
    if '->' in text:
        text, suffix = text.split('->', 1)
        writes = sites(suffix.strip(), env, node.line, records=True)
    if ' with ' in text:
        text, suffix = text.split(' with ', 1)
        work = sites(suffix.strip(), env, node.line)
    if re.search(r'\badaptive\b', text):
        fail('LEGACY_ADAPTIVE', 'adaptive flags are not in the current SysProg grammar; '
             'use the explicit record-dependent instruction or retained guard', node.line)
    adaptive = False
    if 'request_magic' in text:
        pre, text = text.split('request_magic', 1)
        text = 'request_magic ' + text.strip()
    tokens = text.split(None, 1)
    if not tokens:
        fail('OPCODE', 'missing instruction after timestamp or record prefix', node.line)
    kind, rest = tokens[0], tokens[1] if len(tokens) > 1 else ''
    arg = None
    input_ns = None
    if kind == 'decode_syndrome' and 'input_ns=' in rest:
        match = re.fullmatch(r'(.*?)\s+input_ns=(.*?)\s+ns(?:\s+(.*))?', rest)
        if not match:
            fail('OPCODE', 'decoder input_ns requires an expression and explicit ns unit', node.line)
        rest = match[1] + (' ' + match[3] if match[3] else '')
        input_ns = expr(match[2], env, node.line)
        if input_ns <= 0:
            fail('DECODE_INPUT_TIME', 'decoder input transfer must take positive time', node.line)
    if kind in ('idle_extract', 'ppm_rotate'):
        fail('IMPLEMENTATION_REQUIRED', f'{kind} is opaque: expand it into physical instructions '
             'with explicit preparation, gates, measurement and decoding', node.line,
             time=start, stack=stack)
    if kind in ('request_ancilla', 'release_ancilla', 'decode_syndrome'):
        key = 'rounds' if kind == 'decode_syndrome' else 'count'
        match = re.fullmatch(key + r'=(.*?)(?=\s+(?:data|ancilla|a|d)\[|$)(.*)', rest)
        if not match:
            fail('OPCODE', f'{kind} requires {key}=expression', node.line)
        arg, rest = expr(match[1], env, node.line), match[2].strip()
        if arg == 0:
            fail('COUNT', f'{kind} requires a positive {key}', node.line)
    elif kind == 'measure':
        match = re.fullmatch(r'basis=([XZ])\s+(.+)', rest)
        if not match:
            fail('OPCODE', 'measurement requires basis=X or basis=Z and one qubit', node.line)
        arg, rest = match[1], match[2]
    elif kind == 'request_magic':
        match = re.fullmatch(r'state=(\|(?:T|CCZ|AutoCCZ)>)(?:\s+(.+))?', rest)
        if not match:
            fail('OPCODE', 'magic request requires state=|T>, state=|CCZ> or state=|AutoCCZ>', node.line)
        if pre.strip() and match[2]:
            fail('OPERAND', 'magic output must appear once, before or after the opcode', node.line)
        arg, rest = match[1], pre.strip() or (match[2] or '')
    elif kind == 'parity':
        match = re.match(r'bits=(\S+)\s', rest + ' ')
        if not match:
            fail('PARITY', 'parity requires bits=N', node.line)
        arg, rest = expr(match[1], env, node.line), ''
        if arg == 0 or not reads or len(writes) != 1 or arg > len(reads):
            fail('PARITY', 'parity reads 1..hull record bits and writes one record', node.line)
    elif kind not in ('H', 'S', 'X', 'Z', 'Sdg', 'CNOT', 'CZ', 'CY', 'route', 'pauli_frame_update'):
        fail('OPCODE', f'unknown or unsupported opcode {kind}', node.line)
    qubits = sites(rest, env, node.line,
                   fallback=arg if kind in ('request_ancilla', 'release_ancilla') else 1)
    duration = 0 if kind == 'release_ancilla' else source.machine[next(
        key for names, key in TIMINGS.items() if kind in names.split())]
    if input_ns is not None:
        duration += input_ns
    if kind == 'request_magic':
        # Factory holds (owner decision 2026-10-07): held for the factory's own latency; the
        # machine-wide magic_state_latency_ns stays the upper limit and the value without one.
        factory = chosen_factory(source.specs, arg) or {}
        if factory.get('latency', 0) > 0:
            duration = factory['latency']
    return Op(kind, start, duration, qubits, work, reads, writes, arg, adaptive,
              node.line, stack, frames, uid, input_ns=input_ns)


def expand(source, max_ops=1000000):
    return _expand(source, max_ops)


def _expand(source, max_ops=1000000, choose_guard=None, call_interfaces=None):
    ops, calls = [], []
    visited = 0
    def walk(nodes, env, offset, stack=(), frames=()):
        nonlocal visited
        for node in nodes:
            visited += 1
            if visited > max_ops:
                fail('EXECUTION_LIMIT', f'expansion exceeds --max-ops {max_ops}', node.line)
            if node.text == 'skip' and not node.children:
                continue
            if node.text.startswith('when ') and node.text.endswith(':'):
                if choose_guard is None:
                    fail('UNSUPPORTED_CONTROL', f'unsupported statement: {node.text}', node.line)
                if not node.children:
                    fail('EMPTY_BODY', 'guard requires a body', node.line)
                groups = [sites(band, env, node.line, records=True, allow_empty=True)
                          for band in split(node.text[5:-1])]
                if not groups:
                    fail('OPERAND', 'empty guard selector', node.line)
                if choose_guard(node, env, offset, stack):
                    walk(node.children, env, offset, stack, frames)
                continue
            loop = re.fullmatch(r'for\s+(.+?)\s*(?:<=|≤)\s*(\w+)\s*<\s*(.+?)\s+every\s+(.+):', node.text)
            if loop:
                lo, hi = expr(loop[1], env, node.line), expr(loop[3], env, node.line)
                period = time_expr(loop[4], env, node.line)
                if not node.children:
                    fail('EMPTY_BODY', 'loop requires an explicit body', node.line)
                if hi - lo > max_ops:
                    fail('EXECUTION_LIMIT', 'loop exceeds expansion limit', node.line)
                for index in range(lo, hi):
                    walk(node.children, {**env, loop[2]: index}, offset + (index - lo) * period,
                         stack + (f'{loop[2]}={index}',), frames)
                continue
            match = re.fullmatch(r'@(.+?)\s+(ns|us|µs|ms|s)\s+(.+)', node.text)
            if not match or node.children:
                fail('UNSUPPORTED_CONTROL', f'unsupported statement: {node.text}', node.line)
            start = offset + expr(match[1], env, node.line) * SCALES[match[2]]
            text = match[3]
            call = re.fullmatch(r'call\s+([^\s:\[\](),]+)\((.*)\)', text)
            if call:
                name = call[1]
                if name not in source.gadgets:
                    fail('UNKNOWN_GADGET', f'no gadget named {name}', node.line)
                gadget = source.gadgets[name]
                args = [expr(item, env, node.line) for item in split(call[2])]
                if len(args) != len(gadget.formals):
                    fail('ARITY', f'{name} expects {len(gadget.formals)} arguments', node.line)
                ancestors = [calls[i] for i in frames if calls[i].name == name]
                if ancestors:
                    if calls[frames[-1]].name != name:
                        fail('RECURSION', f'unsupported mutual recursion through {name}', node.line)
                    chain = [[call.env[formal] for formal in gadget.formals]
                             for call in ancestors] + [args]
                    if not any(all(0 <= after[i] < before[i]
                                   for before, after in zip(chain, chain[1:]))
                               for i in range(len(args))):
                        fail('RECURSION', f'{name} lacks a consistently decreasing natural parameter', node.line)
                if len(frames) >= 256:
                    fail('RECURSION_LIMIT', 'more than 256 active gadget calls', node.line)
                local = {**source.witness, **dict(zip(gadget.formals, args))}
                declared = register_widths(gadget.widths, local, gadget.line)
                span = time_expr(gadget.span, local, node.line)
                if frames:
                    parent = calls[frames[-1]]
                    if start < parent.start or start + span > parent.end:
                        fail('CALL_SPAN', f'{name} returns at {start + span} ns, outside '
                             f'parent {parent.name} interval [{parent.start}, {parent.end})',
                             node.line, time=start, stack=stack, parent_line=parent.line)
                cid, first = len(calls), len(ops)
                key = (name, tuple(args), start, node.line, stack)
                current = Call(cid, name, start, start + span, node.line, frames, [], visited,
                               interface_key=key, env=local)
                if name in source.interfaces:
                    authored = public_interface.resolve(source.interfaces[name], local,
                                                        sites, expr, fail, node.line)
                    current.borrowed_interface = tuple(sorted(authored['borrows']))
                    current.private_interface = tuple(sorted(authored['private']))
                    current.private_slots = authored['slots']
                if call_interfaces is not None:
                    if key not in call_interfaces:
                        fail('GADGET_INTERFACE', 'missing dynamic call interface', node.line)
                    interface = call_interfaces[key]
                    if name in source.interfaces and (
                            set(interface['borrowed']) != authored['borrows'] or
                            set(interface['private']) != authored['private'] or
                            interface['slots'] != authored['slots']):
                        fail('GADGET_INTERFACE', 'dynamic interface disagrees with authored spec', node.line)
                    current.borrowed_interface = tuple(sorted(interface['borrowed']))
                    current.private_interface = tuple(sorted(interface['private']))
                    current.private_slots = interface['slots']
                calls.append(current)
                walk(gadget.body, local, start, stack + (f'{name}@{start}ns',), frames + (cid,))
                calls[cid].ops = ops[first:]
                # Callee widths count its footprint; base arguments relocate those identities
                # inside the program registers. They are not absolute address ceilings.
                touched = set(k for op in ops[first:]
                              for k in op.qubits + op.work + op.reads + op.writes)
                for reg, width in declared.items():
                    if sum(key[0] == reg for key in touched) > width:
                        fail('GADGET_BOUNDS', f'{name}: {reg} footprint exceeds declared width',
                             node.line, stack=stack)
                for op in ops[first:]:
                    if op.start < start or op.end > start + span:
                        fail('CALL_SPAN', f'{name} operation ends at {op.end}, outside '
                             f'call interval [{start}, {start + span})', op.line, stack=op.stack)
            else:
                op = parse_op(text, start, source, env, node, stack, frames, len(ops))
                op.order = visited
                ops.append(op)
    walk(source.body, source.witness, 0)
    return ops, calls


FACTORY_SPECS = ('factory', 'factory_ccz', 'factory_autoccz')


def chosen_factory(specs, state):
    """The factory contract a magic request draws on, as the OCaml VM chooses it: `factory_ccz` for
    |CCZ> when declared, `factory_autoccz` for |AutoCCZ>, otherwise `factory`."""
    if state == '|CCZ>' and 'factory_ccz' in specs:
        return specs['factory_ccz']
    if state == '|AutoCCZ>':
        return specs.get('factory_autoccz')
    return specs.get('factory')


def rates(op, factory):
    result = dict.fromkeys(CAPACITIES[1:], 0)
    result['max_parallel_gates'] = int(op.kind in ('H', 'S', 'X', 'Z', 'Sdg', 'CNOT', 'CZ', 'CY'))
    result['decoders'] = int(op.kind == 'decode_syndrome')
    def rate(count): return (1000 * count + op.duration - 1) // op.duration if op.duration else 0
    traffic = (op.arg if op.kind == 'parity' else len(op.reads)) + len(op.writes)
    result['classical_data_bandwidth'] = ((1000 * traffic + op.input_ns - 1) // op.input_ns
        if op.input_ns is not None else rate(traffic))
    result['qubit_routing_bandwidth'] = rate(len(op.qubits)) if op.kind == 'route' else 0
    result['ancilla_bandwidth'] = rate(len(op.qubits) if op.kind == 'request_ancilla' else len(op.work))
    if op.kind == 'request_magic':
        result['factories'] = 1
        for key, field in (('max_parallel_gates', 'gates'), ('decoders', 'decoders'),
                           ('classical_data_bandwidth', 'classical_data_bandwidth'),
                           ('qubit_routing_bandwidth', 'qubit_routing_bandwidth')):
            result[key] += factory[field]
    return result


def reservation_peaks(entries, capacity, code, scope):
    """Audit full service reservations; exits precede entries at a shared boundary."""
    events, active = [], {}
    for i, (start, end, demand, line, label) in enumerate(entries):
        if end <= start:
            continue
        events.extend([(start, 1, i), (end, 0, i)])
    used = dict.fromkeys(CAPACITIES[1:], 0)
    peaks = used.copy()
    for time, opening, i in sorted(events):
        start, end, demand, line, label = entries[i]
        if not opening:
            active.pop(i)
            for key, value in demand.items():
                used[key] -= value
            continue
        active[i] = (line, label)
        for key, value in demand.items():
            used[key] += value
            if used[key] > capacity[key]:
                fail(code, f'{scope}: reserved {key} demand {used[key]} exceeds {capacity[key]}',
                     line, time=time, resource=key, required=used[key], capacity=capacity[key],
                     contributors=[{'line': l, 'scope': s} for l, s in active.values()])
            peaks[key] = max(peaks[key], used[key])
    return peaks


def check_call_services(source, ops, calls):
    """Check each callee once, then replace its subtree by its declared full-window profile.

    Every called gadget requires all six authored service fields.
    A parent with a profile must pay its children's complete reservations, not their idle gaps.
    Each primitive appears in exactly one direct bucket, preventing parent/child double counting.
    """
    direct = {None: []}
    children = {None: []}
    for call in calls:
        direct[call.uid], children[call.uid] = [], []
        children[call.parents[-1] if call.parents else None].append(call.uid)
    for op in ops:
        owner = op.frames[-1] if op.frames else None
        direct[owner].append((op.start, op.end, rates(op, chosen_factory(source.specs, op.arg)),
                              op.line, '/'.join(op.stack) or 'program'))
    exported, profiles = {}, {}
    for call in reversed(calls):
        entries = direct[call.uid] + [entry for child in children[call.uid]
                                     for entry in exported[child]]
        spec = call_spec(source, call)
        if GADGET_SERVICES.keys() <= spec.keys():
            profile = {axis: spec[key] for key, axis in GADGET_SERVICES.items()}
            actual = reservation_peaks(entries, profile, 'GADGET_SERVICE_BUDGET', call.name)
            profiles[call.uid] = dict(declared=profile, implementation_peaks=actual)
            exported[call.uid] = [(call.start, call.end, profile, call.line, call.name)]
        else:
            missing = sorted(GADGET_SERVICES.keys() - spec.keys())
            fail('GADGET_PROFILE', f'{call.name}: called gadget lacks service fields {missing}',
                 call.line, time=call.start)
    entries = direct[None] + [entry for child in children[None] for entry in exported[child]]
    peaks = reservation_peaks(entries, source.machine, 'CALL_SERVICE_CAPACITY', 'program')
    return peaks, profiles


def check_call_memory(source, ops, calls, contracts, data_width):
    """Execute direct scope operations and opaque child entry/return events.

    Callee interiors are checked once and replaced by a constant private reservation until return.
    Borrowed inputs already belong to the caller. Returned private identities become caller-owned.
    """
    direct, children = {None: []}, {None: []}
    for call in calls:
        direct[call.uid], children[call.uid] = [], []
        children[call.parents[-1] if call.parents else None].append(call)
    for op in ops:
        direct[op.frames[-1] if op.frames else None].append(op)
    exported = {}

    def scope(owner, inputs):
        label = 'program' if owner is None else calls[owner].name
        events = [(op.start, 1, op.order, 0, 'op', op) for op in direct[owner]]
        for call in children[owner]:
            events.append((call.start, 1, call.order, 0, 'enter', call))
            events.append((call.end, 0 if call.start < call.end else 1,
                           call.order, 1, 'exit', call))
        outside, active = dict.fromkeys(inputs, 0), {}
        peak = len(outside)
        limit = (resolve_spec(source.specs['program'], source.witness) if owner is None
                 else call_spec(source, calls[owner]))['qubits']

        def observe(time, line):
            nonlocal peak
            demand = len(outside) + sum(frame['slots'] for frame in active.values())
            peak = max(peak, demand)
            details = dict(time=time, resource='qubits', required=demand,
                           contributors=[calls[cid].name for cid in active])
            if owner is None and demand > source.machine['qubits']:
                fail('CALL_QUBIT_CAPACITY', f'program reserves {demand} qubits across active calls',
                     line, capacity=source.machine['qubits'], **details)
            if demand > limit:
                fail('PROGRAM_MEMORY_BUDGET' if owner is None else 'GADGET_MEMORY_BUDGET',
                     f'{label}: full call memory peak {demand} exceeds {limit}',
                     line, capacity=limit, **details)

        observe(0, 0 if owner is None else calls[owner].line)
        for time, _, _, _, kind, item in sorted(events, key=lambda event: event[:4]):
            def error(message):
                fail('CALL_MEMORY_OWNERSHIP', f'{label}: {message}', item.line, time=time)
            if kind == 'op':
                touched = set(item.qubits + item.work)
                if any(touched & frame['footprint'] for frame in active.values()):
                    error('direct operation touches an active child footprint')
                opens = set(item.qubits if item.kind == 'request_ancilla' else item.work)
                uses = set() if item.kind == 'request_ancilla' else set(item.qubits)
                if any(key not in outside or outside[key] > time for key in uses):
                    error('operation uses an unavailable caller allocation')
                if opens & outside.keys():
                    error('operation opens an already owned identity')
                if item.kind == 'release_ancilla':
                    for key in uses: del outside[key]
                else:
                    for key in uses: outside[key] = item.end
                for key in opens: outside[key] = item.end
            elif kind == 'enter':
                frame = exported[item.uid]
                if any(key not in outside or outside[key] > time for key in frame['borrowed']):
                    error('child borrows an unavailable caller allocation')
                if frame['private'] & outside.keys():
                    error('child private footprint aliases a caller allocation')
                if any(frame['footprint'] & other['footprint'] for other in active.values()):
                    error('child footprints overlap')
                for key in frame['borrowed']: outside[key] = item.end
                active[item.uid] = frame
            else:
                frame = active.pop(item.uid)
                if frame['outputs'] & outside.keys():
                    error('returned private allocations alias the caller')
                for key in frame['outputs']: outside[key] = item.end
            observe(time, item.line)
        if active:
            fail('CALL_MEMORY_OWNERSHIP', f'{label}: unfinished call frame')
        return peak, set(outside)

    for call in reversed(calls):
        contract = contracts[call.uid]
        peak, final = scope(call.uid, contract['borrowed'])
        if peak < contract['physical_peak']:
            fail('CALL_MEMORY_REFINEMENT',
                 f'{call.name}: private reservation underestimates physical allocation',
                 call.line, required=contract['physical_peak'], capacity=peak, time=call.start)
        if final != contract['borrowed'] | contract['outputs']:
            fail('CALL_MEMORY_OWNERSHIP', f'{call.name}: summary and physical return disagree',
                 call.line, time=call.end)
        slots = peak-len(contract['borrowed'])
        if call.private_slots is not None:
            if slots > call.private_slots:
                fail('GADGET_INTERFACE', f'{call.name}: private reservation exceeds interface',
                     call.line, required=slots, capacity=call.private_slots)
            slots = call.private_slots
            peak = len(contract['borrowed']) + slots
            if peak > call_spec(source, call)['qubits']:
                fail('GADGET_INTERFACE', f'{call.name}: authored reservation exceeds qubit spec',
                     call.line, required=peak, capacity=call_spec(source, call)['qubits'])
        exported[call.uid] = dict(contract, peak=peak, slots=slots,
                                  footprint=contract['borrowed'] | contract['private'])
    peak, _ = scope(None, {('data', i) for i in range(data_width)})
    return peak, exported


def check_lower_claims(source, operations, data_floor, spec, scope):
    """Conservative schedule-independent floors. Never use starts or measured finish.

    A measurement producing a decoded record must finish before that decoder.
    Service work is demand times duration divided by the actual machine capacity.
    This is an independent audit of a claim; a Lean certificate is still required.
    """
    if not any(key in spec for key in ('qubits_min', 'runtime_min')):
        return None
    if not all(key in spec for key in ('qubits_min', 'runtime_min')):
        fail('LOWER_SPEC', f'{scope}: both qubits_min and runtime_min are required')
    pending = list(source.body)
    for gadget in source.gadgets.values():
        pending.extend(gadget.body)
    while pending:
        node = pending.pop()
        if node.text.startswith('when '):
            fail('LOWER_BOUND_UNSUPPORTED', 'lower-bound audit needs a minimum over runtime '
                 'branches; one simulated branch is insufficient', node.line)
        pending.extend(node.children)
    return _check_lower_claims_on_trace(source, operations, data_floor, spec, scope)


def _check_lower_claims_on_trace(source, operations, data_floor, spec, scope):
    """Local evidence for one trace; guarded admission requires checking every path.

    Only the bounded all-path auditor uses this directly. A failure on any path, including
    an empty or skipped body, rejects the authored lower claim for the whole program.
    """
    if not any(key in spec for key in ('qubits_min', 'runtime_min')):
        return None
    if not all(key in spec for key in ('qubits_min', 'runtime_min')):
        fail('LOWER_SPEC', f'{scope}: both qubits_min and runtime_min are required')
    produced = {}
    causal = max((op.duration for op in operations), default=0)
    work = dict.fromkeys(CAPACITIES[1:], 0)
    released = dict.fromkeys(CAPACITIES[1:], None)
    for op in operations:
        ready = 0
        if op.kind == 'measure':
            for record in op.writes:
                produced[record] = op.duration
        if op.kind == 'decode_syndrome':
            ready = max((produced.get(key, 0) for key in op.reads), default=0)
            causal = max(causal, ready + op.duration)
        for axis, demand in rates(op, source.specs.get('factory', {})).items():
            amount = demand * op.duration
            work[axis] += amount
            if amount:
                # Every charged job starts at or after this common causal release floor.
                # Unknown producers and non-decoder jobs contribute zero, never a guess.
                released[axis] = ready if released[axis] is None else min(released[axis], ready)
    service = {axis: (amount + source.machine[axis] - 1) // source.machine[axis]
               for axis, amount in work.items() if source.machine[axis] > 0}
    after_release = {axis: (released[axis] or 0) + duration
                     for axis, duration in service.items()}
    time_floor = max([causal, *after_release.values()])
    # A release requires every named, distinct identity to be live simultaneously.
    # This uses instruction operands, never the chosen schedule's observed peak.
    release_floor = max((len(set(op.qubits)) for op in operations
                         if op.kind == 'release_ancilla'), default=0)
    qubit_floor = max(data_floor, release_floor)
    if spec['qubits_min'] > qubit_floor or spec['runtime_min'] > time_floor:
        fail('LOWER_BOUND_UNSUPPORTED', f'{scope}: claimed lower bound exceeds the available '
             f'schedule-independent evidence (qubits={qubit_floor}, time={time_floor} ns)',
             evidence_qubits=qubit_floor, evidence_time_ns=time_floor)
    if spec['qubits_min'] > spec['qubits'] or spec['runtime_min'] > spec['runtime']:
        fail('LOWER_SPEC', f'{scope}: lower bound exceeds upper bound')
    return dict(qubits=qubit_floor, release_qubits=release_floor,
                causal_time_ns=causal, service_time_ns=service,
                service_release_ns=released, released_service_time_ns=after_release,
                time_ns=time_floor, semantics='schedule-independent evidence; not a Lean proof')


def execute(source, max_ops=1000000):
    return _execute(source, max_ops)


def _execute(source, max_ops=1000000, choose_guard=None, call_interfaces=None,
             *, _lower_claim_checker=check_lower_claims):
    if max_ops < 1:
        fail('EXECUTION_LIMIT', '--max-ops must be positive')
    ops, calls = _expand(source, max_ops, choose_guard, call_interfaces)
    widths = register_widths(source.widths, source.witness)
    # Only persistent data is materialized from its declaration. Ancilla/record widths are
    # SSA address bounds, potentially enormous after nested calls; they are not live storage.
    if widths['data'] > max_ops:
        fail('EXECUTION_LIMIT', 'persistent data width exceeds execution limit')
    # Preserve the emitted per-identity order while scheduling independent scopes chronologically.
    prior = {}
    for op in ops:
        for key in op.qubits + op.work + op.reads + op.writes:
            if key in prior and op.start < prior[key].start:
                fail('DEPENDENCY_ORDER', f'{key} moves backwards relative to line {prior[key].line}',
                     op.line, time=op.start, stack=op.stack)
            prior[key] = op
    ordered = sorted(ops, key=lambda op: (op.start, op.uid))
    # Entire call footprints are exclusive, even if their internal active windows are disjoint.
    check_call_ownership(ordered, calls, fail)
    live = {('data', i): (0, None) for i in range(widths['data'])}
    # Releasing physical storage does not make its virtual SSA name fresh again.
    # Retain factory workspace as well as explicit allocation identities.
    allocated = {}
    peak, finish = len(live), 0
    records, routes = {}, []
    used = dict.fromkeys(CAPACITIES[1:], 0)
    peaks = used.copy()
    active, events = {}, []
    if peak > source.machine['qubits']:
        fail('QUBIT_CAPACITY', 'initial data register exceeds physical qubit capacity',
             required=peak, capacity=source.machine['qubits'], time=0)
    for op in ordered:
        def error(code, message, **details):
            fail(code, message, op.line, time=op.start, stack=op.stack, **details)
        for key in op.qubits + op.work + op.reads + op.writes:
            if key[0] in widths and key[1] >= widths[key[0]]:
                error('REGISTER_BOUNDS', f'{key} exceeds declared width {widths[key[0]]}')
        if op.adaptive and not op.reads:
            error('ADAPTIVE_INPUT', 'adaptive instruction has no controlling record')
        if op.work and op.kind != 'request_magic':
            error('WORKSPACE', 'only request_magic acquires implicit workspace')
        if op.kind in ('request_ancilla', 'release_ancilla'):
            if len(op.qubits) != op.arg or any(k[0] != 'ancilla' for k in op.qubits):
                error('ALLOCATION_SHAPE', 'count must equal the named physical ancilla range')
        if op.kind in ('H', 'S', 'X', 'Z', 'Sdg', 'measure') and len(op.qubits) != 1:
            error('ARITY', f'{op.kind} requires exactly one physical qubit')
        if op.kind in ('CNOT', 'CZ', 'CY') and len(op.qubits) != 2:
            error('ARITY', f'{op.kind} requires exactly two physical qubits')
        if op.kind == 'route' and len(op.qubits) < 2:
            error('ARITY', 'route requires at least two distinct qubits')
        factory = chosen_factory(source.specs, op.arg) if op.kind == 'request_magic' else None
        if op.kind == 'request_magic':
            if not factory:
                error('FACTORY_SPEC', 'request_magic requires spec factory')
            if not op.work or any(k[0] != 'ancilla' for k in op.work):
                error('FACTORY_WORKSPACE', 'factory must acquire explicit private ancilla workspace')
            if len(op.qubits) != factory['output_qubits'] or not op.qubits:
                error('FACTORY_OUTPUT', 'magic output width disagrees with factory contract')
            if len(op.work) < factory['workspace_qubits'] or factory['workspace_qubits'] == 0:
                error('FACTORY_WORKSPACE', 'workspace is smaller than factory contract')
            if not 0 < factory['latency'] <= op.duration:
                error('FACTORY_LATENCY', 'scheduled factory interval is below contracted latency')
        opens = op.qubits if op.kind == 'request_ancilla' else op.work
        uses = () if op.kind == 'request_ancilla' else op.qubits
        for key in opens:
            if key in live:
                error('DOUBLE_ALLOCATION', f'{key} is already allocated')
            if key in allocated:
                error('SSA_REALLOCATION', f'{key} reuses a retired allocation identity',
                      earlier_line=allocated[key])
        for key in opens:
            allocated[key] = op.line
        if set(opens).intersection(uses):
            error('WORKSPACE_ALIAS', 'factory output and private workspace overlap')
        for key in uses:
            if key not in live:
                error('USE_BEFORE_ALLOCATION', f'{key} has not been allocated or was released')
            if live[key][0] > op.start:
                error('QUBIT_BUSY', f'{key} is not ready until {live[key][0]} ns',
                      earlier_line=live[key][1])
        if op.kind in ('CNOT', 'CZ', 'CY'):
            if not any(end <= op.start and set(op.qubits) <= keys for keys, end in routes):
                error('ROUTE_REQUIRED', 'two-qubit gate has no completed route for both operands')
        for key in op.reads:
            if key not in records or records[key][0] > op.start:
                error('RECORD_NOT_READY', f'{key} has no completed producer')
            ready, decoded = records[key]
            needs_decode = op.kind in ('pauli_frame_update', 'parity') or (
                op.kind != 'decode_syndrome' and key[0] == 'syndrome')
            if needs_decode and (decoded is None or decoded > op.start):
                error('DECODE_REQUIRED', f'{key} must finish decoding before this consumer')
        if op.kind == 'decode_syndrome' and (not op.reads or op.writes):
            error('DECODE_INPUT', 'decode requires nonempty input records and no output clause')
        if op.kind == 'measure':
            if len(op.writes) != len(op.qubits):
                error('MEASUREMENT_OUTPUT', 'each measured physical qubit must write one record')
        elif op.writes and op.kind != 'parity':
            error('RECORD_WRITER', 'only measurements and record parities produce records')
        if op.kind == 'release_ancilla' and (op.reads or op.writes):
            error('ZERO_DURATION_TRAFFIC', 'zero-duration release cannot transfer records')
        for key in op.writes:
            if key in records and key[0] not in SOURCE_REGS.values():
                error('RECORD_OVERWRITE', f'{key} is already defined')
        while events and events[0][0] <= op.start:
            _, index = heapq.heappop(events)
            for key, value in active.pop(index)[1].items(): used[key] -= value
        demand = rates(op, chosen_factory(source.specs, op.arg) if op.kind == 'request_magic' else None)
        if op.duration:
            for key, value in demand.items():
                if used[key] + value > source.machine[key]:
                    error('SERVICE_CAPACITY', f'{key}: demand {used[key] + value} '
                          f'exceeds {source.machine[key]} {UNITS[key]}', resource=key,
                          required=used[key] + value, capacity=source.machine[key],
                          contributors=[o.line for o, d in active.values() if d[key]] + [op.line])
                used[key] += value
                peaks[key] = max(peaks[key], used[key])
            active[op.uid] = (op, demand)
            heapq.heappush(events, (op.end, op.uid))
        if op.kind == 'release_ancilla':
            for key in op.qubits: del live[key]
        else:
            for key in uses + opens: live[key] = (op.end, op.line)
        peak = max(peak, len(live))
        if len(live) > source.machine['qubits']:
            error('QUBIT_CAPACITY', f'{len(live)} live qubits exceed machine capacity',
                  required=len(live), capacity=source.machine['qubits'])
        invalid = set(opens) | (set(op.qubits) if op.kind in ('route', 'release_ancilla') else set())
        routes = [(keys, end) for keys, end in routes if not keys.intersection(invalid)]
        if op.kind == 'route': routes.append((set(op.qubits), op.end))
        # A parity is computed from decoded records, so its output is final when it ends.
        for key in op.writes: records[key] = (op.end, op.end if op.kind == 'parity' else None)
        if op.kind == 'decode_syndrome':
            for key in op.reads: records[key] = (records[key][0], op.end)
        finish = max(finish, op.end)
    pending = [key for key, (_, end) in records.items() if key[0] == 'syndrome' and end is None]
    if pending:
        fail('PENDING_SYNDROME', f'undecoded syndrome outputs at return: {pending[:8]}', time=finish)
    remaining = [key for key in live if key[0] == 'ancilla']
    if remaining:
        fail('ANCILLA_LEAK', f'ancillas/workspace not explicitly released: {remaining[:8]}', time=finish)
    budget = resolve_spec(source.specs['program'], source.witness)
    if budget.get('returned_ancilla_qubits', 0) or budget.get('pending_syndrome_bits', 0):
        fail('PROGRAM_RETURN', 'a complete program must return no private ancillas or pending syndromes',
             time=finish)
    reserved_until = max([finish] + [call.end for call in calls])
    if peak > budget['qubits'] or reserved_until > budget['runtime']:
        violations = []
        if peak > budget['qubits']:
            violations.append(f"physical peak {peak} qubits exceeds program limit {budget['qubits']} qubits")
        if reserved_until > budget['runtime']:
            violations.append(f"operation/call horizon {reserved_until} ns exceeds program runtime "
                              f"{budget['runtime']} ns (primitive finish {finish} ns)")
        fail('PROGRAM_BUDGET', '; '.join(violations),
             time=reserved_until if reserved_until > budget['runtime'] else finish,
             peak_qubits=peak, final_time_ns=finish,
             reserved_until_ns=reserved_until, specification=budget)
    lower_evidence = _lower_claim_checker(source, ops, widths['data'], budget, 'program')
    summaries, memory_contracts = [], {}
    for call in calls:
        introduced, borrowed = _call_ports(call)
        local_ops = sorted(call.ops, key=lambda o: (o.start, o.uid))
        private = introduced
        if call.private_slots is not None:
            if not borrowed <= set(call.borrowed_interface):
                fail('GADGET_INTERFACE', f'{call.name}: undeclared borrowed input', call.line)
            if not introduced <= set(call.private_interface):
                fail('GADGET_INTERFACE', f'{call.name}: undeclared private identity', call.line)
            borrowed, private = set(call.borrowed_interface), set(call.private_interface)
            if borrowed & private:
                fail('GADGET_INTERFACE', f'{call.name}: borrowed/private interfaces overlap', call.line)
        owned, local_peak = set(borrowed), len(borrowed)
        for op in local_ops:
            if op.kind == 'release_ancilla':
                if borrowed.intersection(op.qubits):
                    fail('GADGET_BORROW', f'{call.name} releases a borrowed caller qubit', op.line)
                owned.difference_update(op.qubits)
            else: owned.update(op.qubits if op.kind == 'request_ancilla' else op.work)
            local_peak = max(local_peak, len(owned))
        local_time = max((o.end - call.start for o in call.ops), default=0)
        spec = call_spec(source, call)
        # Both boundary allocations must fit in every admissible implementation.
        # `owned` is reconstructed from actual allocation/release identities, not
        # from the claimed returned count or the observed intermediate peak. With
        # SSA allocation and valid lifetimes, retiming cannot change the final set.
        _lower_claim_checker(source, call.ops, max(len(borrowed), len(owned)), spec, call.name)
        if local_peak > spec['qubits'] or call.end - call.start > spec['runtime']:
            fail('GADGET_BUDGET', f'{call.name}: peak={local_peak}, runtime={local_time} ns '
                 f'exceeds its resource spec', call.line, time=call.start)
        returned = len(owned - borrowed)
        if call.name in source.interfaces:
            authored = public_interface.resolve(source.interfaces[call.name], call.env,
                                                sites, expr, fail, call.line)
            if owned - borrowed != authored['returns']:
                fail('GADGET_INTERFACE', f'{call.name}: returned identities disagree with spec', call.line)
            opened_records, external_reads, external_controls = set(), set(), set()
            for op in local_ops:
                external_reads.update(set(op.reads) - opened_records)
                external_controls.update(key for key in set(op.reads) - opened_records
                                         if op.kind == 'pauli_frame_update' or
                                         (op.kind != 'decode_syndrome' and key[0] == 'syndrome'))
                opened_records.update(op.writes)
            decoded_records = {key for op in local_ops if op.kind == 'decode_syndrome'
                               for key in op.reads}
            local_routes = []
            route_events = [(op.start, 1, op.uid, op) for op in local_ops
                            if op.frames and op.frames[-1] == call.uid]
            route_events += [(child.start, 0, child.uid, child) for child in calls
                             if child.parents and child.parents[-1] == call.uid]
            for _, event_kind, _, op in sorted(route_events, key=lambda event: event[:3]):
                if event_kind == 0:
                    child_private, child_borrowed = _call_ports(op)
                    invalid = child_private | child_borrowed
                    local_routes = [(keys, end) for keys, end in local_routes if not keys & invalid]
                    continue
                if op.kind in ('CNOT', 'CZ', 'CY') and not any(
                        end <= op.start and set(op.qubits) <= keys for keys, end in local_routes):
                    fail('GADGET_ROUTE_REQUIRED', f'{call.name}: route must be established inside gadget',
                         op.line)
                invalid = set(op.work)
                if op.kind in ('request_ancilla', 'release_ancilla', 'route'):
                    invalid.update(op.qubits)
                local_routes = [(keys, end) for keys, end in local_routes if not keys & invalid]
                if op.kind == 'route':
                    local_routes.append((set(op.qubits), op.end))
            pending_records = {key for key in opened_records if key[0] == 'syndrome'} - decoded_records
            if (external_reads != authored['reads'] or external_controls != authored['controls'] or
                    opened_records != authored['writes'] or
                    pending_records != authored['pending'] or decoded_records != authored['decodes']):
                fail('GADGET_INTERFACE', f'{call.name}: record interface disagrees with spec', call.line)
        if returned != spec.get('returned_ancilla_qubits', 0):
            fail('GADGET_RETURN', f'{call.name} returns {returned} private qubits; '
                 'declare the ownership transfer or release them before return', call.line)
        written = {key for op in call.ops for key in op.writes if key[0] == 'syndrome'}
        decoded = {key for op in call.ops if op.kind == 'decode_syndrome' for key in op.reads}
        pending_count = len(written - decoded)
        if 'pending_syndrome_bits' in spec and pending_count != spec['pending_syndrome_bits']:
            fail('GADGET_RETURN', f'{call.name} returns {pending_count} pending syndrome bits; '
                 'return specification disagrees', call.line)
        memory_contracts[call.uid] = dict(borrowed=borrowed, private=private,
                                         outputs=owned-borrowed, physical_peak=local_peak)
        summaries.append(dict(name=call.name, start_ns=call.start, end_ns=call.end,
                              peak_qubits=local_peak, execution_time_ns=local_time,
                              returned_ancilla_qubits=returned,
                              authored_interface=(
                                  {key: sorted(value) if isinstance(value, set) else value
                                   for key, value in authored.items()}
                                  if call.name in source.interfaces else None)))
    reservation_peaks_, profiles = check_call_services(source, ordered, calls)
    memory_peak, memory_profiles = check_call_memory(source, ordered, calls, memory_contracts,
                                                   widths['data'])
    for call, summary in zip(calls, summaries):
        summary['service_profile'] = profiles.get(call.uid)
        summary['reserved_peak_qubits'] = memory_profiles[call.uid]['peak']
        summary['private_reservation_qubits'] = memory_profiles[call.uid]['slots']
    return dict(status='PASS', path=source.path, source_sha256=source.sha256,
                lower_bound_evidence=lower_evidence,
                final_time_ns=finish, peak_qubits=peak, operations=len(ops),
                reserved_until_ns=reserved_until, reserved_peak_qubits=memory_peak,
                service_peaks=peaks, machine=source.machine, calls=summaries,
                reserved_service_peaks=reservation_peaks_,
                gadget_service_profiles_complete=len(profiles) == len(calls),
                missing_public_interfaces=sorted(source.gadgets.keys() - source.interfaces.keys()),
                semantics='resource/protocol simulation; no quantum-state or fault-tolerance proof')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('--json', action='store_true', help='emit structured results and errors')
    parser.add_argument('--max-ops', type=int, default=1000000)
    parser.add_argument('--require-public-interfaces', action='store_true',
                        help='refuse any gadget without an authored resource_interface')
    args = parser.parse_args(argv)
    try:
        source = parse_source(args.path)
        if args.require_public_interfaces and source.gadgets.keys() - source.interfaces.keys():
            fail('MISSING_INTERFACE', 'missing authored interfaces: ' +
                 ', '.join(sorted(source.gadgets.keys() - source.interfaces.keys())))
        result = execute(source, args.max_ops)
    except VMError as error:
        result = dict(status='FAIL', path=str(args.path), **error.info)
        if args.json: print(json.dumps(result, indent=2))
        else:
            where = f'{args.path}:{error.info["line"]}'
            print(f'{where}: {error.info["code"]} at {error.info["time_ns"]} ns: {error}', file=sys.stderr)
            if error.info['call_stack']: print('  in ' + ' / '.join(error.info['call_stack']), file=sys.stderr)
        return 1
    except (OSError, UnicodeError) as error:
        print(f'{args.path}: INPUT_ERROR: {error}', file=sys.stderr)
        return 2
    except RecursionError:
        print(f'{args.path}: EXECUTION_LIMIT: expression or call nesting is too deep', file=sys.stderr)
        return 2
    if args.json: print(json.dumps(result, indent=2))
    else:
        print(f'PASS {args.path}: final_time={result["final_time_ns"]} ns, '
              f'peak_qubits={result["peak_qubits"]}, reserved_peak_qubits={result["reserved_peak_qubits"]}, '
              f'operations={result["operations"]}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
