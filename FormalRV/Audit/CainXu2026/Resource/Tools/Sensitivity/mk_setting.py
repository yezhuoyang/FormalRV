"""Make one machine setting of the sensitivity study: a copy of the paper's baseline machine (and
system spec) with one numeric machine input changed; every other input keeps its default.

usage: python mk_setting.py PAPER FIELD MULT [NAME]
       python mk_setting.py PAPER FIELD =VALUE [NAME]     (an exact integer value)
  PAPER  GE21 | G25 | CX: the baseline is D:/formalrv_work/sens-20261014/PAPER/baseline
  FIELD  a machine-block field (qubits, gate2q_ns, classical_data_bandwidth, ...), or one of
         decoder_model_overhead / decoder_model_slope (the two terms of Gidney 2025's
         `decoder_latency_model: A + B*n/624 ns`), or classical_memory (an installed capacity added
         to the machine, relative to the baseline listing's reported peak, as in the earlier screen)
  MULT   the multiplier, e.g. 0.9, 1.1, 0.25, 10; the value is round(base*MULT), at least 1
Writes PAPER/NAME/point.machine (and point.sysspec) and setting.json, NAME default
all_FIELD_xMULT (dot -> p) or all_FIELD_vVALUE. Capacity fields are also replaced in the system
spec's service ceilings that equal the baseline capacity (the authored ceilings follow the machine,
as in the earlier screen). Refuses a value equal to the baseline; a value another setting of the same
field already has is reported as `duplicate NAME` and nothing is written.
"""
import io, json, os, re, sys

ROOT = 'D:/formalrv_work/sens-20261014'
# machine field -> name of the matching ceiling in a spec's resource clause
CEILING = {'max_parallel_gates': 'gates', 'factories': 'factories', 'decoders': 'decoders',
           'classical_data_bandwidth': 'classical_data_bandwidth',
           'qubit_routing_bandwidth': 'qubit_routing_bandwidth', 'ancilla_bandwidth': 'ancilla_bandwidth',
           'qubits': 'qubits'}
# the baseline listings' reported classical-memory peaks (bits), the earlier screen's reference
MEMORY_PEAK = {'GE21': 1542936068725561, 'G25': 981741344619649}
# where the earlier screen placed the classical_memory field in each machine block (after this field)
MEMORY_AFTER = {'GE21': 'pauli_frame_update_ns', 'G25': None}


def existing(paper, field, value):
    pdir = os.path.join(ROOT, paper)
    for n in os.listdir(pdir):
        f = os.path.join(pdir, n, 'setting.json')
        if os.path.exists(f):
            s = json.load(io.open(f, encoding='utf-8'))
            if s['field'] == field and s['value'] == value:
                return n
    return None


def main():
    paper, field, arg = sys.argv[1], sys.argv[2], sys.argv[3]
    base_dir = os.path.join(ROOT, paper, 'baseline')
    machine = io.open(os.path.join(base_dir, 'point.machine'), encoding='utf-8', newline='').read()
    head, sep, rest = machine.partition('}')
    if field in ('decoder_model_overhead', 'decoder_model_slope'):
        m = re.search(r'decoder_latency_model:\s*(\d+)\s*\+\s*(\d+)\*n/(\d+)\s*ns', head)
        if not m:
            sys.exit('%s: no decoder_latency_model in the baseline machine' % paper)
        group = 1 if field == 'decoder_model_overhead' else 2
        old = int(m.group(group))
        span = (m.start(group), m.end(group))
    elif field == 'classical_memory':
        if paper not in MEMORY_PEAK:
            sys.exit('%s: no reported classical-memory peak' % paper)
        old, span = MEMORY_PEAK[paper], None
    else:
        m = re.search(r'(\b%s:\s*)(\d+)(\s*[A-Za-z/]+)' % re.escape(field), head)
        if not m:
            sys.exit('%s: field %s not declared in the baseline machine' % (paper, field))
        old, span = int(m.group(2)), (m.start(2), m.end(2))
    if arg.startswith('='):
        new, mult = int(arg[1:]), None
        name = sys.argv[4] if len(sys.argv) > 4 else 'all_%s_v%d' % (field, new)
    else:
        mult = float(arg)
        new = max(1, int(old * mult + 0.5))   # nearest integer, ties upward
        name = sys.argv[4] if len(sys.argv) > 4 else 'all_%s_x%s' % (field, ('%g' % mult).replace('.', 'p'))
    if new == old and field != 'classical_memory':
        sys.exit('%s %s %s rounds to the baseline value %d' % (paper, field, arg, old))
    dup = existing(paper, field, new)
    if dup:
        print('duplicate', dup, field, old, '->', new)
        return
    if span:
        head = head[:span[0]] + str(new) + head[span[1]:]
    else:
        # classical_memory: an installed capacity added to the machine block
        after = MEMORY_AFTER[paper]
        if after:
            m = re.search(r'\b%s:\s*\d+\s*[A-Za-z/]+' % after, head)
            head = head[:m.end()] + ', classical_memory: %d bits' % new + head[m.end():]
        else:
            head = head.rstrip() + ', classical_memory: %d bits ' % new
    out = os.path.join(ROOT, paper, name)
    os.makedirs(out, exist_ok=True)
    io.open(os.path.join(out, 'point.machine'), 'w', encoding='utf-8', newline='').write(head + sep + rest)
    spec_path = os.path.join(base_dir, 'point.sysspec')
    replaced = 0
    if os.path.exists(spec_path):
        spec = io.open(spec_path, encoding='utf-8', newline='').read()
        if field in CEILING:
            pat = re.compile(r'(\b%s:\s*)%d(\s)' % (re.escape(CEILING[field]), old))
            spec, replaced = pat.subn(lambda mm: mm.group(1) + str(new) + mm.group(2), spec)
        io.open(os.path.join(out, 'point.sysspec'), 'w', encoding='utf-8', newline='').write(spec)
    json.dump({'paper': paper, 'setting': name, 'field': field, 'multiplier': mult if mult is not None else new / old,
               'base': old, 'value': new, 'spec_ceilings_replaced': replaced,
               'reference': 'reported classical-memory peak' if field == 'classical_memory' else 'baseline machine'},
              io.open(os.path.join(out, 'setting.json'), 'w', encoding='utf-8'), indent=1)
    print(name, field, old, '->', new, 'ceilings', replaced)


main()
