"""The audit-by-pieces plan of a Cain-Xu listing: every top-level statement of `program`, and the
statement that calls cxIQFT split into its gadget's top-level statements (K.J), as the record's
audit was.  usage: python cx_plan.py LISTING  ->  prints 'P:MB P:MB ...' (MB: the working set a
piece is expected to reach). The listing is read through scripts/program_sources.py."""
from pathlib import Path
import re
import sys

ROOT = next(q for q in Path(__file__).resolve().parents if (q / 'lakefile.toml').is_file())
sys.path.insert(0, str(ROOT / 'scripts'))
from program_sources import read_program  # noqa: E402

gadget_lines, cur, body = {}, None, []
for ln in read_program(sys.argv[1]).splitlines(keepends=True):
    if ln and not ln[0].isspace():
        if cur is not None:
            gadget_lines[cur] = body
        m = re.match(r'gadget (\w+)\[', ln)
        cur = m.group(1) if m else ('program' if ln.startswith('program[') else '?')
        body = []
    elif cur is not None and ln.startswith('  ') and not ln.startswith('   '):
        body.append(ln.strip())
if cur is not None:
    gadget_lines[cur] = body
plan = []
for k, s in enumerate(gadget_lines['program'], 1):
    m = re.search(r'call (\w+)\(', s)
    if m and m.group(1) == 'cxIQFT':
        plan += ['%d.%d:4400' % (k, j) for j in range(1, len(gadget_lines['cxIQFT']) + 1)]
    else:
        plan.append('%d:%d' % (k, 4800 if k == 5 else 4000))
print(' '.join(plan))
