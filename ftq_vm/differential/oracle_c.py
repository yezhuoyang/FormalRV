"""Oracle (c): how much of the harness's written-out output the Python reference VM (ftq_vm/sysprog.py) reads.

usage (repository root): python -m ftq_vm.differential.oracle_c [COUNT] [SEED]
For COUNT cases of each generator it gives the flat_inline form and the loop form to
`sysprog.parse_source` and `sysprog.execute`, and prints how many parse, how many execute, the
reference VM's error codes, and what it cannot read. It only measures; it changes nothing.
"""
import random
import sys
import tempfile
from collections import Counter
from pathlib import Path

from ftq_vm import sysprog

from .generators import GENERATORS


def attempt(text):
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / 'case.sysprog'
        p.write_text(text, encoding='utf-8', newline='')
        try:
            source = sysprog.parse_source(p)
        except Exception as e:                                  # the reference VM's own refusal to read
            return 'parse: %s: %s' % (type(e).__name__, str(getattr(e, 'info', {}).get('code', '') or e)[:70]), None
        try:
            return 'executed', sysprog.execute(source)
        except sysprog.VMError as e:
            return 'refused: %s' % e.info.get('code'), None
        except Exception as e:
            return 'execute: %s: %s' % (type(e).__name__, str(e)[:70]), None


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    count = int(argv[0]) if argv else 60
    rnd = random.Random(int(argv[1]) if len(argv) > 1 else 1)
    for name in sorted(GENERATORS):
        cases = []
        for c in GENERATORS[name](rnd):
            cases.append(c)
            if len(cases) >= count:
                break
        for form in ('flat_inline', 'loop'):
            stats = Counter(attempt(getattr(c, form)())[0] for c in cases)
            read = sum(v for k, v in stats.items() if k == 'executed' or k.startswith('refused'))
            print('%-11s %-11s %3d cases: read %3d (%3.0f%%)  %s' % (name, form, len(cases), read, 100.0 * read / len(cases),
                                                                   '; '.join('%s x%d' % kv for kv in stats.most_common(5))))


if __name__ == '__main__':
    main()
