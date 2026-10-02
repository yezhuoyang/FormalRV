"""Reuse the independent frame audit for nested loop/call fixtures."""
import json
from pathlib import Path
import sys
from audit_public_frames import ROOT, audit

if __name__ == '__main__':
    report = audit(ROOT / 'FormalRV/Examples/PublicCalls',
                   [('parallel', 4000, 4, [0, 0]), ('decoder_limited', 8000, 2, [0, 4000]),
                    ('slow_decoder', 5000, 4, [0, 0])],
                   [0, 1, 2, 3, 10, 11, 12, 13], 'wrapper')
    text = json.dumps(report, indent=2) + '\n'
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(text, encoding='utf-8')
    else:
        print(text, end='')
