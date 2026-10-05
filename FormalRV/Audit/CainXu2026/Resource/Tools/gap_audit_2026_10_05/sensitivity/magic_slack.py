"""Slack of every request_magic in the listing: time from the state's request (+ the
charged magic latency) to the first later op that touches the requested patch.
usage: python magic_slack.py LISTING"""
import re, sys
L = sys.argv[1]
lines_of = {}
for l in open('gadget_lines.txt'):
    g, s, e, n = l.rstrip('\n').split('\t'); lines_of[g] = (int(s), int(e))
sites = {3197930: 'synthItemZ7', 3200502: 'synthItemZZ6', 3862035: 'qclaInitG', 3866414: 'qclaPLevel',
         3870073: 'qclaPLevel', 3873736: 'qclaGLevel', 3877395: 'qclaGLevel', 3881058: 'qclaCLevel',
         3884717: 'qclaCLevel', 3892857: 'cuccaroMAJ', 3896517: 'cuccaroUMA', 3903819: 'unaryQROMSegCoh',
         3913310: 'powerProduct'}
need = {}
for ln, g in sites.items():
    s, e = lines_of[g]; need[ln] = (s, e)
lo = min(s for s, e in need.values()); hi = max(e for s, e in need.values())
buf = {}
with open(L, encoding='utf-8') as f:
    for i, line in enumerate(f, 1):
        if i < lo: continue
        if i > hi: break
        buf[i] = line.rstrip('\n')
rx = re.compile(r'^(\s*)@(.*?) ns\s+(.*)$')
for ln, g in sorted(sites.items()):
    s, e = need[ln]
    req = buf[ln]
    m = rx.match(req); ind = len(m.group(1)); a = m.group(2)
    patch = re.search(r'ancilla\[([^:\]]+):', m.group(3)).group(1)
    first = None
    for j in range(ln + 1, e + 1):
        t = buf[j]
        mm = rx.match(t)
        if not mm: continue
        if (('ancilla['+patch+':') in mm.group(3) or ('ancilla['+patch+']') in mm.group(3) or (', '+patch+':') in mm.group(3)) and 'request_magic' not in mm.group(3) and 'release' not in mm.group(3) and mm.group(2).isdigit() and a.isdigit() and int(mm.group(2)) >= int(a):
            if first is None or int(mm.group(2)) < int(first[1]): first = (j, mm.group(2), mm.group(3)[:90])
    try:
        av = int(a); fv = int(first[1]) if first else None
        slack = (fv - av - 1000) if fv is not None else None
    except ValueError:
        slack = None
    print(f'{g:16s} line {ln}: request @{a[:60]}; first use line {first[0] if first else None} @{first[1][:60] if first else None}; slack {slack}')
    if first: print(f'      {first[2]}')
