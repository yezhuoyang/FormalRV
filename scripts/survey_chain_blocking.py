#!/usr/bin/env python3
"""survey_chain_blocking.py — WHICH NOSPEC HOLES ACTUALLY BLOCK THE TOP CHAIN?

  `survey_chain_graph.py` counts every NOSPEC gadget on the reachable graph.  That number
  OVERSTATES the work: a NOSPEC gadget whose PARENT already has a proved row does not block
  anything.  A proved row is a legitimate chain LEAF (the basis rail) — the caller cites it,
  so editing that row's spec still breaks the caller.  Its own proof inlining a spec-less
  callee is exactly the situation `CHAIN_METHOD.md` calls the basis rail, not a defect.

  BLOCKING set = walk down from the `program` block, descending ONLY through nodes whose row
  must still be PROVED (OPEN rows, and NOSPEC nodes once they are given a spec); STOP at any
  gadget that already has a proved row.  Every NOSPEC node met on that walk is BLOCKING: the
  chain has to pass through it and there is nothing there to cite.

  usage:  PYTHONIOENCODING=utf-8 python scripts/survey_chain_blocking.py
"""
import io, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
spec = importlib.util.spec_from_file_location("sg", os.path.join(os.path.dirname(os.path.abspath(__file__)), "survey_chain_graph.py"))
# survey_chain_graph runs its report at import; re-implement the small bits we need instead.
import re
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAPERS={'CainXu2026':'FormalRV/Audit/CainXu2026/80_CainXu2026.prog',
        'Gidney2025':'FormalRV/Audit/Gidney2025/70_Gidney2025.prog',
        'GE2021':'FormalRV/Audit/GidneyEkera2021/60_GE2021.prog',
        'Vanilla':'FormalRV/Audit/Vanilla/50_Shor.prog'}
LEANDIRS={'CainXu2026':'FormalRV/Audit/CainXu2026','Gidney2025':'FormalRV/Audit/Gidney2025',
          'GE2021':'FormalRV/Audit/GidneyEkera2021','Vanilla':'FormalRV/Audit/Vanilla'}
HDR=re.compile(r'^(gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\[')
SPEC=re.compile(r'^spec\s+([A-Za-z_][A-Za-z0-9_]*)\s*:')
DEF=re.compile(r'^define\s+([A-Za-z_][A-Za-z0-9_]*)')
QDEF=re.compile(r'qparmspec_def\s+([A-Za-z_][A-Za-z0-9_.]*)\s+from\s+"([^"]+)"\s+for\s+"([^"]+)"')
def parse(path):
    lines=io.open(os.path.join(ROOT,path),encoding='utf-8').read().split('\n')
    blocks={}; cur=None; mode=None; order=[]
    for ln in lines:
        s=ln.rstrip()
        if not s.strip() or s.lstrip().startswith('#'): continue
        m=HDR.match(s)
        if m:
            cur=m.group(2); mode='body'
            blocks.setdefault(cur,{'kind':m.group(1),'body':[],'spec':[]}); order.append(cur); continue
        m=SPEC.match(s)
        if m:
            cur=m.group(1); mode='spec'
            blocks.setdefault(cur,{'kind':'?','body':[],'spec':[]}); continue
        if DEF.match(s) or s.startswith('use ') or s.startswith('code '):
            cur=None; mode=None; continue
        if cur and mode: blocks[cur][mode].append(s)
    return blocks, order
def calls(body, names):
    out=[]
    for s in body:
        for m in re.finditer(r'\b([A-Za-z_][A-Za-z0-9_]*)\s*\(', s):
            n=m.group(1)
            if n in names and n not in out: out.append(n)
    return out
def lean_sources(d):
    out=[]
    for dp,_,fs in os.walk(os.path.join(ROOT,d)):
        for f in fs:
            if f.endswith('.lean'): out.append(os.path.join(dp,f))
    return out
def proved_map(paper, progpath):
    consts={}
    files=lean_sources(LEANDIRS[paper])+lean_sources('FormalRV/QParamSpec')
    texts={f:io.open(f,encoding='utf-8',errors='replace').read() for f in files}
    for f,t in texts.items():
        for m in QDEF.finditer(t):
            if os.path.basename(m.group(2))==os.path.basename(progpath):
                consts.setdefault(m.group(3),set()).add(m.group(1).split('.')[-1])
    proved={}
    for blk,cs in consts.items():
        thms=[]
        for f,t in texts.items():
            for c in cs:
                for m in re.finditer(r'\ntheorem\s+([A-Za-z_][A-Za-z0-9_\']*)', t):
                    seg=t[m.end():m.end()+3000]; body=seg.split(':=')[0]
                    if re.search(r'\bspecTriple\s+'+re.escape(c)+r'\b', body): thms.append(m.group(1))
        proved[blk]=sorted(set(thms))
    return consts, proved
report={}
for paper,path in PAPERS.items():
    blocks,order=parse(path); names=set(order)
    prog=[n for n in order if blocks[n]['kind']=='program'][0]
    consts,proved=proved_map(paper,path)
    def status(n):
        if not blocks[n]['spec']: return 'NOSPEC'
        return 'PROVED' if proved.get(n) else 'OPEN'
    # walk: descend through nodes that still need a proof (program, OPEN, NOSPEC); stop at PROVED.
    blocking=[]; needlink=[]; seen=set(); stack=[prog]
    parent={prog:None}
    while stack:
        n=stack.pop(0)
        if n in seen: continue
        seen.add(n)
        st=status(n)
        if st=='PROVED' and n!=prog:
            continue                       # usable chain leaf — do not descend
        if st=='NOSPEC': blocking.append(n)
        else: needlink.append(n)
        for c in calls(blocks[n]['body'],names):
            if c not in seen:
                parent.setdefault(c,n); stack.append(c)
    allnospec=[n for n in order if n in seen or True]
    # full reachable set for the raw count
    r=set(); st2=[prog]
    while st2:
        n=st2.pop(0)
        if n in r: continue
        r.add(n)
        for c in calls(blocks[n]['body'],names):
            if c not in r: st2.append(c)
    raw=[n for n in r if status(n)=='NOSPEC']
    nonblock=[n for n in raw if n not in blocking]
    print(f'=== {paper}')
    print(f'  NOSPEC on the reachable graph : {len(raw)}')
    print(f'  BLOCKING (chain must pass)    : {len(blocking)}: {", ".join(blocking)}')
    print(f'  non-blocking (under a PROVED row, which is a legitimate chain leaf): {len(nonblock)}: {", ".join(nonblock)}')
    print(f'  rows still to PROVE (links)   : {len(needlink)}: {", ".join(needlink)}')
    print()
