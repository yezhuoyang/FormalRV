#!/usr/bin/env python3
"""survey_chain_graph.py — CAN THE GADGET SPECS OF A `.prog` BE CHAINED INTO ITS PROGRAM ROW AT ALL?

  ★ WHY THIS EXISTS (2026-09-03).  The chaining discipline (`Audit/Vanilla/CHAIN_METHOD.md`) proves
  a caller's row FROM its callees' rows.  That needs every gadget on the path from the `program`
  block to the leaves to CARRY A SPEC — a gadget with no `spec` has no row, so its callers can only
  be proved by unfolding its body, which is the un-chained situation the discipline exists to end.

  This script walks the call graph from the `program` block and prints, per reachable gadget:
  NOSPEC / OPEN / proved:<theorems>, then the three lists that decide the plan:
    -- NOSPEC on the reachable graph   ← holes in the spec graph; the chain CANNOT pass through
    -- OPEN rows on the reachable graph ← rows that exist and are unproved
    -- NOT reachable from the program  ← rows that do not matter for the program's outcome

  Result on 2026-09-03: Vanilla 0 holes / 0 open; CainXu2026 29 / 3; Gidney2025 25 / 14;
  GE2021 17 / 7.  See `Audit/CHAIN_STATUS_PAPERS.md`.

  ⚠ TRIAGE TOOL.  It reads the `.prog` TEXT (a call is `name(` inside a block body) and greps
  `theorem … specTriple <Req>` for the proved column, keyed on `qparmspec_def … for "<block>"`.
  A row it calls proved may be proved by the basis rail (from the circuit), not by a link; whether
  a proof is a LINK is decided by `#chain_gate`, not here.

  usage:  python scripts/survey_chain_graph.py
"""
import io, re, sys, os, glob
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAPERS={'CainXu2026':'FormalRV/Audit/CainXu2026/80_CainXu2026.prog',
        'Gidney2025':'FormalRV/Audit/Gidney2025/70_Gidney2025.prog',
        'GE2021':'FormalRV/Audit/GidneyEkera2021/60_GE2021.prog',
        'Vanilla':'FormalRV/Audit/Vanilla/50_Shor.prog'}
HDR=re.compile(r'^(gadget|program)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\[')
SPEC=re.compile(r'^spec\s+([A-Za-z_][A-Za-z0-9_]*)\s*:')
DEF=re.compile(r'^define\s+([A-Za-z_][A-Za-z0-9_]*)')
PRIM={'X','CX','CCX','CZ','H','Rz','S','T','measure','ctrl','skip','reset','Z','Y','CS','SWAP'}
def parse(path):
    lines=io.open(os.path.join(ROOT,path),encoding='utf-8').read().split('\n')
    blocks={}  # name -> dict(kind, body_lines, spec_lines)
    cur=None; mode=None; order=[]
    for ln in lines:
        s=ln.rstrip()
        if not s.strip(): continue
        if s.lstrip().startswith('#'):
            continue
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
        if cur and mode:
            blocks[cur][mode].append(s)
    return blocks, order
def calls(body, names):
    out=[]
    for s in body:
        for m in re.finditer(r'\b([A-Za-z_][A-Za-z0-9_]*)\s*\(', s):
            n=m.group(1)
            if n in names and n not in out: out.append(n)
    return out
def specfields(spec):
    f={}
    for s in spec:
        m=re.match(r'\s*(requires|assumes|ensures|outcomes|resource|preserves|touches)\b\s*(.*)',s)
        if m: f[m.group(1)]=m.group(2)
    return f
# ---- reachability + proved status ----
LEANDIRS={'CainXu2026':'FormalRV/Audit/CainXu2026','Gidney2025':'FormalRV/Audit/Gidney2025',
          'GE2021':'FormalRV/Audit/GidneyEkera2021','Vanilla':'FormalRV/Audit/Vanilla'}
QDEF=re.compile(r'qparmspec_def\s+([A-Za-z_][A-Za-z0-9_.]*)\s+from\s+"([^"]+)"\s+for\s+"([^"]+)"')
def lean_sources(d):
    out=[]
    for dp,_,fs in os.walk(os.path.join(ROOT,d)):
        for f in fs:
            if f.endswith('.lean'): out.append(os.path.join(dp,f))
    return out
def proved_map(paper, progpath):
    # block -> (consts, proved-theorem-names)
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
                for m in re.finditer(r'theorem\s+([A-Za-z_][A-Za-z0-9_\']*)[^:]*?:\s*[^\n]*?specTriple\s+'+re.escape(c)+r'\b', t, re.S):
                    pass
                # multi-line statement: find theorem headers and scan up to ':= ' for specTriple c
                for m in re.finditer(r'\ntheorem\s+([A-Za-z_][A-Za-z0-9_\']*)', t):
                    seg=t[m.end():m.end()+3000]
                    body=seg.split(':=')[0]
                    if re.search(r'\bspecTriple\s+'+re.escape(c)+r'\b', body):
                        thms.append(m.group(1))
        proved[blk]=sorted(set(thms))
    return consts, proved
for paper,path in PAPERS.items():
    blocks,order=parse(path)
    names=set(order)
    prog=[n for n in order if blocks[n]['kind']=='program'][0]
    consts,proved=proved_map(paper,path)
    seen=[]; stack=[prog]
    while stack:
        n=stack.pop(0)
        if n in seen: continue
        seen.append(n)
        for c in calls(blocks[n]['body'],names):
            if c not in seen: stack.append(c)
    print(f'=== {paper}: {len(seen)} gadgets reachable from `{prog}` (of {len(order)})')
    nospec=[n for n in seen if not blocks[n]['spec']]
    openrows=[n for n in seen if blocks[n]['spec'] and not proved.get(n)]
    for n in seen:
        b=blocks[n]; cs=calls(b['body'],names)
        st='NOSPEC' if not b['spec'] else ('proved:'+','.join(proved.get(n,[])) if proved.get(n) else 'OPEN')
        print(f'  {n:26} {st:40} <- {", ".join(cs) if cs else "(leaf)"}')
    print(f'  -- NOSPEC on the reachable graph: {len(nospec)}: {", ".join(nospec)}')
    print(f'  -- OPEN rows on the reachable graph: {len(openrows)}: {", ".join(openrows)}')
    unreach=[n for n in order if n not in seen]
    print(f'  -- NOT reachable from the program: {len(unreach)}: {", ".join(unreach)}')
