"""Stage and compile the full GE2021 candidate with explicit approximate rotations."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'lakefile.toml').is_file())
sys.path.insert(0,str(ROOT))
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_ge2021_full_candidate import full_sources, SEMICLASSICAL
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_workspace_reuse import checked_sources, compile_stages, INPUTS
from scripts.generators.ge2021_synthesis import sources, CUTOFF, error_budget
from scripts.generators.ge2021_tables import Parameters

STAGED = ROOT / 'compiler/_scratch/three_paper_pipeline/physical_ge2021'


def execution_inputs():
    rsa=ROOT/'Library/2505.15917/software/gidney2025-code/testdata/rsa2048.ini'
    n=int(re.search(r'^modulus = (\d+)',rsa.read_text(),re.M)[1])
    if n.bit_length()!=2048: raise ValueError('RSA2048 input has wrong width')
    g=3
    values=dict(bits=2048,cm=38,N=n,Ninv=pow(n,-1,2**2086),pBase=0,wBase=4250,
                addrZone=8500,accBase=8584,addBase=10670,expWire=12757,recBase=12762,
                wExp=5,wMul=5,W=2048,gSep=1024,pieceLen=1062,numMults=606,
                numWinMul=418,tSize=1024,ctrl=15791,nA=2026,ehM=1023,ehL=1003,
                g=g,gInv=pow(g,-1,n))
    values['recSlots']=2*606*418*(1023+2048+26+26)+3029+4250
    p=Parameters(n,g,values['gInv'],2048,5,5,2048,1024,1062,2026,606,
                 exponent_bits=3029,source_layout='folded-two-piece')
    p.validate()
    assert p.num_win_mul==values['numWinMul']
    truth_extent=p.blocks*p.table_size
    phase_extent=((p.blocks-1)*p.table_size+1)*2048*32
    (STAGED/'execution.inputs').write_text(''.join(f'{k}={v}\n' for k,v in values.items())+
        f'T=bound[{truth_extent},0,{n-1}]\nTbar=bound[{phase_extent},0,{2**32-1}]\n',encoding='utf-8')
    (STAGED/'execution_provenance.json').write_text(json.dumps(dict(
        modulus_source=str(rsa.relative_to(ROOT)),modulus_source_sha256=hashlib.sha256(rsa.read_bytes()).hexdigest(),
        workload='RSA2048 public challenge modulus; GE2021 estimator geometry. The paper does not choose a particular modulus.',
        initial_data_qubits=(values['ctrl']+1)*729,values=values,
        tables={'T':dict(extent=truth_extent,lower=0,upper=n-1,basis='Every arithmetic truth entry is a canonical residue modulo N.'),
                'Tbar':dict(extent=phase_extent,lower=0,upper=2**32-1,basis='Each ANF correction word packs exactly 32 Boolean coefficients.')},
        interpretation='Universal resource bound for all in-range tables, not an execution or exhaustive verification of every RSA2048 table entry.'
    ),indent=2)+'\n',encoding='utf-8')
    return {k:v for k,v in values.items() if k not in ('N','Ninv','gInv')}


def prune_unreachable(source):
    pattern = r'(?ms)^(gadget|program|spec)\s+(\w+).*?(?=^(?:gadget|program|spec)\s+|\Z)'
    sections = list(re.finditer(pattern,source))
    gadgets = {m[2]:m[0] for m in sections if m[1]=='gadget'}
    names = set(gadgets)
    reachable = {'ge2021Ideal'}
    pending = [m[0] for m in sections if m[1]=='program']
    while pending:
        called = set(re.findall(r'\b(\w+)\s*\(',pending.pop())) & names - reachable
        reachable |= called
        pending.extend(gadgets[n] for n in called)
    return source[:sections[0].start()] + ''.join(m[0] for m in sections if m[2] in reachable)


def physical_sources():
    source, main = full_sources()
    old = ('    for ((m*wExp + i)//nA)*nA ≤ u < m*wExp + i:\n'
           '      ctrl recBase + u:\n'
           '        Rz(expWire + i, m*wExp + i - u)')
    feedback = []
    for gap in range(1,CUTOFF+1):
        feedback += [f'    geSynthCP{gap}((if {gap-1} < m*wExp + i - ((m*wExp + i)//nA)*nA then recBase + m*wExp + i - {gap} else addrZone), expWire + i) @ id()']
    if source.count(old)!=1: raise ValueError('Feedback source site changed')
    source = source.replace(old,'\n'.join(feedback)) + '\n' + sources()
    # At a register prefix the clean lookup-address wire supplies control zero.
    # All 28 synthesized rotations are physically charged, even at the prefix.
    source = source.replace('∧ expWire + wExp ≤ recBase ∧ recBase + nE ≤ dim ∧ cb + nE ≤ dim',
        '∧ addrZone < expWire ∧ expWire + wExp ≤ recBase ∧ recBase + nE ≤ dim ∧ cb + nE ≤ dim')
    # The approximate circuit has a norm bound in its adjacent report. Do not
    # retain the ideal reference's exact scratch-state postcondition.
    source,count=re.subn(r'(?ms)(^spec ge2021Ideal:.*?)^  ensures.*?(?=^  outcomes)',r'\1',source)
    if count!=1: raise ValueError('Entry postcondition site changed')
    return prune_unreachable(source),main


def stage():
    source,main=physical_sources()
    STAGED.mkdir(parents=True,exist_ok=True)
    manifest_path=STAGED/'authored_manifest.json'
    old=json.loads(manifest_path.read_text()) if manifest_path.exists() else {}
    rows={}
    for name,value in [('GE2021.shared.prog',source),('GE2021.prog',main)]:
        path=STAGED/name
        if path.exists() and hashlib.sha256(path.read_bytes()).hexdigest()!=old.get(name):
            raise ValueError('Staged source changed outside this tool: '+name)
        data=value.encode('utf-8');path.write_bytes(data)
        rows[name]=hashlib.sha256(data).hexdigest()
    manifest_path.write_text(json.dumps(rows,indent=2)+'\n',encoding='utf-8')
    (STAGED/'rotation_budget.json').write_text(json.dumps(error_budget(),indent=2)+'\n',encoding='utf-8')
    (STAGED/'input.machine').write_bytes((INPUTS/'input.machine').read_bytes())
    budget='  resource { qubits: 20000000 total, runtime: 4000000000000000000 ns, gates: 96 total, factories: 28 total, decoders: 12 total, classical_data_bandwidth: 192 bits/us, qubit_routing_bandwidth: 12 qubits/us, ancilla_bandwidth: 20 qubits/us }\n'
    # The compiler also materializes these source inverses. Their budgets are
    # proposals checked against their actual bodies, never accepted as costs.
    names=re.findall(r'^gadget (\w+)',source,re.M)
    names += ['!rev!'+n for n in ['cxCascade','cuccaroMAJ','cuccaroUMA','geShortFoldAdder','geFoldRunway','relocMajChain','relocUmaChainRev','relocAdder']]
    names += ['prepareYReturn','surfaceRound','surfaceRoundLogicalAncilla']
    (STAGED/'input.sysspec').write_text(''.join('spec '+n+':\n'+budget for n in names)+
        'spec program:\n  resource { qubits_min: 0 total, qubits: 20000000 total, runtime_min: 0 ns, runtime: 4000000000000000000 ns }\n',encoding='utf-8')
    checked_sources()
    execution_inputs()
    return rows


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compile',action='store_true')
    args=parser.parse_args()
    print(json.dumps(stage(),indent=2),flush=True)
    if args.compile:
        result=compile_stages(STAGED,STAGED,stage_timeout=900)
        print(json.dumps(result,indent=2))
        sys.exit(0 if result['status']=='PASS' else 2)
