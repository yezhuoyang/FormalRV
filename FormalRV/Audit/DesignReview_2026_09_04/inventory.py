"""Read-only source census; outputs Inventory.json next to this script.

Lexically strips Lean comments/strings for import and declaration-token counts.
This is not a Lean parser or an axiom audit. Reachability follows local imports.
"""
import collections
import json
import pathlib
import re
import subprocess

OUT = pathlib.Path(__file__).resolve().parent
ROOT = OUT.parents[2]
SRC = ROOT / 'FormalRV'

def strip_lean(text):
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        pair = text[i:i+2]
        if depth:
            if pair == '/-': depth += 1; out.extend('  '); i += 2; continue
            if pair == '-/': depth -= 1; out.extend('  '); i += 2; continue
            out.append('\n' if text[i] == '\n' else ' '); i += 1; continue
        if string:
            if text[i] == '\\': out.extend('  '); i += 2; continue
            if text[i] == '"': string = False
            out.append('\n' if text[i] == '\n' else ' '); i += 1; continue
        if pair == '/-': depth = 1; out.extend('  '); i += 2; continue
        if pair == '--':
            end = text.find('\n', i)
            if end == -1: end = len(text)
            out.extend(' ' * (end-i)); i = end; continue
        if text[i] == '"': string = True; out.append(' '); i += 1; continue
        out.append(text[i]); i += 1
    return ''.join(out)

paths = [ROOT/'FormalRV.lean'] + sorted(SRC.rglob('*.lean'))
paths = [p for p in paths if OUT not in p.parents]
modules, texts, stripped = {}, {}, {}
for p in paths:
    mod = '.'.join(p.relative_to(ROOT).with_suffix('').parts)
    modules[mod] = p
    texts[mod] = p.read_text(encoding='utf-8-sig')
    stripped[mod] = strip_lean(texts[mod])
imports = {m: re.findall(r'^\s*import\s+([\w.]+)', t, re.M) for m,t in stripped.items()}
def closure(start, graph):
    seen, todo = set(), [start]
    while todo:
        cur = todo.pop()
        if cur in seen: continue
        seen.add(cur)
        todo.extend(n for n in graph.get(cur, []) if n in modules)
    return seen
reachable = closure('FormalRV', imports)
reverse = collections.defaultdict(list)
for m, deps in imports.items():
    for dep in deps:
        if dep in modules: reverse[dep].append(m)
groups = collections.defaultdict(lambda: {'files':0,'lines':0,'reachable':0})
for m,p in modules.items():
    group = p.relative_to(SRC).parts[0] if p.is_relative_to(SRC) else '(root)'
    if group.endswith('.lean'): group = '(umbrellas)'
    groups[group]['files'] += 1
    groups[group]['lines'] += len(texts[m].splitlines())
    groups[group]['reachable'] += m in reachable
missing = [{'importer':m,'import':d} for m,ds in imports.items() for d in ds
           if d.startswith('FormalRV.') and d not in modules]
tokens = {}
for token in ['sorry','axiom','native_decide','unsafe','admit']:
    matches=[]
    for m,t in stripped.items():
        for match in re.finditer(r'\b'+token+r'\b',t):
            matches.append({'module':m,'line':t.count('\n',0,match.start())+1,
                            'reachable':m in reachable})
    tokens[token]=matches
ci = (ROOT/'.github/workflows/lean_action_ci.yml').read_text(encoding='utf-8')
ci_paths = sorted(set(re.findall(r'(?:scripts|FormalRV)/[\w/.-]+\.(?:py|lean)',ci)))
status = subprocess.run(['git','status','--porcelain=v1'],cwd=ROOT,text=True,
                        encoding='utf-8',capture_output=True,check=True).stdout.splitlines()
result = {
 'scope':str(ROOT), 'note':'Working-tree snapshot. Reachability != proof relevance; lexical tokens != axiom dependencies.',
 'files':len(paths),'lines':sum(len(t.splitlines()) for t in texts.values()),
 'root_reachable':len(reachable),'root_unreachable':len(set(modules)-reachable),
 'folders':dict(sorted(groups.items())),
 'largest_files':sorted([{'module':m,'lines':len(t.splitlines())} for m,t in texts.items()],key=lambda x:-x['lines'])[:25],
 'largest_reverse_closures': sorted([{'module':m,'dependents':len(closure(m,reverse))-1} for m in modules],key=lambda x:-x['dependents'])[:30],
 'missing_local_imports':missing,
 'missing_imports_in_root_closure':[x for x in missing if x['importer'] in reachable],
 'outside_root_closure':sorted(set(modules)-reachable),
 'tokens':tokens,
 'unlimited_limits': [{'module':m,'line':t.count('\n',0,x.start())+1,'setting':x.group(0)}
   for m,t in stripped.items() for x in re.finditer(r'set_option\s+(?:maxRecDepth|maxHeartbeats)\s+0',t)],
 'missing_ci_paths':[p for p in ci_paths if not (ROOT/p).exists()],
 'worktree_status_counts':dict(collections.Counter(s[:2] for s in status)),
}
(OUT/'Inventory.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:result[k] for k in ['files','lines','root_reachable','root_unreachable','folders','largest_files','largest_reverse_closures','missing_imports_in_root_closure','missing_ci_paths','worktree_status_counts']},indent=2))
print('Lexical token counts:', {k:len(v) for k,v in tokens.items()})
print('Unlimited proof limits:',len(result['unlimited_limits']))
