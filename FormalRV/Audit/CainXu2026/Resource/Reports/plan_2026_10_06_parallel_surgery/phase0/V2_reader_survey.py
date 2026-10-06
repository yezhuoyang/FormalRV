"""Phase 0 item V2: who reads `.qec` text or the `.qec` syntax tree, and what a new statement would meet.

Read-only. Text scans of source files and one pass over the installed CainXu2026 `.qec` stage through
scripts/program_sources.py. No compiler, no lake, no VM. Memory: the largest object is the joined CainXu
`.qec` text (about 12 MB) plus the source files of the repository read one at a time; well under 200 MB.

Run from anywhere:  python V2_reader_survey.py [--json]
Every printed number is COMPUTED by this script. It writes V2_reader_survey.json beside itself with --json.
"""
import json
import os
import re
import sys
from collections import Counter, defaultdict, deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[6]
assert (ROOT / 'lakefile.toml').exists(), ROOT
sys.path.insert(0, str(ROOT / 'scripts'))
import program_sources  # noqa: E402

SKIP_DIRS = {'.lake', '.git', '_scratch', 'node_modules', '__pycache__', '_opam'}


def walk(top, suffix):
    top = ROOT / top
    if top.is_file():
        yield top
        return
    for d, dirs, files in os.walk(top):
        dirs[:] = [x for x in dirs if x not in SKIP_DIRS and not x.startswith('_build')]
        for f in files:
            if f.endswith(suffix):
                yield Path(d) / f


def rel(p):
    return p.relative_to(ROOT).as_posix()


def text_of(p):
    return p.read_text(encoding='utf-8', errors='replace')


def nlines(s):
    return s.count('\n') + (0 if s.endswith('\n') or not s else 1)


# ---------------------------------------------------------------------------------------------------------
# owners
def expand_braces(pat):
    m = re.search(r'\{([^{}]*)\}', pat)
    if not m:
        return [pat]
    out = []
    for alt in m.group(1).split(','):
        out += expand_braces(pat[:m.start()] + alt + pat[m.end():])
    return out


def glob_re(pat):
    r = ''
    i = 0
    while i < len(pat):
        if pat.startswith('**', i):
            r += '.*'
            i += 2
        elif pat[i] == '*':
            r += '[^/]*'
            i += 1
        else:
            r += re.escape(pat[i])
            i += 1
    return re.compile('^' + r + '$')


OWNERS = []
for claim in json.loads((ROOT / 'docs/codemap/owners.json').read_text(encoding='utf-8')):
    for raw in re.split(r',\s*(?![^{]*\})', claim['paths']):
        for pat in expand_braces(raw.strip()):
            OWNERS.append((glob_re(pat), claim['session'], claim['lane']))


def owner(path):
    hits = sorted({s for rx, s, _ in OWNERS if rx.match(path)})
    return '+'.join(hits) if hits else '-'


# ---------------------------------------------------------------------------------------------------------
# A. Lean import graph
LEAN_ROOTS = ['FormalRV', 'FormalRV.lean', 'scripts', 'compiler/test', 'compiler/bin', 'ftq_vm']
IMPORT = re.compile(r'^\s*(?:public\s+)?import\s+([A-Za-z0-9_.«»]+)', re.M)

lean_text = {}
for top in LEAN_ROOTS:
    for p in walk(top, '.lean'):
        lean_text[rel(p)] = text_of(p)


def module_of(path):
    return path[:-5].replace('/', '.') if path.startswith('FormalRV') else None


mod_path = {module_of(p): p for p in lean_text if module_of(p)}
imports = {p: [mod_path[m] for m in IMPORT.findall(t) if m in mod_path] for p, t in lean_text.items()}
importers = defaultdict(set)
for p, deps in imports.items():
    for d in deps:
        importers[d].add(p)


def closure_up(seed):
    seen, q = set(), deque([seed])
    while q:
        for u in importers[q.popleft()]:
            if u not in seen:
                seen.add(u)
                q.append(u)
    return seen


def closure_down(seed):
    seen, q = {seed}, deque([seed])
    while q:
        for u in imports.get(q.popleft(), []):
            if u not in seen:
                seen.add(u)
                q.append(u)
    return seen


TARGETS = {'FormalRV (default)': 'FormalRV.lean'}
for p in sorted(lean_text):
    if p.startswith('FormalRV/Targets/'):
        TARGETS[p[len('FormalRV/Targets/'):-5]] = p
target_members = {name: closure_down(root) for name, root in TARGETS.items()}

SEEDS = {
    'Syntax': 'FormalRV/QParamQEC/Syntax.lean',
    'ArtifactRead': 'FormalRV/Compile/Artifact/ArtifactRead.lean',
    'ArtifactSurface': 'FormalRV/Compile/Artifact/ArtifactSurface.lean',
    'File (older dialect)': 'FormalRV/QParamQEC/File.lean',
}
DISTINCT = ['mergeOp', 'condMerge', 'mergeBatch', 'prepPlus', 'prepState', 'condFrame', 'measLogical', 'storeSrc']
CTOR = re.compile(r'(?<![A-Za-z0-9_])(?:Stmt)?\.(' + '|'.join(DISTINCT) + r')\b')
POSITIONAL_FILE = re.compile(r'⟨\[\],\s*\[\],\s*\[\],\s*\[\],\s*\[\]')
QEC_PATH = re.compile(r'"([^"\n]*\.qec)"')
LOADS = re.compile(r'artifact_text_def|include_str|program_str|ProgramSource\.readText|IO\.FS\.readFile')
READER_CALL = re.compile(r'ArtifactRead\.target\b|ArtifactRead\.readTarget|checkTarget\b|ArtifactSurface\.targetLines')


def lean_row(p):
    t = lean_text[p]
    ctors = sorted(set(CTOR.findall(t)))
    return {
        'path': p,
        'lines': nlines(t),
        'owner': owner(p),
        'stmt_ctors': len(ctors),
        'positional_file': len(POSITIONAL_FILE.findall(t)),
        'reader_calls': len(READER_CALL.findall(t)),
        'qec_paths': sorted(set(QEC_PATH.findall(t))),
        'loads_text': bool(LOADS.search(t)),
        'targets': [n for n, ms in target_members.items() if p in ms and n != 'All'],
    }


lean = {}
for name, seed in SEEDS.items():
    direct = sorted(importers[seed])
    trans = sorted(closure_up(seed))
    lean[name] = {
        'seed': seed, 'seed_lines': nlines(lean_text[seed]), 'direct': direct, 'transitive': trans,
        'transitive_lines': sum(nlines(lean_text[p]) for p in trans),
        'per_target': {n: len([p for p in trans if p in ms]) for n, ms in target_members.items()},
    }

syntax_closure = set(lean['Syntax']['transitive'])
rows = [lean_row(p) for p in sorted(syntax_closure)]
match_sites = [r for r in rows if r['stmt_ctors'] >= 1]
exhaustive = [r for r in rows if r['stmt_ctors'] >= 6]
positional = [r for r in rows if r['positional_file']]
by_dir = Counter(os.path.dirname(r['path']) for r in rows)

# every Lean file (in or out of the library) that names a .qec path
qec_namers = []
for p, t in sorted(lean_text.items()):
    paths = sorted(set(QEC_PATH.findall(t)))
    if paths:
        qec_namers.append({'path': p, 'n': len(paths), 'audit': [q for q in paths if 'Audit/' in q],
                           'cainxu': [q for q in paths if 'CainXu' in q]})
lean_cainxu_any = sorted(p for p, t in lean_text.items()
                         if re.search(r'CainXu2026[A-Za-z0-9_]*\.qec|CainXu2026.{0,40}"qec"', t))
audit_cainxu_lean = [p for p in lean_text if p.startswith('FormalRV/Audit/CainXu2026/')]
audit_cainxu_in_closure = [p for p in audit_cainxu_lean if p in syntax_closure]
cainxu_target_in_closure = sorted(target_members.get('CainXu2026', set()) & (syntax_closure | {SEEDS['Syntax']}))

# ---------------------------------------------------------------------------------------------------------
# B. OCaml
ML_ROOTS = ['compiler/lib', 'compiler/bin', 'compiler/test', 'ftq_vm/ocaml', 'ftq_vm/differential']
ml_text = {rel(p): text_of(p) for top in ML_ROOTS for p in walk(top, '.ml')}
AST = ml_text['compiler/lib/syntax/qec_ast.ml']
m = re.search(r'\ntype stmt =\n(.*?)\ntype prog', AST, re.S)
ml_ctors = re.findall(r'^  \| ([A-Z][A-Za-z]*)', m.group(1), re.M)
lean_syntax = lean_text[SEEDS['Syntax']]
m2 = re.search(r'\ninductive Stmt where\n(.*?)\n  deriving', lean_syntax, re.S)
lean_ctors = re.findall(r'^  \| ([a-zA-Z]+)', m2.group(1), re.M)
ML_CTOR = re.compile(r'\b(' + '|'.join(ml_ctors) + r')\b')
ML_STRONG = ['MergeOp', 'MergeBatch', 'CondMerge', 'PrepPlus', 'PrepState', 'CondFrame', 'MeasLogical', 'ParityRec',
             'StoreSrc', 'PpmRot']
ML_STRONG_RE = re.compile(r'\b(' + '|'.join(ML_STRONG) + r')\b')
WILD = re.compile(r'\bStmt\s*_\s*->|\|\s*_\s*->')


def strip_ml_comments(t):
    return re.sub(r'\(\*.*?\*\)', '', t, flags=re.S)


ml_rows = []
for p, t in sorted(ml_text.items()):
    code = strip_ml_comments(t)
    strong = sorted(set(ML_STRONG_RE.findall(code)))
    row = {
        'path': p, 'lines': nlines(t), 'owner': owner(p),
        'stmt_ctors': len(strong),
        'stmt_mentions': len(ML_STRONG_RE.findall(code)) + len(re.findall(r'\b(Extract|Split)\b', code)),
        'wild_arms': len(re.findall(r'\bStmt\s*_\s*->', code)),
        'reads_text': bool(re.search(r'Qec_text_input\.', code)),
        'prints_text': bool(re.search(r'Qec_print\.', code)),
        'codes': bool(re.search(r'parse_codes_block|merged_decls|\.codes\b|Code\.block', code)),
    }
    row['stmt_wrap'] = len(re.findall(r'\bStmt\s*\(', code))
    if row['stmt_ctors'] or row['stmt_wrap'] or row['reads_text'] or row['prints_text'] or p.endswith(('qec_ast.ml', 'qec_text_input.ml', 'qec_print.ml')):
        ml_rows.append(row)


def group_of(p):
    parts = p.split('/')
    return '/'.join(parts[:3]) if parts[0] == 'compiler' and parts[1] == 'lib' else '/'.join(parts[:2])


ml_groups = defaultdict(lambda: [0, 0, 0])
for r in ml_rows:
    g = ml_groups[group_of(r['path'])]
    g[0] += 1
    g[1] += r['lines']
    g[2] += r['stmt_mentions']

# ---------------------------------------------------------------------------------------------------------
# C. Python
PY_ROOTS = ['scripts', 'ftq_vm', 'FormalRV', 'compiler/test', 'compiler/examples', 'compiler/bin', 'check_spectem.py']
STMT_WORDS = [r'= merge\b', r'= split\b', r'\bextract\b', r'canonical_product', r'mergebatch', r'\bcodes:', r'\bstab\b',
              r'logX|logZ', r'decode rounds', r'prepare \|', r'alloc (?:ancilla|LogicalAncilla)', r'frame on']
py_rows = []
py_counts = Counter()
for top in PY_ROOTS:
    for p in walk(top, '.py'):
        t = text_of(p)
        if not re.search(r'''\.qec\b|['"]qec['"]''', t):
            continue
        r = rel(p)
        if '/phase0/' in r:
            continue
        words = [w for w in STMT_WORDS if re.search(w, t)]
        row = {'path': r, 'lines': nlines(t), 'owner': owner(r),
               'shared_reader': bool(re.search(r'program_sources|read_program|iter_programs', t)),
               'raw_read': bool(re.search(r'read_text\(|open\(', t)),
               'cainxu': bool(re.search(r'CainXu', t)),
               'stmt_words': len(words)}
        row['class'] = ('parses statements' if row['stmt_words'] >= 3 else
                        'looks for a few words' if row['stmt_words'] >= 1 else 'passes the path on')
        py_counts[row['class']] += 1
        py_rows.append(row)

# ---------------------------------------------------------------------------------------------------------
# D. The installed CainXu .qec: which statement forms it holds today
stage = ROOT / 'FormalRV/Audit/CainXu2026/CainXu2026.qec'
qec = program_sources.read_program(stage)
FORMS = [
    ('code header `NAME [[n,k,d]]:`', r'^  \S.*\]\]:$', None),
    ('template `= canonical_product`', r' = canonical_product base=', True),
    ('template `= canonical_batch`', r' = canonical_batch base=', False),
    ('code row `phase `', r'^    phase ', True),
    ('gadget header', r'^gadget ', True),
    ('gadget `requires` line', r'^\s+requires ', False),
    ('`= merge`', r' = merge ', True),
    ('`= merge` with `* PROD` family', r' = merge .* \* PROD ', False),
    ('factor with `^` selector', r'\]\^', False),
    ('`= mergebatch`', r' = mergebatch ', False),
    ('`extract `', r'^\s+extract ', True),
    ('`extract ` with `phase=`', r'^\s+extract .* phase=', False),
    ('`= split`', r' = split ', True),
    ('`decode rounds=`', r'^\s+decode rounds=', True),
    ('`parity c[`', r'^\s+parity c\[', False),
    ('`prepare |0>`', r'^\s+prepare \|0>', False),
    ('`prepare <state> -> F[b][l]` (existing logical)', r'^\s+prepare \|[^>]*> -> (?!ancilla\[|LogicalAncilla\[)', False),
    ('`magic |AutoCCZ>`', r' magic \|AutoCCZ>', False),
    ('`magic |CCZ>`', r' magic \|CCZ>', True),
    ('`magic |T>`', r' magic \|T>', True),
    ('`measure `', r'^\s+measure ', True),
    ('`frame on `', r'^\s+frame on ', True),
    ('selector `¬`', '¬', False),
    ('`source c[`/`source m[` store', r'^\s+source [cm]\[', True),
    ('`uncompute ` call', r'^\s+uncompute ', True),
    ('`ppmrot(`', r'^\s+ppmrot\(', True),
    ('`when `', r'^\s+when ', True),
    ('`surgery`/`part `/`system ` (the new forms)', r' = surgery |^  part |^  system |extract surgery ', None),
]
form_counts = []
qec_lines = qec.split('\n')
for label, rx, lean_arm in FORMS:
    c = re.compile(rx)
    form_counts.append((label, sum(1 for line in qec_lines if c.search(line)), lean_arm))
no_lean_arm = [(lbl, n) for lbl, n, arm in form_counts if arm is False and n > 0]

# ---------------------------------------------------------------------------------------------------------
# E. First guard that each reader's statement dispatch takes on the new forms.
# A transcription of the ORDER of the guards only (OCaml: compiler/lib/syntax/qec_text_input.ml `leaf` and
# `block`, compiler/lib/syntax/qppm_parse.ml `parse_codes_block`; Lean: ArtifactRead.lean
# `readTargetLeafWithFamilies`, `readCodes`). What the entered arm then does is read from the source and stated
# in V2.md; this section does not execute either reader.
def top_split(sep, s):
    depth = 0
    for i in range(len(s) - len(sep) + 1):
        c = s[i]
        if c in '([':
            depth += 1
        elif c in ')]':
            depth -= 1
        elif depth == 0 and s.startswith(sep, i):
            return [s[:i], s[i + len(sep):]]
    return [s]


def ocaml_arm(t):
    guards = [('skip', t == 'skip'), ('for', t.startswith('for ')), ('when', t.startswith('when ')),
              ('alloc', t.startswith('alloc ')), ('parity', t.startswith('parity c[')),
              ('source store', t.startswith('source ')), ('prepare ancilla', t.startswith('prepare |+> -> ancilla[')),
              ('prepare', t.startswith('prepare ')), ('= merge', len(top_split(' = merge ', t)) == 2),
              ('= mergebatch', len(top_split(' = mergebatch ', t)) == 2), ('= split', len(top_split(' = split ', t)) == 2),
              ('ppmrot', t.startswith('ppmrot(')), ('magic', len(top_split(' magic ', t)) == 2),
              ('extract', t.startswith('extract ')), ('decode', t.startswith('decode rounds=')),
              ('measure', t.startswith('measure ')), ('frame on', t.startswith('frame on ')), ('frame', t.startswith('frame ')),
              ('gadget call (text has a `(`)', '(' in t)]
    return next((n for n, hit in guards if hit), 'none: `unsupported QEC instruction` quoting the line')


def lean_arm(t):
    guards = [('skip', t == 'skip'), ('for', t.startswith('for ')), ('when', t.startswith('when ')),
              ('ppmrot', t.startswith('ppmrot(')), ('alloc ancilla', t.startswith('alloc ancilla')),
              ('alloc LogicalAncilla', t.startswith('alloc LogicalAncilla')),
              ('prepare', t.startswith(('prepare |+> -> ancilla', 'prepare |Y+> -> LogicalAncilla',
                                        'prepare |+> -> LogicalAncilla'))),
              ('magic', ' magic ' in t), ('= merge', ' = merge ' in t), ('extract', t.startswith('extract ')),
              ('decode', t.startswith('decode rounds=')), ('= split', ' = split ' in t),
              ('source store', t.startswith('source ')), ('measure', t.startswith('measure ')),
              ('frame on', t.startswith('frame on ')), ('frame', t.startswith('frame ')),
              ('gadget call (text has a `(`)', '(' in t)]
    return next((n for n, hit in guards if hit), 'none: the reader returns `none`')


def ocaml_code_row(t):
    if t.endswith(']]:'):
        return 'code header'
    for n, pre in (('stab', 'stab '), ('phase', 'phase '), ('logX/logZ', 'logX['), ('logX/logZ', 'logZ[')):
        if t.startswith(pre):
            return n
    return 'none: `unknown code row` quoting the row (or `a code row before any header`)'


def lean_code_row(ind, t):
    if ind != 2:
        return 'not reached (indent 4 rows are read only under a code header)'
    if ' [[' in t and t.endswith(']]:'):
        return 'code header'
    if ' = canonical_product base=' in t:
        return 'merged template'
    return 'none: the reader returns `none`'


NEW_STATEMENTS = [
    'BothZ1 W0 = surgery Z[LogicData[0][0]] & Z[LogicData[0][1]] on LogicData[0] with ancilla[0,1) -> c[0,2) '
    'commuting=proved distinct=proved',
    'TeleZZ_0_64 W3 = surgery ALL v from 0 to 64 . Z[LogicData[0][v]] Z[LogicalAncilla[v][0]] on LogicData[0], '
    'ALL v from 0 to 64 . LogicalAncilla[v] with ancilla[40,18395) -> c[12,76) commuting=proved distinct=proved',
    'extract surgery W0 rounds=2 using ancilla[1,6) -> syndrome[0,10)',
    'Z[LogicData[0][0]] & Z[LogicData[0][1]] = split W0 -> c[2,3)',
    'Z[LogicData[0][0]] = split W0 -> c[2,3)',
]
NEW_CODE_ROWS = [
    (2, 'part BothZ on FourTwoTwo sites=3 ancilla=1 layers=1 cokernel=0:'),
    (4, 'init |0> a[0,1)'), (4, 'new Z[0] X[a.0]'), (4, 'deform 0 Z[a.0]'), (4, 'gives[0] Z[0] = new[0] new[2]'),
    (4, 'by X[1] a[0]'), (4, 'read Z a[0,1)'),
    (2, 'system BothZ1 measures=2 bridges=0 layers=1 type2=0 distance=unclaimed:'),
    (4, 'slot 0 BothZ'), (4, 'product[0] 0.gives[0]'), (4, 'bridge[0] 0.new[12] 1.new[0]'),
    (4, 'ALL v from 0 to 64 . fix bridge[v] Z[(v+1).0] on bridge[v]'),
]
trace = {'statements': [(t, ocaml_arm(t), lean_arm(t)) for t in NEW_STATEMENTS],
         'code_rows': [(t, ocaml_code_row(t), lean_code_row(i, t)) for i, t in NEW_CODE_ROWS]}
TEMPLATE_SPLIT = [t for _, t in NEW_CODE_ROWS if len(top_split(' = canonical_product base=', t)) == 2
                  or len(top_split(' = canonical_batch base=', t)) == 2]

closure_owner = Counter(r['owner'] for r in rows)
no_target = [r for r in rows if not r['targets']]

# ---------------------------------------------------------------------------------------------------------
out = {
    'lean': {k: {kk: vv for kk, vv in v.items() if kk not in ('direct', 'transitive')} |
             {'direct_count': len(v['direct']), 'transitive_count': len(v['transitive'])} for k, v in lean.items()},
    'lean_direct_readers': {k: v['direct'] for k, v in lean.items() if k != 'Syntax'},
    'lean_syntax_match_sites': match_sites, 'lean_positional_file': positional,
    'lean_syntax_closure_by_dir': dict(by_dir.most_common()),
    'lean_qec_namers': qec_namers, 'lean_cainxu_qec_namers': lean_cainxu_any,
    'ocaml_stmt_ctors': ml_ctors, 'lean_stmt_ctors': lean_ctors, 'ocaml_rows': ml_rows,
    'python_rows': py_rows, 'cainxu_qec_forms': form_counts, 'dispatch_trace': trace,
}

P = print
P('== A. Lean ==')
P(f'Lean files scanned: {len(lean_text)}; modules in the FormalRV library tree: {len(mod_path)}')
for name, v in lean.items():
    P(f"{name}: {v['seed']} ({v['seed_lines']} lines); direct importers {len(v['direct'])}; "
      f"transitive dependents {len(v['transitive'])} ({v['transitive_lines']} lines)")
    P('   per lake target: ' + ', '.join(f'{n}={c}' for n, c in v['per_target'].items()))
P(f'target sizes (modules): ' + ', '.join(f'{n}={len(ms)}' for n, ms in target_members.items()))
P('Syntax dependents by directory (top 25):')
for d, c in by_dir.most_common(25):
    P(f'   {c:4d}  {d}')
P(f'Syntax dependents that name a distinctive Stmt constructor: {len(match_sites)} files, '
  f"{sum(r['lines'] for r in match_sites)} lines")
P(f'   of these with >= 6 of the {len(DISTINCT)} distinctive constructors (candidate exhaustive matches): {len(exhaustive)}')
for r in sorted(match_sites, key=lambda r: (-r['stmt_ctors'], r['path'])):
    P(f"   {r['stmt_ctors']}  {r['lines']:5d}  {r['owner']:14s} {r['path']}  [{','.join(r['targets']) or 'no target'}]")
P(f'positional `File` literal candidates: {sum(r["positional_file"] for r in positional)} in {len(positional)} files')
for r in positional:
    P(f"   {r['positional_file']}  {r['path']}")
for name in ('ArtifactRead', 'ArtifactSurface'):
    P(f'direct importers of {name}:')
    for p in lean[name]['direct']:
        P(f'   {nlines(lean_text[p]):5d}  {owner(p):14s} {p}')
P(f'Lean files that name a .qec path in a string: {len(qec_namers)}; naming a path under Audit/: '
  f"{sum(1 for r in qec_namers if r['audit'])}; naming a CainXu .qec: {len(lean_cainxu_any)}")
for r in qec_namers:
    if r['audit']:
        P(f"   {r['path']}: {r['audit']}")
P(f'Lean files under FormalRV/Audit/CainXu2026: {len(audit_cainxu_lean)}; of them in the Syntax closure: '
  f'{len(audit_cainxu_in_closure)}')
P(f'modules of target CainXu2026 that are Syntax.lean or depend on it: {len(cainxu_target_in_closure)}')
for p in cainxu_target_in_closure[:40]:
    P(f'   {p}')

P('\n== B. OCaml ==')
P(f'OCaml stmt constructors ({len(ml_ctors)}): {" ".join(ml_ctors)}')
P(f'Lean Stmt constructors ({len(lean_ctors)}): {" ".join(lean_ctors)}')
low = {c.lower() for c in lean_ctors}
P('OCaml constructors with no Lean constructor of the same name: ' +
  ' '.join(c for c in ml_ctors if c.lower() not in low))
P(f'.ml files scanned: {len(ml_text)}; files that name a statement constructor or the reader/printer: {len(ml_rows)}')
for g, (n, ln, men) in sorted(ml_groups.items()):
    P(f'   {g:32s} files={n:3d} lines={ln:6d} constructor mentions={men}')
for r in ml_rows:
    if r['path'].startswith('compiler/test'):
        continue
    flags = ''.join(c for c, on in (('R', r['reads_text']), ('P', r['prints_text']), ('C', r['codes'])) if on)
    P(f"   {r['stmt_ctors']:2d} ctors {r['stmt_mentions']:4d} mentions wrap={r['stmt_wrap']:3d} wild={r['wild_arms']:2d} {flags:3s} "
      f"{r['lines']:5d}  {r['owner']:14s} {r['path']}")

P('\n== C. Python ==')
P(f'.py files that mention .qec: {len(py_rows)}; ' + ', '.join(f'{k}: {v}' for k, v in py_counts.items()))
P(f"   of them mention CainXu: {sum(1 for r in py_rows if r['cainxu'])}; use the shared reader: "
  f"{sum(1 for r in py_rows if r['shared_reader'])}")
for r in py_rows:
    if r['class'] != 'passes the path on':
        P(f"   {r['stmt_words']:2d} words  {'shared' if r['shared_reader'] else 'raw   '} "
          f"{'CainXu' if r['cainxu'] else '      '} {r['lines']:5d}  {r['owner']:14s} {r['path']}")

P('\n== D. Installed CainXu2026.qec ==')
P(f'joined text: {len(qec.encode("utf-8"))} bytes, {len(qec_lines)} lines')
for label, n, arm in form_counts:
    tag = {True: 'Lean arm', False: 'NO Lean arm', None: ''}[arm]
    P(f'   {n:8d}  {label:52s} {tag}')
P('forms present today that the Lean reader has no arm for: ' + ('; '.join(f'{lbl} ({n})' for lbl, n in no_lean_arm) or 'none'))

P('\n== E. First guard taken by the present readers on the new forms (order of guards only) ==')
for t, o, l in trace['statements']:
    P(f'   {t[:70]}...' if len(t) > 70 else f'   {t}')
    P(f'      OCaml: {o}')
    P(f'      Lean : {l}')
for t, o, l in trace['code_rows']:
    P(f'   {t}')
    P(f'      OCaml: {o}')
    P(f'      Lean : {l}')
P(f'code rows that the .qec reader would take for a merge template: {len(TEMPLATE_SPLIT)}')
P('\n== F. Owners ==')
P('Syntax dependents by owner claim: ' + ', '.join(f'{k}: {v}' for k, v in closure_owner.most_common()))
P(f'Syntax dependents in no lake target: {len(no_target)} ({sum(r["lines"] for r in no_target)} lines)')
P('OCaml statement sites by owner claim: ' +
  ', '.join(f'{k}: {v}' for k, v in
            Counter(r['owner'] for r in ml_rows if not r['path'].startswith('compiler/test')).most_common()))

if '--json' in sys.argv:
    (HERE / 'V2_reader_survey.json').write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding='utf-8')
    P('\nwrote V2_reader_survey.json')
