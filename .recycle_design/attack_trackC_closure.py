import os, re

ROOT = r'c:\Users\yezhu\Documents\FormalRV\FormalRV'
BASE = os.path.dirname(ROOT)

mods = {}
for dp, _, fs in os.walk(ROOT):
    for f in fs:
        if not f.endswith('.lean'):
            continue
        p = os.path.join(dp, f)
        rel = os.path.relpath(p, BASE)
        rel = rel.replace(os.sep, '.')[:-5]
        txt = open(p, encoding='utf-8', errors='replace').read()
        mods[rel] = re.findall(r'^import\s+([A-Za-z0-9_.]+)', txt, re.M)

def closure(m):
    seen, st = set(), [m]
    while st:
        x = st.pop()
        if x in seen:
            continue
        seen.add(x)
        st.extend(i for i in mods.get(x, []) if i not in seen)
    return seen

tgt = [k for k in mods if k.endswith('Gidney2025.MainTheorem')]
print('MainTheorem module(s):', tgt)
c = closure(tgt[0])
print('closure size:', len(c))
print('GE2021 modules in closure:', sorted(x for x in c if 'GidneyEkera2021' in x))
print('.Oracle. modules in closure:', [x for x in c if '.Oracle.' in x])
print('EHResourceRealCircuitPhys in closure:', any('EHResourceRealCircuitPhys' in x for x in c))

# NEGATIVE CONTROL: a module that certainly IS in the closure must be found,
# and a fabricated module must NOT be.
print('NEG-CTL closure contains fabricated module:', 'FormalRV.No.Such.Module' in c)
print('POS-CTL closure contains its own target:', tgt[0] in c)

cap = [k for k in mods if k.endswith('GidneyEkera2021.Capstone.EkeraHastad')]
cc = closure(cap[0])
print('EkeraHastad closure size:', len(cc))
print('Oracle/Measured in EkeraHastad closure:', [x for x in cc if '.Oracle.' in x or '.Measured' in x])

cache = {}
def cl(m):
    if m not in cache:
        cache[m] = closure(m)
    return cache[m]

def revdeps(pred):
    tgts = {k for k in mods if pred(k)}
    return {m for m in mods if cl(m) & tgts}, len(tgts)

for name, pred in [
    ('EH analysis capstone', lambda k: k.endswith('GidneyEkera2021.Capstone.EkeraHastad')),
    ('Oracle/* (all)', lambda k: '.Oracle.' in k and 'GidneyEkera2021' in k),
    ('P_phys module', lambda k: 'EHResourceRealCircuitPhys' in k),
    ('IdealQFT seam column', lambda k: 'ProgramAdapters.GE2021.IdealQFT' in k),
    ('Oracle/Measured/*', lambda k: 'GidneyEkera2021.Oracle.Measured.' in k),
]:
    r, n = revdeps(pred)
    print(f'{name}: modules={n} transitive dependents={len(r)}')
