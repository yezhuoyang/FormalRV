"""Negative controls: a single-gate mutation of the compiled circuit must be caught.

Mutation sites are drawn from the lines the unmutated run (seed 1, first input) executes, so each
mutant differs from the original on the simulated trajectory.
"""
import random, sys
import simcirc as sc

path, bound = sys.argv[1], float(sys.argv[2])
n_each = int(sys.argv[3]) if len(sys.argv) > 3 else 3
lines = open(path).read().splitlines()
sc.COVER.clear()
sc.main(path, bound, runs=1)
cov = set(sc.COVER)
print(f'coverage: {len(cov)} of {len(lines)} lines executed on the first trajectory')
rng = random.Random(7)


def pick(prefix):
    xs = [i for i, l in enumerate(lines) if l.startswith(prefix) and (i + 1) in cov]
    return rng.sample(xs, min(n_each, len(xs)))


muts = []
for i in pick('RZ '):
    t = lines[i].split()
    muts.append((i, f'RZ {t[1]} {int(t[2]) + 1}', 'RZ angle halved'))
for i in pick('RZ '):
    muts.append((i, '', 'RZ deleted'))
for i in pick('CX '):
    muts.append((i, '', 'CX deleted'))
for i in pick('H '):
    muts.append((i, '', 'H deleted'))
for i in pick('X '):
    muts.append((i, '', 'X deleted'))
caught = 0
for i, new, what in muts:
    m = list(lines)
    m[i] = new
    open('mut.txt', 'w').write('\n'.join(m) + '\n')
    print(f'--- mutant: line {i + 1} "{lines[i]}" -> "{new}" ({what})', flush=True)
    try:
        w = sc.main('mut.txt', bound, runs=1)
        caught += w > bound / 2
    except (AssertionError, sc.Leak) as e:
        print('  caught structurally:', e, flush=True)
        caught += 1
print(f'caught {caught}/{len(muts)} mutants')
