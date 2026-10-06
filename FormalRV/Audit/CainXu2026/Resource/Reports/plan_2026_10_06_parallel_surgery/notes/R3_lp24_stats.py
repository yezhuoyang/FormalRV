"""R3 statistics: the declared LP24 logical rows and how they overlap.

Reads the LP24 extraction stage through scripts/program_sources.py (never a raw member read) and prints
the figures quoted in R3_lp24_and_compiler.md, section 1.  Sets and Python integers as bit masks only;
no dense matrix.  Peak memory is well under 1 GB; run time is about 30 s.
Run from the repository root: python <this file>
"""
import collections
import random
import re
import statistics as st
import sys

sys.path.insert(0, '.')
from scripts.program_sources import read_program  # noqa: E402

STAGE = 'FormalRV/Audit/Resource/PaperInputs/components/CainXu2026Codes/LP24/extraction.qec'
N, K = 5278, 1480
FACTOR = re.compile(r'([XYZ])\[(\d+)\]')


def load():
    stab = {'X': [], 'Z': []}
    log = {'X': {}, 'Z': {}}
    for line in read_program(STAGE).split('\n'):
        s = line.strip()
        if s.startswith('stab '):
            f = FACTOR.findall(s)
            kinds = {a for a, _ in f}
            assert len(kinds) == 1
            stab[kinds.pop()].append(sum(1 << int(b) for _, b in f))
            continue
        m = re.match(r'log([XZ])\[(\d+)\]\s+(.*)', s)
        if m:
            f = FACTOR.findall(m.group(3))
            assert {a for a, _ in f} == {m.group(1)}
            log[m.group(1)][int(m.group(2))] = sum(1 << int(b) for _, b in f)
    return stab, {k: [v[i] for i in range(K)] for k, v in log.items()}


def pc(m):
    return bin(m).count('1')


def quantiles(v, ps=(0, 5, 25, 50, 75, 95, 100)):
    v = sorted(v)
    return {p: v[min(len(v) - 1, int(p / 100 * (len(v) - 1) + 0.5))] for p in ps}


def layer(rows, idx):
    cnt = [0] * N
    tot = 0
    for i in idx:
        m = rows[i]
        tot += pc(m)
        while m:
            b = m & -m
            cnt[b.bit_length() - 1] += 1
            m ^= b
    return tot, max(cnt), sum(c > 0 for c in cnt)


def main():
    random.seed(20261006)
    stab, log = load()
    print('checks: X', len(stab['X']), 'Z', len(stab['Z']),
          'weights', collections.Counter(pc(m) for m in stab['X'] + stab['Z']))
    for kind in 'XZ':
        rows = log[kind]
        other = stab['Z' if kind == 'X' else 'X']
        w = [pc(m) for m in rows]
        print(f'log{kind}: weight min {min(w)} max {max(w)} mean {st.mean(w):.1f} quantiles {quantiles(w)}')
        print('  histogram by 100:', sorted(collections.Counter(x // 100 * 100 for x in w).items()))
        dis = sum(1 for a in range(K) for b in range(a + 1, K) if rows[a] & rows[b] == 0)
        print(f'  pairwise disjoint pairs: {dis} of {K * (K - 1) // 2} ({dis / (K * (K - 1) / 2):.5f})')
        ov = [pc(rows[a] & rows[b]) for a, b in
              ((random.randrange(K), random.randrange(K)) for _ in range(20000)) if a != b]
        print(f'  overlap of a random pair: mean {st.mean(ov):.1f} quantiles {quantiles(ov)}')
        order = sorted(range(K), key=lambda i: w[i])
        best = 0
        for trial in range(301):
            o = order[:]
            if trial:
                random.shuffle(o)
            used = 0
            c = 0
            for i in o:
                if rows[i] & used == 0:
                    c += 1
                    used |= rows[i]
            best = max(best, c)
        print(f'  largest pairwise-disjoint family found (greedy, 301 orders): {best}; N / min weight = {N // min(w)}')
        for label, idx in (('rows 0..32', range(33)), ('rows 0..129', range(130)), ('rows 0..1159', range(1160)),
                           ('1160 random rows', random.sample(range(K), 1160))):
            tot, mx, touched = layer(rows, idx)
            print(f'  layer of {label}: sum of weights {tot} = {tot / N:.1f} N; '
                  f'most rows on one qubit {mx}; qubits touched {touched}')
        for k in (2, 8, 33):
            prod = []
            for s in range(0, K - k, 37):
                m = 0
                for i in range(s, s + k):
                    m ^= rows[i]
                prod.append(pc(m))
            print(f'  product of {k} consecutive rows: mean weight {st.mean(prod):.0f}')
        sample = random.sample(range(K), 60)
        touch = [sum(1 for c in other if c & rows[i]) for i in sample]
        print(f'  opposite-type checks meeting one row (60 rows): mean {st.mean(touch):.0f} '
              f'min {min(touch)} max {max(touch)} of {len(other)}')
        union = 0
        for m in rows:
            union |= m
        print(f'  qubits in at least one row: {pc(union)} of {N}')
    bad = sum(1 for a in range(0, K, 7) for b in range(K)
              if (pc(log['X'][a] & log['Z'][b]) & 1) != (a == b))
    print('symplectic pairing violations (every 7th X row against all Z rows):', bad)
    y = [pc(log['X'][i] | log['Z'][i]) for i in range(K)]
    print(f'Y rows (support = union): weight min {min(y)} max {max(y)} mean {st.mean(y):.1f}')
    deg = collections.Counter()
    for kind in 'XZ':
        d = collections.Counter()
        for m in stab[kind]:
            while m:
                b = m & -m
                d[b.bit_length() - 1] += 1
                m ^= b
        deg[kind] = collections.Counter(d.get(q, 0) for q in range(N))
    print('data-qubit degree in X checks', dict(deg['X']), 'in Z checks', dict(deg['Z']))


if __name__ == '__main__':
    main()
