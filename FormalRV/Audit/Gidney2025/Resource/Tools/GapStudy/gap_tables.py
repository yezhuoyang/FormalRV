"""Gidney2025 runtime gap tables: one prime of the compiled listing against the paper's time model.

usage: python gap_tables.py LISTING INPUTS

Reads the listing through calltree.Browser (exact naturals, the listing's own declared spans) and prints
1. per loop: iterations per prime, our time per iteration and per prime, the paper's model (main.tex
   tbl:subroutine-tallies at 2 ms per addition, 2 ms per lookup, 1 ms per phaseup, l.1214);
2. one prime split by operation kind (lookup, addition, phaseup, readout, streaming, measured fix-up,
   copies, and the remainder of each step's pitch);
3. the operations' own durations.
A `when` item is a measured fix-up: the listing reserves it as taken (the paper counts it at one half).
"""
import pathlib
import sys
from collections import defaultdict

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from calltree import Browser, FOR, F  # noqa: E402

ADD = {'gidneyAddNoCarry__Hot1', 'gidneyAddNoCarry__Hot2', 'gidneyModAddSub', 'gidneyModAddBackRec',
       'conditionalAddPNC', 'gidneyCompare', 'addConstNoCarry'}
COPY = {'cxCascade', 'accYSwapG', 'scatterBand'}

# the paper's model per iteration: (additions, lookups, phaseups), tbl:subroutine-tallies
PAPER = {'loop1': (1, 1, 0), 'loop2': (2, 0, 0), 'loop3 startup': (0, 1, 0), 'loop3 body': (2, 1, 0),
         'loop4': (1.5, 2.5, 1), 'unloop3 body': (2.5, 1.5, 1), 'unloop3 cleanup': (0, 0, 1),
         'unloop2': (2, 0, 0)}


def paper_ms(row):
    a, l, p = PAPER[row]
    return 2 * a + 2 * l + 1 * p


def kind(item, ctx):
    k, name, _, _, guarded = item
    if guarded:
        return 'measured fix-up (reserved as taken)'
    if k == 'call' and name == 'lookupPP':
        return 'lookup'
    if k == 'call' and name in ADD:
        return 'addition'
    if k == 'call' and name == 'mxDescending':
        return 'X readout'
    if k == 'call' and name in COPY:
        return 'copies (CX cascades, swaps)'
    if k == 'for' and name.startswith('z_sz'):
        return 'cold <-> hot streaming'
    if (k == 'call' and name.startswith('powerProduct')) or k == 'for':
        return 'lookup' if ctx == 'lookup' else 'phaseup'
    return 'other: ' + name


class Prime:
    def __init__(self, listing, inputs):
        self.b = Browser(listing, inputs, {})
        self.rows = []          # (loop row, iterations per prime, our ns per iteration)
        self.kinds = defaultdict(int)
        self.ops = {}

    def loop_body(self, g):
        """Items of the body of `g`'s single top-level loop, at its first trip, and the trip pitch."""
        b = self.b
        args = b.find(g)
        d = b.gadgets[g]
        env = {**b.env, **dict(zip(d['formals'], args))}
        node = next(k for k in b.gtree(g).kids if k.kind == 'for')
        lo, var, hi, how, pitch = FOR.match(node.text).groups()
        lo_v = b.ev(lo, env)
        n = b.ev(hi, env) - lo_v
        env[var] = lo_v
        pitch_v = b.ev(pitch, env)
        b.trees['__body__'] = node
        b.gadgets['__body__'] = {'formals': list(env), 'span': '0', 'lines': []}
        items = b.items('__body__', [env[k] for k in env])
        del b.trees['__body__'], b.gadgets['__body__']
        return n, pitch_v, items

    def add(self, row, count, pitch, items, ctx, mult=1):
        """`count` iterations of one step of `row`, `mult` instances of these items per iteration."""
        self.rows.append((row, count, pitch))
        used = 0
        for it in items:
            self.kinds[kind(it, ctx)] += count * mult * it[3]
            used += mult * it[3]
            if it[0] == 'call':
                self.ops.setdefault(it[1], it[3])
        self.kinds['remainder of the step pitch'] += count * (pitch - used)

    def run(self):
        b = self.b
        # loop 1: one window per trip
        n, pitch, items = self.loop_body('gLoop1')
        self.add('loop1', n, pitch, items, 'lookup')
        # loop 2 and unloop 2: one step call plus its trip's own items
        for g, row in (('gLoop2', 'loop2'), ('gUnloop2', 'unloop2')):
            n, pitch, items = self.loop_body(g)
            flat = []
            for it in items:
                if it[0] == 'call' and it[1] in ('gLoop2Step', 'gUnloop2Step'):
                    flat += b.items(it[1], b.find(it[1]))
                else:
                    flat.append(it)
            self.add(row, n, pitch, flat, 'phaseup')
        # loop 3: startup (items before the first step), 35 steps, the band swaps
        top = b.items('gLoop3', b.find('gLoop3'))
        steps = [it for it in top if it[1] == 'gLoop3Step']
        first = top.index(steps[0])
        self.add('loop3 startup', 1, sum(it[3] for it in top[:first]), top[:first], 'lookup')
        sitems = b.items('gLoop3Step', b.find('gLoop3Step'))
        self.add('loop3 body', len(steps), steps[0][3], sitems, 'lookup')
        rest = [it for it in top[first:] if it[1] != 'gLoop3Step']
        self.add('loop3 swaps', 1, sum(it[3] for it in rest), rest, 'lookup')
        # loop 4
        top = b.items('gLoop4', b.find('gLoop4'))
        steps = [it for it in top if it[1] == 'gLoop4Step']
        self.add('loop4', len(steps), steps[0][3], b.items('gLoop4Step', b.find('gLoop4Step')), 'phaseup')
        # unloop 3: 5 rounds x (7 + swap + 7) steps, then the cleanup
        round_items = b.items('gUnloop3Round', b.find('gUnloop3Round'))
        rounds = [it for it in b.items('gUnloop3Rounds', b.find('gUnloop3Rounds')) if it[1] == 'gUnloop3Round']
        halves = [it for it in round_items if it[1].startswith('gUnloop3Half')]
        per_half = [it for it in b.items('gUnloop3HalfA', b.find('gUnloop3HalfA')) if it[1] == 'gUnloop3Step']
        nsteps = len(rounds) * len(halves) * len(per_half)
        self.add('unloop3 body', nsteps, per_half[0][3], b.items('gUnloop3Step', b.find('gUnloop3Step')), 'phaseup')
        swaps = [it for it in round_items if not it[1].startswith('gUnloop3Half')]
        self.add('unloop3 swaps', len(rounds), sum(it[3] for it in swaps), swaps, 'phaseup')
        top = b.items('gUnloop3', b.find('gUnloop3'))
        clean = [it for it in top if it[1] != 'gUnloop3Rounds']
        whole = b.span('gUnloop3', b.find('gUnloop3'))
        self.add('unloop3 cleanup', 1, whole - sum(it[3] for it in top if it[1] == 'gUnloop3Rounds'), clean, 'phaseup')


def main():
    listing, inputs = sys.argv[1:3]
    p = Prime(listing, inputs)
    p.run()
    prime = p.b.span('gOnePrime', p.b.find('gOnePrime'))
    total = sum(n * pitch for _, n, pitch in p.rows)
    print(f'one prime (gOnePrime span): {prime:,} ns; the rows below sum to {total:,} ns')
    print()
    print('| Loop | Iterations per prime | Ours per iteration | Paper per iteration | Ours per prime | Paper per prime | Ratio |')
    print('|---|---:|---:|---:|---:|---:|---:|')
    for row, n, pitch in p.rows:
        pm = paper_ms(row) if row in PAPER else 0
        ratio = f'{pitch / 1e6 / pm:,.0f}x' if pm else '-'
        print(f'| {row} | {n} | {pitch / 1e6:,.1f} ms | {pm:g} ms | {n * pitch / 1e9:,.3f} s | '
              f'{n * pm / 1e3:,.3f} s | {ratio} |')
    paper_prime = sum(n * paper_ms(r) for r, n, _ in p.rows if r in PAPER) / 1e3
    print(f'| **one prime** | | | | **{total / 1e9:,.3f} s** | **{paper_prime:,.3f} s** | '
          f'**{total / 1e9 / paper_prime:,.0f}x** |')
    print()
    print('| Kind | Per prime | Share |')
    print('|---|---:|---:|')
    for k, v in sorted(p.kinds.items(), key=lambda kv: -kv[1]):
        print(f'| {k} | {v / 1e9:,.3f} s | {100 * v / total:.1f}% |')
    print()
    print('| Operation | Duration |')
    print('|---|---:|')
    for name, ns in sorted(p.ops.items(), key=lambda kv: -kv[1]):
        if not name.startswith('gLoop') and not name.startswith('gUnloop'):
            print(f'| `{name}` | {ns / 1e6:,.3f} ms |')


if __name__ == '__main__':
    main()
