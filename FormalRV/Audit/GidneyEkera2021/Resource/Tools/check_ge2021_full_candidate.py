"""Build the staged GE2021 program using padded runways and recycled exponents.

The canonical source and its active proof build are untouched. The replacement
contracts describe executable layout/resource obligations; the old contiguous,
coherent-register success theorem is not asserted for this different program.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'lakefile.toml').is_file())
sys.path.insert(0, str(ROOT))
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_padded_arithmetic import candidate_sources
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_workspace_reuse import checked_sources
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_exponent_boundaries import replace_once

STAGED = ROOT / 'compiler/_scratch/three_paper_pipeline/full_ge2021'
RECORDS = ('((2^(wExp + wMul) - 1) + W'
           ' + (2^((wExp + wMul)//2) - (wExp + wMul)//2 - 1)'
           ' + (2^((wExp + wMul) - (wExp + wMul)//2) - ((wExp + wMul) - (wExp + wMul)//2) - 1))')

SEMICLASSICAL = '''
gadget geSemiclassicalWindow[q: recBase + nE, c: cb + nE](wExp, expWire, recBase, m, nA, nE, cb):
  for 0 ≤ i < min(wExp, nE - m*wExp):
    for ((m*wExp + i)//nA)*nA ≤ u < m*wExp + i:
      ctrl recBase + u:
        Rz(expWire + i, m*wExp + i - u)
    H(expWire + i)
    measure expWire + i ↦ c[cb + m*wExp + i]
    when c[cb + m*wExp + i]:
      X(recBase + m*wExp + i)
      X(expWire + i)

spec geSemiclassicalWindow:
  requires  0 < wExp ∧ 0 < nA ∧ nA < nE ∧ nE ≤ 2*nA
            ∧ expWire + wExp ≤ recBase ∧ recBase + nE ≤ dim ∧ cb + nE ≤ dim
  resource  { toffoli: 0, meas: min(wExp, nE - m*wExp),
              qubits: wExp + nE }
'''


def replace_spec(source, name, body):
    pattern = rf'(?m)^spec {re.escape(name)}:\n(?:[ \t].*\n|\n)*'
    result, count = re.subn(pattern, f'spec {name}:\n{body.rstrip()}\n\n', source)
    if count != 1:
        raise ValueError('Expected one source contract for ' + name)
    return result


def full_sources():
    source, main = candidate_sources()
    source = source.replace('params  wExp, wMul, W, w, gSep', 'params  wExp, wMul, W, gSep')
    source = source.replace('params  numMults, numWin, numWinMul, tSize, ctrl, cb, nA',
                            'params  numMults, numWinMul, tSize, ctrl, nA')
    source = source.replace('params  ehM, ehL, ehD', 'params  ehM, ehL')
    # Source window is now a virtual concatenation of low data, the second
    # complete piece, and one short-fold carry. Its last three window bits are zero.
    old = next(line for line in source.splitlines() if line.startswith('define geSourceWindow('))
    source = replace_once(source, old,
        'define geSourceWindow(bits, gSep, pieceLen, wMul, k, y) = Σ i < wMul . '
        '(if k*wMul + i < gSep + pieceLen then bit(y, i)*2^(k*wMul + i) else '
        '(if k*wMul + i < gSep + pieceLen + 1 then bit(y, i)*2^pieceLen else 0))')
    start, end = source.index('program ge2021Ideal['), source.index('spec ge2021Ideal:')
    program = f'''program ge2021Ideal[q: ctrl + 1, c: recSlots]:
  gePreparePaddedTwoPieces(bits, cm, N, Ninv, 1, gSep, pieceLen, pBase, accBase, addBase) @ id()
  gePreparePaddedTwoPieces(bits, cm, N, Ninv, 0, gSep, pieceLen, wBase, accBase, addBase) @ id()
  X(ctrl)
  for 0 ≤ m < numMults:
    hadamards(expWire, min(wExp, nA + ehL - m*wExp)) @ id()
    gMultiplicationRwLoaded(wExp, wMul, W, bits, gSep, pieceLen, pBase, wBase,
                            addrZone, expWire, 0, m, 0, numWinMul, tSize, ctrl,
                            m*2*numWinMul*{RECORDS}) @ id()
    geSemiclassicalWindow(wExp, expWire, recBase, m, nA, nA + ehL,
                          2*numMults*numWinMul*{RECORDS}) @ id()
  readout(bits, gSep, pieceLen, pBase, wBase, numMults,
          2*numMults*numWinMul*{RECORDS} + nA + ehL) @ id()

'''
    source = source[:start] + program + source[end:]
    source = replace_spec(source, 'ge2021Ideal', '''
  requires  0 < wExp ∧ 0 < wMul ∧ 0 < gSep ∧ 0 < cm ∧ cm ≤ gSep
            ∧ bits = 2*gSep ∧ pieceLen = gSep + cm ∧ W = bits
            ∧ N%2 = 1 ∧ 1 < N ∧ N < 2^bits ∧ N*2^cm ≤ 2^(bits + cm)
            ∧ N*Ninv%2^(bits + cm) = 1 ∧ Ninv < 2^(bits + cm)
            ∧ 1 < g ∧ g < N ∧ 0 < gInv ∧ gInv < N ∧ g*gInv%N = 1
            ∧ 0 < ehM ∧ 0 < ehL ∧ nA = ehM + ehL
            ∧ numMults = ceilDiv(nA + ehL, wExp)
            ∧ numWinMul = ceilDiv(gSep + pieceLen + 1, wMul)
            ∧ tSize = 2^(wExp + wMul)
            ∧ (∀ m < numMults . ∀ pass < 2 . ∀ k < numWinMul . ∀ a < tSize .
                 T[((2*m + pass)*numWinMul + k)*tSize + a]
                   = geTableValue(bits, N, g, gInv, wExp, wMul, gSep, pieceLen,
                                  nA, nA + ehL, m, pass, k, a))
            ∧ (∀ b < 2*numMults*numWinMul . ∀ i < W . ∀ lo < 2^halfLo(wExp + wMul) .
                 Tbar[(b*tSize)*(W*2^halfLo(wExp + wMul)) + i*2^halfLo(wExp + wMul) + lo]
                   = gePhaseWord(wExp + wMul, b*tSize, i, lo))
            ∧ pBase + regWidth(bits, gSep, pieceLen) ≤ wBase
            ∧ wBase + regWidth(bits, gSep, pieceLen) ≤ addrZone
            ∧ addrZone + zoneStride(wExp, wMul) ≤ accBase
            ∧ accBase + bits + cm ≤ addBase
            ∧ addBase + bits + cm + 1 ≤ expWire
            ∧ expWire + wExp ≤ recBase ∧ recBase + nA + ehL ≤ ctrl ∧ ctrl < dim
            ∧ recSlots = measLaChain(wExp, wMul, W, numMults, numWinMul)
                           + nA + ehL + regWidth(bits, gSep, pieceLen)
  assumes   {{ |0⟩_q[0, dim) }}
  ensures   {{ |0⟩_q[expWire, expWire + wExp)
               ⊗ |0⟩_q[addrZone, addrZone + zoneStride(wExp, wMul))
               ⊗ |0⟩_q[accBase, accBase + bits + cm)
               ⊗ |0⟩_q[addBase, addBase + bits + cm + 1) }}
  outcomes  none
  resource  { qubits: ctrl + 1,
              meas: measLaChain(wExp, wMul, W, numMults, numWinMul)
                      + nA + ehL + regWidth(bits, gSep, pieceLen) }
''')
    # Fold only the source of a pass; its otherwise idle lookup buffer provides
    # the carry and clean adder scratch. The target has a separate lookup buffer.
    before = ('                                            numWinMul, tSize, ctrl, cb):\n'
              '  for 0 ≤ k < numWinMul:')
    source = replace_once(source, before,
        '                                            numWinMul, tSize, ctrl, cb):\n'
        '  geFoldRunway(gSep, pieceLen - gSep, pieceLen, pBase + ((m + pass)%2)*(wBase - pBase)) @ id()\n'
        '  for 0 ≤ k < numWinMul:')
    marker = '\nspec gMultiplyAddRwLoaded:'
    source = replace_once(source, marker,
        '\n  uncompute geFoldRunway(gSep, pieceLen - gSep, pieceLen, pBase + ((m + pass)%2)*(wBase - pBase)) @ id()\n' + marker)
    old_copy = 'copyWindowTo(wMul, srcBase, k,    (addrZone) + wExp) @ id()'
    if source.count(old_copy) != 2:
        raise ValueError('Unexpected source-copy sites')
    source = source.replace(old_copy,
        'geCopyFoldedWindow(gSep, pieceLen - gSep, pieceLen, srcBase, wMul, k, addrZone + wExp) @ id()')
    # The contiguous-register semantic contracts do not describe the folded
    # circuit. Keep truthful layout/resource contracts without asserting them.
    for name, multiplier_count in [('gMultiplicationRwLoaded', '2'), ('gMultiplyAddRwLoaded', '1')]:
        source = replace_spec(source, name, f'''
  requires  0 < wExp ∧ 0 < wMul ∧ 0 < gSep ∧ gSep < pieceLen
            ∧ pieceLen - gSep ≤ gSep ∧ bits = 2*gSep ∧ W = bits
            ∧ numWinMul = ceilDiv(gSep + pieceLen + 1, wMul)
            ∧ pBase + regWidth(bits, gSep, pieceLen) ≤ wBase
            ∧ wBase + regWidth(bits, gSep, pieceLen) ≤ addrZone
            ∧ addrZone + zoneStride(wExp, wMul) ≤ eBase
            ∧ eBase + (eWin + 1)*wExp ≤ ctrl ∧ ctrl < dim
  resource  {{ toffoli: {multiplier_count}*(numWinMul*toffLookupAdd(wExp + wMul, bits, gSep, pieceLen)
                                       + 4*(pieceLen - gSep + 1)),
              meas: {multiplier_count}*numWinMul*measLookupAdd(wExp + wMul, W) }}
''')
    source = replace_spec(source, 'gLaRwAtLoaded', '''
  requires  0 < wExp ∧ 0 < wMul ∧ 0 < gSep ∧ gSep < pieceLen
            ∧ pieceLen - gSep ≤ gSep ∧ bits = 2*gSep ∧ W = bits
            ∧ srcBase + regWidth(bits, gSep, pieceLen) ≤ addrZone
            ∧ tgtBase + regWidth(bits, gSep, pieceLen) ≤ addrZone
            ∧ (srcBase + regWidth(bits, gSep, pieceLen) ≤ tgtBase
                ∨ tgtBase + regWidth(bits, gSep, pieceLen) ≤ srcBase)
            ∧ addrZone + zoneStride(wExp, wMul) ≤ eBase + eWin*wExp
            ∧ eBase + (eWin + 1)*wExp ≤ ctrl ∧ ctrl < dim
  resource  { toffoli: toffLookupAdd(wExp + wMul, bits, gSep, pieceLen),
              meas: measLookupAdd(wExp + wMul, W) }
''')
    return source + '\n' + SEMICLASSICAL, main


def stage():
    source, main = full_sources()
    STAGED.mkdir(parents=True, exist_ok=True)
    manifest_path = STAGED / 'authored_manifest.json'
    old = json.loads(manifest_path.read_text()) if manifest_path.exists() else {}
    rows = {}
    for name, value in [('GE2021.shared.prog', source), ('GE2021.prog', main)]:
        path = STAGED / name
        if path.exists() and hashlib.sha256(path.read_bytes()).hexdigest() != old.get(name):
            raise ValueError('Staged source changed outside this tool: ' + name)
        data = value.encode('utf-8')
        path.write_bytes(data)
        rows[name] = hashlib.sha256(data).hexdigest()
    manifest_path.write_text(json.dumps(rows, indent=2) + '\n', encoding='utf-8')
    checked_sources()
    return rows


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', action='store_true', required=True)
    parser.parse_args()
    print(json.dumps(stage(), indent=2))
