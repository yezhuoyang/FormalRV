"""Stage paper-derived GE padded preparation and reversible runway components.

Candidate sources stay in compiler scratch while the canonical proof audit runs.
This script never edits generated program stages or claims a formal proof.
"""
from __future__ import annotations

import argparse
import difflib
import hashlib
import json
from pathlib import Path
import sys

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'lakefile.toml').is_file())
sys.path.insert(0, str(ROOT))
from scripts.program_sources import read_program
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_workspace_reuse import checked_sources, repaired_source
from FormalRV.Audit.GidneyEkera2021.Resource.Tools.check_exponent_boundaries import exponent_source

STAGED = ROOT / 'compiler/_scratch/three_paper_pipeline/padded_arithmetic'

COMPONENTS = '''
gadget gePreparePaddedTwoPieces[q: addBase + bits + cm + 1]
    (bits, cm, N, Ninv, k, gSep, pieceLen, regBase, accBase, addBase):
  cosetPrepFromZero(bits + cm, cm, N, Ninv, k, regBase, accBase, addBase) @ id()
  for 0 ≤ j < bits + cm - gSep:
    CX(regBase + bits + cm - 1 - j, regBase + bits + 2*cm - 1 - j)
    CX(regBase + bits + 2*cm - 1 - j, regBase + bits + cm - 1 - j)
    CX(regBase + bits + cm - 1 - j, regBase + bits + 2*cm - 1 - j)
  hadamards(regBase + gSep, cm) @ id()
  cxCascade(cm, 1, regBase + gSep, 1, addBase) @ id()
  uncompute relocAdder(pieceLen, regBase + pieceLen, addBase) @ id()
  cxCascade(cm, 1, regBase + gSep, 1, addBase) @ id()

spec gePreparePaddedTwoPieces:
  requires  0 < cm ∧ cm ≤ gSep ∧ bits = 2*gSep ∧ pieceLen = gSep + cm
            ∧ N%2 = 1 ∧ k < N ∧ N < 2^bits
            ∧ N*Ninv%2^(bits + cm) = 1 ∧ Ninv < 2^(bits + cm)
            ∧ regBase + 2*pieceLen ≤ accBase
            ∧ accBase + bits + cm ≤ addBase ∧ addBase + bits + cm + 1 ≤ dim
  resource  { toffoli: toffCosetPrep(bits + cm, cm) + 2*pieceLen,
              clifford: cliffCosetPrep(bits + cm, cm, N, Ninv, k)
                        + 3*(bits + cm - gSep) + 3*cm + 4*pieceLen,
              t: 7*(toffCosetPrep(bits + cm, cm) + 2*pieceLen), rot: 0, meas: 0 }

gadget geShortFoldAdder[q: addBase + cm + 2](cm, highBase, carryBase, addBase):
  for 0 ≤ k < cm + 1:
    if k = 0:
      cuccaroMAJ(addBase + cm + 1, highBase, addBase) @ id()
    else:
      cuccaroMAJ(addBase + k - 1, (if k < cm then highBase + k else carryBase), addBase + k) @ id()
  for 0 ≤ k < cm + 1:
    if cm - k = 0:
      cuccaroUMA(addBase + cm + 1, highBase, addBase) @ id()
    else:
      cuccaroUMA(addBase + cm - k - 1, (if cm - k < cm then highBase + cm - k else carryBase), addBase + cm - k) @ id()

spec geShortFoldAdder:
  requires  0 < cm ∧ highBase + cm ≤ carryBase ∧ carryBase < addBase
            ∧ addBase + cm + 2 ≤ dim
  resource  { toffoli: 2*(cm + 1), t: 14*(cm + 1),
              clifford: 4*(cm + 1), rot: 0, meas: 0 }

gadget geFoldRunway[q: srcBase + 2*pieceLen + cm + 3](gSep, cm, pieceLen, srcBase):
  cxCascade(cm, 1, srcBase + gSep, 1, srcBase + 2*pieceLen + 1) @ id()
  geShortFoldAdder(cm, srcBase + pieceLen, srcBase + 2*pieceLen, srcBase + 2*pieceLen + 1) @ id()
  cxCascade(cm, 1, srcBase + gSep, 1, srcBase + 2*pieceLen + 1) @ id()

spec geFoldRunway:
  requires  0 < cm ∧ cm ≤ gSep ∧ pieceLen = gSep + cm
            ∧ srcBase + 2*pieceLen + cm + 3 ≤ dim
  resource  { toffoli: 2*(cm + 1), t: 14*(cm + 1),
              clifford: 2*cm + 4*(cm + 1), rot: 0, meas: 0 }

gadget geCopyFoldedWindow[q: max(srcBase + 2*pieceLen + 1, addrBase + wMul)]
    (gSep, cm, pieceLen, srcBase, wMul, k, addrBase):
  for k*wMul ≤ v < min(gSep, (k + 1)*wMul):
    CX(srcBase + v, addrBase + v - k*wMul)
  for max(gSep, k*wMul) ≤ v < min(gSep + pieceLen, (k + 1)*wMul):
    CX(srcBase + cm + v, addrBase + v - k*wMul)
  for max(gSep + pieceLen, k*wMul) ≤ v < min(gSep + pieceLen + 1, (k + 1)*wMul):
    CX(srcBase + 2*pieceLen, addrBase + v - k*wMul)

spec geCopyFoldedWindow:
  requires  0 < cm ∧ cm ≤ gSep ∧ pieceLen = gSep + cm ∧ 0 < wMul
            ∧ srcBase + 2*pieceLen + 1 ≤ addrBase ∧ addrBase + wMul ≤ dim
  resource  { toffoli: 0, t: 0, rot: 0, meas: 0,
              clifford: min(wMul, gSep + pieceLen + 1 - k*wMul) }
'''


def candidate_sources():
    shared, main = checked_sources()
    previous, previous_main = exponent_source(repaired_source(read_program(shared).replace('\r\n', '\n')),
                                               read_program(main).replace('\r\n', '\n'))
    return previous + '\n' + COMPONENTS, previous_main


def stage():
    shared, main = candidate_sources()
    STAGED.mkdir(parents=True, exist_ok=True)
    for name, content in [('GE2021.shared.prog', shared), ('GE2021.prog', main)]:
        target = STAGED / name
        wanted = content.encode('utf-8')
        if target.exists() and target.read_bytes() != wanted:
            raise ValueError('Existing staged source differs; review before replacing: ' + str(target))
        target.write_bytes(wanted)
    checked_sources()
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in STAGED.glob('*.prog')}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', action='store_true', required=True)
    parser.parse_args()
    print(json.dumps(stage(), indent=2))
