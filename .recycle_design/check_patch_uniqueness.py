# -*- coding: utf-8 -*-
import io, sys
R = r"C:\Users\yezhu\Documents\FormalRV"

CHECKS = [
 ("FormalRV/Shor/Program/GE2021QCLA.lean",
  '''      bits = 6, gSep = 3, pieceLen = 4  \u21d2  2 runway pieces, 12 runway-add calls

      quantity                  ripple (frozen)   QCLA (sibling)    delta
      Toffolis                              600              888    1.48\u00d7
      Clifford                            2 785            2 977    1.07\u00d7
      wires touched                         901              917      +16
      per runway-add Toffolis                16               40    2.5\u00d7
      adder share of Toffolis               32 %             54 %'''),
 ("FormalRV/Shor/Program/GE2021QCLA.lean",
  '''  **The proxy.**  The whole-circuit Toffoli count rises 1.48\u00d7, not 2.5\u00d7, because at this setting the
  adder is only 32 % of the Toffolis before the swap \u2014 the lookups are the rest.'''),
 ("FormalRV/Shor/Program/GE2021QCLA.lean",
  '''    (cOld.toff == 600 && cNew.toff == 888
      && cOld.cliff == 2785 && cNew.cliff == 2977
      && wOld == 901 && wNew == 917
      -- the delta is 12 runway-add calls at 24 extra Toffolis each
      && cNew.toff - cOld.toff == 12 * (40 - 16))'''),
 ("FormalRV/Audit/CainXu2026/CainXuPPMProtocol.lean",
  '''    (ws.length == 648
      && (ws.filter (\u00b7 < 5)).length == 624 && (ws.filter (\u00b7 \u2265 5)).length == 24
      && ws.foldl max 0 == 6
      -- the paper's own rule is 2.79x cheaper than charging 3 per layer
      && paperTimedLayers ws == 696
      && 3 * ws.length == 1944
      && 1944 * 100 / 696 == 279)'''),
 ("FormalRV/Audit/CainXu2026/CainXuPPMProtocol.lean",
  '''      && lp.length == 13672 && timedLayers lp == 1944
      -- one magic request per Toffoli, over the WHOLE program
      && magicRequests lp == toff && toff == 888)'''),
 ("FormalRV/Audit/CainXu2026/CainXuPPMProtocol.lean",
  '''    (timedLayers lp / 3 == 648
      && magicRequests lp * 100 / (timedLayers lp / 3) == 137)'''),
 ("FormalRV/Audit/CainXu2026/CainXuAllLayerGaps.lean",
  '''    (shorWidths.length == 648
      && shorWidths.foldl (\u00b7+\u00b7) 0 == 888
      && shorWidths.foldl max 0 == 6
      && shorWidths.foldl (\u00b7+\u00b7) 0 * 100 / shorWidths.length == 137)'''),
 ("FormalRV/Audit/CainXu2026/CainXuAllLayerGaps.lean",
  '''    (paperTimedLayers shorWidths == 696
      && 3 * shorWidths.length == 1944
      && (shorWidths.filter (\u00b7 < 5)).length == 624)'''),
 ("FormalRV/Shor/ProgramAdapters/GE2021/Seam/MatchedEnvLayout.lean",
  '''theorem shipped_env_fails_the_real_tiling : 1 * 2 \u2260 6 := by norm_num'''),
]

bad = 0
for f, txt in CHECKS:
    s = io.open(R + "\\" + f.replace("/", "\\"), encoding="utf-8").read()
    c = s.count(txt)
    print(("OK  " if c == 1 else "BAD(%d)" % c), f, "|", txt.splitlines()[0][:70].encode("ascii","replace").decode())
    if c != 1:
        bad += 1
sys.exit(1 if bad else 0)
