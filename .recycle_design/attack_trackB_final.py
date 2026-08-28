# -*- coding: utf-8 -*-
"""Apply the FINAL (attack-corrected) Track-B patch set to a copy of GE2021Paper.lean."""
import io, os, sys
R = r"C:\Users\yezhu\Documents\FormalRV"
SRC = os.path.join(R, "FormalRV", "Shor", "Program", "GE2021Paper.lean")
OUT = os.path.join(R, ".recycle_design", "FINAL_GE2021Paper_trackB.lean")

s = io.open(SRC, encoding="utf-8").read()

B3_OLD = ('#guard rep "env: bits = w * numWin (the windows exactly tile the register)"\n'
          '  (envOf "bits" == envOf "w" * envOf "numWin")')

B3_NEW = io.open(os.path.join(R, ".recycle_design", "FINAL_B3_newtext.txt"),
                 encoding="utf-8").read().rstrip("\n")

PATCHES = [
 ("B1", '  [ ("w",3), ("wExp",2), ("wMul",1), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)',
        '  [ ("w",5), ("wExp",2), ("wMul",3), ("W",5), ("bits",6), ("gSep",3), ("pieceLen",4)'),
 ("B2", '  , ("qStart",0), ("numWin",2), ("tSize",32)',
        '  , ("qStart",0), ("numWin",3), ("tSize",32)'),
 ("B3", B3_OLD, B3_NEW),
]
out = s
for tag, old, new in PATCHES:
    n = out.count(old)
    if n != 1:
        print("PATCH %s count=%d ABORT" % (tag, n)); sys.exit(1)
    out = out.replace(old, new)
    print("applied", tag)
io.open(OUT, "w", encoding="utf-8", newline="\n").write(out)
print("wrote", OUT)
