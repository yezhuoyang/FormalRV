# -*- coding: utf-8 -*-
import io, os, sys
S = os.path.dirname(os.path.abspath(__file__))
TGT = r"C:/Users/yezhu/Documents/FormalRV/FormalRV/Shor/Program/GE2021Paper.lean"
src = io.open(TGT, encoding='utf-8').read()
for i in range(1, 9):
    o = io.open(os.path.join(S, "p%d.old" % i), encoding='utf-8').read()
    n = io.open(os.path.join(S, "p%d.new" % i), encoding='utf-8').read()
    c = src.count(o)
    if c != 1:
        print("P%d: FAIL count=%d" % (i, c))
        sys.exit(1)
    idx = src.index(o)
    print("P%d: unique at line %d  (old %d chars -> new %d chars)" % (i, src[:idx].count("\n") + 1, len(o), len(n)))
    src = src.replace(o, n)
io.open(sys.argv[1], 'w', encoding='utf-8', newline='').write(src)
print("WROTE", sys.argv[1])
