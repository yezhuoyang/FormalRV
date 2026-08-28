# -*- coding: utf-8 -*-
import io, os
R = r"C:\Users\yezhu\Documents\FormalRV"
GP = "FormalRV/Shor/Program/GE2021Paper.lean"
ME = "FormalRV/Shor/ProgramAdapters/GE2021/Seam/MatchedEnvLayout.lean"

M1_OLD = '''/-- \u26a0\u2605\u2605\u2605\u2605\u2605\u2605 **AND THE SHIPPED ENVIRONMENT FAILS THE REAL RELATION.**

`fullEnvG` has `wMul = 1`, `numWin = 2`, `bits = 6`: the windows cover `1 \u00b7 2 = 2` of the `6`
multiplicand bits.  The shipped guard passes only because it measures the DEAD `w = 3` against
`numWin = 2`.

\u21d2 A defect in the frozen program, not merely in this file's choice of parameters.  Recorded as a
theorem because the guard family cannot see it.

\u26a0 SCOPE: this proves the ARITHMETIC (`1 * 2 \u2260 6`).  That the under-coverage is a semantic error
follows from `copyWindowTo`'s body, quoted above, and is not itself formalised here. -/
theorem shipped_env_fails_the_real_tiling : 1 * 2 \u2260 6 := by norm_num'''

B3_OLD = ('#guard rep "env: bits = w * numWin (the windows exactly tile the register)"\n'
          '  (envOf "bits" == envOf "w" * envOf "numWin")')

s_me = io.open(os.path.join(R, ME.replace("/", os.sep)), encoding="utf-8").read()
s_gp = io.open(os.path.join(R, GP.replace("/", os.sep)), encoding="utf-8").read()
print("M1 extended oldText count =", s_me.count(M1_OLD))
print("B3 oldText count          =", s_gp.count(B3_OLD))
