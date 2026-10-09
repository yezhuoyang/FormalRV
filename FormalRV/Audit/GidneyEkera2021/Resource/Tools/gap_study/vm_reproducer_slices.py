"""Slices of the installed GE2021 listing (v2) above the gadget level: one call of a loop gadget at the paper's
arguments (taken from the laat extract, gLaRwAtLoaded(5, 5, 2048, 2048, 1024, 1062, 0, 2126, 4252, 6378, 6462, ...))
with the loop counts reduced. The inputs file is the paper's; only the call's own count arguments change."""
import pathlib
H = pathlib.Path(__file__).resolve().parent; G = H.parent.parent
L = (G / 'v2/ge.sysprog').read_text(encoding='utf-8').split('\n')
p = next(i for i, s in enumerate(L) if s.startswith('program['))
q = next((i for i in range(p + 1, len(L)) if L[i] and not L[i].startswith(' ')), len(L))
RV = "16725609063072, 50009170473, 14609431573853, 9680457237926378904, 25879335927899559"
S = {
  'mulAdd_w2': f"gMultiplyAddRwLoaded(5, 5, 2048, 2048, 1024, 1062, 0, 2126, 4252, 6378, 6462, 0, 0, 0, 606, 2, 1024, 9492, 9493, 0, 0, 0, {RV})",
  'mulAdd_w4': f"gMultiplyAddRwLoaded(5, 5, 2048, 2048, 1024, 1062, 0, 2126, 4252, 6378, 6462, 0, 0, 0, 606, 4, 1024, 9492, 9493, 0, 0, 0, {RV})",
  'mult_w2': f"gMultiplicationRwLoaded(5, 5, 2048, 2048, 1024, 1062, 0, 2126, 4252, 6378, 6462, 0, 0, 606, 2, 1024, 9492, 9493, 0, 0, 0, {RV})",
  'modexp_m2w2': f"gModExpIdealLoaded(5, 5, 2048, 2048, 1024, 1062, 0, 2126, 4252, 6378, 6462, 2, 606, 2, 1024, 9492, 9493, 2026, 0, 0, 0, {RV})",
}
for tag, call in S.items():
    (H / f'{tag}.sysprog').write_text('\n'.join(L[:p + 1] + ['  @0 ns  call ' + call] + L[q:]) + '\n', encoding='utf-8', newline='\n')
print('ok', list(S))
