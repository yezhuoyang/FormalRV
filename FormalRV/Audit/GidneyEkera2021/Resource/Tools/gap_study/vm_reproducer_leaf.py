"""Small reproducers: unaryQROMSegCoh with recursion depth d in {1,2,3}, from the new listing (g3) and the old
one (v2/ge.sysprog), same arguments as the qrom extract except d; rv_span = the d = 10 span (an upper bound)."""
import json, pathlib
H = pathlib.Path(__file__).resolve().parent; G = H.parent
ARGS = "2048, 6378, 6388, 4252, 1, 1024, 1063, 9492, 0, 0, 9493, 0, 0, 0, 16725609849312, 50009171823, 14609642010478, 9680457237967794096, 25879335929496665"
SPAN = {'new': json.load(open(G / 'g3/report.json'))['contracts']['unaryQROMSegCoh']['runtime'], 'old': 2064052333}
SRC = {'new': G / 'g3/out.sysprog', 'old': G / 'v2/ge.sysprog'}
for which, src in SRC.items():
    L = src.read_text(encoding='utf-8').split('\n')
    p = next(i for i, s in enumerate(L) if s.startswith('program['))
    q = next((i for i in range(p + 1, len(L)) if L[i] and not L[i].startswith(' ')), len(L))
    for d in (1, 2, 3, 4, 5, 6):
        call = f"unaryQROMSegCoh({d}, {ARGS}, {SPAN[which]})"
        (H / f'leaf_{which}_d{d}.sysprog').write_text('\n'.join(L[:p + 1] + ['  @0 ns  call ' + call] + L[q:]) + '\n', encoding='utf-8', newline='\n')
print('ok')
