"""Execution inputs of the Gidney2025 .sysprog for resource_vm at the RSA-2048 paper point.

usage: python make_paper_inputs.py POINT.json INSTANCE.json OUT.inputs

POINT.json    every scalar the program's `params` line names (the point the Lean module
              Semantic/Validation/PaperPointRequires proves admissible)
INSTANCE.json the residue primes in certificate order (`primes`), the same list as
              FormalRV/Shor/Witness/RSA2048Residue/Primes.lean

Tables:
  Pmod, Pm1      explicit: the 21640 primes and p - 1 (PaperPointTables.TR.pr)
  Tanf           bound[P*primeStride + W1*2^w1, 0, 2^34-1]: tanfR holds ANF words of at most
                 34 bits (anfTab 6 32 / 6 22 / 5 34 in PaperPointTables.tanfAt).  The last
                 W1*2^w1 entries are the tail lookup after the primes, read at offset
                 P*primeStride (`toffTail(nP*primeStride)` in the program).  709,113,216 entries
                 exceed the VM's explicit-table limit, so only its guard envelope is used
  Tbar           bound[4096*P*primeStride, 0, 255]: tbarOf … 8 words (tbarOf_lt)
  synthBits,     the certified per-depth Clifford+T counts ctDepthL / ctDepthT of
  tSynth         FormalRV/Descent/Passes/CliffordT/CliffordTNoise.lean, evaluated by Lean (depths 0..63;
                 the certificates cover depths up to 32, zero beyond)
  synthAnc       1 where a depth has a certified word (ctDepthL > 0), else 0
"""
import json, sys

CT_L = [0, 0, 3, 8, 1156, 1190, 1169, 1162, 1166, 1242, 1212, 1203, 1157, 1131, 1196, 1162, 1178,
        1159, 1153, 1174, 1162, 1128, 1240, 1268, 1154, 1302, 1325, 1343, 1393, 1440, 1408, 1465,
        1465] + [0] * 31
CT_T = [0, 0, 0, 1, 92, 94, 94, 92, 94, 96, 96, 96, 94, 90, 94, 92, 94, 92, 92, 92, 92, 90, 98,
        100, 94, 102, 106, 106, 110, 114, 110, 116, 116] + [0] * 31

PARAMS = ("P m mx my D cl ell f w1 W1 w3 W3a W3b w4 W4 trunc maskBits gradBits top recTop ehLogD "
          "expBase dlogBase accBase resBase helpBase addrBase ppBase recBase gradBase cb primeStride "
          "offL1 offL3a offL3b offL3c offL4 modN shT baseG baseH").split()

point_path, inst_path, out = sys.argv[1:4]
pt = json.load(open(point_path))
primes = [int(p) for p in json.load(open(inst_path))['primes']]
P, stride = int(pt['P']), int(pt['primeStride'])
tail = int(pt['W1']) * 2 ** int(pt['w1'])
assert len(primes) == P, (len(primes), P)
lines = [f"{k}={int(pt[k])}" for k in PARAMS]
lines += ['Pmod=[' + ','.join(map(str, primes)) + ']',
          'Pm1=[' + ','.join(str(p - 1) for p in primes) + ']',
          f'Tanf=bound[{P * stride + tail},0,{2 ** 34 - 1}]',
          f'Tbar=bound[{4096 * P * stride},0,255]',
          'tSynth=[' + ','.join(map(str, CT_T)) + ']',
          'synthAnc=[' + ','.join('1' if l > 0 else '0' for l in CT_L) + ']',
          'synthBits=[' + ','.join(map(str, CT_L)) + ']']
open(out, 'w', encoding='utf-8', newline='\n').write('\n'.join(lines) + '\n')
print('wrote', out, len(lines), 'inputs')
