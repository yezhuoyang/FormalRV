from fractions import Fraction as F
D=86400.0
PROG=5541160853073787024000/1e9  # s
W=2048; w=10; nW=418; nM=606; LA=2*nW*nM
rows=[]
def add(name,count,each_s,owner,evidence):
    rows.append((name,count,each_s,count*each_s,owner,evidence))
slots=LA*W*2**w
add('Phase-fixup CZ slot (maskedPhaseFlips row, one per measured word bit x address)',slots,3.178816,'OURS','maskedPhaseFlips row loop pitch 3178816000 (listing L3921385/L3919947); cxPhaseFixup loop i<W (L3924366)')
add('Lookup CNOT slot (unaryQROMSegCoh leaf, one per word bit x address)',slots,1.576424,'OURS','unaryQROMSegCoh d=0 arm: for j<W every 1576424000 (L3911161)')
add('QCLA adder (qclaRunwayAddC, 2086 bits)',LA,928798.454398,'OURS','qclaRunwayAddC span at call env; Toffoli slot 7.030869 s (qclaInitG L3862033)')
add('Unary-iteration internal node (CCZ AND + CNOT + uncompute)',LA*(2**w-1),17.548947,'OURS','unaryQROMSegCoh arm 1, coefficient 17548947000*(2^d-1)')
add('cxPhaseFixup H+measure per word bit (3 |Y+> injections)',LA*W,7.317332,'OURS','cxPhaseFixup loop i<W every 7317330000 (L3922823)')
add('powerProduct x2 + powerProductRelease x2 per unlookup',LA,2*434.1711+2*673.7955,'OURS','descend.py at call env')
add('copyWindowTo x4 per lookup-addition',LA*4,7.83664,'OURS','cxLaAt body L3924383-87')
add('cosetPrepFromZero x2 (schoolbook const-mult, Cuccaro)',2,100137742.58031,'OURS','runtime_breakdown_at_paper_point.txt')
add('cxIQFT (coherent windowed IQFT, synthesized rotations)',1,382389282.268526,'OURS','runtime_at_paper_point.txt')
add('hadamards (3029 exponent qubits)',1,19642.262315,'OURS','runtime_at_paper_point.txt')
add('cxExpMeasure',1,7048.779842,'OURS','runtime_at_paper_point.txt')
tot=sum(r[3] for r in rows)
print(f'sum of rows {tot:,.1f} s = {tot/D:,.1f} d ; program {PROG:,.1f} s = {PROG/D:,.1f} d ; residual {PROG-tot:,.1f} s')
for r in sorted(rows,key=lambda r:-r[3]):
    print(f'| {r[0]} | {r[1]:,} | {r[2]:,.6f} s | {r[3]/D:,.1f} d | {100*r[3]/PROG:.4f}% | {r[4]} | {r[5]} |')
