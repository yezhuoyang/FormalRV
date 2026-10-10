"""Paper point (PaperPointTables.lean:72-82): spread of the accumulator word pre(y) and the resulting
probability that the first readout is nonzero, under the model "residues r_i uniform in [1, p_i)".
Uses the pre-repair instance's 21640 primes (RSA2048Residue/Chunk*.lean at 9a8c64c2), the repo's N (RSA2048.lean), and
the repo's windowContribution (HoareContributionValues.lean:164):
  ((crtCoefficient(L,p) * 2^(j*w4) * addr) % L % N) >> shT, then % (N >> shT).
Mask: s uniform in [0, 2^maskBits) added WITHOUT reduction (eA, TopStart.lean:113)."""
import re, glob, random, math, os, sys, subprocess

root = sys.argv[1]
primes = []
for k in range(11):
    # the pre-repair instance (S2 replaced the primes after 9a8c64c2): read it from that commit
    txt = subprocess.run(["git", "-C", root, "show", f"9a8c64c2:FormalRV/Shor/Witness/RSA2048Residue/Chunk{k:02d}.lean"],
                         capture_output=True, text=True, encoding="utf-8", check=True).stdout
    body = txt.split("def certs", 1)[1]
    primes += [int(a) for a in re.findall(r"\((\d+), \d+, \[", body)]
assert len(primes) == 21640, len(primes)
rsa = open(os.path.join(root, "FormalRV/Shor/Witness/RSA2048.lean"), encoding="utf-8").read()
def flist(name):
    blk = rsa.split(f"def {name} : List ℕ := [", 1)[1].split("]", 1)[0]
    return [int(x) for x in re.findall(r"\d+", blk)]
p_ = math.prod(flist("pFactors")) + 1
q_ = math.prod(flist("qFactors")) + 1
N = p_ * q_
shT, w4, W4, maskBits = 2032, 5, 5, 26
Mt = N >> shT
print("bits N =", N.bit_length(), " Mtrunc =", Mt, " primes range", min(primes), max(primes))

# A_i = (L/p_i) mod N via prefix/suffix products; c_i = ((L/p_i) mod p_i)^(p_i-2) mod p_i
P = len(primes)
pre_ = [1] * (P + 1)
for i, p in enumerate(primes): pre_[i + 1] = pre_[i] * p % N
suf = [1] * (P + 1)
for i in range(P - 1, -1, -1): suf[i] = suf[i + 1] * primes[i] % N
A = [pre_[i] * suf[i + 1] % N for i in range(P)]
# (L/p) mod p: product tree for L, then L mod p^2 // p
def prod_tree(xs):
    while len(xs) > 1:
        xs = [xs[k] * xs[k + 1] if k + 1 < len(xs) else xs[k] for k in range(0, len(xs), 2)]
    return xs[0]
L = prod_tree(list(primes))
C = []
for p in primes:
    lp = (L % (p * p)) // p
    C.append(pow(lp, p - 2, p))
print("L bits =", L.bit_length())
# window table: value(i, j, addr) = ((A_i * ((c_i * 2^(5j) * addr) % p_i)) % N >> shT) % Mt
# ((L/p)*c*x) % L = (L/p) * ((c*x) % p), and then % N = (A * ((c*x)%p)) % N
def wval(i, j, addr):
    p = primes[i]
    return ((A[i] * ((C[i] * (1 << (j * w4)) * addr) % p)) % N >> shT) % Mt
random.seed(1)
tables = [[[wval(i, j, a) for a in range(32)] for j in range(W4)] for i in range(P)]
def pre_sample():
    tot = 0
    for i, p in enumerate(primes):
        r = random.randrange(1, p)
        t = tables[i]
        for j in range(W4):
            tot += t[j][(r >> (j * w4)) & 31]
    return tot
S = [pre_sample() for _ in range(400)]
mu = sum(S) / len(S)
sd = (sum((x - mu) ** 2 for x in S) / (len(S) - 1)) ** 0.5
pairs = [abs(S[2 * k] - S[2 * k + 1]) for k in range(len(S) // 2)]
Ed = sum(pairs) / len(pairs)
Wm = 2 ** maskBits
print(f"pre: mean {mu:.4g}, sd {sd:.4g}; E|pre(y)-pre(y')| = {Ed:.4g}; mask width {Wm}")
print(f"Pr[first readout != 0] ~= E|d|/W = {Ed / Wm:.4f}  (Assumption2Gap at delta<=1/4 needs progMass >= 0.125)")
print("max accumulator", max(S) + Wm, "< trunc 2^33:", max(S) + Wm < 2 ** 33)
