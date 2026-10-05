# GE2021 modular-table repair design

This investigation concerns the repository's `GE2021.shared.prog`, not a
refutation of the published algorithm. The published construction already uses
modular multiplication tables, their inverse pass, and a derived measurement-phase
correction. The repository declared the two arrays as free inputs and constrained
only lookup-word width. The checked zero-table counterexample exposes that missing
specification.

The table repair below is necessary. It does not prove the finite coset/runway
encoding or the final success probability. In particular, correctly chosen tables
cannot repair the previously proved full-padding preparation collapse.

## Grounding and reuse

The primary GE source specifies `y = g^(N+1)` and the two-exponent function
`g^e1 * y^(-e2)`: `Library/1905.09749/source/main.tex:468–485`. Its section on
optimization interactions explicitly requires table offsets in `[0,N)`:
`main.tex:667–670`. The earlier windowed-arithmetic source gives the forward and
inverse multiply-add tables: `Library/1905.07682/source/main.tex:463–490`.

Reuse `Arithmetic/Windowed/WindowedArith.lean:tableValue` and its proved windowed
modular sum identity. Its address-concatenation comment puts the exponent digit
in the high bits; the actual GE source copies it to the **low** bits. Therefore
reuse the arithmetic identity after proving the actual address split, rather than
copying that comment into this source's contract.

Reuse `QParamSpec/Basis/PhaseTable.lean:anf_involutive` and `anf_evaluation` for
phase algebra. `Semantic/PowerProduct.lean:ppProd_eq` and `testBit_ppProd` already
identify the product wires with the subset monomials. The natural-word packing
adapter and coherent measured-unlookup theorem must still connect these owners.

A search of `compiler/lib`, `compiler/bin`, `compiler/test`, and `scripts` found no
existing modular/ANF table generator. `compiler/lib/ssa_check.ml:313–327` explicitly
reports that table witnesses are absent; its guard fallback checks circuit
geometry without supplying table contents. It is not a table correctness check.

## Actual bit conventions

The physical address is always `a = e + 2^wExp * y`. Here `e` and `y` are the
little-endian integers physically stored in the copied exponent/source windows.

The actual parsed IQFT input convention reverses bits **within each whole exponent
register**. For multiplication window `m`, the logical contribution is

```text
E = rev(e,wExp) * 2^(nA-(m+1)*wExp)                    if m*wExp < nA
E = rev(e,wExp) * 2^(numMults*wExp-(m+1)*wExp)         otherwise.
```

Both the window's bit order and the placement of the window matter when `wExp>1`.
Reversing only the order of windows is insufficient. The accompanying generator
makes its ordering choice explicit in metadata and defaults to this convention.
The optional ordinary order is retained for regressions and other callers.

The source copies consecutive physical data bits. Its data prefix has
`pieceCount(bits,gSep)*pieceLen` bits, but successive pieces have logical radix
`2^gSep`. Physical bit `j` therefore contributes
`2^((j//pieceLen)*gSep + j%pieceLen)`. Adjacent pieces' runway weights can overlap.
Unused high bits in the final partial source window are zero padding. The source
proof must establish that those copied scratch bits really are zero at each call.

## Exact existing-language contract fragment

Add scalar parameters `g, gInv`; these are public setup values. No factors or
secret logarithm are table-construction inputs. Use the existing `rev`, `bit`,
`pieceCount`, `halfLo`, `halfHi`, and `ppSpec` definitions.

```text
define geExpWord(wExp,nA,numMults,m,e) = rev(e,wExp)*2^(if m*wExp < nA then nA-(m+1)*wExp else numMults*wExp-(m+1)*wExp)

define geFactor(N,g,gInv,wExp,nA,numMults,m,e) = if m*wExp < nA then g^geExpWord(wExp,nA,numMults,m,e)%N else gInv^((N+1)*geExpWord(wExp,nA,numMults,m,e))%N

define geSourceWindow(bits,gSep,pieceLen,wMul,k,y) = Σ i < wMul . (if k*wMul+i < pieceCount(bits,gSep)*pieceLen then bit(y,i)*2^(((k*wMul+i)//pieceLen)*gSep+(k*wMul+i)%pieceLen) else 0)

define geTableValue(bits,N,g,gInv,wExp,wMul,gSep,pieceLen,nA,numMults,m,p,k,a) = ((if p = 0 then geFactor(N,g,gInv,wExp,nA,numMults,m,a%2^wExp) else N-geFactor(N,gInv,g,wExp,nA,numMults,m,a%2^wExp))*geSourceWindow(bits,gSep,pieceLen,wMul,k,a//2^wExp))%N

define gePhaseCoeff(w,o,i,s) = (Σ a < 2^w . bit(T[o+a],i)*ppSpec(w,s,a))%2

define gePhaseWord(w,o,i,L) = Σ H < 2^halfHi(w) . gePhaseCoeff(w,o,i,L+2^halfLo(w)*H)*2^H

define gePrime(n) = 1 < n ∧ (∀ divisor < n . divisor ≤ 1 ∨ n%divisor ≠ 0)
```

The top must require the scalar clauses

```text
1 < g ∧ g < N ∧ 0 < gInv ∧ gInv < N ∧ g*gInv%N = 1 ∧ N ≤ 2^W
gePrime(ehFactorHigh(ehD,N)) ∧ gePrime(ehFactorLow(ehD,N))
ehFactorLow(ehD,N) < ehFactorHigh(ehD,N)
```

as well as the two exact table clauses:

```text
∀ m < numMults . ∀ p < 2 . ∀ k < numWinMul . ∀ a < tSize .
  T[((2*m+p)*numWinMul+k)*tSize+a] =
    geTableValue(bits,N,g,gInv,wExp,wMul,gSep,pieceLen,nA,numMults,m,p,k,a)

∀ b < 2*numMults*numWinMul . ∀ i < W . ∀ L < 2^halfLo(wExp+wMul) .
  Tbar[(b*tSize)*(W*2^halfLo(wExp+wMul))+i*2^halfLo(wExp+wMul)+L] =
    gePhaseWord(wExp+wMul,b*tSize,i,L)
```

These are specification definitions; no `define` call is added to a circuit body.
Root owns parsing and integrating the actual source fragment. Names can be adjusted
to the final shared owner without changing its formulas.

The coefficient formula uses `ppSpec(w,s,a)`, with those arguments in that order:
it selects truth-table addresses `a` contained in coefficient selector `s`.
Evaluating the phase polynomial later uses the opposite containment direction.

The phase offset includes the **word offset** `b*tSize`, not block ordinal `b`.
The source representation has sparse gaps. Canonical generation writes zero in
those unused positions; correctness only constrains words actually read.

Ordinary powers keep the mathematical specification shallow and exact. A proposed
recursive repeated-squaring `define` was rejected because current consumers often
fix evaluation fuel at 64: at cryptographic sizes it would truncate and change the
mathematical value. The Python generator uses efficient three-argument `pow`.
Literal evaluation of ordinary gigantic powers inside the current source evaluator
is impractical; a future certified repeated-squaring data interface should address
that separately, with an explicit adequate fuel theorem.

## Why each condition is needed

For `m=0,p=0,k=0,a=2^wExp`, the selected exponent is zero and source word is one.
The new arithmetic equation forces `T[a]=1`, since `N>1`. Thus every zero table is
excluded for an algorithmic reason independent of `g` or `ehD`.

The second pass must add the **negative inverse**, because the source body always
adds. For ordinary-order `N=15,g=2,gInv=8,wExp=wMul=1`, the first forward row is
`[0,0,1,2]`, and the matching inverse-clear row is `[0,0,14,7]`. In the actual reversed
ordering these rows occur at the first register's least-significant window rather
than its first physical window. At `W=4` the forward row's phase words are
`[2,2,0,2,0,0,0,0]`.

An invertible identity base `g=1` produces no useful exponent dependence even with
correct tables. Requiring `1<g<N` rejects that classically detectable setup. This
restriction alone is not a proved universal success bound for other orders.

The root equations did not establish distinct prime factors. For `N=45,ehD=14`,
they give `5,9`; with unit base `g=2`, `2^46 mod45=34` while `2^14 mod45=4`.
For `N=9,ehD=6`, they give repeated factor `3`; `2^10 mod9=7` while `2^6 mod9=1`.
Both violate the reduction's claimed relation despite satisfying the previous
root equations. Distinct primality allows the intended Euler-totient argument.
Assuming `g^(N+1)=g^ehD` directly would hide this missing problem-domain condition.

## Constructive witness and finite regressions

`scripts/generators/ge2021_tables.py` constructs all used truth and phase words deterministically.
Its production default is `reversed-within-register`; it records that choice in its
JSON artifact. Its output is explicitly marked untrusted data for the parsed
contract to check. It does not claim to certify a circuit or its success event.

The original small, no-wrap, single-piece **table fixture** uses

```text
N=15, g=2, gInv=8, bits=5, cm=1, W=5, gSep=pieceLen=5,
wExp=wMul=1, ehM=4, ehL=1, nA=5, numMults=6, numWinMul=5, tSize=4.
```

Both prepared offsets fit: `(2^cm-1)*N+1=16 < 32`. The generator needs no `cm`,
because tables do not depend on the coset's number of representatives.
This original fixture does **not** satisfy the subsequently introduced complete
arithmetic-budget guard: `1024*60 > 2^1`. Its JSON and tests are retained as small
table regressions, not as evidence that the final repaired top is satisfiable.

`python scripts/generators/ge2021_tables.py self-test` passed on 2026-09-05:

- Both exponent orders: 240 truth words, 600 used phase words, sparse extent 2370.
- 1,200 independently evaluated phase polynomials per order.
- 180 forward/inverse-clear modular arithmetic checks per order.
- All 64 physical exponent assignments reconstruct the intended two-base product.
- Separate width-two exponent windows check all 64 physical assignments, detecting
  reversal within each window as well as reversal of the window positions.
- Zero tables, a wrong inverse-pass entry, and a mutated phase word are rejected.
- An overlapping-runway window has weights `[0,4,4,8]`, not `[0,4,8,12]`.
- A final partial source window ignores its zero padding bit; extra fixture tables
  pass exhaustive phase evaluation.

No normal Lake build or compiler build was run by this subtask. The root task owns
source parsing, source-bound Lean regression proofs, and final canonical validation.

## Independent review of the installed source repair

The subsequently installed shared source matches the generator's truth/phase
formulas. It uses inline trial-divisor clauses equivalent to `gePrime`, and the
strict output bound `N < 2^W`. With odd `N>1`, this is equivalent to the proposed
nonstrict bound because `N` cannot be a positive power of two. The top additionally
requires `N*2^cm ≤ 2^bits` and the currently supported one-piece specialization
`gSep=pieceLen=bits`. The generator can construct more general arithmetic tables;
that is not a claim that those more general parameters satisfy the repaired top.

The longest new numeric define-call chain is
`geTableValue → geFactor → geExpWord → rev → bit`, of depth five. Inspection of
`QParamSpec/QParamExpr.lean:SExpr.evalF` confirms that only a user-defined function
call consumes fuel; finite sum/product iteration does not consume fuel per term.
Consequently the new shallow definitions do not inherit the rejected recursive
modular-power truncation problem at fuel 64. This is a source inspection result,
not a newly proved general stabilization theorem for all source definitions.

The review found an additional caller geometry defect: `numWinMul=ceil(bits/wMul)`
does not bound the full final copied window. At `bits=5`, a source register has
11 wires, but `wMul=12` and `numWinMul=1` previously remained admissible. A source
copy starting at `pBase` then reads the next arithmetic register's first bit. That
target bit can change during the addition, so copying again cannot clear the
corresponding address bit. Still larger windows can overlap the address workspace.
This is independent of whether the table ignores those excess address bits.

The root repair adds `numWinMul*wMul ≤ regWidth(bits,gSep,pieceLen)` to the top and
three loaded-chain callers. At `gLaRwAtLoaded`, it adds the local form
`(k+1)*wMul ≤ regWidth(...)` and ordered-disjoint complete source/target intervals.
These conditions keep copied source wires inside a register that the arithmetic
does not change. Existing source-end-before-address and address-end-before-exponent
conditions then separate all copy controls from their targets. The distinct CNOT
targets and unchanged controls justify repeating the ascending copy loop to undo
it. The final padded source bits still need their clean-state invariant in the
coherent arithmetic proof.

This pass rechecked the exponent split, reversed digit placement, inverse sign,
phase packing, final active-register parity, prime clauses, and initial no-wrap
condition. It found no other new arithmetic defect in those repaired definitions.
The relation between finite binary additions and modular addition remains an
approximation obligation; no table-input clause silently discharges it.

## Padding-budget arithmetic and replacement witness

The source repair subsequently reserves half of the ideal `1/8` lower bound for
finite-arithmetic error. `Shor/EkeraHastad/ArithmeticBudget.lean` proves, using existing
real square-root lemmas, that the natural-number guard `1024*K ≤ 2^cm` implies
`2*sqrt(K/2^cm) ≤ 1/16`. Its numeric transfer theorem combines that bound with
explicit hypotheses `1/8 ≤ ideal` and `ideal - error ≤ actual` to conclude
`1/16 ≤ actual`. It does not postulate or prove a circuit trace-distance bound.
All three clean-proof gates passed a direct Lean check; the log is
`arithmetic-budget-direct.log`. Root owns ordinary-build integration.

The replacement fixture `ge2021-tables-N15-budget.json` uses

```text
N=15, g=2, gInv=8, bits=23, cm=19, W=4, gSep=pieceLen=23,
wExp=wMul=1, ehM=4, ehL=1, nA=5, numMults=6, numWinMul=23, tSize=4.
```

Here `K=2*6*23=276`, `1024*K=282624 ≤ 524288=2^19`, and
`N*2^cm=7864320 ≤ 8388608=2^23`. The table artifact has 1,104 truth words,
2,208 used phase words, and sparse phase extent 8,808. The generator independently
evaluated all 4,416 phase polynomials successfully.

For source-facing Lean checks the JSON also stores compact templates: 96 truth
words and 192 phase words. Multiplication indices have classes
`[0,0,0,1,2,0]`, representing identity, multiplication by four, and multiplication
by two. Source windows are periodic modulo four because `2^4 mod15=1`.
The template block is `(2*class+pass)*4+k%4`. All expanded source truth/phase words
were checked against these templates before writing the artifact. The constructor
still uses only public base/inverse/modulus inputs, never the secret logarithm.

The generated artifacts now also distinguish the two inverse conventions:
`gInv=8` is the inverse of base `g=2` modulo `N=15`, while `Ninv` is the inverse
of `N` modulo the binary register modulus `2^bits`. The generator computes the
latter rather than carrying it over from another geometry: it is 15 at `bits=5`
and 7,270,127 at `bits=23`. Each odd-modulus fixture checks
`N*Ninv % 2^bits = 1`. For an even modulus, the generator reports `Ninv=null`
with an explicit unavailable status, since that inverse does not exist.
Both JSON fixtures were regenerated with this metadata; table contents are unchanged.

The temporary `Audit/GidneyEkera2021/TableArithmetic.lean` supplied a direct-checked period
identity `2^k %15 = 2^(k%4) %15`, its scaled-product version, and natural-power
cast/floor normalization helpers. All four clean gates passed. The N437 construction
below no longer uses periodic N15 templates, so this unreferenced module was removed
instead of retaining an unused proof interface. Its check log records the completed
arithmetic work. Needed cast facts remain local to the actual source regression.

## Current noncollision fixture

The subsequent discovery of a small-order failure means the N=15 padding fixture
also cannot witness the final repaired source precondition: its public base has
order four, while the new finite-label noncollision guard excludes such early
powers equal to one. This is a separate restriction from the arithmetic padding
budget. The retained N=15 arrays are historical table regressions only.

The new compact artifact `ge2021-tables-N437.json` uses

```text
N=437=19*23, g=2, gInv=219, Ninv=262907037,
bits=28, cm=19, W=9, gSep=pieceLen=28, wExp=wMul=1,
ehD=42, ehM=6, ehL=1, nA=7, numMults=8, numWinMul=28.
```

The generator checks every `1 ≤ t < 170` has `2^t mod437 ≠ 1`, where
`170=2^nA+ehD*(2^ehL-1)`. It also verifies the exact order 198 computationally.
The padding arithmetic is `K=448`, `1024*K=458752 ≤ 524288=2^19`.
These are untrusted finite witness computations; the actual parsed Lean contract
remains the authority for acceptance.

The artifact stores only sixteen nontrivial coefficients, in multiplication-major,
pass-minor order:

```text
[397,295,196,136,423,281,256,268,16,355,4,109,2,218,372,316].
```

They apply to exponent digit one. For exponent digit zero the forward coefficient
is one and the inverse-clear coefficient is 436. At address zero or one the source
digit is zero, so the truth word is zero. Otherwise it is `coefficient*2^k mod437`.
The generator checks this compact formula against all 1,792 truth words and checks
all 16,128 phase-polynomial evaluations. The phase table still comes from the same
Boolean ANF constructor. No new interpreter or assumed quantum output law is added.

### Parsed modular-clause certificate

The N437 constructor now has a direct-checked Lean proof of the actual parsed
modular-table obligation, `SProp'.holds geDefs 64 context (clause 22
geTopReq.requires)`. The proof unfolds the checked source definition and reduces
the physical index to `((2*m+pass)*28+k)*4+a`. It keeps `k<28` symbolic, reduces
the eight multiplication positions, two passes, and four addresses, and proves
the natural/integer/complex cast and floor identities locally. Thus the table
arithmetic is checked against the source rather than an independently transcribed
contract. The two larger fixed source powers are closed by kernel-checked
arithmetic (`decide`, not `native_decide`).

The clean gate accepted the proof with only the project's permitted standard
axioms (`propext`, `Quot.sound`, `Classical.choice`); the direct check exited zero.
The log is `table-modular-N437-final2.log`. The proof was handed to the owner of
`Audit/GidneyEkera2021/TableContractRegression.lean` for assembly with its checked
phase clause and the remaining scalar preconditions. This certifies an input
contract component; it does not establish quantum circuit correctness or the
final Shor success lower bound.

The checked modular proof has been copied into the canonical regression file.
The temporary scratch Lean file was deleted after that handoff; its logs remain.
