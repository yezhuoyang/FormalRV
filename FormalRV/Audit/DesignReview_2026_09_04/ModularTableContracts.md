# Modular table contracts and the full-padding obstruction

This note records the arithmetic investigation requested during the Shor success closure pass.
It separates constructive table algebra from the source circuit's remaining arithmetic and
approximation obligations. No final distribution or Born bound is assumed below.

## A constructive phase table

For a lookup block at the actual source offset `tOff`, fix output bit `i` and let
`f_i(a) = bit(T[tOff + a], i)`. Identify each `w`-bit address with its set of set bits.
For every selector `S`, define its coefficient by

`c_i(S) = XOR over U subset S of f_i(U)`.

The new shared `QParamSpec/Basis/PhaseTable.lean` proves, in `ZMod 2`, that applying this
powerset transform twice returns every input truth-table entry (`anf_involutive`). Its
`anf_evaluation` theorem permits the actual full selector domain, with monomials zero
outside selectors contained in the input address. This is a constructive theorem valid for
every finite table, not an existential phase oracle or an assumed output law.

The actual GE power-product owner is `Semantic/PowerProduct.lean`. Its `ppProd_eq` and
`testBit_ppProd` show that the product wire is precisely this subset monomial; `ge_ppSpec_value`
binds the natural-number product to the parsed `ppSpec` definition. Its two halves therefore
evaluate `c_i(mL + 2^kL*mH)` using the masked CZ grid.

The concrete packing compatible with the current source indices is

`Tbar[tOff*(W*2^kL) + i*2^kL + mL] = sum over mH < 2^kH of
    c_i(mL + 2^kL*mH) * 2^mH`.

Every packed word is below `2^(2^kH)`. Offsets not used by any lookup block can be zero. The
existing lookup blocks begin at distinct multiples of `tSize`; the source's multiplication
by `W*2^kL` leaves sparse but disjoint phase-table blocks. Do not silently replace `tOff`
by the block ordinal when packing: the circuit uses the word offset itself.

For example, at `wExp=wMul=1`, `W=4`, and `tOff=0`, the first multiply-by-`2^e` table modulo
15 is `[0, 0, 1, 2]` in address order `a=e+2*y`. The four output-bit ANF grids pack as
`Tbar[0..8) = [2, 2, 0, 2, 0, 0, 0, 0]`. The low output bit is `y XOR (e AND y)`;
the next output bit is `e AND y`. Both are nonconstant and have genuine mixed terms.

The finite set / natural word packing bridge and the use of this identity in the existing
`phaseRelease_pair_cancel` theorem remain integration obligations. The shared theorem proves
the coefficient construction; it does not falsely claim those source bindings are already done.

## The intended modular lookup values

The source's address construction is explicit: the exponent window occupies its low `wExp`
bits, and the source-register window occupies the next `wMul` bits. Thus
`a = e + 2^wExp*y`. Lookup block `(m, pass, k)` has word offset
`((2*m + pass)*numWinMul + k)*tSize`.

For a multiplication factor `G_m(e)` invertible modulo `N`, the two arithmetic passes should
add respectively `G_m(e)*source` and `-G_m(e)^(-1)*new_source`, modulo `N`. This leaves the
former source at zero and the destination at `G_m(e)*source`. The alternating base formula in
`gMultiplyAddRwLoaded` and `cxMultiplyAdd` follows this convention.

For one contiguous piece, the intended lookup value at window `k` is

- pass 0: `(G_m(e) * y * 2^(k*wMul)) mod N`;
- pass 1: `(-G_m(e)^(-1) * y * 2^(k*wMul)) mod N`, represented in `[0,N)`.

For a real runway layout this formula must change. The physical accumulator word contains
`pieceLen` bits per piece, while successive pieces have logical radix `2^gSep`. A physical bit
at index `j` contributes weight `2^((j//pieceLen)*gSep + j%pieceLen)`, so a source window can
cross a piece boundary. The table must sum the individual bit weights of that window. Treating
every physical bit as weight `2^j` is incorrect when `gSep < pieceLen`.

In the two-register short-discrete-log reduction suggested by the source event, one can use
an invertible base `g` modulo `N`, set `x = g^(N+1) mod N`, use positive powers of `g` for
the first exponent register, and inverse powers of `x` for the second. The source currently
has no parameter or arithmetic table contract identifying this choice. Establishing the
factorization relation to the event's `ehD` also requires the appropriate number-theoretic
conditions; the source's quadratic root equations alone do not identify the lookup table.

This recipe makes the desired classical table realizable. It does not prove that the finite
coset/runway representation implements the desired modular operation exactly.

## A parameter boundary that erases all residue information

Both top-level source contracts permit `cm = bits`. The already proved coset postcondition is

`2^(-cm/2) * sum over j < 2^cm of |(offset + j*N) mod 2^bits>`.

Since the source also requires `N*Ninv mod 2^bits = 1`, at `cm=bits` this is a permutation of
the entire computational basis. It equals the uniform state for every `offset`. In particular,
the preparations meant to encode residue one and residue zero are identical. This is not a
claim about an approximation metric: it is exact equality of the two coherent state vectors.

`QParamSpec/Basis/CosetBoundary.lean` formalizes the affine permutation and finite-sum argument
and applies the existing `cosetGate_term` and Hadamard action. Its endpoint states equality of
the actual existing `cosetCom` density outputs for any two legal offsets at full padding.
No channel interpreter, circuit behavior, or output distribution is newly postulated.

`Audit/CosetBoundary.lean:parsed_coset_calls_collapse` also checks both actual GE and Cain
parsed call lowerings. Thus the equality is source-facing, rather than an isolated property
of a circuit helper. These shared and source-facing endpoints passed the kernel proof gates.

A small realizable arithmetic and geometry point in the GE source is:

| Parameter | Value |
| --- | --- |
| `bits`, `cm`, `gSep`, `pieceLen`, `W` | 4 |
| `N`, `Ninv` | 15 |
| `wExp`, `wMul`, `ehL` | 1 |
| `ehM`, `numWinMul`, `tSize` | 4 |
| `numMults`, `nA`, `ehD` | 6, 5, 8 |
| `pBase`, `wBase`, `addrZone`, `accBase`, `addBase` | 0, 9, 18, 50, 54 |
| `expWire`, `recBase`, `ctrl` | 59, 65, 71 |
| `recSlots`, `dim` | 351, 423 |

Here the root equations give factors 3 and 5, `15*15 mod 16 = 1`, the table width admits every
residue modulo 15, and the source's layout bands are disjoint. For the single piece, a correctly
phase-uncomputed lookup-controlled addition leaves a uniform target register invariant.
The preceding table example therefore does not fix the loss of residue information.

The checked lemma establishes the preparation collapse. Extending this into a source-level
full-program zero-success counterexample requires the source-bound coherent arithmetic and
IQFT steps; that stronger counterexample is not claimed as already proved here.

## Existing proof owners and exact missing links

| Responsibility | Reuse owner | Missing integration |
| --- | --- | --- |
| Coset preparation | `Basis/CosetPrepBasis.lean`; each paper's `Semantic/CosetPrep.lean` | A valid finite coset/runway invariant with error bounds |
| Relocated constant arithmetic | `Basis/MulConstBasis.lean`, `Basis/RelocAdderBasis.lean` | The lookup-selected modular addition contract |
| Independent runway pieces | `Basis/RunwayAddBasis.lean`; GE `Semantic/RunwayAdd.lean` | Reconstruct logical residue and bound boundary carries |
| Cain carry-lookahead pieces | Cain `Semantic/QclaPiece.lean`, `ChainRunway.lean` | Same coherent encoded arithmetic invariant |
| Coherent QROM | Lookup `SegCohNonConst.segChan_run_gen` | Source segmented-writer bridge being handled separately |
| Power-product monomials | GE `Semantic/PowerProduct.lean` | Reindex ANF subsets as natural selector words |
| Masked CZ phase | GE `Semantic/MaskedPhaseFlips.lean` | Pair action connected to the constructed `Tbar` coefficients |
| Measured cancellation | `Hoare/MeasuredUncompute.lean` | Instantiate the phase identity for all coherent address pairs |

The current top arithmetic rows mostly assert workspace cleanup and even assume a zero
exponent band. They cannot be the cutpoints after the actual Hadamard preparation. Strengthen
them with a source-bound coherent encoded relation; do not add a final-output distribution as
a hypothesis. A finite-padding restriction must be justified together with a quantitative
error analysis before claiming the universal final success bound.

## Zero-table obstruction and proof-interface repairs

The source admits a smaller concrete point with `W=1` and both arrays constantly zero.
Keep the preceding `N=15` values and layout; replace `recSlots` by 207 and `dim` by 279.
`ZeroTableWitness.lean` checks the exact parsed top-level requires and initial precondition
at this point. In particular, `ehL=1` satisfies the repaired positive second-register condition.
Zero `Tbar` is also the correct ANF transform of zero `T`; this case does not exploit a bad
phase table.

At this point each address window has two bits. The actual loaded lookup/add consists of
two address-copy CNOTs, the parsed segmented QROM, the existing runway adder, the parsed
unlookup, and the two reverse address copies. The local proof in `ZeroTableProgram.lean`
shows that this whole call preserves every data density entry, including off-diagonal entries,
and emits four independent uniform measurement records. It requires only the actual clean
QROM ancillas, zero addend/carry wires, and four fresh records. The address-copy targets and
power-product scratch may be dirty or coherent. The proof uses existing QROM, Cuccaro,
phase-release, pair-support, and CNOT rules; it does not replace the semantic interpreter.

The source-selected command has an actual lowering witness, obtained from the parsed
QROM's proved existence. No default command is used when parsing or lowering fails. Each
loaded call lowers at fuel `F+44` for every `F`, and the source loop consumes 48 such calls.
The local channel, nested source loop, and full top-level composition now all pass the
ordinary Lean build. `ZeroTableCounterexample.parsed_counterexample` combines the actual
requires, parsed preparation, trace-one input, draft lowering, zero event probability,
and failure of the parsed outcome column. This proves the zero-table obstruction for
the complete current program. See `SuccessBoundPass.md` for the proof chain and logs.

Two avoidable interface restrictions delayed this source composition:

- Existing relocated-adder and runway lowering theorems hardcoded the empty array
  environment, although their circuits never inspect arrays. Their lowering-only statements
  now infer an arbitrary `ArrEnv`; the same proof and semantic owners are reused.
- A local call's elaboration environment contains loop binders, while its already elaborated
  circuit is lowered in the caller's environment. Tying these two environments together
  prevents direct use of the canonical loop rule. The loaded-call lowering now exposes both
  environments and uses the existing GE-to-Lookup QROM elaboration transport to remove
  irrelevant binders. This is a source-lowering property, not a new channel assumption.

Future semantic rows should expose these two environments independently from the outset.
Avoid resolving either restriction by fully unfolding a large instantiated circuit: that
approach made a simple array-environment change consume millions of reduction steps.
