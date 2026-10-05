# GE2021 source defects versus the published construction

Investigation date: 2026-09-05. Read-only source/paper review; this note adds no theorem,
changes no program, and does not claim the positive success bound is repaired.

The checked zero-table counterexample establishes a defect in this repository's specification.
It does not establish a defect in Gidney and Ekerå's algorithm. The repository program accepts
an arbitrary table; the published construction computes particular arithmetic tables. Several
additional transcription problems must also be repaired before proving the intended algorithm.

## Primary provenance checked

The [GE2021 paper](https://arxiv.org/pdf/1905.09749), especially §§2.1, 2.2, 2.4, 2.7, 2.9,
and 2.15, describes arithmetic with an invertible base, canonical modular table values,
additional coset padding, encoded runways, and approximation error. Its factoring reduction
uses `y = g^(N+1)` and the two-exponent function `g^e1 * y^(-e2)`. These conditions matter to
the success analysis; arbitrary bounded tables are not among the permitted substitutions.

The [author's GE repository](https://github.com/Strilanc/efficient-quantum-factoring-2019)
contains the paper assets and estimation scripts. Its estimator is not an executable
gate-level factoring program. The corresponding local primary copy is
[estimate_costs.py](C:/Users/yezhu/Documents/FormalRV/Library/1905.09749/source/anc/estimate_costs.py:163).
It sets `piece_len = runway_sep + deviation_padding`, and
`reg_len = n + deviation_padding * piece_count`; width and padding are different quantities.

The [windowed arithmetic paper](https://arxiv.org/pdf/1905.07682), §3, identifies the author's
`quantumpseudocode` v0.1 examples as its executable source. The verified relevant example is
[times_equal_exp_mod.py at v0.1](https://github.com/Strilanc/quantumpseudocode/blob/v0.1/examples/times_equal_exp_mod.py).
It rejects noninvertible bases, computes exponent-dependent powers and inverses, adds the
forward product table, subtracts the inverse product table, and relabels the two registers.
This is an exact modular-arithmetic example; it does not by itself implement GE2021's combined
coset/runway circuit.

## Confirmed specification bug: table semantics are absent

At review time, [GE2021.shared.prog](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/GE2021.shared.prog:204)
only imposes `T[a] < 2^W`. It neither identifies a modular base nor constrains the entries to
implement multiplication; it also does not bind `Tbar` to the measured phase correction of `T`.
Zero tables satisfy these conditions, and the complete checked counterexample exploits exactly
this freedom. Zero `Tbar` is the correct phase table for zero `T`, so a phase relation alone
cannot fix this counterexample.

Repair the actual parsed precondition with a realizable classical table contract. For a
contiguous register and exponent window factor `G_m(e)`, forward entries are
`G_m(e) * y * 2^(k*wMul) mod N`. Because the repository uses addition in both passes, inverse
entries must instead encode `-G_m(e)^(-1) * y * 2^(k*wMul) mod N`. Require canonical outputs
below `N` and sufficient output width, then derive the width condition. Bind the second
exponent register to the intended inverse base. Prove that the table constructor satisfies
the contract. Do not merely prohibit all-zero tables: numerous other incorrect tables remain.

For this repository's piecewise data layout, replace the contiguous place weight by the
decoded weight of each source bit. The contiguous `copyWindowTo` is correct for the physical
data array; the data pieces are consecutive, while the addend/carry area is separate.
Changing the copy stride would introduce another bug.

## Confirmed specification bug: coset capacity is too weak

The local preparation theorem correctly describes the circuit it implements:
`(offset + j*N) mod 2^bits`, for `j < 2^cm`. Calling this an encoding of a residue requires
additional capacity. A sufficient uniform condition is `N * 2^cm ≤ 2^bits`; for a single
offset, the exact last-term condition is `offset + (2^cm - 1)*N < 2^bits`.
The existing `cm ≤ bits` fails to provide either. At `cm=bits`, the checked collapse theorem
shows every offset produces the same uniform state.

The [author's coset example](https://github.com/Strilanc/quantumpseudocode#quantum-pseudo-code)
computes padding as total register length minus modulus bit length. It does not permit
the counterexample's identification of padding with total capacity. Repair the caller's
capacity obligation; preserve the useful low-level modular preparation theorem, whose present
statement is true. Name total width, modulus width, and padding distinctly in new interfaces.

## Confirmed program mismatch: no runway encoding between preparation and arithmetic

The top program calls plain `cosetPrepFromZero` and immediately starts arithmetic. Its
`gRunwayAdd` treats every `pieceLen` consecutive data bits as an independent piece, while
lookup addends are split every `gSep` bits. There is no intervening runway encoder.

The primary [runway construction](https://arxiv.org/pdf/1905.08488), Figure 2 and
Definition 4.1, initializes the runway in a uniform superposition and subtracts its value
from the higher part. Its decoding combines the low piece with `2^gSep` times the high
piece. Plain binary concatenation instead uses `2^pieceLen`. This preparation difference
is substantive when `gSep < pieceLen`.

A concrete arithmetic diagnostic survives the capacity repair: take
`N=15`, `bits=5`, `cm=1`, `gSep=3`, `pieceLen=4`. The residue-one preparation contains plain
words `1` and `16`, without wraparound. Under the two-piece radix used by the runway layout,
word `16` is pieces `(0,1)` and decodes to `8`, not residue `1`. This diagnostic has not been
promoted to a full program Lean counterexample; it identifies the encoding mismatch directly.

Repair with a proved encoder into the actual piece layout, then carry its coherent invariant
through arithmetic. As a bounded first milestone, a single-piece specialization avoids the
interior-runway mismatch, but it must be explicitly identified as that specialization and
still needs coset capacity and approximation bounds.

## Additional integration checks before claiming success

- The actual `gIdealIQFT` specification has input bit reversal in its phase formula.
  Consequently, do not copy the author's little-endian exponent table formula without
  checking the repository's physical exponent order separately within both registers.
- The current multiplication contracts assume zero exponent bits, although the top program
  first applies Hadamards. Their cutpoints must describe coherent encoded data with arbitrary
  exponent values, not merely cleaned workspace.
- Error accounting is required for the implemented finite encoding. Repairing tables and
  capacity does not justify keeping an exact ideal success constant without a proved margin.
- The published order/number-theoretic conditions must be translated into the source
  contract. The current equations for factors and `ehD` do not determine the modular function.

These findings support a constructive correction to this repository's transcription and
contracts. No author defect was established by this investigation. A claim about the authors
would require a counterexample satisfying their stated construction and its conditions.

## Resolved source exponent order and the good-pair sign

This section is a mathematical derivation from the existing source-bound IQFT theorem, not
a newly kernel-checked theorem. The source statement is at
[gIdealIQFT](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/GE2021.shared.prog:994);
the semantic owner independently derives this coefficient in
[ChainIdealIQFT.lean](C:/Users/yezhu/Documents/FormalRV/FormalRV/Audit/GidneyEkera2021/Semantic/Readout/Fourier/ChainIdealIQFT.lean:304).

Write `L = ehL`, `M = ehM`, `nA = L+M`, `nB = L`, and
`nT = numMults*wExp = nA+nB`. The physical exponent word is
`eLow + 2^nA*eHigh`. The source IQFT matrix coefficient for raw measured words `(j,k)` is

`(1/sqrt(2^nT)) * exp(-2πi*(rev(eLow,nA)*j/2^nA + rev(eHigh,nB)*k/2^nB))`.

Therefore the arithmetic must interpret the logical exponents as
`A = rev(eLow,nA)` and `B = rev(eHigh,nB)`. For the existing IQFT and event to stay unchanged,
the modular function must be `g^A * y^(-B)`, with `y = g^(N+1) mod N` and
`y = g^ehD mod N` under the separate number-theoretic argument.

The exact contribution of physical bit `t` is:

| Physical bit | Base used | Exponent weight |
| --- | --- | --- |
| `0 ≤ t < nA` | `g` | `2^(nA-1-t)` |
| `nA ≤ t < nT` | `yInv` | `2^(nT-1-t)` |

Here `y*yInv mod N = 1`; the minus sign is in the base choice for the second register.
Bit reversal is separate within the two registers, never across the whole `nT`-bit band.

The loaded source copies an exponent window as a little-endian digit `e`, with physical
bits `t = m*wExp+i`. Thus set

`windowExponent(m,e) = rev(e,wExp) * 2^(endBit(m) - (m+1)*wExp)`,

where `endBit(m)=nA` when `m*wExp<nA`, and `endBit(m)=nT` otherwise. The forward
multiplication factor is `G_m(e)=g^windowExponent mod N` in the first register and
`G_m(e)=yInv^windowExponent mod N` in the second. The existing `nA%wExp=0`, together with
`nT=numMults*wExp`, ensures no window crosses the register boundary; all subtractions above
are nonnegative on called windows. The negative-inverse addend in pass 1 is the inverse of
this entire factor, not a reversal of the pass index.

For example, at `wExp=2`, `nA=4`, `nB=2`, the first window with physical digit `e=1`
contributes logical exponent `rev(1,2)*2^(4-2)=8`. The ordinary little-endian recipe would
incorrectly contribute `1`. Correct factors in the three windows are respectively
`g^(4*rev(e,2))`, `g^rev(e,2)`, and `yInv^rev(e,2)`.

The plus sign in `ehGoodPair` is correct for this inverse-second-base convention. On an
integer fibre `z=A-d*B`, substitute `A=z+d*B` into the IQFT coefficient. The phase becomes

`exp(-2πi*z*j/2^nA) * exp(-2πi*B*(d*j + 2^M*k)/2^nA)`.

The first factor is common to the fibre and disappears under squared modulus. Negating
all phases complex-conjugates the sum, preserving its squared modulus. Centering `B` by
`2^(L-1)` multiplies by another common unit phase. This gives the positive centered phase
used in [ehProb](C:/Users/yezhu/Documents/FormalRV/FormalRV/Shor/EkeraHastad/EkeraEndToEnd.lean:22),
whose fibres are explicitly `A=z+d*B` in
[ehBe](C:/Users/yezhu/Documents/FormalRV/FormalRV/Shor/CFS/EkeraLemma7.lean:195).
[SourceEvent.lean](C:/Users/yezhu/Documents/FormalRV/FormalRV/Shor/EkeraHastad/SourceEvent.lean:86)
then identifies the source balanced-residue test with the analytic predicate.

Using a positive second base instead would give the opposite relative sign
`2^M*k-d*j` on the corresponding fibres. Changing the IQFT sign on both registers would
not compensate for this relative-sign error. The current `+` event therefore supports
the inverse second base, with the two separate input reversals described above.

The equality of integer-fibre probabilities with modular group-label probabilities still
requires its own collision/order argument. Correct ordering and signs do not discharge it.

## Checked classical factoring identity

[FactoringReduction.lean](C:/Users/yezhu/Documents/FormalRV/FormalRV/Shor/EkeraHastad/FactoringReduction.lean:16)
now proves `g^(p*q+1) ≡ g^(p+q) mod (p*q)` for distinct natural primes `p,q` and
`g.Coprime(p*q)`. The proof reuses Mathlib's totient multiplication, prime totient, and
Euler exponent-reduction lemmas. Both the congruence and remainder forms passed a direct
`lake env lean FormalRV/Shor/EkeraHastad/FactoringReduction.lean` check on 2026-09-05;
both clean gates reported only `propext`, `Quot.sound`, and `Classical.choice`.
This proves the public-versus-factor-sum base identity without knowing the factors in
the table constructor. It does not prove that distinct integer labels stay distinct
modulo the order of `g`; that probability-model bridge remains separate.

## Finite diagnostic: correct tables and capacity still need an error budget

The review-only [diagnostic](ge2021_success_diagnostic.py)
imports `scripts/generators/ge2021_tables.py`; it does not define replacement Lean semantics. It starts
with both plain coset preparations, evaluates each single-piece table-driven addition modulo
`2^bits`, groups by BOTH final data words, and applies separately reversed-input Fourier
transforms. It assumes coherent lookup/unlookup correctness and is an untrusted floating-point
calculation, not a formal counterexample or a proof of program correctness.

The exact requested repaired arithmetic fixture `N=15,g=2,bits=5,cm=1,ehL=1` gives success
`0.75`. Across 73 initial cases at `ehL=1` with `N=15,21,35`, none violated `1/8`.
Wider second registers expose violations even with correct tables and no-wrap capacity:

| N | g | cm | bits | ehM | ehL | Arithmetic diagnostic | Exact modular-oracle control |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 21 | 2 | 1 | 6 | 4 | 3 | 0.075199204802 | 0.502086525566 |
| 21 | 2 | 1 | 6 | 4 | 4 | 0.038182877216 | 0.499550512837 |
| 21 | 4 | 1 | 6 | 4 | 3 | 0.075970760503 | 0.335420494682 |
| 35 | 2 | 1 | 7 | 4 | 3 | 0.090557403042 | 0.707273495178 |

Here `wExp=wMul=1`, `gSep=pieceLen=W=bits`, `nA=ehM+ehL`, and
`numMults=ehM+2*ehL`. For `N=21`, `ehD=10`; for `N=35`, `ehD=12`.
All coset inputs fit, all bases are units, and both final data registers are traced without
assuming the previous source register cleared. The first failing example was additionally
checked by summing complex phases directly, without an FFT, agreeing within `1e-10`.
State normalization agreed with one within floating-point roundoff.

For `N=21,g=2,ehL=3`, increasing padding gives:

| cm | bits | Success diagnostic |
| --- | --- | --- |
| 1 | 6 | 0.075199204802 |
| 2 | 7 | 0.081275236975 |
| 3 | 8 | 0.092850045812 |
| 4 | 9 | 0.131018639972 |

The completed 88-case run has eight values below `1/8`. Full inputs and results are in
[ge2021_success_diagnostic.json](ge2021_success_diagnostic.json).
Run from the repository root with
`python FormalRV/Audit/DesignReview_2026_09_04/ge2021_success_diagnostic.py`.
These examples are strong regression candidates for the later Lean approximation proof.

## A precise source-level margin to aim to prove

The [GE paper, §2.9](https://arxiv.org/pdf/1905.09749), and
[encoded-permutation Theorem 2.7](https://arxiv.org/pdf/1905.08488) use trace-distance bound
`2*sqrt(deviation)`. The author's estimator uses `4*sqrt(deviation)` instead; this is
conservative relative to the cited theorem, not its exact constant.

For the actual single-piece source loop, count `K = 2*numMults*numWinMul` lookup additions.
Each canonical addend is below `N`. The intended encoded-permutation argument bounds total
deviation by `K/2^cm`; `K` already counts both passes and both operand roles, so no extra
factor of two for the two data registers is needed in this count. The general runway
version needs the additional number-of-pieces factor and a correct runway encoder.

Once the actual circuit approximation and ideal modular-label probability bridges are
proved, the corresponding success statement is
`Pr[nonzeroGoodPair] ≥ 1/8 - 2*sqrt(K/2^cm)`. The currently proved ideal floor is only `1/8`,
so it cannot support retaining `1/8` after a nonzero approximation loss.

A useful fixed source claim is `Pr[nonzeroGoodPair] ≥ 1/16` with the integer guard
`1024*K ≤ 2^cm`. If retaining the estimator's conservative factor four, use
`4096*K ≤ 2^cm` instead. Integer guards avoid approximate numerical comparisons and give
an explicit error margin. The source now adopts the `1024*K` guard and the `1/16`
outcome. This is a repaired theorem target, not a presently discharged semantic claim.
In particular, the independent modular-label collision/order bridge must not be silently
assumed away.

Small `cm=1` fixtures remain valid tests of arithmetic table construction and physical
geometry. They should not be used as witnesses for a top-level specification requiring
the quantitative success margin. For example, the single-piece `N=15`, `numMults=6`,
`wMul=1` geometry with `bits=4+cm` first satisfies the above integer padding guard at
`cm=19` for coefficient two, or `cm=21` for coefficient four.

## Checked local addition boundary

[CosetAdditionValidity.lean](../../QParamSpec/Basis/CosetAdditionValidity.lean)
now proves that adding any `addend < N` to `offset + j*N` preserves the residue modulo
`N` whenever `offset < N`, `N*2^cm ≤ 2^bits`, and `j < 2^cm - 1`. Its proof shows the
new coset index `j + (offset+addend)/N` is below `2^cm`, reuses the existing no-wrap
encoding lemma, and then applies the existing relocated Cuccaro adder theorem to the actual
source MAJ/UMA circuit. Any failing representative must be the unique final index
`2^cm - 1`. All five declarations passed direct Lean checking and clean-dependency gates.

This is the local arithmetic ingredient for the intended deviation count. It does not yet
establish the composed quantum trace-distance bound or the final success theorem.

[PaddingRegression.lean](../GidneyEkera2021/Semantic/Validation/PaddingRegression.lean)
extracts the exact padding clause from the freshly parsed source requirement. It proves
that both diagnostic geometries `(numMults,numWinMul,cm)=(10,6,1)` and `(6,5,1)` fail
that requirement for every completion of the remaining context, including arbitrary
tables and input/output arrays. These three declarations passed direct Lean checking
against the refreshed source bindings and all clean-dependency gates.

## Bounded ideal modular-oracle scan

The review-only [ideal scan](ge2021_ideal_scan.py)
reuses `ideal_modular_success` from the existing diagnostic. It computes the actual modular
labels `g^A * (g^(-(N+1)))^B mod N`, traces those labels, and tests the existing nonzero
good-pair event after the two Fourier transforms. It scans every nonidentity unit for
the six distinct-prime products below, with `d=p+q`, minimal `m` such that `d<2^m`, and
`ell=1,2,3,4`. This is an untrusted floating-point check, not a Lean theorem.

| N | Cases | Minimum ideal success | Example attaining minimum |
| --- | --- | --- | --- |
| 15 | 28 | 0.500000000000 | g=4, order=2, ell=1 |
| 21 | 44 | 0.332883885907 | g=4, order=3, ell=4 |
| 35 | 92 | 0.456298377366 | g=11, order=3, ell=4 |
| 55 | 156 | 0.216992169619 | g=26, order=5, ell=4 |
| 77 | 236 | 0.083853716627 | g=15, order=5, ell=4 |
| 143 | 476 | 0.297937700821 | g=27, order=5, ell=4 |

All 1,032 cases stayed above `1/16`, but the `N=77` example is below `1/8`. Thus this
bounded diagnostic does not refute the repaired `1/16` outcome. It does directly challenge
the proposed transfer of the existing integer-label `1/8` floor to every admissible
modular oracle: the missing modular-order argument is consequential. In particular,
subtracting a `1/16` arithmetic loss from an unestablished `1/8` ideal floor is not yet a
valid proof of the repaired outcome. Full rows are saved in
[ge2021_ideal_scan.json](ge2021_ideal_scan.json).
The scan completed in about 27 seconds and never allocated a physical coset state;
the largest label/Fourier array had `143*512*16` complex entries.

This small-order example also sits outside the paper's stated high-probability factoring
situation. The [GE paper, §2.1](https://arxiv.org/pdf/1905.09749), corresponding to local
`Library/1905.09749/source/main.tex` lines 470–473, distinguishes recovering `p+q` modulo
the base order from recovering `p+q` itself; the latter requires order greater than `p+q`.
It discusses a random base and large random RSA integers, for which that order condition
holds with overwhelming probability. The current source's pointwise allowance of every
nonidentity unit is stronger. Here the base order is five while `p+q` is eighteen.
This is further evidence of a missing repository domain/probability condition, not evidence
of an author algorithm defect. An order-greater-than-`d` restriction alone should not be
asserted sufficient for the particular existing `1/8` lemma without proving its complete
modular-label transfer conditions.

## Checked sufficient modular-label restriction

[FactoringReduction.lean](../../Shor/EkeraHastad/FactoringReduction.lean)
now proves a sufficient restriction independently of any output distribution. Set
`S = Q + d*(L-1)`, where the two exponent ranges are `A<Q` and `B<L`. If `N>1`,
`g` is coprime to `N`, and every natural `t<S` satisfies `t=0` or `g^t % N != 1`, then
the existing `ZMod` unit power is injective on the entire integer interval
`[-d*(L-1), Q-1]`. Every signed oracle exponent `A-d*B` lies in that interval.

The proof uses existing group cancellation and integer powers: equality of two different
labels would make a positive power smaller than `S` equal one. It also supplies natural
exponent/remainder injectivity and the adapter from the exact source-shaped remainder
guard to the modular-unit statement. All five new declarations passed direct Lean
checking and clean-dependency gates; the two earlier factoring identities still pass.

This finite guard is a deliberately sufficient restriction for a deterministic base path.
It is stronger than merely requiring base order greater than `d`, and stronger than the
paper's high-probability discussion of random base selection. It introduces no claim
about an unknown output distribution. Proving the guarded circuit's Fourier probability
and composed approximation bound still requires connecting the existing semantic owners.

## Checked weighted modular fibres — 2026-09-06

[ModularLabels.lean](../../Shor/EkeraHastad/ModularLabels.lean)
now connects the guarded modular labels to the existing integer fibres used by `ehProb`.
The public second base `g^(N+1)` is identified with the factor-sum power as an existing
`ZMod` unit, and the inverse-power product is proved to have signed exponent `A-d*B`.
The finite guard then identifies each modular fibre with the image of the existing
`ehBe` set under `b ↦ ((e+b*d).toNat,b)`.

The capstone preserves arbitrary complex amplitudes: summing squared norms of amplitude
sums over distinct modular labels equals summing the corresponding squared norms over
the existing `ehE` and `ehBe`. It also proves that unused integer fibres contribute zero.
This is stronger than a counting or cardinality identity. All nine declarations passed
direct Lean checking and the clean-dependency gates.

No output distribution is assumed or invented by this module.

## Checked Fourier normalization — 2026-09-06

[ModularFourier.lean](../../Shor/EkeraHastad/ModularFourier.lean)
now proves the exact remaining analytic identity. On each integer fibre `A=e+d*B`,
the negative two-register Fourier phase becomes the existing centered, balanced-residue
EH phase. The proof removes a common unit phase, proves invariance under integer full
periods, and uses complex conjugation to change the Fourier sign without changing the
squared norm. The resulting coefficient is `d*j+2^m*k`, so the source's plus convention
is retained rather than silently changing the success event.

The capstone evaluates the explicit modular-label Fourier amplitudes, including their
`1/2^(2*ell+m)` normalization, and proves their summed squared norms equal the existing
`ehProb`. All three public declarations passed direct Lean checking and clean-dependency
gates. This is a proved identity on explicit amplitudes; it does not assume any circuit's
measurement distribution. Identifying the actual IQFT circuit with these amplitudes,
the physical finite-coset approximation, and parsed circuit composition remain separate
obligations.

## Checked finite permutation overlap — 2026-09-06

[PermutationOverlap.lean](../../QParamSpec/Basis/PermutationOverlap.lean)
proves eight lemmas on finite supports and the existing `QState` column vectors. Applying
the same permutation preserves symmetric-difference size, and per-step discrepancies
accumulate as an integer sum. For two equal-amplitude support states, the squared vector
distance is exactly the discrepancy size times the squared amplitude; their inner
product is exactly the intersection size times that weight. With support cardinality `L`
and normalized weight `1/L`, the real overlap is `1-D/(2*L)`, where `D` is the symmetric
difference size. All eight declarations passed direct Lean and clean-dependency checks.

This identifies the useful composition path: count differing basis labels before taking
norms, rather than adding per-step vector norms. If each ideal-step comparison changes
at most two representatives, then `D <= 2*K`, giving squared vector error at most `2*K/L`.
The standard pure-state trace-distance formula would then give at most `sqrt(2*K/L)`,
which is below the source's conservative `2*sqrt(K/L)` budget. That last measurement/trace
bound is mathematical guidance here, not a claim that this new module proves a trace
norm theorem. The actual arithmetic must still establish the uniform-support state forms,
the concrete reversible permutations, and every local discrepancy bound; the IQFT and
measurement transport must then be connected to those proved states.

## Checked dimension-independent Born-event perturbation — 2026-09-06

[PureEventDistance.lean](../../QParamSpec/Basis/PureEventDistance.lean)
now proves the needed event comparison directly, without relying on an unformalized
trace-distance formula. For any two normalized existing pure-state vectors and any finite
set of computational-basis outcomes, the squared difference of the Born-event probabilities
is at most the squared vector distance. Normalization identifies twice the event difference
with a signed sum over the whole basis; finite Cauchy--Schwarz and the parallelogram identity
give the constant-one estimate. There is no factor depending on Hilbert-space dimension.

The module also proves that every existing matrix isometry preserves the squared vector
distance, so a shared IQFT can be applied after the arithmetic comparison. A wrapper states
the event result using the repository's existing `probability_of_outcome` and
`Pure_State_Vector` definitions. All six public declarations passed direct Lean checking
and clean-dependency gates.

Consequently, once the actual circuit's aggregate squared vector error is proved at most
`2*K/L`, the event error is at most `sqrt(2*K/L)`, and the checked conservative corollary
gives `2*sqrt(K/L)`. The current `1024*K <= 2^cm` budget remains sufficient; there is no
need to weaken it to compensate for a crude factor-two vector-distance bound. Establishing
that aggregate circuit error, the actual ideal-state Fourier coefficients, and the parsed
program proof remains necessary. The generic metric theorem does not assume or supply those
circuit-specific facts.

Proof-interface observation: the existing `SQIRPort.QState` is a `def` alias for a column
matrix. Matrix multiplication instance synthesis did not unfold that alias when checking
generic isometry lemmas, although the state types are definitionally equal. Those lemmas
therefore state their matrix parameters explicitly and still apply to existing states.
A canonical transparent state alias or a small set of public transport lemmas would remove
this recurring elaboration obstacle without introducing another state semantics.

## Checked parsed GE2021 arithmetic-error budget — 2026-09-06

[HoareArithmeticBudget.lean](../GidneyEkera2021/Semantic/Arithmetic/Contracts/HoareArithmeticBudget.lean)
connects these estimates to the actual parsed top-level GE2021 row. The existing
`PaddingRegression.requires_padding` extracts the clause; the new proof evaluates its
natural context parameters using existing evaluator lemmas and obtains exactly
`1024*(2*numMults*numWinMul) <= 2^cm`. There is no parallel hand-written input contract.

The capstone uses `K=2*numMults*numWinMul`, reversible physical support transitions, a
per-addition discrepancy of at most `2*R` labels, and per-label weight `1/(R*2^cm)`.
Transition and boundary premises are required only for indices below `K`; the proof
extends the sequences by identity internally to reuse the generic composition theorem.
It derives the aggregate squared vector error, transports it through a shared matrix
isometry, and proves the final diagonal Born-event error is at most `1/16` from the parsed
requirement. Both public declarations passed direct Lean and clean-dependency gates.

This closes the source-to-numerical-budget link. It leaves the physical support/permutation
actions, local boundary counts, normalized equal-amplitude state forms, and identification
of the shared isometry with the actual IQFT as explicit circuit-specific proof obligations.
It does not claim that those premises have been discharged for the whole parsed program.

Ownership cleanup remains useful: the production bridge currently imports
`PaddingRegression` solely because it owns the padding-clause extraction. Moving that
single source fact into a production binding owner and having the regression import it
would improve the dependency direction without duplicating the proof.

## Checked local coset support counts — 2026-09-06

[CosetSupport.lean](../../QParamSpec/Basis/CosetSupport.lean)
discharges the local count estimate for the existing relocated adder. It applies the
already-proved `coset_add_sum_boundary` identity to integer membership indicators: outside
the two encoded endpoints, the actual and ideal support membership is identical. Thus one
coset changes at most two basis labels, even when the implemented final word wraps modulo
`2^bits`. The proof retains the required `N*2^cm <= 2^bits` capacity, reduced offset/addend,
and separated register-band hypotheses.

The circuit specialization uses the actual `Gate.applyNat` action of the existing
`relocatedAdderCircuit`, through `relocAdder_encReloc`; it does not reinterpret addition.
For a finite family of spectator labels with their own table values, finite-union
subadditivity gives discrepancy at most twice the number of labels. This upper bound even
allows noninjective embeddings, since collisions cannot increase the discrepancy.

Separate decode-based lemmas prove that the input representatives and actual translated
representatives are injective over the finite coset indices. Consequently, disjoint tagged
spectator supports have exactly `R*2^cm` basis representatives before and after addition.
These cardinality statements supply the normalization side of the support argument without
assuming that an arbitrary physical embedding is injective. All eight public declarations
passed direct Lean checking and clean-dependency gates.

The remaining circuit-specific work is to identify each parsed table/arithmetic step with
this existing adder action and to prove the spectator embedding's frame/layout facts in the
full physical basis. The local count bound is now proved for the concrete adder; those source
and embedding pins are not claimed by this module.

## Checked mixed-state event transport for coherent release — 2026-09-06

[MixedEventDistance.lean](../../QParamSpec/Basis/MixedEventDistance.lean)
extends the pure-vector perturbation estimate to existing density-matrix mixtures. The
finite-mixture theorem uses common nonnegative real weights summing to one and the same
selected diagonal event in every branch. Its pure-mixture specialization derives the
branch estimates from `PureEventDistance`, rather than assuming an output distribution.

The module proves additivity, scalar linearity, and convex error transport directly for
`Meaning.eventProb`, the probability meaning used by parsed QParamSpec outcomes. It also
identifies the exact release output `(1/2)^records.length • SegCohGeneric.mix dim records ρ`
with a finite convex sum over the existing `ListDriver.allMasks` and `flipBy` operations.
This is a density matrix, not a pure superposition of the measurement records. Repeated
mask labels remain separate weighted branches, so normalization does not assume distinct
records or a collision-free mask enumeration.

The concrete mask estimate proves that the existing `flipBy` action on a pure density
matrix is a shared matrix isometry built from existing X gates, assuming its record wires
are on-device. Consequently, the exact normalized record mixture changes any shared
selected diagonal event by at most the original vector distance. The final theorem
`record_mix_isometry_error` allows a common preceding isometry and derives `2*sqrt δ`
from squared vector error at most `2*δ`. Retaining the records therefore does not introduce
a dimension factor or require increasing the existing 1024 padding coefficient.

This matches the release proof's `measured_sweep_pair`: its record list is
`(List.range (wsum (relW k) k)).map (fun j => cb+j)`, and its coefficient is exactly
`(1/2)^(wsum (relW k) k)`. The mixture theorem does not itself prove that a parsed source
channel lowers to that sweep or that a subsequent circuit is covariant under those record
flips; the maintained `cEval_mix` theorem is available for that separate composition pin.

The actual GE2021 selected outcome remains the conjunction of `ehGoodPair` on the two
exponent-readout bands and a nonzero first reading, both after the `measLaChain` record
prefix. The same event/predicate must be used on the physical and ideal sides. Two further
identifications remain explicit: connecting this parsed record predicate to the selected
physical basis event, and showing that this event ignores earlier release records when
comparing the ideal mixed output to the pure EH probability. The new
`forgetRest_normalized_mix` proves the exact marginal collapse by reusing existing
`forgetRest_smul`, `forgetRest_branchSum`, and `allMasks_sub`. It does not silently assume
that an arbitrary event is preserved by forgetting.

All eleven public declarations passed direct Lean checking and clean-dependency gates;
validation is retained in `mixed-event-distance-check.log`. No new quantum, density-matrix,
measurement, or probability semantics was introduced.

## Checked record-reader semantics and record frame — 2026-09-06

[ReadoutEvent.lean](../../QParamSpec/Basis/ReadoutEvent.lean)
proves that the existing `bandProj` is its expected computational-basis diagonal operator,
using the maintained projector basis action. It then derives `bandReadsProb` and full
`eventProbAtWidth` as selected diagonal sums. Full record readings are unique below the
window bound; the decoder is the existing `BasisRail.bitWord` applied to physical wire bits
obtained through `nat_to_funbool`. Thus the big-endian matrix index convention and the
little-endian classical record convention are both represented explicitly.

`eventProb_re_eq_selected_sum` is an exact equality for the real probability used by
QParamSpec outcomes, with no state-distribution premise. `selected_band_eq_diagonal_reading`
gives the corresponding equality for any chosen contiguous subband and any selected set
of readings. The module also supplies the actual parsed `.bandRead` evaluator bridge and
an in-range subwindow lemma. The generic word-fold proof was extracted from
`CainXu2026/Semantic/QclaCarry`; the old owner now imports this shared proof and derives its
local `boolN` spelling instead of maintaining a second induction. All ten public gates
passed direct Lean; root also confirmed the ordinary build including the old wrapper.

[ReadoutRecordFrame.lean](../../QParamSpec/Basis/ReadoutRecordFrame.lean)
proves that an existing band Born read is invariant under an on-device X gate on a disjoint
wire, using projector commutation and cyclicity of matrix trace. It extends this to the
existing `flipBy` mask operation and the exact normalized `SegCohGeneric.mix` release
mixture, including arbitrary selections of the data-band readings. All four public gates
passed direct Lean. This is a density-matrix identity for arbitrary input matrices, not an
assumption that records are pure or that an arbitrary predicate ignores them.

The GE-specific remaining step under active implementation is reducing the actual parsed
predicate's full window to its two adjacent exponent-readout bands, then applying these
shared identities. That reduction must evaluate the actual `measLaChain` record prefix,
retain the source's nonzero first reading, and derive the two word widths from requires.
### Checked source event and retained release records (2026-09-06)

`Audit/GidneyEkera2021/HoareReadoutEvent.lean` now passes direct Lean checking with all
14 proof gates clean (`ge-readout-event-check.log`). Its event and word expressions are
projections of the actual parsed top outcome. The source requires imply the two register
widths used by the EH predicate. The probability is exactly the selected physical diagonal
sum, with the framework's big-endian matrix indexing and the source's little-endian record
reading explicitly reconciled. The same probability is a selection of exponent-band
readings alone. In particular, the normalized existing `SegCohGeneric.mix` on earlier
release records leaves this exact source event unchanged for arbitrary density matrices.

This closes the event-selection and release-record-independence pins. It does not assert
that the actual arithmetic circuit has the ideal modular-label output or that its IQFT
and measurement channel have already been connected to `ehProb`; those remain separate
circuit-action/composition obligations.

### Shared Fourier, measurement, and two-coset readout proofs (2026-09-06)

The generic projector/outer-product and Gram-fibre lemmas formerly owned by
`Audit/Vanilla/OutcomesOrbit.lean` were extracted to
`QParamSpec/Basis/FourierReadout.lean`. The former owner has thin compatibility wrappers.
Its accidental dependency on `Audit/TrivialCircuitFailsTheOutcomesColumn` was removed;
the two remaining bridge facts now come from their explicit `QParamBridge` owner.
The shared module and corrected wrapper passed direct checking and ordinary builds.

`HoareModularIQFT.lean` proves the actual maintained GE IQFT matrix action on arbitrary
input-dependent backgrounds, retaining the within-register input bit reversals and negative
Fourier phases. Its six gates passed both direct checking and the ordinary build. The
coefficient identity alone was deliberately not reported as an output-distribution proof.

`Basis/ExpMeasureReadout.lean` proves exact transport of exponent-band Born readings by
the existing measured-and-cleared exponent loop, including coherent cross terms and finite
superpositions. `HoareExponentReadout.lean` binds this loop to the actual parsed
`gExpAllMeasure` body and transports the named source outcome using the evaluated top
requires. Their six and two gates respectively passed direct checking and ordinary builds.
This covers exponent measurement; any final residue-readout sweep still needs its event
frame when composing the whole program.

`Basis/CosetReadout.lean` now proves the physical basis-collision criterion for a packed
exponent word over BOTH finite coset registers: collisions require equal exponent words,
equal active logical residues, and equality of EACH representative index. It handles
either active-register parity and retains the inactive coset's nonzero representatives of
logical zero. The explicit hypotheses include nonoverlapping bands, device fit, and
`N * 2^cm <= 2^bits`; all seven gates passed direct checking and ordinary builds.

`Basis/BandFibreProbability.lean` groups the existing Born cross-sum by finite physical
labels. `Basis/CosetBornProbability.lean` discharges all its physical reading/collision
hypotheses for the concrete two-coset basis writes, then sums both uniform representative
families. Their combined amplitude is `1 / 2^cm`; summing the squared amplitudes over
`2^cm * 2^cm` representatives cancels exactly, leaving the complex residue-fibre
interference. This does not identify retained classical records with coherent spectators.
The modules' two and three gates passed direct checking and ordinary builds. Logs are
`band-fibre-probability-check.log` and `coset-born-probability-check.log`.

### Actual IQFT command and two-coset EH probability (2026-09-06)

`Audit/GidneyEkera2021/HoareCosetIQFT.lean` closes the ideal IQFT distribution bridge.
Its capstone `parsed_iqft_coset_probability` evaluates the existing
`c_eval (giqftCom ...)` on an explicitly written pure input density. The input coherently
contains every exponent pair, with the required within-register bit reversal, and both
uniform finite coset representative indices. The active coset residue is the existing
modular unit power `g^(A-d*B)`; the inactive logical residue is zero, with its full finite
coset still present. Either active-register parity is allowed.

The theorem concludes that the existing physical `bandReadsProb` equals the existing
`ehProb` at the two words decoded from the packed output. The proof uses the maintained
IQFT matrix action and command semantics, the checked physical basis collisions, explicit
two-index normalization, and the previously proved modular Fourier identity. Summing over
all physical residues is justified by proving that residues outside the input-label image
have empty fibres. Neither a distribution nor a label-surjectivity premise is assumed.

Packing is the source's little-endian `j + 2^(ell+m)*k`; quotient and remainder operations
are explicitly typed as natural-number operations before conversion to real phase factors.
This prevents Lean's expected real type from accidentally selecting real division when
decoding the high word. The phase convention remains negative, and the integer fibre is
`A-d*B`, matching the established `d*j + 2^m*k` event.

The explicit input now has one maintained name, `idealCosetKet`, and
`parsed_iqft_coset_output` exposes the exact computed coherent family for subsequent
measurement rules. All eight proof gates passed direct Lean checking, including the whole
command-density capstone, without warnings. Root confirmed the ordinary build passed.
Validation is in `ge-coset-iqft-check.log`.

Still separate: proving the actual loaded approximate arithmetic circuit is close to this
explicit ideal input, composing its normalized retained-record mixture, and applying the
already source-bound exponent measurement/event theorem through the final residue-readout
sweep. The new result does not claim those remaining whole-program obligations are proved.

### Complete parsed readout suffix reaches the ideal 1/8 floor (2026-09-06)

`HoareIdealOutcome.parsed_ideal_readout_suffix_ge_eighth` now proves the exact source
success event has probability at least `1/8` after the existing IQFT command, the actual
parsed `gExpAllMeasure` body, and the actual parsed final `readout` body, starting from
the maintained `idealCosetKet`. The suffix uses the existing `Com.useq`/`c_eval` semantics.
Both measured bodies are identified through actual `GadgetEnv.find`/`elabAt`/`toBaseCom`
equalities. The theorem has no assumed output distribution or success-probability premise.

The source's `ehM`, `ehL`, `ehD`, and `N` context bindings and the actual parsed top
requires establish the analytic parameter domain. In particular, factor-sum positivity
follows from the source discriminant condition `4*N <= ehD*ehD` and `N > 1`.
The source's bounded word decoder is proved equal to natural remainder and quotient,
and finite output packing carries the existing nonzero good-pair count to the precise
physical event. Every computed coherent Fourier/coset term has fresh measurement and copy
destinations because the explicit background is clean there and the written bands are
disjoint. These are concrete state/layout premises, not outcome premises.

The new shared `Basis/ReadoutEventFrame.lean` proves that a record-only measurement sweep
preserves a disjoint band's Born probability for arbitrary density matrices. Its proof
uses existing computational-basis projectors, their completeness and idempotence, cyclic
trace, and the existing X-frame theorem. `HoareResidueReadout.lean` binds that frame to the
actual parsed final `readout` body and the named source event. Retained release mixtures
therefore need no purity assumption for this final sweep.

The three owners passed a combined direct check with all thirteen clean gates and no
warnings (`readout-frame-combined-check.log`): shared frame 3, parsed residue frame 2,
ideal source suffix 8. The earlier separate direct checks also validate the shared frame
and the seven-gate prefix of the ideal outcome module. Root confirmed the ordinary build
passed all three owners (3823 jobs, `ideal-readout-suffix-build.log`). The temporary combined
`.lean` was removed after integration; its validation log remains.

The remaining success-bound gap is the actual arithmetic preparation/comparison before
this suffix. Work now targets the physical loaded-add permutation and the two-coset support
discrepancy, so the existing arithmetic error budget can be instantiated instead of assumed.

## 2026-09-06: loaded two-coset support and normalization bridge

`HoareLoadedSupport.lean` now proves the actual existing `loadedAddAction` induces a
permutation of all physical basis indices, provided its exponent/source read windows
are disjoint from the target. The proof reads the preserved address, cancels the same
addition modulo `2^bits`, and reconstructs the physical input bits. This is a derived
permutation of the existing action, not another gate interpreter.

Its `loaded_write_target` rewrites the actual action on a target-band word to the
literal table-selected translation. The source decoder reads the full physical source
word, including its coset representative. Reusing `CosetAdditionValidity`'s existing
two-endpoint sum identity and `CosetSupport`'s union bound gives
`loaded_labelled_support_card_le`: at most `2 * labels.card` physical support entries
change at each reduced addition. Capacity and `offset < N`, `selectedAddend < N` remain
explicit arithmetic requirements; no error or output-distribution bound is assumed.

The concrete embedding uses exponent word, source coset seed, and target coset seed.
The target residue may depend on BOTH exponent and source seed during a partial pass.
`two_coset_family_injective` proves these physical representatives distinct, in either
source/target register order, and `two_coset_support_card` proves the exact size
`(2^expBits * 2^cm) * 2^cm`. Thus the spectator count for the existing arithmetic budget
is `R = 2^expBits * 2^cm`, retaining both cosets rather than silently zeroing one register.

Validation: first ten gates ordinary PASS (3849 jobs, `loaded-support-build.log`).
An existing local support=image proof was then extracted as the public
`bandCosetSupport_eq_image`, so normalization can reuse it; all eleven resulting gates
directly PASS without warnings (`ge-loaded-support-check.log`). The shared existing
union-discrepancy proof was exposed publicly in `CosetSupport`, all nine gates ordinary
PASS (3721 jobs), rather than duplicating its proof.

`Basis/UniformSupport.lean` proves exact coefficients, squared norm, and normalized
permutation transport for explicit finite sums of the existing `f_to_vec` vectors.
All five clean gates directly PASS (`uniform-support-check.log`). These algebra lemmas
remove support-coefficient and normalization assumptions once an actual family and its
proved physical permutation are supplied. The GE-specific specialization is being
checked in `HoareLoadedNormalization.lean`; no whole-program arithmetic error or final
success theorem is asserted by this progress note.

The normalization specialization is now complete: `HoareLoadedNormalization.lean`
directly PASSes all five clean gates without warnings (`ge-loaded-normalization-check.log`).
`twoCosetBasis` only names the existing three band writes. Its exact coefficient and
normalization theorems use the previously proved physical injection, not a state-shape
hypothesis. `loaded_two_coset_coefficients_and_norm` then proves those same properties
for the explicit family after the actual `loadedAddAction`, with support transported by
its proved finite permutation. The exact squared amplitude is
`1 / ((2^expBits * 2^cm) * 2^cm)`.

Parent ordinary integration subsequently confirmed `UniformSupport` and the eleven-gate
`HoareLoadedSupport` together PASS (3850 jobs). Remaining integration is the actual
multi-window/multi-pass reference-support sequence, its table bounds and end-of-pass
modular labels, and comparison through the measured-release mixtures to the already
proved source readout bound. These lemmas do not declare those remaining obligations solved.

Additional documentation defect observed while connecting physical support coordinates:
`Core/QuantumLib.lean:77` describes `f_to_vec` as encoded little-endian via
`funbool_to_nat`, but the actual definition at lines 24-36 explicitly implements
big-endian physical indexing (`f 0` is the most significant bit). Band `writeBits`
words have their own little-endian convention. The new support proofs consistently
use the actual definitions, so this is a misleading comment rather than a discovered
proof or circuit defect; correct that comment in a future core-documentation cleanup.

Build/dependency design issue exposed during the pass proof: GE's pure finite-support
lemmas currently inherit Gidney2025 source bindings through the existing semantic reuse
chain (`GE2021/Semantic/ChainUnlookup` imports `Gidney2025/Semantic/LookupPPRow`, and other
release owners import Gidney2025 PP rows). A Gidney2025 binding refresh consequently
blocks checking a GE2021 support-cardinality theorem. The existing proof reuse is useful,
but source-independent physical word actions and their arithmetic lemmas should eventually
have small maintained owners below parsed paper-specific rows. This would preserve the
actual source-bound circuit proof while preventing unrelated source recompilation from
invalidating its pure mathematical support lemmas. Do not duplicate or replace the
release semantics to obtain this separation; extract the already maintained definitions
and proofs after the current integration stabilizes.

## 2026-09-06: one complete loaded-pass error proved

`HoareLoadedPassError.lean` directly PASSes all five clean gates without warnings
(`ge-loaded-pass-error-check.log`). The checked theorem `two_coset_pass_error` uses
the exact ascending `List.range k` fold of the existing `loadedAddAction`, with source
window `sourceBase + j*wm` and a caller-supplied table offset schedule `off j`.
The actual source schedule can instantiate this with
`((2*m + pass)*count + j)*tableStride`; no alternative loop evaluator is defined.

The ideal intermediate target residue is the initial target plus the literal prefix
sum of table entries, reduced modulo N. Each address reads the preserved physical
exponent window and the full physical source word. Source coset seeds remain explicit.
`passResidue_eq_windows` identifies those decoder addresses with the expected integer
window formula once source-word bits and any declared zero padding are pinned.

`pass_support_discrepancy` proves the cumulative support discrepancy
`<= 2*k*R`, with `R` the number of spectator labels, by applying the previously proved
loaded-cell boundary bound and physical permutation at every actual window. It does
not take an abstract support-step or accumulated-error premise. For the concrete two
cosets, `R = 2^expBits * 2^cm`. The final theorem proves that BOTH explicit actual and
reference vectors are normalized and that their squared L2 distance is at most
`2*k / 2^cm`. Initial and intermediate physical injections, support coefficients,
normalization, and support-step bounds are all derived rather than assumed.

The remaining caller conditions are ordinary geometry, coset capacity, residues below
N, and actual selected table entries below N. The source table definition supplies its
mod-N value bound; parsed pass channel composition is maintained separately by root.
This theorem is a one-pass arithmetic comparison, not a claim that the whole program's
remaining multi-pass source/record/readout composition is already complete.

A temporary combined check was attempted during dependency refreshes but never reached
elaboration because imported generated bindings were temporarily absent. The final
successful check used the real module and ordinary-built imports. Its temporary combined
scratch and a completed scalar scratch were deleted; diagnostic/validation logs remain.

## 2026-09-06: modular pass endpoints and seed-role bridge (checking pending)

New owner `HoarePassResidue.lean` is drafted with twelve gates. It identifies the
actual source row offset `((2*m + pass)*windows + k)*tSize`, consumes the actual top
requirement through `HoareTableRequires.required_table_entry`, sums the existing
`tableValueN` values using `table_window_sum_correct`, removes the finite source seed
only after the complete sum, and invokes `second_pass_clears` for the negative inverse.
The proposed final capstone writes both complete physical cosets: product in the
opposite register, old logical residue zero, both representative indices retained.
The first/second ideal families are connected by an explicit bijection of seed indices.
The related support and finite-vector sums use that same reindexing.

This owner has NOT yet passed its full direct check: `HoareLoadedPassError.olean` was
waiting for ordinary integration and source-binding regeneration temporarily removed
transitive Resource owners. A temporary combined check also stopped at a missing
`Resource.Loops.olean`, before elaborating the new proof. No theorem from this draft
should yet be reported as checked. Its scalar packed-address, modulo-coset cancellation,
and shift/window identities separately passed direct Lean (`residue-scalar-check.log`),
and the scalar scratch was removed. The combined scratch remains only until the final
real-module validation can replace it.

The existing adjacent-band `giqft_writes_comm` proof was extracted and generalized to
`BasisCosetReadout.write_bands_commute`, accepting either disjoint physical register
order. All eight shared gates passed direct checking; the inherited `push_neg`
deprecation was then replaced with `push Not`. `Semantic/ChainIdealIQFT` now imports the
shared owner and keeps the exact previous theorem statement as a one-line wrapper.
This avoids a second independent band-commutation proof and a physical-SWAP assumption.
Both shared files are stable for the parent-owned ordinary refresh.

## 2026-09-06: modular pass endpoints and seed-role bridge complete

The real `HoarePassResidue.lean` module now passes direct Lean checking: all twelve
`#verify_clean` gates, no warnings, exit 0 (`ge-pass-residue-check.log`). This replaces
the pending status above. The source-row arithmetic, parsed-requires adapter, coset-seed
cancellation, two-pass clearing, and concrete basis/support/ket reindexing are checked.
No intended output distribution is assumed. The exact complete support still includes
both finite cosets, including representatives `seed*N` of logical zero.

The temporary combined file was removed after this successful real-module check;
its prior missing-import diagnostic log is retained. Parent-owned ordinary integration
is requested. The next outstanding bridge is the complete arithmetic loop's linear
support discrepancy, preserving counts before converting to vector/event error.

## 2026-09-06: complete two-pass support comparison checked

`HoareModExpSupport.lean` passes direct Lean with five clean gates and no warnings
(`ge-modexp-support-check.log`, exit 0). The complete loaded fold is represented by
its proved finite permutation. `two_pass_support_discrepancy` proves the exact two
physical source folds differ from the product/zero reference by at most
`4*numWinMul*(2^expBits*2^cm)` physical indices. The proof derives each pass comparison
from the actual table entries, uses the seed-role bijection at the pass boundary,
and transports the first discrepancy through the second permutation unchanged.

The new `HoareModExpError.lean` global induction and normalization capstone are
DRAFTED, NOT YET CHECKED. Their intended bound is squared vector distance at most
`2*(2*m*numWinMul)/2^cm` after `m` actual `multiplicationAction` folds. They derive
physical word pins from the declared zero padding, and keep ordinary source table
row equations explicit. Parent source-requires/layout specialization is still a
separate unchecked assembly step; existing `HoareTableRequires` supplies its table
extraction mechanism but does not itself complete that physical-prefix interface.
A bounded combined direct attempt stopped at the temporarily missing existing
`SpecTripleConseq.olean`, before elaborating this new owner. No global theorem from
this draft should yet be reported as proved. Parent is rebuilding the existing
shared import closure before its direct check can proceed.

## 2026-09-06: complete source-loop arithmetic error checked

The real `HoareModExpError.lean` module now passes direct Lean with all thirteen
clean gates, no warnings, exit 0 (`ge-modexp-error-check.log`). This supersedes the
pending global status above. The earlier twelve-gate check passed with one harmless
tactic-style warning, which was removed before this final complete check.

The physical action is exactly the existing ascending fold of `multiplicationAction`.
The reference after `m` multiplications is the product of the actual table factors,
in the register selected by `activeBase`, with logical zero in the other register
and both finite coset seeds retained. The proof derives physical word pins from the
existing band writes and declared zero padding. Each actual two-pass permutation
contributes at most `4*numWinMul*(2^expBits*2^cm)` discrepant support entries, yielding
`4*m*numWinMul*(2^expBits*2^cm)` after the complete prefix. No square-root error is
summed across passes.

`modexp_vector_error` proves both explicit vectors normalized and squared distance
at most `2*(2*m*numWinMul)/2^cm`. `modexp_event_error_le_sixteenth` then extracts the
padding inequality from the actual parsed top requires and context variables,
uses the maintained Born/isometry estimate and arithmetic-budget lemma, and proves
any shared-isometry diagonal event changes by at most `1/16`. No independent
coefficient, norm, support-step, or output-distribution premise is accepted.

The remaining adapter inputs are ordinary source arithmetic/layout facts, bounded
`T = tableValueN` row equations, initial/background padding, and the shared matrix
isometry. Parent work must still connect these to the exact first-five-statement
channel, retained classical-record mixture, and parsed IQFT/readout suffix. The
new event theorem is not being presented as an already assembled full-program
success theorem. Ordinary integration is requested; `HoareModExpSupport` already
passed its parent-owned 3862-job ordinary build with all five gates.

The unused owned `ModExpErrorCombined.lean` scratch was removed following this
successful real-module check. Its missing-import diagnostic log is retained.

## 2026-09-06: arithmetic reference equals the proved IQFT input

`HoareArithmeticReference.lean` passes direct Lean with all eight clean gates,
no warnings, exit 0 (`ge-arithmetic-reference-check.log`). Its capstone
`arithmetic_reference_eq_cosetKet` identifies the final explicit arithmetic
`idealFamily` vector with `HoareCosetIQFT.idealCosetKet` exactly. The active-register
flag is `decide (numMults % 2 = 1)`.

This is a proved identity, not an input/output-state premise. The proof derives
the counts of windows in the two exponent bands from the actual divisibility and
total-width clauses, applies `packed_register_product_signed`, and takes the
natural value of that modular label. It reindexes the physical packed exponent
word with the existing bounded bit reversal and `packedOutputEquiv`. Odd final
parity reindexes the two finite coset seeds with `two_coset_roles_ket`. Finally it
commutes the existing disjoint band writes, reuses `iqr_writeBits_splice`, and
reorders the same finite sums and common amplitude. Both complete physical cosets
remain in the exact vector equality.

The proof needs only the ordinary prime/distinctness/coprime/inverse arithmetic,
positive exponent-window width, source band divisibility and total width, and
source data-before-exponent geometry. It does not introduce an assumed output
distribution, a new QFT meaning, or a new physical arithmetic interpreter. The
root-owned remaining composition must use this identity together with the actual
parsed arithmetic channel, record mixture, source-layout extraction, and IQFT
isometry/readout theorems to obtain the full program claim.

Parent ordinary integration now confirms `HoareModExpError` passed its complete
thirteen-gate build in the 3882-job batch. The eight-gate arithmetic-reference
owner is stable and requested for ordinary integration.

## 2026-09-06: actual source prefix and IQFT event comparison checked

`HoareSourceArithmeticError.lean` passes direct Lean with its complete
`parsed_prefix_iqft_event_error` gate, no warnings, exit 0
(`ge-source-arithmetic-error-check.log`). It invokes the checked
`parsed_arithmetic_prefix_channel` internally, starting with the actual all-zero
state. A supplied command is identified only by its literal parsed-prefix lowering
pin. The prepared family is identified by `initial_family`, and the computed
reference is substituted using the exact arithmetic/IQFT vector identity.

The actual `giqftMat` isometry and its commutation with the saved arithmetic
records are derived using `HoareIQFTIsometry`. `MixedEventDistance` then transports
the proven vector bound through the normalized existing record mixture. The
result compares the actual first-five-statement prefix followed by `giqftCom`
with the same normalized record mixture of `giqftCom(idealCosetKet)`, for a common
finite computational-basis event, with error at most `1/16` paid by the actual
parsed padding requirement.

No prefix-action theorem, state/reference equality, unitarity, coefficient,
normalization, support discrepancy, or output distribution is assumed by this
capstone. Its explicit remaining premises are ordinary source numeric parameters,
caller/array bindings, source table and phase-table equations, modular inverse
and prime conditions, parsed requires/context values, and the actual lowering pin.
Full caller-value/requirement decoding and the final named source readout event are
root/team assembly work. In particular, an event-error estimate does not by
itself prove future measurement records clean; the concrete support proof and
measurement transport retain that obligation explicitly.

The prior `HoareArithmeticReference` owner also passed its parent-owned 3899-job
ordinary build with all eight gates. The new source-prefix comparison is stable
and requested for ordinary integration.

## 2026-09-06: selected-event success composition drafted

`HoareSourceArithmeticSuccess.lean` now composes the actual prefix/IQFT error
with the maintained ideal good-pair bound. Its conclusion uses the explicit
source factor-sum convention and nonzero first exponent reading, and concerns
the actual first-five-statement prefix and `giqftCom` starting from `zeroKet`.
Saved arithmetic records are retained as the existing normalized mixture, then
ignored only by a proved disjoint-band equality.

The generic selected-band and saved-record helpers, and their specialization to
the actual EH predicate, pass the focused direct check recorded in
`ge-source-success-helpers-check.log`. A concrete elaboration pitfall appeared:
the generic predicate's classical decision procedure and the concrete EH
predicate's computed decision procedure make otherwise identical printed sums
fail `rw`. The maintained readout owner's explicit
`convert`/`Finset.sum_congr`/`split_ifs` pattern resolves this without changing the
event or assuming a probability equality. The temporary diagnostic source has
been removed; its check log is retained.

The full owner has not yet passed its direct check: the root-owned ordinary
shared-module rebuild temporarily removed `MeasuredUncompute.olean` and then
`HoareLoadedPass.olean`. Validation will resume after the actual source-prefix
closure is stable. This paragraph is a progress record, not a completed proof
claim; the final parsed measurement/readout transport and source-requires
adapter also remain separate team assembly work.

The full `HoareSourceArithmeticSuccess` direct check has now **passed**, exit 0,
with both public gates accepted and no warnings
(`ge-source-arithmetic-success-check.log`, final direct session 95876). In
particular, `parsed_prefix_iqft_selected_ge_sixteenth` proves the actual prefix
followed by the actual IQFT has the explicit selected EH-good/nonzero exponent
reading probability at least `1/16`, by combining the proven `1/16` physical
error with the ideal `1/8` lower bound.

The only added analytic numerical premises are `2 ≤ ehM`,
`p+q < 2^ehM`, and the source's bounded no-positive-period guard. Positivity of
the factor sum is derived from primality. The exact source arithmetic/phase
rows, physical layout, parsed prefix lowering, inverse/factor conditions and
padding `requires` are inherited from the maintained source error theorem;
none is replaced by a free output-distribution premise. Ordinary integration
is requested. Root/team still own the terminal source readout and the numeric
source-requires wrapper. The next adapter will establish that every normalized
state satisfying the actual full-zero `assumes` is this concrete zero input.

## 2026-09-06: normalized parsed input identified

`HoareInitialState.lean` passes its direct check with three clean gates and no
warnings (`ge-initial-state-check.log`, session 2411). The literal
`parsed_assumes_shape` pin is axiom-free. `parsed_assumes_eq_zero` proves that
every existing `ValidState` satisfying `StateAssertionHolds` of the actual
`geTopReq.assumes`, with matching physical `dim`, equals
`zeroKet * zeroKet.conjTranspose`.

The proof reuses the maintained writer-projector and full-band diagonal action.
Mathlib's single-entry multiplication and trace lemmas show that full zero
support plus trace one fixes the entire density. No alternative valid-state
notion, pure-input assumption, or prepared-state substitution is introduced.
This is the missing initial-state adapter needed to apply the actual zero-input
source-channel proof to a canonical normalized semantic Hoare contract.

## 2026-09-06: actual source cleanup assertion checked

`HoareSourceCleanup.lean` passes its first full direct check, exit 0, one clean
public gate and no warnings (`ge-source-cleanup-check.log`, session 70950).
`parsed_terminal_cleanup` returns the literal final-two-call lowering at
`f+8` and proves `AssertionHolds` of the actual top ensures at `F+6` after that
command. Its input remains the normalized existing mixture of saved arithmetic
records on an arbitrary supported vector; no record mixture is treated as a
pure superposition.

The proof invokes the maintained `suffix_cleanup_and_frame` theorem. The exact
call parameters, physical record offsets, complete residue-register width,
parity-selected data base, and scratch/measurement disjointness are derived
from caller values and the actual parsed top requirement. The existing
`FinalCleanupRequires.suffix_input_mixed_cells` supplies the local cell support
from the preceding arithmetic/IQFT spectator-coefficient invariant, and
`ensures_of_cleanup` converts the result back to the authored source assertion.
No cleanup triple, lowering pin, state action, or postcondition is assumed by
this adapter. Root owns the concrete coefficient-support theorem and whole
program composition. `InitialState` and `SourceCleanup` are stable for ordinary
integration, alongside the previously handed-off source success owner.

## 2026-09-06: terminal validity and release-mixture normalization

`HoareTerminalValidity.lean` passes its direct check with two clean public gates
and no warnings (`ge-terminal-validity-check.log`, session 56529). The actual
parsed terminal suffix lowers to a command satisfying the maintained `ComOK`:
all measurement, CNOT and residue-readout wire conditions come from the actual
source requirement and caller values. The second theorem applies the existing
`validState_preserved` rule to any command with that exact lowering. No terminal
validity triple is assumed.

The new theorem-only shared owner `Basis/RecordStateValidity.lean` also passes
its direct check with four clean gates and no warnings
(`record-state-validity-check.log`, session 85337). It connects unit squared
column norm to the existing pure `ValidState`, proves positivity and the exact
trace of the existing release-record `mix`, and shows that its existing
`(1/2)^records.length` normalization preserves `ValidState`. The trace argument
uses the actual in-range X command's maintained trace preservation. It neither
introduces a density semantics nor identifies a classical mixture with a pure
superposition. Ordinary integration is requested. The source-specific wrapper
that supplies arithmetic/IQFT norm and record bounds from parsed requirements
is drafted, but has not yet been checked against refreshed source imports.

The coordinated ordinary build has now passed `HoareInitialState`,
`HoareTerminalValidity`, `HoareSourceCleanup`, and shared `RecordStateValidity`
(the latter at job 3942, four clean gates), as confirmed by root. The source
binding/import refresh also rebuilt `HoareSourceState` successfully.

`HoareSourceValidity.lean` then passes its first direct check, exit 0, all three
public gates and no warnings (`ge-source-validity-check.log`, session 22140).
`arithmetic_norm_of_requires` obtains unit norm of the actual `arithmeticKet`
from the maintained complete physical permutation/support theorem, deriving
its numeric geometry and table entries from the actual parsed top requirement.
`iqft_norm_of_requires` applies the actual `giqftMat` isometry with its source
exponent dimensions. `iqft_mixture_valid_of_requires` derives the saved-record
wire bounds and applies the maintained normalized mixture adapter.

The final conclusion is `ValidState` of exactly the normalized `savedRecords`
mixture on `HoareSourceState.iqftKet`, the density already produced by the actual
source prefix/IQFT channel. Its public inputs are only the actual scalar/table
context bindings and `geTopReq.requires` at `F+6`; there is no independent
normalization, state-action, output-distribution, table-formula, isometry or
record-fit premise. This completes the local validity bridge; ordinary
integration of this last owner and the whole-program canonical `SemanticAt`
assembly remain root-owned work.

## 2026-09-06: coherent Cain–Xu in-place QCLA caller bridge

The Cain–Xu fixed-value `Block` interfaces in `HoareCompute` and `HoareQcla`
cover matrices supported on a single operand assignment, but do not by
themselves identify arithmetic on coherent superpositions of operand values.
The maintained `inPlaceGate_action` already contains the necessary arithmetic
on an arbitrary background. The missing caller adapter was restoration of an
arbitrary physical label from its own operand bits and clean scratch.

New `CainXu2026/HoareInPlaceCoh.lean` passes direct Lean with four clean gates
and no warnings (`cain-inplace-coherent-check.log`, final session 54486).
`requires_layout` reuses the existing QCLA source layout decoder; the actual
`qclaInPlace` row differs only by the stronger `2<n` clause. `input_encoding`
proves that re-encoding the actual operand words restores the complete input
label when Z and X scratch are zero. `action_on_clean_input` then applies the
maintained in-place arithmetic theorem and returns the modular sum with scratch
reset, preserving the original spectator background.

`parsed_coherent_channel` includes the actual checked `qclaInPlace` lowering
and transports the existing `superOf` density for arbitrary finite operand and
spectator families and arbitrary complex amplitudes. Only source context
bindings, the parsed `requires`, and branchwise initial scratch-zero conditions
are supplied; no adder-action, final-state, or probability premise is assumed.
The result reuses the existing encodings, pair channel and density linearity,
without adding quantum semantics. This is a concrete arithmetic caller bridge
for piece/accumulator additions, not a claim that the complete Cain–Xu modular
exponentiation or success theorem is finished. Ordinary integration is root's
next step; no existing source or build target was edited by this addition.

## 2026-09-06: contiguous Cain–Xu piece caller connected coherently

`HoareInPlaceCoh` has passed ordinary integration, as confirmed by root. The
next maintained owner, `CainXu2026/HoarePieceAddCoh.lean`, now passes direct Lean
with four clean gates and no warnings (`cain-piece-coherent-check.log`, final
session 79250). The actual caller is named `qclaPieceAddC`; the current source
has no `qclaAccAdd` gadget.

The caller's parsed `requires` supplies its six numerical conditions. These
are proved sufficient for the actual `qclaInPlace` callee requirement in the
corresponding scalar context, including every cross-band separation and both
bounds obtained by splitting the single `2*n+1` scratch region. The coherent
channel then reuses `HoareInPlaceCoh` and the existing exact parsed caller
lowering. A proved encoding equality simplifies its result to a write of only
`(actual accumulator word + actual addend word) % 2^n` into the accumulator.
The addend, its spare carry wire, and every spectator retain their input bits.

Thus the exact parsed contiguous piece call now acts on arbitrary coherent
operand/spectator families and arbitrary complex amplitudes, with only its
source requirement/context bindings and initial scratch-zero conditions.
Arithmetic, in-place action, and final output are not additional premises. No
source language, `.prog` body, or maintained dependency was changed. A single
temporary combined check was started before root's scheduling instruction
arrived; its source was removed, its log retained, and all final verification
used the maintained leaf with ordinarily built imports. Ordinary integration
of the piece owner is requested. The runway loop/full Cain–Xu factoring proof
is outside this completed bounded addition.
