# The nonzero EH success event

The missing nonzero-first-word analytic bound is now proved. The new theorem
`FormalRV.Shor.EkeraHastad.NonzeroSuccess.eh_nonzero_good_event_ge_eighth` states

```
ell >= 1, m >= 2, 0 < d < 2^m
  implies
1/8 <= sum_{j < 2^(ell+m)} sum_{k < 2^ell}
         if EHGoodPair(m,ell,d,j,k) and j != 0 then ehProb(ell,m,d,j,k) else 0.
```

This uses the original `ehProb` definition, not an assumed probability attached to an
arbitrary circuit. All five gates in `NonzeroSuccess.lean` passed direct Lean checking
with only `propext`, `Quot.sound`, and `Classical.choice`. The root integration owns the
subsequent normal Lake validation.

## Why excluding zero does not lose this analytic bound

Let `M = 2^(ell+m)` and `b = 1/(4*M)`. The existing count theorem supplies at least
`M/2` good first words. The existing Lemma 7 proof gives probability at least `b`
for a chosen good partner of each first word.

Erasing first word zero removes one counted word. However, first word `2^m` remains
inside the register because `ell >= 1`, and it is nonzero. Its balanced residue modulo
`2^m` is zero. The existing reduction theorem shows that every good partner of this
word has zero balanced residue modulo `M` as well.

For that word, every phase in the integer fibre sum is exactly zero. The original
fibre-count inequality therefore supplies probability at least `2*b`: there is no
factor `1/2` loss from bounding the cosine. That extra `b` compensates for erasing zero.
The final theorem sums all accepted pairs, rather than exposing a chosen partner.

The proof reuses the existing `sum_Te_sq_ge`, `ehTtot`, `ehE_card_le`,
`count_good_pairs_lower_bound_general`, and `cresid_reduction_forward` proofs.
It introduces no gate semantics or command interpreter.

## The parsed arithmetic test and the analytic event

`Shor/EkeraHastad/SourceEvent.lean` now proves the expression-level connection.
All seven clean-proof gates passed direct Lean checking. For positive `n`, the
source expression

```
if u % n < (n + 1) // 2 then u % n else n - u % n
```

evaluates to `abs(cresid(u,n))`. This uses the existing `SExpr.evalF` and its
shared arithmetic and function-call lemmas. The proof handles the source's exact
complex subtraction and the natural remainder bound explicitly.

`holds_nonzeroGoodPairTest_iff` proves that the expanded comparison and repeated
nonzero first-word condition mean `EHGoodPair m ell d j k and j != 0` when `m>=2`
and the source argument expressions have the stated natural values. It records
the evaluator's actual fuel distinction: the `bmodAbs` arguments are evaluated
one level below the outer comparison and nonzero-word test. A word expression
must therefore have the stated value at both relevant levels.

`Audit/SuccessEventBindings.lean` supplies source lookup and outcome-shape pins
for Cain, Gidney, canonical GE, and the requested GE draft. The pins reuse their
existing source bindings; they do not add a second parser or evaluator. Both
modules now pass ordinary integration builds, in addition to the direct joint
check with all fourteen gates accepted. All seven binding pins are `rfl` proofs
and use no axioms. The resumed source-fresh audit is recorded separately in
`SuccessBoundValidation.json`.

This closes the arithmetic meaning gap, not the circuit distribution gap. The
record words must still be related to the Fourier outcomes, and the implemented
oracle and approximation error must still justify the relevant distribution.

## Precisely which mathematical core was recovered

Commit `d76de297` removed the EH Lean modules while their README continued to advertise
them. The following essential definitions and proofs were recovered from `d76de297^`:

- `Shor/CFS/ArithPrelude.lean`: the existing narrow import surface, with no declarations.
- `Shor/CFS/EkeraLemma7.lean`: the constructive-interference and exact fibre-count proofs.
- `Shor/EkeraHastad/EkeraHastad.lean`: only the unchanged `cresid` and `EHGoodPair` definitions.
- `Shor/EkeraHastad/EkeraCombinatorics.lean`: the existing general good-pair counting proof.
- `Shor/EkeraHastad/EkeraEndToEnd.lean`: the existing probability formula, chosen partners,
  and original analytic bound. The former factoring capstone was omitted.

Declaration namespaces and probability definitions retain their previous owners.
No deleted oracle implementation, modular-oracle equality assumption, or factoring
capstone was restored. The misleading old combinatorics header claiming that the general
case remained open, and that `p+q` for odd RSA primes is odd, was removed.

## The group-label boundary remains a mathematical restriction

The recovered formula groups pairs `(a,b)` by the integer `a-b*d`. A modular oracle
instead groups by the group element `g^(a-b*d)`. Distinct integer labels can then merge,
and their amplitudes can cancel. Equality between those two probability formulas cannot
be assumed merely from correct modular arithmetic or `order(g) > d`.

Here is an exact small counterexample to that unrestricted extension. Take
`ell=1`, `m=2`, `d=2`, and a cyclic target of order `r=3`. Prepare

```
1/4 * sum_{a=0..7} sum_{b=0..1} |a,b,(a-2*b) mod 3>
```

and apply exact Fourier transforms of sizes 8 and 2. For a measured pair `(j,k)`, the
three target-fibre amplitudes have common factor `1/16`. The accepted nonzero pairs
and their amplitude numerators are:

| `(j,k)` | Numerators for target labels `0,1,2` | Probability |
| --- | --- | --- |
| `(2,1)` | `1-2i, 1+i, -2+i` | `3/64` |
| `(4,0)` | `1, 0, -1` | `1/128` |
| `(6,1)` | `1+2i, 1-i, -2-i` | `3/64` |

Their total probability is exactly `13/128`, strictly below `1/8`, despite `r>d`.
The omitted good pair `(0,0)` has probability `43/128`. Exact symbolic complex
arithmetic checked these finite sums; this example is not a Lean theorem about any
of the three complete `.prog` programs.

The original EH analysis assumes
`order(g) >= 2^(ell+m) + 2^ell*d`, which prevents the relevant integer labels from
coinciding. This is explicit in the
[original paper](https://arxiv.org/abs/1702.00249), and in the local primary source
`Library/1702.00249/source/iacr-arxiv.tex:399-402,456-468,808-811`.

Adding that condition with `ell=m` would not repair the GE2021 factoring claim:
for its convention `d=p+q`, `d^2 >= 4*N` and `d<2^m`, so `2^(2*m)>4*N`;
the multiplicative order is less than `N`. The required order bound would be impossible.
The [GE2021 paper](https://arxiv.org/abs/1905.09749) explicitly delegates the fuller
`ell=m` analysis to Ekerå's post-processing paper, Appendix A.2.1; see its local
`Library/1905.09749/source/main.tex:468-510`. A theorem for smaller `ell` under a verified
order restriction is a valid restricted route, but cannot stand in for that default regime.

## Source hypotheses and approximation

- GE and Cain lacked positive `ehL`, despite the called IQFT row requiring a nonempty
  second exponent band. Root added `1 <= ehL` during this pass.
- At natural-valued GE/Cain parameters, `ehD>0` follows from `N%2=1` and
  `4*N <= ehD*ehD`; an independent positivity premise is unnecessary there.
- Gidney has `my>=1` already. Root added positive `ehLogD` to express a positive short
  logarithm. Allowing zero alone would not refute the abstract good-pair probability
  inequality, but it would not express the intended informative logarithm instance.
- The `d` supplied to the event must be related to the actual oracle tables. Width bounds
  on those tables do not supply that relation.
- Approximate coset/runway arithmetic and approximate Fourier transforms need quantified
  errors. An exact ideal lower bound of `1/8` only yields `1/8-epsilon` after an additive
  event-probability error `epsilon`. Preserving an exact `1/8` final target requires an
  independently proved positive margin, or a source parameter restriction ensuring it.

The analytic nonzero event is now closed. The modular-oracle, exact-source circuit,
approximation, and sample-to-factor recovery connections are separate obligations.
