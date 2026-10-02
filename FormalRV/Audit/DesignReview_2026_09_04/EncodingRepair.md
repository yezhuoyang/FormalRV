# Coset and runway encoding repair

This investigation concerns the repository's `GE2021.shared.prog`, not a demonstrated
defect in the published Gidney–Ekerå algorithm. It uses the current source and the existing
proved circuit actions. Source line numbers below refer to the pre-repair file and may move.

## The finite coset contract lacks its size condition

The top program at lines 171–172 prepares both residues with the ordinary contiguous
`cosetPrepFromZero` gadget. `Basis/CosetPrepBasis.lean:cosetGate_term` proves its actual
term action is `(offset + j*N) % 2^bits`, for `j < 2^cm`. The local gadget's present modulo
postcondition is correct. The defect is using this local result as a modular-residue
encoding without guaranteeing that the modulo `2^bits` leaves those residues intact.

`cm < bits` alone is insufficient: with `bits=4`, `cm=3`, `N=15`, the term for residue
one and `j=2` is `31 % 16 = 15`, whose residue modulo 15 is zero, not one.

A sufficient size contract, valid simultaneously for every `offset < N`, is

```
N * 2^cm ≤ 2^bits
```

Indeed, `offset + j*N < (j+1)*N ≤ 2^cm*N ≤ 2^bits`. Therefore every basis term really
has residue `offset` modulo `N`. This is a structural condition derived from the
prepared encoding, not an arbitrary exclusion of the known witness. For `N>1` it also
implies `cm<bits`, excluding the full-padding collapse.

The new shared `QParamSpec/Basis/EncodingValidity.lean` has five checked theorems:

- `coset_term_lt`: no term wraps under this size condition;
- `coset_term_residue`: reading a term modulo `N` returns its logical offset;
- `coset_offsets_eq_of_term_eq`: different offsets have disjoint term supports;
- `coset_padding_lt`: the condition excludes full padding for `N>1`;
- `cosetGate_term_unwrapped`: the existing circuit action has the unwrapped word.

All five passed direct Lean checking and `#verify_clean`, using only standard axioms.
The last theorem explicitly reuses `BasisCosetPrep.cosetGate_term`; there is no new
gate interpreter, quantum model, or assumed success distribution.

For practical parameters, `bits` must include padding: if `N<2^n`, choosing
`bits ≥ n+cm` suffices. Merely retaining an unpadded `bits=bitLength(N)` and changing
the top requires will correctly reject that resource point; it will not make its old
qubit count faithful to a padded implementation.

This condition makes the initial finite encodings valid. It does not remove the
finite-boundary error caused by subsequent additions. That error still needs the
existing coset deviation analysis connected to the actual parsed circuit.

## The program does not construct the runway representation

The same top program immediately feeds the contiguous binary cosets into the runway
arithmetic. The addition source at lines 661–665 uses accumulator piece `p` at
`runBase + p*pieceLen`; its lookup at lines 614–615 writes ordinary table bits into
the lower `gSep` bits of each strided addend piece. No stage between coset preparation
and modular exponentiation scatters the original data chunks, prepares runway slack,
or establishes an encoded arithmetic invariant.

When `gSep<pieceLen`, the physical coordinate and the logical weight differ. A physical
bit at `j=pieceLen` is the first bit of the next piece and contributes logical weight
`2^gSep`, whereas the contiguous coset preparation treats it as `2^pieceLen`. Thus a
table contract that only fixes multiplication values cannot establish the necessary
initial encoded-state precondition.

Independently, even the permitted `gSep=pieceLen` boundary has no room for a runway
carry. `Basis/RunwayAddBasis.lean:raFold` proves that every piece adds modulo
`2^pieceLen`, independently of the others. For two 2-bit pieces, the accumulator value
3 plus addend 1 becomes physical accumulator 0, because the low piece wraps and the
high piece stays zero. Ordinary integer addition gives 4; modulo 5 also gives 4.
The local `gRunwayAdd` spec accurately states these piecewise semantics, so this is
a missing representation/approximation obligation in the caller, not an incorrect
Cuccaro-adder proof.

Both diagnoses also have direct kernel-checked regressions in the same new module:

- `contiguous_coset_is_not_runway_encoded` uses `N=15`, `bits=5`, `cm=1`, `gSep=3`,
  `pieceLen=4`, offset one, and coset label one. The no-wrap condition holds (`30≤32`).
  It rewrites the existing circuit action to the contiguous word 16, then evaluates
  the existing two physical register decoders with logical radix eight. Their weighted
  sum is eight, whose residue modulo 15 is eight rather than one. No shared runway
  decoder was found, so the statement explicitly exposes this sum instead of defining
  an unproved encoding interpretation.
- `runway_no_slack_drops_carry` directly evaluates the existing `ascGate (raGt 0 2 2) 2`.
  Its input accumulator decodes to three, low addend to one, and both carry wires are
  zero. Its output accumulator decodes to zero, while `(3+1)%5=4`. The computational
  proof uses only `propext`. This proves what the existing gate does, rather than only
  calculating the abstract expression claimed to represent it. The existing
  `Semantic/RunwayAdd.lean:gRunwayAdd_lower` binds that gate to the parsed gadget.

A temporary single-piece mode (`pieceCount(bits,gSep)=1`) avoids this particular
cross-piece encoding mismatch, but it still needs finite coset error bounds and
correct arithmetic and phase tables. A full runway repair requires an explicit
encoding circuit and a coherent encoded-state invariant with the carry-error bound.
It must update the resource formula for the real extra preparation and storage.

Do not claim that adding the coset size condition alone proves the final probability
bound. Do not change the proved local modulo coset or piecewise adder postconditions
to the desired global arithmetic action: their present statements describe what the
implemented gates actually do.


## Coherent addition bridge (2026-09-06)

`QParamSpec/Basis/CosetAdditionValidity.lean` now extends the earlier basis facts with
five checked equalities/bounds, reusing the existing relocated Cuccaro circuit,
`encReloc` encoding, `f_to_vec`, and `uc_eval` semantics:

- `relocAdder_encReloc` identifies the complete output assignment, including the
  restored addend, clean carry, and untouched wires.
- `relocAdder_coherent_sum` applies that exact action to any finite sum with arbitrary
  complex amplitudes. This is a phase-preserving vector equality.
- `coset_add_sum_boundary` proves the arithmetic finite-sum cancellation for any
  additive commutative group.
- `relocAdder_coset_boundary` specializes it to the actual adder matrix. If residue
  addition stays below `N`, the coherent result equals the reduced coset exactly.
  Otherwise its difference from the reduced coset is exactly the final implemented
  basis vector minus the omitted first basis vector. The final physical word keeps
  its actual modulo `2^bits`; no-wrap is never silently asserted for that boundary.
- `relocAdder_coset_squared_error` scales the identity by the existing coset amplitude
  `1/sqrt(2^cm)` and proves squared L2 vector error at most `2/2^cm` for one addition.
  Its norm calculation reuses the existing basis-state normalization theorem.

Direct checking exited zero, and all ten public clean gates in the module passed;
see `coset-coherent-check.log`. No new gate interpreter, encoding definition, or
assumed output distribution was introduced. The exact unnormalized identity is
separate from its normalized error corollary.

The aggregate `K/2^cm` deviation remains a separate obligation. Summing the square
roots of these one-step squared-error bounds would give a bound proportional to
`K/sqrt(2^cm)`, which would not justify a padding budget linear in `K`. A valid
aggregate proof needs an invariant or approximate-encoding composition argument
that preserves the relevant error structure, and then a link to the parsed source
and its measurement channel.

A documentation issue found during this search remains in
`Arithmetic/Windowed/WindowedCostModel.lean:27`: it attributes a circuit-tied coset
deviation result to `Audit.GidneyEkera2021.CosetDeviationCircuitTied`, but that module
is absent from the current source tree. Its numerical resource calculation should
not be read as a presently available semantic error proof.

## Coherent lookup-add contract (2026-09-06)

The previous `gLaRunwayAt` row restored address and workspace while omitting the accumulator
entirely; it also omitted the control from its postcondition. Such a row could not express the
arithmetic or relative phases needed by modular exponentiation. The shared source now states
both address and packed data coherently, with coefficients `α(a + 2^w*x)` preserved exactly.

One source definition, `runwayLookupAdd`, gives the actual per-piece map. For
`P = pieceCount(bits,gSep)`, `L = pieceLen`, and `G = gSep`, piece `p` reads the accumulator's
`L` bits at packed offset `p*L` and adds the lookup word's `G` bits at offset `p*G`, modulo
`2^L`. The resulting pieces are packed at offsets `p*L`. This is the existing independent
relocated-adder operation; it is not global addition modulo the packed register width and
does not assert a repaired multi-piece modular encoder.

The table-to-wire map is exactly
`runBase + P*L + (L+1)*(i//G) + i%G`. Thus table chunks are zero-extended into separate addend
bands and each carry remains private. Address `a` selects `T[tOff+a]`; addresses and data
indices use low bits first. The phase table is constrained at the actual source index
`tOff*(W*2^halfLo(w)) + i*2^halfLo(w) + lo` to equal the existing `gePhaseWord` definition.
The row also requires bounded table words, restores control `1`, and explicitly supplies
zero input record wires through `cb+measLookupAdd(w,W)`. Output records remain unobserved.

The circuit, original geometric conjunct order, and resource formulas are unchanged. The
new parsing pins are in `Audit/GidneyEkera2021/HoareLookupAddContract.lean`. This strengthens
the actual obligation; its complete coherent proof is still open. Reuse points are
`BasisRunwayAdd.raFold`, the existing relocated-adder coherent extension, and
`HoareSegCoh.segmented_channel`, which already acts on arbitrary coherent inputs.

The focused module passed direct checking, exit 0, with all three clean gates in
`lookup-add-contract-check.log`. These gates pin the amplitude binder, both coherent
assertion columns, and the exact parsed piecewise arithmetic definition. They are content
checks of the requested obligation, not proofs of the entire lookup-add circuit.
The fresh ordinary source-reader build also passed all 3769 jobs in
`coherent-source-refresh.log`, including the geometry and table-contract regressions.

## The source arithmetic is connected to the existing adder

`Audit/GidneyEkera2021/HoareRunwayValue.lean` now proves the source expression's value through
the existing `SExpr.evalF` interpreter. For arbitrary geometry with positive `gSep`, the result
is exactly the finite sum of independent modular piece additions described above. This uses
the parsed definition and existing arithmetic/summation evaluation lemmas, including the
necessary nonnegative-subtraction condition in `pieceCount`.

For the top program's supported specialization `bits = gSep = pieceLen = n > 0`, the source
value is `(x+y) % 2^n`. The existing `BasisRunwayAdd.raFold` proves that the actual adder's
decoded accumulator has that value on basis inputs with the declared data/addend and a clean
carry. The final corollary pairs this equality with `SemanticProof.gRunwayAdd_lower` for the
actual parsed gadget and `raWellTyped` under its one-piece wire bound.

All four public clean gates passed direct checking, exit 0, in `runway-value-check.log`.
This proves the arithmetic bridge and its source lowering. The coherent lookup, phase-correct
unlookup, and complete channel composition remain distinct obligations; no output distribution
or channel equivalence is assumed by these arithmetic theorems.
## Reachable helpers missing semantic rows (2026-09-06)

Strict `.qppm` emission found thirteen reachable GE helpers whose old generated rows contained
only `verify` and resource text, with no input or output assertion: `mulAccConst`,
`mulAccConstLow`, `ctrlAddConst`, `addConstInto`, `cPrepMasked`, `cPrepConst`, `cxCascade`,
`accYSwapG`, `relocAdder`, `relocMajChain`, `relocUmaChainRev`, `cuccaroMAJ`, and `cuccaroUMA`.
All thirteen occur in the transitive call graph of the actual program. They cannot be removed
as unused imports or treated as specified merely because resource text exists.

The shared source now supplies coherent amplitude-family contracts for these actual bodies.
The primitive gate and separated-adder rows reuse the maintained Cain-Xu descriptions; the
cascade uses full cross-index disjointness, as required by the maintained Gidney2025 row.
Constant preparation uses the existing primitive natural XOR and truncation. This avoids
introducing an extra width-dependent fuel requirement from a recursively evaluated XOR helper.

The MAJ/UMA boundary is an arithmetic word, not a circuit execution hidden in a source function.
`geAdderCarry(k,x,y)` is the carry out of the low `k` bits. After MAJ the accumulator holds
`x XOR y`, add-register bit `j` holds `carry(j+1,x,y) XOR bit(y,j+1)`, and the carry wire holds
`bit(y,0)`. The UMA row consumes that state and restores the addend and zero carry while writing
the modular sum. `ArithmeticContractChecks.middle_and_sum_small` kernel-checks every pair of
inputs at widths 1 through 4 against the existing `Gate.applyNat` and separated-adder circuits
(`arithmetic-contract-checks.log`, exit 0, clean gate). This finite diagnostic does not claim the
general coherent rows are proved; their obligations are now explicit and available to binding.

The checked transitive graph also identifies two genuinely unused definitions, `mulInPlaceConst`
and `holdCtrl`. Emission reports their omission and verifies that every retained root and callee
resolves in the retained gadget table. The shared source definitions themselves remain intact.

The round-trip check additionally caught an emitter bug: `logicalLines` removes indentation,
and the old exact-error branch returned those lines directly. The `.qppm` reader consequently
dropped semantic rows at the next parse. Emission now restores the spec-body indentation before
rendering, and still requires exact render/parse fixpoint equality before writing.
