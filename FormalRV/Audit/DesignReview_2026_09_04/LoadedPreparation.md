# GE2021 source preparation bridge

`HoareLoadedPreparation.lean` connects the actual first four statements of the
requested draft program with the family used by `HoareLoadedNormalization` and
`HoareLoadedPassError`:

1. `cosetPrepFromZero` at `pBase`, residue offset 1;
2. `cosetPrepFromZero` at `wBase`, residue offset 0;
3. Hadamards on the complete physical exponent band;
4. `X(ctrl)`.

The output keeps both independent finite coset seeds and every exponent word.
Its basis assignments are the existing `twoCosetBasis` with source residue 1,
target residue 0, and background `update (fun _ => false) ctrl true`. The common
amplitude is exactly `(1/2^cm)*(sqrt(2)/2)^expBits`.

The missing shared-proof capability was preparation over an already populated
background. The old `cosetGate_term` fixes its input to `bandAssign`, which zeroes
every spectator wire. That is sufficient for the first preparation and cannot by
itself preserve the first coset while the second preparation executes. The new
background helper quotes the existing `mipAct_spec`, `acGateAll_spec`, and
`cosetGate_off`; it imposes zero only on the register being prepared and its shared
scratch bands. The existing arbitrary-background Hadamard theorem supplies the
coherent sum. No basis-density equality is used to infer relative phases.

The file names products of existing unitary matrices and existing commands; these
are not a new interpreter. The source prefix has explicit shape/position pins,
and its lowering uses the existing parsed gadget lowerings. Call expressions are
evaluated in the caller environment through the existing elaboration rule.

The general preparation theorem states numeric layout, inverse, and capacity
conditions explicitly. The separate checked source-precondition decoder now
supplies all of them from the actual complete top row. Neither endpoint assumes
a whole-prefix output vector, normalization, probability distribution, or
correctness of the later arithmetic.

The six generic preparation helpers have passed a direct check against built
shared-semantic imports (`coset-background-scratch4.log`, exit 0). These include
the arbitrary-background arithmetic, command conjugation, coherent coset vector,
unwrapped coset vector, exponent/control action, and exact scalar coefficient.
The disposable scratch copied the existing `iqr_writeBits_eq_bandOverW` proof
verbatim solely to avoid its temporarily unavailable audit import; it was deleted
after the proof fixes were integrated. The canonical owner imports that existing
bridge and does not duplicate it.

`sourcePrelude` selects the actual first three statements and accepts an explicit
continuation. Its lowering theorem consumes the continuation's actual lowering at
fuel `F + 20`, then proves the complete prefix at `F + 23`. This lets the later
arithmetic stage compose with preparation without duplicating those parsed-call
proofs. `source_prefix_lower` specializes it to the source control `X`.

The complete owner now passes all 18 clean gates, including the final parsed
preparation endpoint and its continuation: `loaded-preparation-final.log`,
direct Lean exit 0. Root ordinary integration also passed all 18 gates (24-second
leaf build, confirmed 2026-09-06). The earlier diagnostic
logs are retained: a rewrite initially expanded the entire parsed gadget, and
two retries stopped at shared imports being rebuilt. The final lowering keeps
the body opaque with `rewrite`, proves caller argument equalities separately,
normalizes its gadget environment once, then applies the existing lowerings.
The complete profiled retry took about 40 seconds. Temporary scratch sources
were deleted; the existing generic writer bridge has a single public owner.

The follow-up `HoarePreparationRequires.lean` is checked separately. Its
endpoint reads the actual `draftTop.requires`, with scalar caller/context
agreement and a physical dimension pin. It derives the modular inverse, capacity,
and all layout conditions, constructs `PrefixParameters`, and applies the exact
prefix theorem. Thus those conditions are discharged from source,
not supplied as detached semantic assumptions. It reuses `BasisRail`'s comparison
eliminators and the focused `HoareSourceLayoutValue` evaluator owner extracted by
the table-proof agent. All four gates passed on its first direct check:
`preparation-requires-first.log`, exit 0. Its ordinary integration passed in the
3,878-job source batch, including all four gates.
The physical `dim` pin is separate from ordinary caller values, matching the
existing context constructor and avoiding a redundant caller parameter.

Import-design finding: `QParamSpec/QParamCompose.lean` imports the concrete
`Examples/Grover/GadgetSpec.lean` demonstration, while shared audit binding and
basis modules import the composition interface. Consequently, an ordinary GE
semantic leaf build can require unrelated example proofs and temporarily block
on `Grover/Diffusion.olean`. Keep the generic composition interface and its
example demonstrations in separate modules in a later coordinated extraction.
No shared import refactor was attempted during the active build. The focused
layout-value extraction above avoids adding another such dependency in this work.
