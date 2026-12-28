# How a compiler is specified and proved

This document gives the design rules and the proof techniques for a compiler between two languages of this
repository. The examples come from the direct compilers of this folder, which translate a circuit program
(`Circ`) into Pauli rotations and then into a program of Pauli-product measurements (PPM). Their rules are in
[COMPILATION_RULES.md](COMPILATION_RULES.md), an output is in [SHOR_PPM_PROGRAM.md](SHOR_PPM_PROGRAM.md), and
the generic definitions are in [Contract](../Contract/README.md).

## 1. Design rules

### 1.1 Compile syntax tree to syntax tree

A compiler between parametric languages keeps the parameters and the loops. The parameters are replaced by
numbers in the elaborator of the target, after the compiler. A compiler that evaluates them first produces one
flat program for each choice of the parameters, and the size of that program grows with them.

`Circ.toPPMSym` keeps the structure of the source. `toPPMSym_elab` proves that elaborating its output gives
the same program as the ground compiler `Circ.toPPM?`. Every theorem about the ground compiler therefore holds
for the parametric one. The generic form of this statement is `ParametricSquare`.

### 1.2 Operations on values happen at elaboration

*Any operation in your target that inspects a value must happen at elaboration*, never in the parametric
program. Examples are comparing, sorting and removing duplicates. Two symbolic indices have no order until the
parameters have values.

The gate dictionary sorts the factors of a Pauli product by qubit index (`mk2`, `sort3`). The leaves of a
parametric program (`PPMSym`) are therefore whole gates, not rotations, and the sorting happens in
`PPMSym.elab`. `RotSym.eval` in [CoherentPPM/Compiler.lean](CoherentPPM/Compiler.lean) sorts an axis at the
same moment, and [CoherentPPM/Events.lean](CoherentPPM/Events.lean) allocates ancillas and classical slots
after it.

### 1.3 Soundness is an implication from success

The statement is: if the compiler returns a program, that program is correct. A refusal is not an error.

```lean
def SqAt (env : VarEnv) (aenv : ArrEnv) (off : Nat) (c : Circ) : Prop :=
  ∀ p, Circ.toPPMSym c = some p →
    Circ.rots? env aenv off c = some (PPMSym.rots env aenv off p)
```

An equation between the two `Option` values is false in general. For an empty loop whose body does not
compile, `Circ.rots?` returns `some []`, because it never reads the body, and `Circ.toPPMSym` returns `none`.
The equation (`CompilesTo`) is right only when both sides refuse the same programs. The implication is
`CompilesSoundly`, and `compilesSoundly_not_compilesTo` proves that it is weaker.

### 1.4 Look for the cases where both sides are `none`

An equation between `Option` values says nothing where both sides are `none`. For each such theorem, list the
constructors where this happens and check that the program of interest does not contain them. `Circ.rots?`
refuses `ctrl` and `prim`, and `shorProgram` contains both, so the theorems about `Circ.rots?` apply to its
modular multiplier (`shorArith`) and not to the whole program.

### 1.5 Do not define the reference beside the theorem

A theorem that compares the output of a compiler with an object defined in the same file is weaker than it
looks. A new name for the output is normal. A new name on the reference side needs a second theorem that
identifies it with the object the reader has in mind. For example, `bandedIQFT` is defined in
[DictionaryLeg.lean](DictionaryLeg.lean), and no theorem identifies it with `QFTinv`.

### 1.6 Separate namespaces

Two modules that state their rules in the same namespace can use the same name twice, and then no file can
import both. The modules with rules therefore have their own namespaces, for example
`FormalRV.Descent.CtrlElim`, `FormalRV.Descent.CallInv` and `FormalRV.Descent.Prims`. Building each module
alone does not show such a clash. One file that imports all of them does.

## 2. Proof techniques

**One lemma for each rule.** Each translation rule has a lemma that assumes the statement for the parts of the
program and proves it for the whole.

```lean
theorem S_Seq (ha : SoundAt env aenv off a) (hb : SoundAt env aenv off b) :
    SoundAt env aenv off (a ⨾ b)
```

The final theorem (`soundAt`, `sqAt`) is an induction with one lemma for each constructor. The refused
constructors have lemmas too (`S_H`, `S_Prim`, `P_Ctrl`), so the limit of the compiler is part of the proof.
The generic form is `CompilerRules`, with the induction in `CompilerRules.sound`.

**A resource count computed from the source.** A compiler that emits nothing satisfies every rule on
well-formedness and on the addition of costs. It fails a statement whose right side is computed from the
source. For the direct compiler this is `toPPM?_magicT`: the number of T states of the output is the T count
of the source gates. The generic form is `Anchored`, and `erasing_compiler_is_not_anchored` proves the remark
about the empty output.

**Approximation by a sum over the factors.** When a compiler replaces gates by approximations, `prod_dist_le`
lifts the errors of the single gates to the circuit. If all factors have operator norm at most 1, then

```
‖U₁·…·Uₖ − V₁·…·Vₖ‖ ≤ ‖U₁ − V₁‖ + … + ‖Uₖ − Vₖ‖
```

[LadderProd.lean](LadderProd.lean) applies it to the inverse-QFT ladder: it writes the matrix of the circuit
as a product (`uc_eval_compileLadder_prod`), bounds the norm of each factor, and bounds the error of each
dropped rotation (`compileLadder_drop_error_le`).

**A dictionary between two conventions for the bits.** `uc_eval` numbers basis states with wire 0 as the most
significant bit. The rotation language uses wire 0 as the least significant bit. The same gate has two
different matrices, related by the bit-reversal permutation `revPerm`:

```
uc_eval (controlled_Rz q t lam) = revPerm n * cphaseLSB n q t lam * revPerm n
```

This is `controlled_Rz_dictionary`. `dictionary_needs_conjugation` gives a case at `n = 3` where the two
matrices differ, so the permutation cannot be left out. `revPerm` is its own inverse, so the relation passes
through products.

## 3. Order of work

1. Give the target language loops and symbolic parameters (1.1), and keep comparisons out of it (1.2).
2. Compare the compiler with a reference on several parameter values by `#guard` before any proof, as
   [Parametric.lean](Parametric.lean) does for four. Include an empty loop and a loop body that does not
   compile.
3. State soundness (1.3) and prove one lemma for each rule.
4. Prove one resource count computed from the source.
5. Check the `none` cases (1.4) and the reference side of each main theorem (1.5).
6. For an approximate compiler, prove the bound for the circuit and not only for one gate.
7. Run `#verify_clean` on each theorem. It fails when a proof uses `sorry` or an axiom that is not allowed.
   `#print axioms` only prints a message.

## Limits

The compiled inverse-QFT ladder is proved to be Clifford+T for a cutoff `c ≤ 2` (`compileLadder_isCliffordT`).
One ladder with cutoff `c` has an error of at most `2π/2^c` (`compileLadder_error_le_tail`). Over the `n`
ladders of an `n`-qubit inverse QFT these bounds add up to `n · 2π/2^c`, which is below the trivial bound 2
only for `c > log₂(πn)`. A useful error therefore needs a larger cutoff than 2. The additional rotations are
not Clifford+T gates, so a compiler to Clifford+T has to synthesize them. The direct compilers do not, the
passes in [Passes](Passes/README.md) do.
