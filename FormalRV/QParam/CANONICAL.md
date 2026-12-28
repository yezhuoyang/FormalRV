# The canonical path from a program to its meaning

A `.prog` program is a parametric circuit, a term of the Lean type `Circ`. Its meaning is computed in three
steps: elaboration removes parameters, loops and calls, lowering translates the result to the target language
`BaseCom`, and the target's semantics gives a channel, a matrix or a relation. This document describes the
three steps, the theorems that connect them, and how a proof about a program uses them. [NORM.md](NORM.md)
states the rule that this path is the only one. The language itself is described in
[GRAMMAR.md](../QParamSpec/QParam/GRAMMAR.md).

```
Circ (parametric)
  |  elabAt = Circ.instantiate        FormalRV/QParam/Elab.lean
Circ (ground)
  |  Circ.toBaseCom                   FormalRV/Shor/Program/GateLangLower.lean
BaseCom dim
  |  c_eval, or comUnitary then uc_eval, or nd_eval
channel, matrix, or relation on states
```

A statement about a program has two layers. Layer 1 is an equation between circuits: it mentions no state and
no register size `dim`. Layer 2 is a statement about the target term: it mentions no `Circ`. The lowering
connects them.

## Step 1: elaboration

`elabAt genv aenv fuel env c` evaluates the parameters of `c` in `env`, unrolls loops, chooses the branch of
every `ite` and replaces every call by the body of the gadget in `genv`. It equals `Circ.instantiate`
(`elabAt_eq_instantiate`). There is one rule per constructor:

| Construct | Rules |
|---|---|
| gates, `measure`, `prim` | `elab_X`, `elab_CX`, `elab_CCX`, `elab_H`, `elab_Rz`, `elab_measure`, `elab_prim` |
| structure | `elab_skip`, `elab_seq`, `elab_embed`, `elab_ctrl`, `elab_cif`, `elab_ite` |
| loops | `elab_forRange`, `elab_forRangeH`, `elab_forRangeDown`, `elab_forRange_peel` |
| calls | `elab_call`, `elab_call_idM`, `elab_call_placed`, `elab_callRev`, `elab_call_unknown` |

- **Loops** become `unrollAsc`, `unrollHead` or `unrollDown`, folds with a rule for zero trips and a rule for
  one more trip. A proof over all sizes is an induction with these two rules. The ascending and the head-first
  fold are different terms (`unrollAsc_ne_unrollHead`).
- **Reversal** has no constructor of its own. An uncompute is a call with a marked name (`Circ.callRev`), and
  `elab_callRev` elaborates it to the reversed body.
- **`embed`** keeps its offset. The offset is not pushed into the gates (`elab_embed_is_not_flattened`); the
  lowering adds it.
- **An unknown gadget name** elaborates to the call itself (`elab_call_unknown`), and the lowering then
  refuses it.

The result is *ground* (`isGround`) when every index is a literal and no loop, branch or call is left.

**Fuel.** The fuel bounds the nesting depth. At fuel 0 elaboration is the identity.

| Theorem | Statement |
|---|---|
| `ground_of_elab` | a program without calls, with fuel at least `depth c`, elaborates to a ground circuit |
| `elab_saturates` | for such a program every larger fuel gives the same circuit |
| `elab_ge_of_ground` | for any program: once the result is ground, every larger fuel gives the same circuit |
| `elab_ge_of_groundAfter` | the same, from the decidable test `groundAfter genv f c` |
| `elab_callFree_is_not_fuel_stable` | without enough fuel the result depends on the fuel |

With calls no fuel can be computed from the program alone, because a gadget environment may be recursive.

## Step 2: lowering

`Circ.toBaseCom aenv dim c env off` returns `some` target term or `none`. It refuses:

- `call` and `prim`;
- a `cifPar` (a correction on a parity of records) whose body is not one of the leaves that `Circ.parBody`
  accepts;
- a `ctrl` whose body does not lower, contains a measurement, or touches the control wire.

It is not computable, because the target gates carry real angles. The gate `Rz q k` is the rotation by −π/2^k.

**Records.** `BaseCom` has no classical memory, so a record is a wire. `measure q c` measures `q` and flips
wire `c` on outcome 1, and `cif c b` runs `b` when wire `c` reads 1. The flip is an assignment only when the
record starts at `|0⟩` and is written once. The first is a condition on the input state. The second is checked
by `checkFile` in [Parser.lean](../QParamSpec/Parser.lean), which refuses a program that writes a record
twice. An `embed` offset does not shift record indices.

**Control.** A `ctrl` of a single `Rz` lowers to five gates, the standard controlled phase. Every other `ctrl`
lowers its body and applies `Com.control?`, which controls each gate of the lowered body. `c_eval_control?_eq`
(`FormalRV/QPE/ControlCompileChannel.lean`) proves that the result is the controlled channel. Because the
first arm looks at the syntax of the body, moving an `embed` across a `ctrl` can change which arm applies. The
predicate `CtrlArmStable` in [EmbedIsAMap.lean](EmbedIsAMap.lean) excludes that case. It is a hypothesis of
`embed_is_a_wire_map`, which proves that an `embed` equals the body with its wires renamed.

**When the lowering succeeds.** `FormalRV/QParamSpec/LoweringDomain.lean` has a rule `lower_*` for each
construct. `toBaseCom_isSome_of_comReady_ctrlFree` covers a whole program without `ctrl`, and
`lower_ctrl_of_fresh` a body that avoids the control wire.

**What a ground circuit depends on.** The lowering of a ground circuit does not depend on the parameter
environment (`toBaseCom_env_congr`) or on the arrays (`ground_toBaseCom_arrays`).

## Step 3: the target

| Semantics | Use | Result |
|---|---|---|
| `c_eval` | any target term | a map on density matrices |
| `uc_eval` | a measurement-free term, after `comUnitary` | a matrix |
| `nd_eval` | any target term, one measurement branch at a time | a relation between states |

`comUnitary` maps a `BaseCom` without measurement to a `BaseUCom` and refuses any other
(`comUnitary_isSome_iff`). `c_eval_pure_of_comUnitary` proves that on a pure state the channel is the matrix
action: `c_eval C (v * vᴴ) = (uc_eval u * v) * (uc_eval u * v)ᴴ`.

## Entry points

For a measurement-free program one function runs the whole path ([Unitary.lean](Unitary.lean)):

```lean
noncomputable def circUnitary? (dim : Nat) (c : Circ) (env : VarEnv := []) (off : Nat := 0)
    (genv : GadgetEnv := []) (aenv : ArrEnv := []) (fuel : Nat := depth c) : Option (BaseUCom dim)
```

`circUnitary?_sound` proves that its result is the meaning of the program, and `circUnitary?_isSome_of_source`
that it succeeds on every program of the fragment `unitaryFrag`. It returns `none` on a measurement and on a
`cif` (`circUnitary?_measure_eq_none`, `circUnitary?_cif_eq_none`).

`circCostSym?` returns the gate count as an expression in the parameters, and `circCostSym?_sound` proves that
its value equals the count of the elaborated circuit. `circDepth?` in `FormalRV/Shor/Program/Layering.lean`
computes the depth of a circuit without calls at given parameters.

For a program with measurements, or with a specification in the program file, the statement is a triple
`specTriple` over `c_eval` ([QParamSpec/README.md](../QParamSpec/README.md)).

## How to prove a gadget

The example is a layer of Hadamard gates, [Ex1_ParallelH.lean](Ex1_ParallelH.lean):

```lean
def hLayer (bv nv iv : String) : Circ :=
  .forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv)))
```

| Part | Theorem | Statement |
|---|---|---|
| Layer 1 | `elab_hLayer` | the program elaborates to `n` Hadamard gates on wires `base + k` |
| Lowering | `hLayer_lowers` | that circuit lowers to the target term `hBandCom dim base n` |
| Layer 2 | `hBandCom_makes_uniform` | the target term maps `\|0…0⟩` to the uniform superposition over the band |
| Composition | `hLayer_uniform_superposition` | the lowering and the action, about the program itself |

All four hold for every width `n`. The first hypothesis, that the loop variable differs from the parameter
`base`, is needed: with equal names the loop variable captures the parameter (`elab_hLayer_capture`). The
hypothesis `base + n ≤ dim` appears only in layer 2, because `Circ` has no register size.

Conventions that keep such a theorem meaningful:

- The lowering is stated as `= some C` with an explicit `C`. A statement of the form "if it lowers, then" is
  true of a program that does not lower.
- Fuel is written as `f + k` with `f` free, so the theorem applies inside a larger program.
- Hypotheses on a gadget environment mention only the parameters and the body of the gadgets that are called.
- `set_option autoImplicit false` turns a mistyped name into an error instead of a new variable.
- `#verify_clean NAME` fails the build when the proof uses an axiom other than `propext`, `Classical.choice`
  and `Quot.sound`.

## Facts about wires

A claim that a program touches or avoids a wire is stated on the elaborated circuit. `Circ.wires` of a call is
empty (`Circ.wires_call_is_empty`), so on the source program the claim would be true for the wrong reason.
[WiresFootprint.lean](../Shor/Program/WiresFootprint.lean) gives membership rules per construct
(`Circ.mem_wires_instantiate_forRange_iff` and the others) and their negations.

## Limits

- No theorem connects `nd_eval` with `c_eval`. A result proved with one is not a result about the other.
- `circDepth?` evaluates one parameter point and refuses an operation for which `opSupports` has no answer. A
  depth for all sizes is proved per gadget, as `hLayer_R_depth` does for the example.
- `prim`, a named unitary, has no lowering. A program that contains one has no meaning on this path.
  [SPECS_SHOR.md](SPECS_SHOR.md) describes the program for which this matters.
- `GExpr.eval` gives an unbound name the value 0. A misspelled width makes a loop with no trips, which
  elaborates without an error (`elab_hLayer_unbound_width`).
