# How to verify a compiler in this repo

Written from one complete arc — the vanilla-Shor `Circ → PPM` compiler, 12 modules, 411
`#verify_clean` gates — and deliberately weighted toward **what went wrong**, because the failures
generalise better than the successes.

Companion to [`COMPILATION_RULES.md`](COMPILATION_RULES.md) (the rules) and
[`SHOR_PPM_PROGRAM.md`](SHOR_PPM_PROGRAM.md) (the output). The reusable Lean vocabulary lives in
[`FormalRV/Contract/`](../Contract/).

---

## Part 1 — Six mistakes, and what each one costs

These are all real; each was caught, and each would have shipped as a plausible-looking theorem.

### 1.1 Instantiate-then-compile is backwards

The first compiler took a concrete environment and evaluated every `GExpr` to a `Nat`, so its
output was one flat program per parameter tuple. That *looks* fine at `bits = 2` and is useless:
at RSA scale the ground program is ~10¹³ statements. The parametric program is **209 lines at every
`n`**.

> **Rule.** A compiler between parametric languages maps *AST to AST*. Parameters are consumed by
> the **elaborator**, not by the compiler. If your target has no loops, you have built a program
> printer, not a compiler.

The fix costs almost nothing once you see it: `Circ.toPPMSym` is structure-preserving, and
`toPPMSym_elab` proves instantiating it *equals* the ground compiler — so the parametric route
inherits every semantic theorem already proved about the ground route, with no new semantics.

### 1.2 Symbolic indices cannot be compared

The first `PPMSym` made each **rotation** a leaf. All four validation `#guard`s failed. Cause:
`mk2` and `sort3` sort Pauli factors by the *evaluated* qubit index, and with symbolic indices you
cannot decide `a < b`.

The fix was to make the leaves **gates**, not rotations — which is exactly what "compile gates to
PPM, leave the structure alone" means. Sorting then happens at elaboration, where indices are `Nat`.

> **Rule.** Any operation in your target that inspects a *value* (comparison, sorting, dedup) must
> happen at elaboration, never in the parametric layer. Push such leaves up until they are opaque.

### 1.3 The commuting square is one-directional, and the biconditional is false

Natural statement: *parametric compilation, instantiated, equals ground compilation.* It is **false**.
An empty loop whose body does not compile has `rots? = some []` (the fold never consults the body)
but `toPPMSym = none` (the `map` propagates the failure).

Correct primitive:

```lean
def SqAt env aenv off c : Prop :=
  ∀ p, Circ.toPPMSym c = some p → Circ.rots? env aenv off c = some (PPMSym.rots env aenv off p)
```

*If* the compiler produces output, the output is correct. Failure to compile is not a soundness
violation.

> **Rule.** State compiler soundness as an implication from success, not as an equation between
> `Option`s — unless you have checked the empty-container case.

Found by a `#guard`, not by reasoning.

### 1.4 A theorem can be `none = none` at most of its cases

`PushEmbed`'s Gate-level flagship is an `Option` equation that reads `none = none.map _` at **eight**
of the source language's constructors. Since `shorProgramExpanded.toGate? = none` (three `prim`s and
a `ctrl` over Toffolis), the theorem **carries no content on the frozen program at all** — while
looking like a correctness result about it.

> **Rule.** For every `Option`-valued obligation, count the constructors at which both sides are
> `none`. Then check whether your *actual target program* lands in that set. If it does, the theorem
> is decoration.

### 1.5 File-local stand-ins in headline statements

Three times, a headline's subject was defined in the same file: `bandedIQFT`, `approxCountdownMat`,
`countdownLSB`. Each theorem then says "a thing I just defined approximates the real object", which
is much weaker than it reads.

> **Rule.** Grep every headline for identifiers defined in the same file. A *new* name for the
> compiler's **output** is fine and often unavoidable — the output had no name before. A new name on
> the **reference** side is a stand-in and the theorem does not say what you think.

### 1.6 Namespace collisions can make a claimed pipeline unassemblable

Two modules each documented the pipeline order `expand → pushEmbed → elimCtrl`, and both declared
their rule lemmas into the bare shared namespace. Six names collided; importing both **failed
outright**. The composition each described could not be built.

> **Rule.** One sub-namespace per module, always. And actually write the file that imports all of
> them — building each in isolation proves nothing about the composite.

---

## Part 2 — Five techniques that carried the weight

### 2.1 Rule-by-rule, with local obligations

One named lemma per translation rule; each *assumes* the obligation for its subprograms.

```lean
theorem S_Seq (ha : SoundAt env aenv off a) (hb : SoundAt env aenv off b) :
    SoundAt env aenv off (a ⨾ b)
theorem S_ForRange (hb : ∀ k, SoundAt ((v, lo.eval env aenv + k) :: env) aenv off b) :
    SoundAt env aenv off (.forRange v lo hi b)
```

The assembly is then **one rule application per constructor** — all the mathematics is in the rules.
Each rule gets its own `#verify_clean`, so a broken rule fails the build on its own line, and the
obligations stay small enough to audit individually.

Put the out-of-fragment constructors in too (`S_H`, `S_Rz`, `S_Prim`, …), each proving `none = none`.
That makes the **fragment boundary a theorem** rather than a docstring remark — and it is what makes
mistake 1.4 visible instead of hidden.

### 2.2 The resource anchor kills erasing compilers

```lean
theorem toPPM?_magicT … : Resource.countMagicT P = Gate.tcount g
```

The trivial compiler `leafBlock := fun _ => .skip` satisfies **every** well-formedness law, every
count-composition law, and every structural invariant — both sides are 0. It cannot satisfy this,
because the right-hand side is computed from the *source*.

> **Rule.** Ship at least one obligation whose right-hand side is computed from the source. Without
> it, "well-typed + counted" is satisfied by a compiler that emits nothing. The repo has shipped that
> exact shape before: `StimDriver.compilePPM` discards the Pauli product and emits an idle memory
> experiment, with a true closed-form count theorem about it.

### 2.3 Approximate compilation = telescoping over a product

The general lemma, proved once, reusable for any gate-replacement compiler:

```lean
theorem prod_dist_le (hone) : ∀ Us Vs, Us.length = Vs.length →
    (∀ U ∈ Us, ‖U‖ ≤ 1) → (∀ V ∈ Vs, ‖V‖ ≤ 1) →
    ‖Us.prod - Vs.prod‖ ≤ ((Us.zip Vs).map (fun p => ‖p.1 - p.2‖)).sum
```

Everything else is plumbing into it: `‖uc_eval c‖ ≤ 1` from syntactic well-typedness
(`norm_uc_eval_le_one`), and the per-gate bound from the gate's diagonal form.

The pre-existing error budget in this repo was **five theorems about scalars and 2×2 matrices**.
The missing step was never the analysis — it was the composition.

> **Rule.** When a paper says "the error is the sum of the per-gate errors", the sum is the easy
> half. Find out whether anyone proved the *lift* to the circuit.

### 2.4 Cross-IR dictionaries are conjugations — measure before proving

Two IRs with different index conventions do **not** satisfy an equation. `uc_eval` encodes basis
states MSB-first (`funbool_to_nat`); the rotation IR indexes LSB-first (`Nat.testBit`). The relation
is a conjugation by bit reversal:

```lean
uc_eval (controlled_Rz q t lam) = revPerm n * cphaseLSB n q t lam * revPerm n
```

`dictionary_needs_conjugation` **proves plain equality is false** — worth shipping, because it stops
the next person re-attempting it. And conjugation is multiplicative, so it passes through products
for free.

Every step here was measured first (12 kernel-checked `by decide` examples: MSB support `{6,7}` vs
LSB support `{3,7}` at n=3, repeated at a second wire pair to rule out coincidence), then proved.

### 2.5 Look for the definitional identification before building a bridge

Joining the compiler to the repo's real inverse-QFT ladder looked like the hard part. It was `rfl`:

```lean
ladderRots n t := (List.range' (t+1) (n-(t+1))).map (fun k => ⟨k, t, k - t⟩)
```

makes `compileRot c ⟨k,t,k-t⟩` **definitionally** `SQIRPort.controlled_Rz k t (-(π/2^(k-t)))`.
Finding the right index list turned a bridge into a unification.

> **Rule.** Before building a semantic bridge between two objects, try to make them the *same term*.
> Spend an hour on the indices first; it can save the bridge entirely.

---

## Part 3 — Checklist for the next compiler

Ordered. Do not skip 1–3; they are where the design errors are.

1. **Is the target parametric?** If it has no loop constructor, stop and add one (1.1).
2. **Does any target operation compare values?** Push those leaves up until opaque (1.2).
3. **`#guard` the compiler against a reference on ≥3 parameter tuples** *before writing a proof*.
   Include an empty-loop case and a non-compiling-body case (1.3).
4. State soundness as **implication from success**, over an `Option`, with the out-of-fragment
   constructors as explicit rules.
5. **One lemma per rule**, each assuming its subprograms' obligation; assembly is one line per
   constructor (2.1).
6. **Ship a source anchor** — an obligation whose RHS is computed from the source (2.2).
7. Count the `none = none` constructors and check where your real program lands (1.4).
8. Grep headlines for same-file identifiers on the reference side (1.5).
9. One sub-namespace per module; build the file that imports them all (1.6).
10. If the compilation is approximate: prove the **telescoping lift**, not just the per-gate bound (2.3).
11. If two IRs meet: **measure the relation numerically** before stating it; expect a conjugation,
    and prove that plain equality fails (2.4).
12. Gate every theorem. `#print axioms` is an *info* message — a `sorry` walks straight past it.

---

## Part 4 — Two constraints this domain imposes

**Exactness and accuracy pull against each other.** `compileLadder_isCliffordT` requires cutoff
`c ≤ 2`; the layer error bound `n · 2π/2^c` beats the trivial ceiling of 2 only for
`c ≳ log₂ n + 2`. At `n = 4096` that is `c ≥ 14`. So the banded object that is *exactly* Clifford+T
is **not** the one with a useful error bound at Shor scale. Closing that needs rotation synthesis for
the `3 ≤ m < c` band — the `RAngle` gap, now with a precise budget attached.

**Only three phase rotations are exactly Clifford+T** (`R₁ = Z`, `R₂ = S`, `R₃ = T`). Everything
below is irrational-angle. This repo deliberately refuses to axiomatise Solovay–Kitaev and instead
drops sub-cutoff rotations with a *derived* error — which is why the error argument exists at all,
and why it has an `n`-fold constant.
