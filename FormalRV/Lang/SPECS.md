# EXERCISE SPECIFICATIONS — written to `SPEC_NORM.md`

Format and priority: **`W` → `S` → `A` → `R` → `N`**, every line present, `none` a legitimate value,
**a missing line is a defect**. All obligations ∀-parametric. See `SPEC_NORM.md` for the rules.

`W` well-formedness · `S` semantic action · `A` ancilla cleanliness · `R` resource · `N` non-vacuity

---

## PART I — CONSTRUCTOR EXERCISES (cover all 18 `Circ` constructors)

### A1. `skip` — the empty circuit
**W.** none.
**S.** acts as the identity on every state, at every `dim`.
**A.** none borrowed.
**R.** count: 0 all types | depth: 0 | space: 0.
**N.** moves: nothing — this is the one spec whose content is that it is vacuous, so it is paired with
A2's `seq` unit laws, which is where it earns its place | false at: never (it is a definition).
**Paper.** internal.

### A2. `seq` — composition
**W.** both operands lower.
**S.** `U(a ⨾ b) = U(b) ∘ U(a)`. Unit laws: `skip ⨾ a = a = a ⨾ skip` **semantically**, ⚠ *not*
syntactically — `Circ` has no smart constructor, so the syntactic equation is FALSE.
**A.** clean if both are.
**R.** count: `cost a + cost b` | depth: `≤ depth a + depth b`, equality iff supports meet | space: union.
**N.** moves: `X q ⨾ X q` is the identity while `X q` is not — so composition has content | false at:
the syntactic unit law, which is refutable by `noConfusion`.
**Paper.** internal.

### A3. `X`, `CX`, `CCX` — the reversible leaves
**W.** `CX a b` needs `a ≠ b`. `CCX a b c` needs `a`,`b`,`c` pairwise distinct. ⚠ **Load-bearing**:
`CX q q` is *not* reversible — it resets the wire instead of self-inverting, which also falsifies
`Circ.reverseOk`.
**S.** `X q : |x⟩ ↦ |x ⊕ e_q⟩`. `CX a b : |x⟩ ↦ |x ⊕ x_a·e_b⟩`. `CCX a b c : |x⟩ ↦ |x ⊕ (x_a ∧ x_b)·e_c⟩`.
∀ abstract indices.
**A.** none borrowed.
**R.** count: `X`,`CX` 1 Clifford; `CCX` 1 Toffoli | depth: 1 each | space: 1, 2, 3 wires.
**N.** moves: `|0⟩ ↦ |1⟩` under `X` | false at: `a = b` in `CX`, where the claimed permutation is not
the realised one.
**Paper.** internal.

### B1. `hLayer base n` — a layer of Hadamards, one per wire  ★ the owner's worked example
**W.** the band fits: `base + n ≤ dim`. ⚠ Unstatable inside `Circ`; carried as a hypothesis.
**S.** from `|0…0⟩` on `[base, base+n)`: output `= 2^(−n/2) · Σ_{x∈{0,1}^n} |x⟩`. ∀ n, ∀ base.
General: `H^⊗n |x⟩ = 2^(−n/2) Σ_y (−1)^(x·y) |y⟩`.
**A.** none borrowed.
**R.** count: exactly `n` Hadamard, 0 others | depth: **1**, because the wires `base+i` are pairwise
disjoint — the disjointness *is* the obligation | space: `n` qubits, no reuse.
**N.** moves: `|0…0⟩` to a state of support `2^n` | false at: `n = 0`, where the gadget elaborates to
`skip` and the claim degenerates.
**Paper.** `main.tex:485` — *"The two exponent registers are initialized to uniform superpositions."*

### B2. `Rz` and the phase ladder
**W.** target wire `< dim`.
**S.** `Rz θ q : |x⟩ ↦ e^(i θ x_q)|x⟩`. A ladder of `n` `Rz` on one target applies the **product** of its
phases.
**A.** none borrowed.
**R.** count: `n` rotations | depth: `n` — same wire, so **no** parallelism (the deliberate contrast to
B1) | space: 1 wire.
**N.** moves: `|1⟩ ↦ e^(iθ)|1⟩`, so it is not the identity for `θ ∉ 2πℤ` | false at: `θ = 0`.
**Paper.** `main.tex:530` — the QFT's classically-controlled phase shifts.
⚠ `Rz` is erased by `Circ.denote` and invisible to `writeWires`. This spec is **unstatable** on the
legacy rails — a large part of why the canonical path exists.

### C1. `measure` + `cif` — measurement-based uncomputation
**W.** ancilla wire disjoint from the data band; the correction targets the ancilla, not the data.
**S.** the gadget acts as `1_data ⊗ |0⟩⟨0|_a` — the data register is unchanged.
⚠ **FALSE for the repo primitive `Circ.mz`**: its two live branches are `|0⟩⟨0|ψ` and `|1⟩⟨1|ψ`, i.e. it
**measures the data**. This spec is for the paper-faithful gadget (X-basis measure + phase fixup).
**A.** ★ **the ancilla is returned to `|0⟩`** — unconditionally, and provable at the pure-state level
with no density machinery.
**R.** count: 1 measurement + 1 conditional Clifford | depth: measurement depth 1 | space: 1 ancilla,
**reused**. ★ The R-spec must show the uncompute is *cheaper* than running the computation backwards, or
the gadget has no reason to exist.
**N.** moves: a dirty ancilla to `|0⟩` | false at: `Circ.mz`, which fails `S` (a real counterexample,
not a hypothetical).
**Paper.** `main.tex:595` — measurement-based uncomputation.

### D1. `ctrl`
**W.** `c ∉ support(U)`. ⚠ And for `ctrl` over a **loop**: the control index must avoid the loop binder,
because `instantiate` evaluates the control in the *extended* environment.
**S.** `ctrl c U = |0⟩⟨0|_c ⊗ I + |1⟩⟨1|_c ⊗ U`.
**A.** clean if `U` is.
**R.** count: **strictly greater than `U`'s** — controlling a `CX` yields a `CCX`, so control has a real
price and the R-spec must exhibit it | depth: `≥ depth U` | space: `+1` wire.
**N.** moves: with `c = |1⟩` it acts as `U`; with `c = |0⟩` it does not | false at: `c ∈ support(U)`,
e.g. `ctrl q (X q)`.
**Paper.** internal.

### D2. `embed` and `ite`
**W.** `embed`: shifted band fits `dim`. `ite`: predicate closed under the environment.
**S.** `embed o b` acts as `b` with every wire shifted by `o`; `embed o₁ (embed o₂ b) = embed (o₁+o₂) b`.
`ite p a b` resolves **at elaboration** — the predicate never reaches the circuit.
⚠ **The classical-index convention must be stated**: rails disagree today on whether `embed` shifts a
`cif`'s classical index. One path ⇒ one convention; name it here.
**A.** clean if the body is.
**R.** `cost (embed o b) = cost b` (placement is free) | `cost (ite p a b)` = cost of the **taken** branch.
**N.** moves: `embed 5 (X 0)` touches wire 5, not 0 | false at: an offset that pushes the band past `dim`.
**Paper.** internal.

### E1. `forRange`, `forRangeH`, `forRangeDown` — and a design decision
**W.** bound is a *bound* variable actually in scope. ⚠ An unbound name evaluates to `0`, so a typo makes
a zero-trip loop that elaborates to `skip` — a successful elaboration of nothing.
**S.** each loop elaborates to the composition of its bodies over the index range, ∀ trip count, at an
abstract body. ★ **THE DESIGN QUESTION: do `forRange` and `forRangeH` have the SAME unitary?** They
differ only in `seq` association and composition is associative — **prove or refute**. If they agree, the
language needs **one** loop constructor, not three.
**A.** clean if the body is, and if bodies do not alias each other's ancillas across trips.
**R.** count: `Σ_{k<n} cost(b[k])`, `= n · cost b` when body cost is index-independent | depth:
`= depth b` if the bodies' supports are **pairwise disjoint** (the B1 case); `= n · depth b` if they
share a wire (the I1 case). ★ **All parallelism lives in this one spec.** | space: union over trips —
`n ·` width only if no reuse.
**N.** moves: one trip is not `skip` | false at: `n = 0`; and `forRange ≠ forRangeH` structurally
(`unrollAsc_ne_unrollHead`), which is what makes the `S` question non-trivial.
**Paper.** internal.

### F1. `call` — the abstraction mechanism
**W.** ★ **THREE conditions, not one**: (i) capture-freedom — no argument mentions a binder of the
callee body; (ii) **arity** — `zip` truncates, and the missing formal is then *dynamically scoped*
against the caller; (iii) call resolution — an unknown name elaborates to **itself**, silently.
`Circ.callsWellFormed` computes (ii) and `instantiate` never consults it.
**S.** `elab (call f args) = elab ((body f)[params ↦ args])`.
**A.** clean if the callee is.
**R.** `cost (call f args) = cost ((body f)[args])`.
**N.** moves: a call is not `skip` | false at: a 1-arg call to a 2-param gadget, which silently binds the
missing formal from the caller's environment.
**Paper.** internal.

### F2. `inv` — inversion
**W.** body is in the reversible fragment.
**S.** `inv g ⨾ g` acts as the identity, for abstract reversible `g`. ⚠ The two copies elaborate at fuel
`m` and `m+1`; use fuel saturation or state why it does not apply.
**A.** clean if `g` is.
**R.** ★ **`cost (inv g) = cost g`** — reversal preserves gate counts. `costN?_reverse` **does not
exist**, and its absence is why the shipped G25 program has *no parametric cost at all*.
**N.** moves: `g` alone is not the identity | false at: `CX q q`, which is not self-inverse.
**Paper.** internal.

### F3. `prim` — named primitive  ⚠ EXPECTED PATH GAP
**W.** name resolves in a primitive dictionary.
**S.** `prim` denotes its named unitary. ⚠ `toBaseCom` **refuses** `prim`, so the canonical path cannot
express this today. **This is a PATH GAP to be merged in** (a primitive dictionary on the canonical
lowering) — never a second rail.
**A.** per primitive.
**R.** per primitive.
**N.** false at: an unknown primitive name.
**Paper.** internal.

### G1. Nested shape — a miniature of the real gadget
Outer `forRange` over `m`, inner `forRange` over `k`, body a `call` that borrows and returns an ancilla,
all under an `embed`.
**W.** F1's three conditions for the inner call; E1's binder condition for both loops; the ancilla wire
disjoint from every band the loops touch.
**S.** the nested elaboration is the double composition; the gadget is correct given the inner one is.
**A.** ★ the ancilla is clean after **every** trip, hence at the end — an induction over both loops.
**R.** count: `outer · inner · cost(body)` | depth: per E1 | space: ★ **the ancilla is REUSED across
trips, so qubit count is NOT multiplied by the trip count**. This is the GE2021 recycling claim in
miniature, and it needs a **cardinality/`Nodup`** rule that the repo does not have.
**N.** moves: the composite is not `skip` | false at: an ancilla that aliases the data band, where `A`
fails while `S` still appears to hold — the exact defect no value proof detects.
**Paper.** internal (mirrors `main.tex:696`'s windowed multiply-add shape).

---

## PART II — VANILLA SHOR GADGETS (textbook specs; the proof is the only variable)

### H1. `QFT_n` / `IQFT_n`
**W.** band fits; `n ≥ 1`.
**S.** `QFT_n : |x⟩ ↦ 2^(−n/2) Σ_{y<2^n} e^(2πi·xy/2^n) |y⟩`; `IQFT_n ∘ QFT_n = id`.
⚠ **STATE THE BIT REVERSAL EXPLICITLY** — `Circ` has no swap constructor, so the gadget realises the
transform *up to bit reversal*; a spec omitting it is FALSE.
**A.** none borrowed.
**R.** count: `n` H + `n(n−1)/2` controlled phase rotations | depth: `O(n)` under the standard schedule |
space: `n`, no reuse.
**N.** moves: `|0…0⟩ ↦` uniform (so `QFT` ⊇ B1 at `x=0`) | false at: omitting bit reversal, which is
refutable at `n = 2`.
**Paper.** `main.tex:533` — the analysis assumes an **ideal** QFT.

### I1. Ripple-carry adder (Cuccaro)
**W.** the two operand bands and the carry ancilla are pairwise disjoint; equal widths.
**S.** `|a⟩|b⟩ ↦ |a⟩|a + b mod 2^n⟩`, ∀ n ∀ a ∀ b.
**A.** the carry ancilla returns to `|0⟩`.
**R.** count: `2n` Toffoli | depth: `O(n)` — ★ the carry chain is inherently sequential, so the
disjointness argument that gives B1 depth 1 must **fail** here, and the proof must show why | space:
`2n + O(1)`.
**N.** moves: `a=1,b=0 ↦ b=1` | false at: overlapping operand bands.
**Paper.** `main.tex:519` — Cuccaro adder, `2n` Toffoli.

### J1. Controlled modular multiplication
**W.** `gcd(a, N) = 1`; `a < N`; workspace disjoint from both registers.
**S.** `|c⟩|x⟩ ↦ |c⟩|x · a^c mod N⟩`.
**A.** the workspace register is returned to `|0⟩` (it holds the partial product mid-gadget).
**R.** count: `O(n)` modular additions ⇒ `O(n²)` Toffoli | depth: `O(n²)` | space: `2n + O(1)`.
**N.** moves: `c=1, x=1 ↦ a` | false at: `gcd(a,N) ≠ 1`, where the map is not invertible.
**Paper.** `main.tex:511` — controlled scaled additions, register swap.

### K1. Modular exponentiation
**W.** `gcd(g, N) = 1`; exponent register width `n_e`; accumulator initialised to `1`.
**S.** `|e⟩|1⟩ ↦ |e⟩|g^e mod N⟩`, ∀ e.
**A.** all workspace clean; ★ and the **coherence** obligation — `S` must hold *simultaneously* for every
`e` in superposition, which follows from linearity **only if** the stage is measurement-free, or else
through the measured channel.
**R.** count: `n_e` controlled multiplications ⇒ `O(n_e·n²)` Toffoli | depth: `O(n_e·n²)` | space:
★ **is the exponent register recycled?** — the GE2021 question in miniature.
**N.** moves: `e=1 ↦ g` | false at: `gcd(g,N) ≠ 1`.
**Paper.** `main.tex:507-508` — iterative controlled modular multiplication.

---

## ACCEPTANCE
An exercise passes only when: `W`,`S`,`A`,`R`,`N` all proved or explicitly `none`; ∀-parametric; **no
legacy rail used** (`denote`, `applyNat`, `dSem`, `runAt`, `toEGate`, `toGate`, `toBaseCom!`, `nd_eval`,
`flatC`, `denoteU`). Anything the path cannot express is a **PATH GAP** to be merged in — never a rail.
