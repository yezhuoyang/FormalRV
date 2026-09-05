# PROMPT — PROVE THE `.qppm` SPECS BY **ENCAPSULATION**

*Written 2026-09-01. Everything named here builds and is axiom-clean
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).*

---

## 0. THE GOVERNING RULE — READ THIS BEFORE ANYTHING ELSE

The owner has stated this three times; it is the architecture, not a preference:

> *"You shouldn't directly try to prove 2^143 branches. Prove **local PPM correctness**, then
> **encapsulate** the local PPM so it has no difference to a unitary gate. Then the proof is just
> the same as the proof of the `.prog` program."*

```
per gadget   :  a bounded branch count, collapsed by ONE leaf lemma   ← the ONLY place branches appear
per program  :  a unitary circuit                                     ← the sequence and fold rules
per spec     :  what Examples/<X>/Proof.lean ALREADY proves           ← unchanged
```

`10_DJ.qppm` carries 143 measurements. **No theorem in this development may reason about `2^143`.**
If a proof starts enumerating the composite, the framing is wrong — find the local unit, collapse
its branches once, give it a gate-level interface, compose.

The interface is `FormalRV/QParamSpecPPM/LoweringComposition.lean` §9:

```lean
def EncapsulatesGate {dim} (Cp : BaseCom dim) (U : BaseUCom dim) (J : DensityMat dim → DensityMat dim) : Prop :=
  LowersUpToJunk Cp (Com.embedU U) J          -- source side is a `Com.embedU`, i.e. a UNITARY
```

---

## 1. WHAT IS ALREADY BUILT — do not rebuild any of it

### `QParamSpecPPM/LoweringComposition.lean` (985 lines, 56 theorems)

| § | gives you |
|---|---|
| §1–2 | `LowersUpToJunk`, `JunkCommutesWith`, `JunkAdditive`; **`lowersUpToJunk_useq`** — the sequence rule. ⚠ its third hypothesis is about the **later source step**: `J₁` escapes from between two source steps only if the later one cannot see it. |
| §3 | `JunkLocalIn` + **`junkCommutesWith_of_junkLocalIn`** — the induction. Its one real step is `Com.meas`, which needs `JunkAdditive`. |
| §4 | `ComFresh` (extends the repo's `BaseUCom.is_fresh` to `Com` **by adding the measurement wire**); `junkCommutesWith_mixOn` — transparency from a wire count. |
| §5 | `mixOnList`, `lowersUpToJunk_useq_mixOnList` — a whole junk BAND. |
| §6 | **`lowersUpToJunk_discarded_meas`** — a PROVED leaf: `Com.meas A cskip cskip` lowers `cskip` leaving `dephaseOn A`. `dephaseOn_ne_id` is its anti-vacuity. |
| §6c | **`mixOn_not_resourceLocal_at_its_own_wire`** — why `hJ` is taken at the block's OWN writer. |
| §7 | **`resourceLocal_c_eval`** — `ResourceLocal P (c_eval Cp)` and `JunkCommutesWith (conjBy P) Cp` are the SAME equation read backwards, so §3's induction proves a compiled command **is** junk. `resourceLocal_c_eval_of_fresh` does it from a wire count. |
| §8 | **`resourceLocal_writerProj_c_eval`** — `hJ` discharged at the obligation's OWN projector (`Writer.proj`), because every writer atom is a `padBand` and `.tensor` is `*`. |
| §9 | `EncapsulatesGate`, `c_eval_embedU_seq`, **`encapsulatesGate_seq`**, **`lowersUpToJunk_foldl` / `encapsulatesGate_foldl` (THE LOOP RULE)**, `loop_of_encapsulated_is_loop_of_gates`. |
| §9d | **`encapsulatesGate_measuring_witness`** — anti-vacuity: a fragment with a real `Com.meas` inside that is exactly the gate `X_Q` plus non-identity junk. |

**Consequence: the JUNK half of every gadget is free.** The `|Y+⟩` prep, the parity ladder, the
ancilla measurement, the record write — all supported off the data band — need **no channel
identified**: their `hLower` is `rfl` (source counterpart is `cskip`) and their `hJ` is a wire count.

### `QParamPPM/LadderConjugation.lean` (411 lines, 17 theorems)

The operator foundation under `measP`, which **the tree did not have** (no two-factor Pauli
projector at general wires exists anywhere else; `QuarterRotChannel`'s are hand-built `Fin 4` and do
not lift).

- `ctrl_conj_target` — `(p₀+p₁x)·z·(p₀+p₁x) = (p₀−p₁)·z` in an **arbitrary ring**
- `cnot_conj_padZ` — `CNOT(c,t)·Z_t·CNOT(c,t) = Z_c·Z_t` at general `dim`
- `ladder2_conj_padZ`, **`ladder2_conj_proj`** — the compiled gadget measures `Z_A·Z_Q·Z_M`
- `pauliProjZZZ_idem` / `_complete` — anti-vacuity: it IS an eigenprojector
- `ctrl_conj_targetProj`, `ctrl_involutive`, `cnot_involutive`, `unladder_ladder`, `conj_comm_step`,
  `padX_conjTranspose`

⚠ `U_lad = CNOT(A,M)·CNOT(Q,M)` and `U_unl = U_lad†` — **opposite orders**, because `uc_eval` of a
`.seq` multiplies the second factor on the LEFT. My first transcription used the same order on both
sides; it typechecked and was a different circuit.

### `QParamPPM/MeasureResetCore.lean` (387 lines, 21 theorems)

`mz`'s argument, as a **support** argument (`SuppAt dim k b σ := P^k_b σ P^k_b = σ`, which *is*
`satisfiesWriter`'s shape), never a branch enumeration:

- **`cnot_conj_proj0`** — `CNOT(q,a)·P^a_0·CNOT(q,a) = Corr q a`. The rung makes the ancilla a COPY;
  that is why `measure Z q -> c` measures `q` and not the ancilla.
- **`corr_split`** — squeezing the correlated state at `a` lands at the SAME value on `q`. **The crux.**
- `corr_of_cleanAt`, `suppAt_flip` / `_kill` / `_add` / `_conj` / `_keep`, `suppAt_meas`,
  `cnot_conjTranspose`, `cnot_comm_projControl`, `c_eval_embedU_eq`, `c_eval_meas_embedU`

### `Examples/DJ/`

- **`ArtifactIsTheCompilation.lean`** — `(compilePPM djProgC).map railNorm = some djQppm.prog`, by
  `decide`, axioms `[propext]`. DJ was the ONLY example missing this pin.
- **`PPMProof.lean`** — `dj_ppmSpecSat_of_junk_fragment`: the artifact's `ppmSpecSat` from **ONE**
  compilation hypothesis plus a wire count. `J` and `hJ` are gone. Also
  `dj_compiler_band_from_requires` (the `12n+8 ≤ dim` conjunct **is** the spine's `A < dim`) and
  `dj_source_triple_at_every_admitted_point`.

---

## 2. THE ONE BLOCKER — a `c_eval` UNFOLDING DISCIPLINE

**This is your first task, and it is not mathematics.**

Every step of `mz`'s argument is proved. Chaining them into
`SuppAt dim q false (c_eval mzCom σ)` **exhausts an 800k-heartbeat budget at `whnf`**. Three
distinct causes were found and fixed and it still did not close:

1. `show` forcing `c_eval` past `uc_eval (BaseUCom.X q)` → `rotation π 0 π` — **transcendental
   whnf**. ⇒ rewrite with `c_eval_embedU_eq` / `c_eval_meas_embedU`, **never `show`**.
2. Defining an intermediate as `L σ L` when `c_eval` produces `L σ Lᴴ`: the `rfl` then has to prove
   `Lᴴ = L` by unfolding matrices. ⇒ carry `Lᴴ`, apply Hermiticity as a **rewrite**.
3. `rfl` under `set` bindings. ⇒ hoist any defeq unfolding **above every `set`**.

The failed assembly was **withdrawn, not left as a `sorry`** — `MeasureResetCore` §5 records the
hole in prose and nothing claims the composite.

### Three routes, none tried to completion

- **(a)** Finish the per-constructor rewrite lemmas so `c_eval` is *never* unfolded by defeq.
  `c_eval_embedU_eq`, `c_eval_meas_embedU`, `suppAt_meas` are the first three and are cheap.
  Add `c_eval_useq_eq` and a `Com`-shaped congruence.
- **(b)** A `Com`-level **normal form**, proved denotation-preserving once, so a gadget is one
  syntactic object rather than a four-level nest.
- **(c)** State each gadget's channel as an **explicit matrix expression** up front and never unfold
  at all — the shape `ladder2_conj_proj` already uses.

**Budget this before `quarterRot`, which is ~4× the size of `mz`.** The same wall will arrive there
with far more terms behind it.

---

## 3. THE TASK LIST, IN ORDER

1. **Fix the unfolding discipline** (§2). Deliverable: `mz_lands_in_zero` — the composite
   `SuppAt dim q false (c_eval (mzCom dim q a c) σ)` under `SuppAt a false σ`, `SuppAt c false σ`.
2. **Close `mz`'s `ppmSpecSat`.** Its `ensures` is `{{ |0⟩_q[q0] }}` — the WRITER arm, which is
   literally `SuppAt`. ⚠ The cleanliness hypotheses are supplied by the spec language: an `assumes`
   **pins every wire it does not name to `|0⟩`**. Check that before assuming it.
   ⚠ Also prove non-vacuity: an out-of-range `measAnc` makes the channel ZERO and the writer arm
   holds for nothing (`WriterArmVacuity`).
3. **The `quarterRot` leaf**: `EncapsulatesGate (compiled quarterRot) S J`. Inputs already on disk —
   `PPM/Proofs/PPMSyntaxPins.lean` pins the compiled shape (`quarterRotZSym_alloc`,
   `quarterRotZCirc`), `LadderConjugation.ladder2_conj_proj` gives the joint measurement,
   `QuarterRotGeneral` gives the four branches at VECTOR level. Owed: the `X_A`-axis measurement,
   the `|Y+⟩` prep as an INVARIANT (`Y_A = +1`, not a vector — that is what lifts off `dim = 2`),
   `cond_on_record`, and the lift to `c_eval`.
4. **Chain three quarterRots into `H`**, then `encapsulatesGate_foldl` for `10_DJ`'s
   `for 0 ≤ i < n`, then `dj_ppmSpecSat_of_junk_fragment`.

---

## 4. TRAPS — all paid for once already

- **Grep `FormalRV/Core/` before proving any 2×2 matrix fact.** `proj0_mul_proj0`,
  `proj1_mul_proj1`, `proj0_mul_proj1`, `proj1_mul_proj0` all exist in
  `Core/UnitarySem/MatrixFoundations.lean`; `BaseUCom.proj_conjTranspose` in `Core/UComUnitary.lean`
  §2b; `pad_u_comm_uc_eval_of_fresh` in `QPE/ControlledGates.lean`;
  `pad_u_pad_ctrl_disjoint_comm`, `pad_u_disjoint_comm`, `pad_u_{add,smul,neg,sub,zero,id,
  mul_pad_u,conjTranspose,ill_typed}` in `Core/UnitarySem/`. I re-proved four of these and had to
  delete them.
- **Noncommutative algebra**: `noncomm_ring` for associativity/distribution, `rw` for hypotheses,
  **alternating in a `calc`**. Hand-rolled `mul_assoc` chains do not survive. `module` normalises
  `e * e` to `e ^ 2`, so split on a `Bool` branch *before* calling it.
- **`pad_ctrl` is definitionally `P₀ᶜ + P₁ᶜ·M_t`** — no decomposition lemma needed; a `show` reaches
  it directly.
- **An over-general hypothesis is indistinguishable from a correct one at the type level.** This
  lane has shipped two unsatisfiable ones (`hAgree : c_equiv Cp Cs`; `hJ` at `∀ w`). When a meta
  theorem quantifies a hypothesis more widely than its proof uses it, **check satisfiability before
  shipping**, and ship the refutation as a theorem.
- **Other sessions edit this tree concurrently.** `git log -3` and check mtimes before blaming your
  own change. Files moved three times during my session.
- The **artifact** is the object under proof — `qppm_file_def` / `prog_def` parses, never a Lean
  transcription. `Examples/<X>/ArtifactIsTheCompilation.lean` is the pin; DJ's was missing.

---

## 5. VERIFY

```bash
lake build FormalRV.QParamPPM.LadderConjugation FormalRV.QParamPPM.MeasureResetCore \
           FormalRV.QParamSpecPPM.LoweringComposition FormalRV.QParamSpecPPM.ResourceLocal \
           FormalRV.Examples.DJ.PPMProof FormalRV.Examples.DJ.ArtifactIsTheCompilation \
           FormalRV.Examples.PauliLadder
# numerics (n = 1 only — see below)
lake env lean --run scripts/EmitNumericCases.lean && python scripts/validate_ppm_numeric.py --mutate
```

**Numerical status, re-run 2026-09-01:** `dj1a0`/`dj1a1` pass **64/64 branches**, five injected
mutations all CAUGHT. ⚠ Scope: `n = 1` only (the `requires` needs `12n+8 ≤ dim`, so `n = 2` is a
`2^32`-square density matrix — untestable); readout excluded; `born=n/a` for the dj cases, so branch
weights are unchecked. Two mutations survive 32/64 — half the branches have parity 0 and cannot see
them, so a cruder test would pass a broken compiler.

**Do not read a green numeric run as evidence the obligation is satisfiable.** Both unsatisfiable
hypotheses above passed every numeric check, because they were about the statement, not the circuit.
