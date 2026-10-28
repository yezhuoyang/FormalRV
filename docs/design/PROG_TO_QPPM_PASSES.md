# `.prog` → `.qppm` as a chain of verified passes

Status (2026-10-02): the OCaml pass chain IS the production compiler: `progc` runs P1 and
lowers every body through `Passes.to_ppm`; the fused traversal is deleted (§6, Migration). In
Lean, the rules of P3–P6 and the allocation theorem are proved (§6). Scope: the front end
`qppmc progc` (`compiler/lib/{prog,progc,ppmc,ctrl_elim}.ml`). `.qppm → .qec` is
out of scope; it already has staged passes (`Rules1`, `Qppm_admission`).

## 1. Why

A `.qppm` artifact is a proof input: proofs read it off disk. Today three facts stop
anyone from trusting it:

1. **The verified compiler is not the one that produces the artifacts.** Lean proofs
   target `Circ.toQParamPPMAST` (`Descent/CoherentPPM.lean`, graph `PendingDerivation`).
   The artifacts come from the OCaml `Ppmc.to_ppm`. The two disagree on the record
   layout: Lean leaves `m[0]` literal and allocates records at interpretation time
   (`allocCircAt`); OCaml threads records and prints `m[6·i]`. `GE2021.qppm` has no
   pin to any Lean compile function.
2. **One fused traversal does five jobs.** `Ppmc.to_ppm_pending` interleaves the gate
   dictionary, the Clifford merge, rotation → PPM selection, ancilla allocation, record
   allocation and the loop pitch. Every certificate in `QParamSpecPPM/` must therefore
   carry all five concerns at once. That is a large part of why the certificate layer
   has grown to ~450 modules (`Cited*`, `Certified*`, `Scoped*`, `Production*`).
3. **Nothing checks the source.** An unbound scalar evaluates to 0 (`Prog.eval_e`).
   A call to an undefined gadget, or with the wrong arity, is priced 0
   (`counts_with`, miss arm). `CX a b` is read by the merge as the fact `a ≠ b`, with
   nothing checking that fact. Nothing checks SSA of `anc`/`m` in the output.

The remedy follows classical compiler construction:

- Split the front end into passes, each with one responsibility.
- Specify each pass as a fixed set of inference rules `input ⇒ output`.
- Prove each rule sound once.
- Check the actual artifact against the rules, instead of trusting the OCaml.

## 2. The pass chain

```
.prog ─P0─► Src ─P1─► Src✓ ─P2─► Core ─P3─► RotIR ─P4─► RotIR ─P5─► TmplIR ─P6─► PPM ─P7─► PPM+cost ─P8─► .qppm
```

| Pass | Responsibility | OCaml | Semantic contract |
|---|---|---|---|
| P0 load | `use` expansion, parse | `Progc.load_prog`, `Prog.parse_file` | none (syntax) |
| P1 check | well-formedness (§3.1), the sort `rec` | `Prog_check` | preserves the program; emits obligations |
| P2 elaborate | record bases, control elimination, reversal | `Progc.elaborate` (`resolve_*`, `Ctrl_elim`, `materialize_reverses`) | exact channel equality |
| P3 dictionary | gate → Pauli rotations | `Pass_dict` (new) | exact, up to global phase |
| P4 merge | Clifford merge inside runs | `Pass_merge` (new) | exact equality of each run's product |
| P5 select | rotation → PPM template | `Pass_select` (new) | per template: exact, or within `synthEps[e]` |
| P6 allocate | template → indexed `anc`/`m` sites | `Pass_alloc` (new) | disjointness of resource sites (§3.6) |
| P7 account | resource columns, `bound:` label | `Ppmc.counts_with` | cost semantics: exact / upper / lower |
| P8 emit | spec transport, normalise, print | `Progc.assemble` | spec with `within ε`, ε from P5 |

`Passes.to_ppm = P6 ∘ P5 ∘ P4 ∘ P3` (`compiler/lib/prog_to_qppm/passes.ml`).

### 2.1 The intermediate languages

P3–P6 never change the control structure; only the straight-line leaves change. So every
intermediate IR is one skeleton, parameterised by its leaf type (`compiler/lib/prog_to_qppm/pass_ir.ml`):

```
Item L ::= Leaf L
         | Meas q k                      measure Z q[q] -> c[k]
         | Cond s Prog                   when s: …
         | CondPar v n s p Prog          record-parity guard
         | Embed o Prog
         | Loop κ v lo hi Prog           κ ∈ {asc, headfirst, desc}
         | Ite p Prog Prog               parameter branch
         | Call g args map
Prog L ::= List (Item L)                 no two adjacent Leaf  ("run-maximal")
```

| IR | Leaf type |
|---|---|
| RotIR (after P3, P4) | a run: rotation list `[(s, e, P)]` plus the run's operand-distinctness facts |
| TmplIR (after P5) | a block: template list `[Phase | Frame P | Quarter r | Inject r | Synth r]` |

A rotation `(s, e, P)` denotes `exp(∓ iπ/2^e · P)`: `s` is the sign, `e` is a symbolic
depth, and `P` is a Pauli product over symbolic wires.

The list form makes run maximality a property of the data. The fused compiler gets
maximal runs across arbitrary `seq`/`skip` nesting by threading a pending run. Here the
same fact is the `⊕` in rule D-Seq.

## 3. The rules

Notation: `⟦e⟧` evaluates a symbolic index at the ambient parameter point. A side
condition written *obligation* is not decided by the compiler. It is emitted, and a later
proof must discharge it from the unit's `requires`.

### 3.1 P1 — well-formedness  `Γ; Δ ⊢ c ok`

Γ maps gadget names to arities. Δ is the scalars in scope: formals, file `params`,
enclosing loop binders, and the implicit record base.

```
fv(e) ⊆ Δ     arrays(e) ⊆ declared
─────────────────────────────── [W-Expr]
Γ; Δ ⊢ e ok

ops pairwise not syntactically equal (after folding)    symbolic pairs ↦ obligation a ≠ b
────────────────────────────────────────────────────── [W-Gate]   X, H, Rz, CX, CCX
Γ; Δ ⊢ gate(ops) ok

v ∉ fv(lo)    Γ; Δ ⊢ lo, hi ok    Γ; Δ,v ⊢ b ok     (v ∈ Δ ⇒ warning: shadowing)
────────────────────────────────────────────────── [W-Loop]
Γ; Δ ⊢ for lo ≤ v < hi: b ok

Γ(g) = n     |args| = n     Γ; Δ ⊢ args ok          (g after stripping `uncompute`)
────────────────────────────────────────────── [W-Call]
Γ; Δ ⊢ g(args) @ m ok

q ∉ syntactic operands of b    b has no measure/guard    ops of b ≠ q ↦ obligations
────────────────────────────────────────────────────────── [W-Ctrl]
Γ; Δ ⊢ ctrl q: b ok
```

`[W-Unit]` requires unique gadget names, unique formals, and no reserved spelling
(`!…`, `#…`, `rv_…`, `__…`). The remaining constructors are congruences.

Output: errors (refusals), warnings, and obligations. The obligations are the
operand-distinctness facts that P4's commutation decisions rely on.

### 3.2 P2 — elaboration (source → core source)

- **P2a record base.** A program's `c[k]` becomes `c[W + k]`, where `W` is the program's
  qubit width. At program-level calls, the record-base argument of a gadget is rebased.
  The record-base parameter is P1's sort `rec` (`Prog_check.rec_sorts`, since 2026-10-02):
  - `R-Use`: a record write, a record read, or an argument at a `rec` position of a callee,
    whose index is `v + …` with `v` a formal, gives `v : rec`. It is a least fixpoint over
    the call graph, so recursion and forward references need no ordering.
  - `R-One`: a gadget has at most one `rec` formal.
  - `R-All`: if it has one, every record index it writes, reads or passes on is relative to it.
  - `R-First` (`Prog_check.first_diags`, since 2026-10-12): the first record slot a unit writes
    in time is its record base: the `rec` formal itself in a gadget that has one, slot 0 in a
    program and in a gadget that has none. A record origin is a `measure` or a call that hands
    a callee its record base. Loop binders stand at their first-trip value (`lo` ascending,
    `hi - 1` descending), and each arm of a compile-time `if` is judged. This is clause
    (1d-iii) of the Lean reader (`FormalRV/QParamSpec/Parser.lean`,
    `recBaseDoesNotStartAtBase`), with the reader's comparison: syntactic equality after its
    normaliser `normE`, which `Prog_check.reader_norm_e` states rule for rule (`fold_e` is not enough:
    the first slot of a doubling ladder, `cb + (2^0 - 1)·2^k`, is `cb` only after `2^0` is
    folded, and three paper programs open a register that way). The reader's other record
    clauses (slots in order, an origin under a loop that the loop does not index, two origins
    on one slot, records without a declared width) have no twin in P1.

  A violation of `R-One`, `R-All` or `R-First` is a P1 error. The bounded fixpoint it replaced
  (`rec_base_round`) guessed the formal and, when a gadget's record indices disagreed, fell
  back silently to "no record base", so those records were not rebased. On the 22 corpus
  units the two tables are equal, with no sort error (`prog_passes recsort`).
- **P2b control elimination.** `ctrl q: b` becomes a call to a `!ctl!g` twin, or an
  inline rewrite (`ctrl_one`). `ctrl q (Rz …)` is kept: it is a PPM primitive.
  *Current implementation:* the control and scratch slots come from a hard-coded,
  Shor-specific table (`Ctrl_elim.slots`, keyed on `modMulInPlace` and `bits`). That is
  an input, not a derivation, and must become an explicit declaration or a P1-checked
  allocation. GE2021 does not use this pass.
- **P2c reversal.** `uncompute g` becomes `!rev!g`, with
  `rev(a;b) = rev b; rev a`,
  `rev(for v∈[lo,hi) b) = for v∈[lo,hi) rev(b)[v ↦ lo+hi−1−v]`,
  and every self-inverse gate unchanged. It is refused under `Rz`/`measure`.

### 3.3 P3 — dictionary  `c ⇒D R`

```
                                   ────────────────────── [D-Leaf]   g ∈ {X, CX, CCX, H, Rz, ctrl·Rz}
                                   g ⇒D [Leaf ⟨dict g, dist g⟩]

  ──────────── [D-Skip]        a ⇒D A    b ⇒D B
  skip ⇒D []                   ───────────────────── [D-Seq]
                               a ; b ⇒D A ⊕ B

  b ⇒D B                                   b ⇒D B
  ─────────────────────── [D-Cond]         ─────────────────────── [D-Loop]   (×3 kinds)
  when c[k]: b ⇒D [Cond c[k] B]            for … b ⇒D [Loop κ v lo hi B]

  x ⇒D X   y ⇒D Y                          ────────────────────────────── [D-Meas]
  ─────────────────────── [D-Ite]          measure q ↦ c[k] ⇒D [Meas q k]
  if p x y ⇒D [Ite p X Y]
                                           ────────────────────────────── [D-Call]
                                           g(a) @ m ⇒D [Call g a m]
```

`D-Par` and `D-Embed` are congruences like `D-Cond`. `D-Embed` excludes a placed call, which
has its own rule, because a placement rides on the call and a placed block is not artifact
syntax:

```
  ─────────────────────────────────────────────────────────── [D-PlacedCall]
  embed o (g(a) @ id) ⇒D [Call g a (shift o)]                  shift o = (#i ↦ o + #i)
```

The Lean `.prog` reader spells `g(a) @ shift(o)` as `embed o (g(a) @ id)`; the OCaml reader and
every artifact spell it as the call with the shift map. `A ⊕ B` concatenates the two lists
and fuses a trailing `Leaf` with a leading one.

The leaf table is the only non-structural content of P3:

```
dict(X q)              = [(+,1,X q)]
dict(CX c t)           = [(+,2,Zc·Xt), (−,2,Zc), (−,2,Xt)]                  dist = [c≠t]
dict(H q)              = [(+,2,Zq), (+,2,Xq), (+,2,Zq)]
dict(CCX a b t)        = dict(H t) ++ ccz(a,b,t) ++ dict(H t)                dist = [a≠b, a≠t, b≠t]
ccz(a,b,t)             = [(+,3,Za),(+,3,Zb),(+,3,Zt),(−,3,ZaZb),(−,3,ZaZt),(−,3,ZbZt),(+,3,ZaZbZt)]
dict(Rz q k)           = [(−,k+1,Zq)]
dict(ctrl a (Rz b k))  = [(−,k+2,Za), (−,k+2,Zb), (+,k+2,Za·Zb)]
```

**Contract.** Each leaf rule is the matrix identity `Π dict(g) = g`, up to global phase,
under `dist g`. The structural rules are congruences. Lean: `gateRotsSym`, `DictBridge`,
`RunDictionary`.

### 3.4 P4 — Clifford merge  `R ⇒M R'`

The structural rules are the skeleton's congruence. There is one leaf rule:

```
───────────────────────────────────────────────── [M-Run]
Leaf ⟨rs, d⟩ ⇒M Leaf ⟨mergeCliffords d rs, d⟩
```

`mergeCliffords` applies three local laws to a fixpoint, at depth 2 and then depth 1.
It never merges at depth 3, because that would change the T-count.

```
(s,e,P)·(s,e,P)  → (s,e−1,P)       e ∈ {1,2}, closed                  [M-Merge]
(s,e,P)·(¬s,e,P) → ε                                                    [M-Cancel]
r·r' → r'·r      axes commute, decided exactly under d                  [M-Comm]
```

**Contract.** Exact equality of the run's product, given `d`. Lean:
`QParamPPM/RotMergeSoundness.lean` proves this for the same function.

### 3.5 P5 — selection  `r ⇒S t`

The rule is decided by the value of the depth `e`, not by its syntactic constructor:

| rule | premise | template | demand (anc, rec) | contract |
|---|---|---|---|---|
| S-Phase | `e = 0` | `Phase` | (0, 0) | global phase `−I` |
| S-Pauli | `e = 1` | `Frame P` | (0, 0) | exact |
| S-Quarter | `e = 2` | `Quarter` | (1, 2) | exact, on a fresh clean `|Y+⟩` site |
| S-T | `e = 3` | `Inject` | (3, 4 or 6) | exact, given a `|T⟩` site and two `|Y+⟩` sites |
| S-Synth | `e ≥ 4`, or `e` not closed | `Synth` | scoped band | within `synthEps[e]` |

A template names no resource site. Its demand is a function of the template alone. That
is what makes P6 independent of rotations.

**Contract.** On fresh, clean resource sites, each template realises its rotation up to
junk on those sites (`LowersUpToJunk`, exactly or within ε). Lean: `GenericQuarterCapsule`,
`GenericTCapsule`, `QParamPPM/Synthesis.lean` (policy-relative).

### 3.6 P6 — allocation  `σ ⊢ V ⇝ T ⊣ σ'`

This is the register allocator. The cursor `σ = ⟨a, m⟩` holds the next free ancilla site
and the next free outcome record, as symbolic expressions. A block is laid out before
every barrier and at the end of every body, even when it is empty.

```
Aⱼ = Σ_{i<j} anc(tᵢ)     Rⱼ = Σ_{i<j} rec(tᵢ)
──────────────────────────────────────────────────────────────────────── [A-Block]
⟨a,m⟩ ⊢ [t₁…tₙ] ⇝ inst(t₁, a+A₀, m+R₀); …; inst(tₙ, a+Aₙ₋₁, m+Rₙ₋₁) ⊣ ⟨a+Aₙ, m+Rₙ⟩

σ ⊢ Meas q k ⇝ measure Z q[q] -> c[k] ⊣ σ            [A-Meas]
σ ⊢ Call g a m ⇝ g(a) @ m ⊣ σ                         [A-Call]   (the callee owns its sites)

σ ⊢ B ⇝ T ⊣ σ'                                        ⟨a, m+1⟩ ⊢ B ⇝ T ⊣ σ'
─────────────────────────────── [A-Cond]              ─────────────────────────────────── [A-Par]
σ ⊢ Cond s B ⇝ when s: T ⊣ σ'                         ⟨a,m⟩ ⊢ CondPar … B ⇝ parity m[m] ← …; when m[m]: T ⊣ σ'

σ ⊢ X ⇝ Tx ⊣ σx     σ ⊢ Y ⇝ Ty ⊣ σy
───────────────────────────────────────────── [A-Ite]   both arms start at σ
σ ⊢ Ite p X Y ⇝ if p Tx Ty ⊣ σx + (σy − σ)

v ∉ fv(lo) ∪ fv(σ)     ⟨0,0⟩ ⊢ B ⇝ _ ⊣ ⟨wa, wm⟩
W_a, W_m binder-free    ∀ v ∈ [lo,hi). ⟦wa⟧ ≤ ⟦W_a⟧ ∧ ⟦wm⟧ ≤ ⟦W_m⟧        (pitch bound)
⟨a + (v−lo)·W_a, m + (v−lo)·W_m⟩ ⊢ B ⇝ T ⊣ _
──────────────────────────────────────────────────────────────────── [A-Loop]
⟨a,m⟩ ⊢ Loop κ v lo hi B ⇝ for … T ⊣ ⟨a + (hi−lo)·W_a, m + (hi−lo)·W_m⟩
```

`A-Embed` is a congruence like `A-Cond`. `inst` instantiates a template's fixed text:
- `Quarter` at `(a, m)`: `prepare |Y+> -> anc[a]; measure P·Z anc[a] -> m[m]; measure X anc[a] -> m[m+1]; when m[m]: frame P; when m[m+1]: frame P`, plus an unconditional `frame P` if the sign is negative.
- `Inject` at `(a, m)`: a `|T⟩` at `anc[a]`, and conditional `Quarter`s at `(a+1, m+2)` and `(a+2, m+4)`.

**Contract (the allocation theorem).** For every parameter point, in the ground unfolding
of `T`:

- every `prepare … -> anc[k]` names a distinct `k`, and every write `-> m[k]` a distinct
  `k`;
- all of them lie in `[⟦σ⟧, ⟦σ'⟧)`;
- every read `when m[k]` follows the write of `m[k]`.

The only premise that is not syntactic is A-Loop's pitch bound.

This theorem is what lets P5's per-template capsules compose. The sequence rule of
`LowersUpToJunk` (`QParamSpecPPM/LoweringComposition.lean`) needs each capsule's junk to
live on sites that no later instance touches. The theorem supplies exactly that, from
syntax.

### 3.7 P7, P8

- **P7** is the walk `counts_with` over the emitted AST, with a memo over the call graph.
  Its judgement `⊢ T : κ` carries a bound label: an `Ite` sums both arms, a guarded body is
  charged unconditionally, a loop closes at its dominating endpoint, and a callee missing
  from the memo is charged 0 (now excluded by P1).
- **P8** copies the source clauses and appends `within ‖·‖ ≤ ε`, where ε is P7's
  `synthEps` column. It then prints through the verified normaliser. Its contract is the
  spec transport `CheckedCompilation.Verified.sound` and `approximate_source`.

## 4. Correctness of the whole chain

For a unit `u` with source `c` and artifact body `T`:

```
P1 ok  ∧  obligations(u) implied by requires(u)
  ⇒ ⟦P3(c)⟧ = ⟦c⟧                      (dictionary, exact)
  ⇒ ⟦P4(P3 c)⟧ = ⟦P3 c⟧                (merge, exact)
  ⇒ each template of P5 realises its rotation on fresh sites, within ε_t
  ⇒ P6: instances occupy disjoint fresh sites     (allocation theorem)
  ⇒ ⟦T⟧ = J ∘ ⟦c⟧  up to  Σ_t ε_t · (amplification)    (LowersUpToJunk seq/loop rules)
  ⇒ ppmSpecSat u  with  within ε                   (spec transport, P8)
```

Each arrow is one lemma per rule of one pass. Nothing in the chain inlines a call. The
rule for `Call` relates a source call to a target call, provided the callee's body was
itself compiled by the same rules. So correctness is by induction on the call graph, not
by expansion (26,507 nodes for Shor, measured 2026-09-14).

## 5. Trusting the artifact: validation, not a second compiler

The failure mode to avoid is a Lean compiler that drifts away from the OCaml one. That has
already happened once. The plan is translation validation, pass by pass:

- The OCaml chain is the producer. It may use any heuristics (merge strategy, pitch
  selection).
- For each pass, a Lean checker takes an (input, output) pair and establishes the pass's
  judgement. Each checker is proved sound against its inductive rules once.
- The intermediate IRs are recoverable from the artifact, because every lowering rule is
  injective:
  - P6 is inverted by abstracting `anc`/`m` indices back to templates, checking A-rules
    (including pitch bounds) on the given indices.
  - P5 is inverted by reading each template as its rotation.
  - P3/P4 are checked by recomputing `mergeCliffords (dict c)` on the source, which Lean
    already parses.

  So the checker needs only the `.prog` and the `.qppm` that Lean already binds.
- Consequently the trusted base is: the rule definitions, the soundness proofs, and the
  Lean parsers. It does not include the OCaml compiler.

## 6. Status (2026-09-26)

### OCaml

Pass chain implemented, additively, beside the unchanged production path:

- New modules: `compiler/lib/{pass_ir,pass_dict,pass_merge,pass_select,pass_alloc,passes,prog_check,ppm_ssa}.ml`.
- New driver: `compiler/bin/prog_passes.ml`.
- New test: `compiler/test/pass_pipeline.ml`.

Validation (run from the repository root):

| Check | Result |
|---|---|
| `prog_passes check` | All 386 gadget/program bodies of the 22 corpus units agree with `Ppmc.to_ppm`: 274 structurally identical, the rest equal modulo `App` association. 21 of 22 artifacts assembled from the pass chain are line-identical to the shipped `.qppm`. `Gidney2025` differs at a spec line; the production compiler shows the same difference, caused by an uncommitted edit to its `.prog`. |
| `prog_passes ssa` | 1,158 ground checks of the allocation contract (every body, all free scalars at 1, 2 and 3): 0 violations. |
| `prog_passes wf` | 0 errors on the corpus; 2 shadowing warnings (the loop binder `g` shadows GE2021/CainXu's generator parameter `g`); 338 operand-distinctness obligations. |
| `dune build @test/runtest-pass_pipeline` | 9 bodies agree; 36 allocation checks pass. Anti-vacuity: a hand-broken allocation is rejected. 13 P1 negative controls are refused, one per defect class. |

`prog_passes dump UNIT DIR` prints P3/P4/P5/P6 for every body. For GE2021 it shows that
`gIdealIQFTRead`'s controlled-phase rungs all go to `Synth`, because their depth is
symbolic. That includes the depth-3 rung, which is an exact T rotation, so it carries a
`synthEps` it does not need.

### Lean

Six modules under `FormalRV/Descent/Passes/`. They reuse the existing `Circ`,
`QParamPPMAST`, `RotSym` and dictionary definitions. All theorems below use only
`propext`, `Quot.sound` and `Classical.choice`, and none uses `sorry`.

`Rules.lean` — the skeleton `Item L`, and P3/P4/P5:

| Theorem | What it establishes |
|---|---|
| `Dict` | the P3 rules: six leaf rules and ten structural rules |
| `dict_iff` | the P3 rules and the P3 function agree |
| `Dict.deterministic` | P3 is deterministic |
| `dict_gate` | every P3 leaf rule emits exactly the existing compiler's `Circ.runRots`/`runDistinct`, whose matrix laws `GateDictionary.local_rule` already proves |
| `mergeRun_is_flush_merge` | P4's leaf rule is the merge `RotMergeSoundness` is about |
| `Select`, `select_iff` | the P5 rules, and agreement with the P5 function |
| `select_anc` | P5's site demand equals the existing reservation `rotAncSlots` |

`Allocation.lean` — P6:

| Theorem | What it establishes |
|---|---|
| `quarterAt`, `injectAt` | the OCaml-faithful templates, with records threaded |
| `claims` | the ground resource semantics |
| `inst_fits` | each template claims exactly inside its demand |
| `Alloc` | the P6 rules |
| **`Alloc.fits`** | **the allocation theorem of §3.6**, for ancilla sites and outcome records |

`Interval.lean` — the loop-pitch analysis, a verified port of OCaml's `fold_e` and
`extremes_e`/`bound_over_e`:

| Theorem | What it establishes |
|---|---|
| `foldE_eval` | literal folding preserves value |
| `extremes_spec` | the interval analysis is sound, constructor by constructor |
| **`boundOver_spec`** | the pitch is binder-free and dominates the footprint at every trip |

This pitch is tighter than `ExprBounds.upperBound`, which the older Lean compiler used. The
artifacts are laid out with this one: with the looser bound, `powerProduct` and
`powerProductRelease` do not reproduce.

`AllocFunction.lean` — the allocator as a function (`alloc`, with pitches from `boundOver`):

| Theorem | What it establishes |
|---|---|
| `alloc_shift` | the footprint does not depend on the base |
| `alloc_sound` | every allocator output is an `Alloc` derivation |
| `compile` | `P6 ∘ P5 ∘ P4 ∘ P3` |
| **`compile_no_reuse`** | **no body the chain compiles prepares an ancilla twice or writes a record twice, in any execution** |

`Kernel.lean` — `alloc` recurses into nested loop bodies by well-founded recursion, which the
kernel does not reduce. `allocL`/`allocI` compute the same function by mutual structural
recursion.

| Theorem | What it establishes |
|---|---|
| `allocL_eq` | the structural allocator equals `alloc` |
| `compileK_eq` | the kernel-evaluable chain `compileK` equals `compile` |

`Printed.lean` — from the compiled term to the parsed artifact. `printed` applies the
verified normaliser to every index and flattens `App`.

| Theorem | What it establishes |
|---|---|
| `claims_printed` | `printed` claims exactly what the term claims |
| `printed_no_reuse` | the allocation theorem, for a printed artifact body |
| `compileGadgets_no_reuse` | the same, for a whole compiled gadget environment |

`Semantics.lean` — the channel semantics of P5/P6, first layer. The `.qppm` meaning of a record
key is only which write a read refers to: `allocCircAt` gives every write a fresh wire. So the
threaded keys P6 prints are irrelevant beyond their distinctness inside one template.

| Theorem | What it establishes |
|---|---|
| `quarterAt_eq`, `injectAt_eq` | P6's templates are, as terms, the `NamedQuarterAllocation`/`NamedTAllocation` instruction lists |
| `inst_allocated` | a template instance denotes the existing `PrimitiveRotation.command` |
| `command_congr`, `namedAfter_base` | the command reads the allocator state only through its evaluated base, and P6's state advances as the older compiler's does |
| `block_allocated`, `block_certificate` | a whole P6 block denotes the existing run command, and exactly realises its rotation list up to junk, under the existing admission `PrimitiveRunCertificate.Ready` |
| **`compiled_run_lowers`** | **P3–P6 on a straight-line source run: the emitted block exactly realises the source gates up to junk on its fresh resources** (`ApproxLowersUpToJunkOn … 0`) |

**The channel semantics, at a parameter point** (`Regroup.lean`, `ScopedLeaf.lean`,
`Ground*.lean`).

*Finding (2026-09-26).* The existing target semantics `ScopedInterpretation.denote` runs the VM
scoper `inlineAt` on the symbolic program. The scoper inlines calls syntactically and scopes
both branches of an `if`, so it cannot interpret a recursive gadget. `unaryQROMSegCoh` recurses
under `if d != 0`, and the scoper refuses `GE2021.qppm` and `CainXu2026.qppm` at every
fuel (probe: fuel exhausted after 60 nested `unaryQROMSegCoh` inlinings). On
`Gidney2025.qppm` it succeeds, but renames 113 of 288 loop binders. So no specification
endpoint built on `ScopedInterpretation.denote` can say anything about GE2021 or CainXu2026.

The pass chain's endpoint therefore uses the per-parameter semantics, which reads a `.qppm`
program the way `elabAt` reads a source. `groundDenote` does five things in order:

1. instantiates the program at the parameter point (`inst`: loops unrolled, `if`s decided,
   calls inlined at evaluated arguments, every index evaluated; a synthesis request becomes a
   ground request, its depth a number);
2. resolves every ground synthesis request by the policy (`rsv`);
3. gives every preparation a fresh site, by running the VM scoper on the ground program;
4. allocates a fresh record for every write;
5. interprets the result.

Recursion is decided at the parameter point. Binder renaming and loop pitches no longer
matter. The policy sees the depth as a number, so it can realise a depth-3 request exactly and
approximate a deeper one.

*The error metric (2026-09-26).* The existing approximate capsules
(`ApproximateRegionComposition.Capsule`) measure error in the operator norm and compose it
through two amplification factors: `seq` gives `L₂·ε₁ + ε₂·K₁`. A measurement or an ancilla reset
makes these factors at least 2. The repository already records `positiveFactor ≤ 72` and
`negativeFactor ≤ 576`. The total error of a program is therefore not the sum of its
approximations' errors, and `Σ synthEps` cannot be derived there.

The chain now measures error by observables on the data. An observable on the data (`DObs`)
has norm at most one and acts trivially on every wire from `D` on. The capsule's bound is
`‖tr(O·(actual ρ − ideal ρ))‖ ≤ ε·tr ρ`, for every such `O` and every positive `ρ` that is clean on
the region's pool. This is the trace distance of the data marginals, the quantity a specification
about the data reads.

Two consequences follow:

- The dual of a channel maps data observables to data observables, so errors ADD under
  sequencing (`OCapsule.seq`: `ε₁ + ε₂`).
- The target's resources — ancillas, records, the parity workspace — live from `D` on. So their
  junk is invisible, and the capsule has no junk map at all.

The second point is what makes retained-record branches cheap. A branch's junk exists only on the
branch its record selects. Tracked as a junk map, it would commute only with later commands that
leave the record alone. Invisible, it needs no such condition (`OCapsule.cond`).

An exact capsule from the existing packets becomes an observable capsule with error zero once
two facts hold (`OCapsule.of_exact`):

- its junk is invisible (`Invis`), built from well-formed commands on resource wires, the twirl
  `mixOn` and conditional junk on resource records;
- its source is a well-formed command.

The run's layout places every wire the junk touches in `[D, dim)` (`invis_runJunk`).

| Module | What it establishes |
|---|---|
| `ObsError` | `Obs` (`−1 ≤ O ≤ 1`, Loewner order), `DObs` (on the data); `dualC`, the Heisenberg dual of a command, with `trace_dualC`, `obs_dualC` (well-formed commands keep observables), `commutesAt_dualC` (fresh commands keep data observables on the data), **`dualC_resource`** (a command on resources only fixes every data observable) |
| `ObsCapsule` | **`OCapsule`**, the observable capsule against an ideal map on the data; **`OCapsule.seq`** (errors add), `skip`, **`of_exact`**, **`cond`** (the branch rule), `ideal_congr`, `target_congr`, `source_congr` |
| `ObsLeaves` | **`invis_runJunk`** (the quarter/T gadgets' junk is invisible on resource wires in range); **`comOK_admitted`** (a checked source run lowers to a well-formed command); `comOK_measurement` |

| Module | What it establishes |
|---|---|
| `Regroup` | runs carry their source gates (`Run.src`, proof data only); `dict_faithful`; `dict_regroup`: the source as the IR groups it (`srcL`) equals the source up to sequence association and `skip` units |
| `GroundSource` | `GAt`, source execution without fuel bookkeeping (it holds for recursive gadgets, where `groundAfter` fails); the inversions; `SrcEquiv.sound` |
| `Ground`, `GroundScope` | `inst`; `inst_mono`; `inlineAt_mono` (new, for every program); `scopeL`, the scoper one ground instruction at a time |
| `GroundPacket` | `GP`: source, allocated ground target, observable region capsule; sequence (errors add), `skip`, `embed`, decided `if`, the three unrolled loop forms (a loop's error is the sum of its trips') |
| `ScopedLeaf`, `GroundLeaf` | the VM scoper on a P6 block; **`run_gp`**: a maximal run's ground packet, whose command is relocated to the existing checked run command |
| `GroundItems` | pending runs (`pend_gp`), a measurement printed as single-`Z` (`meas_gp`), the loop-trip accumulator (`loop_acc`, with per-trip error bounds) |
| `GroundBudget` | `budget eps G`: `Σ eps` over the synthesis requests of a ground list; `rsv`, resolution of a ground list; `ReqFree`; the exact templates are request-free (`free_groundBlock`) |
| `GroundSound` | `Sound` (instantiation, resolution, scoping, and a packet within the budget); `level_sound`/`item_sound`, a mutual induction over the IR that follows `allocL`/`allocI`; the call rule `CallSound` and the synthesis rule `SynthSound` as hypotheses; **`compile_sound`** |
| `GroundPrint` | the printer is invisible at a parameter point: `inst_canon`, `inst_measNorm`, `inst_normApp`, **`inst_printed`** |
| `GroundEndpoint` | `groundDenote`; **`groundFit`**, the footprint by computation; **`Endpoint`**, the claim; `endpoint_of_sound`; **`ground_endpoint`** (below) |
| `SourceSubst` | a source call executes as its body with the parameters bound: `elab_agree` (elaboration reads only free variables), `elab_subst` (literal substitution is binding), **`GAt.call_iff`**, for a closed, `callOK` library |
| `GroundCall` | `LibCompiled`; `AdmitCall` (admission to a call depth); **`callSound`**: every admitted call site is sound, by induction on the call depth |
| `GroundSynth` | `groundReq`, `reqRot`; **`SynthCert`**, the certified synthesis policy; `synth_acc` (a run's requests threaded, errors added); **`synth_sound`**: a checked run whose merged rotations are all synthesis requests is sound against its source within `Σ eps`; **`synthSound_of_cert`** |
| `GroundProgram` | `compileGadgetsRaw`, `compileGadgets_raw`, `libCompiled_raw`; **`ground_endpoint_calls`**; **`ground_endpoint_synth`** |
| `GroundAdmit` | executable checkers with soundness: `admitLB`/`admitCallB` for `AdmitL`/`AdmitCall` (**`admit_of_b`**), `synthOKB` for `SynthOK`, `gadgetsOKB` for `GadgetsOK` |
| `SynthWitness` | `obs_trace_le` (`|tr(O σ)| ≤ tr σ`); the requested rotation is unitary and acts on the data only (`ideal_unitary`, `ideal_commutes`); `trunc_lowering` (dropping a rotation by `θ` costs at most `2·|sin θ|·(|sin θ| + |cos θ|)`, about `2|θ|`); **`truncate_cert_sin`**: truncation is a certified policy with that `eps`, at most `2x(x + 1)`, `x = π/2^k` (`truncEps_le_sharp`), and at most `4π/2^k` (`truncEps_le`); **`ground_endpoint_truncate`** |

`ground_endpoint`: suppose P3–P6 compile a source body `c` to `T`, and the source's IR is
admitted at the parameter point. Its conclusion, `Endpoint`, has two parts, under any call-free
synthesis policy:

- the footprint check `groundFit … (printed T)` succeeds at some fuel;
- at every fuel where it returns sites `b ≤ Bmax` and records `r ≤ Rmax`:
  - `groundDenote … (printed T)` exists at that fuel;
  - it is an observable capsule (`OCapsule`) for the source channel on the records
    `[mb, mb + r)`: every observable on the data sees the two channels differ by at most `ε`;
  - `ε` is at most `budget eps Gp`, where `Gp` is the instantiated artifact.

`groundFit` runs the first four steps of `groundDenote` and reports the scoper's site count and
the allocator's record count. So the layout fit is a computation. `Sound` states the allocation
outside its layout implication, because allocation needs no layout. This pins the end cursor
that `groundFit` reports.

With no synthesised run admitted, that budget is zero, and the two channels have the same data
marginal on every clean input. All results use only the standard axioms.

**A concrete instance: DJ** (`Examples/DJ/GroundEndpoint.lean`). At `n = 2, a = 1`, every
hypothesis of `ground_endpoint_truncate` is discharged by kernel evaluation (`qppm_kernel_rfl`,
about 35 seconds in total):

| Theorem | What it checks |
|---|---|
| `program_is_the_compilation`, `gadgets_are_the_compilation` | `DJ.qppm` (program and 12 gadgets) is the compilation of `DJ.prog` |
| `gadgets_ok`, `shift_free` | the source library is closed and `callOK`; no body uses a raw shift |
| `admitted` | the body is admitted to call depth 2 on 5 data wires: run checks, measurement ranges, and the retained-record branch `when c[i]` |
| `fits` | the footprint is 18 ancilla sites and 54 records |
| `request_free` | the instantiated artifact makes no synthesis request |

**`dj_artifact_means_source`**: the artifact on disk denotes a channel, and no observable on the
five data wires distinguishes it from the source's, on any input clean on the records. The error
is exactly zero.

*Synthesis.* `SynthCert policy eps` is the hypothesis the user approved. For every ground
request on a valid data axis, the policy's realisation, scoped from any state and allocated from
any cursor, is an observable capsule for the requested rotation within `eps` of the request. A
concrete synthesiser is proved against it separately.

`synth_sound` composes a run's requests (`synth_acc`). It identifies the product of the
rotations with the source run's channel by the merge (`FlushCertificate.ideal_merge`) and the
gate dictionary (`RunDictionary.Certificate.ideal_eq`).

**`ground_endpoint_synth`** admits synthesised runs (`SynthOK`: the run check, and every merged
rotation a synthesis request) and calls. Its conclusion is that the artifact's channel is within
`Σ eps` of its synthesis requests of the source's channel — the `Σ synthEps` of the cost model,
in trace distance.

`SynthCert` is satisfiable, so the endpoint is not vacuous. Truncation, which realises every
request by nothing, is certified with `eps = 2·|sin θ|·(|sin θ| + |cos θ|)`
(`truncate_cert_sin`). So **`ground_endpoint_truncate`** carries no synthesis hypothesis at all.
The truncated artifact is within `Σ 2|sin θ|(|sin θ| + |cos θ|) ≤ Σ 4π/2^k` over the dropped
rotations of the source. (Until 2026-09-27 the charge was rounded up to `4·|sin θ|`, twice the
exact `2·sin θ` for a small angle.) This is the
approximate-QFT argument, proved for the compiled program.

*Calls.* The source elaborator inlines a call by substituting literal arguments into the
callee's body, whereas `inst` binds the callee's parameters. `GAt.call_iff` shows the two agree
for a library whose gadgets are closed over their formals and whose calls are forward,
identity-placed and at arity (`GadgetsOK`). `callSound` then proves every admitted call site sound
by induction on call depth. Recursion is admitted to the depth it takes at the given parameter
point.

*GE2021 against these hypotheses* (probed 2026-09-26). The syntactic side conditions hold:

- every source gadget is closed and `callOK`;
- every body is `rawShiftFree`.

The 3 synthesis requests of `gIdealIQFTRead` (the IQFT rungs) each come from one run, a
controlled `Rz` alone in its loop body. So they are synthesis-only runs, which `SynthOK` admits.
The four retained-record branches (`unaryQROMSegCoh`, `ge2021UnlookPhaseup`,
`powerProductRelease`, `gExpAllMeasure`) are admitted by the branch rule. What remains is the
per-parameter admission: run checks, measurement ranges, record ranges, and the layout bound.

*Scope.* The fragment covered is:

- straight-line runs of primitive rotations (depth ≤ 3);
- synthesis-only runs;
- measurements;
- placements (`embed`);
- compile-time branches;
- retained-record branches (`cif`/`.cond` on a record below `D`);
- the three loop forms;
- calls.

The admission (`AdmitL`) consists of these checks, all at the parameter point:

- the existing run check and backend check for each run, or `SynthOK`;
- the measurement ranges;
- the record range of each branch.

**GE2021** (`Audit/GidneyEkera2021/Semantic/Compilation/ArtifactIsTheCompilation.lean`).
Both sides are parses of the files on disk, and both equations are checked by the kernel
(`qppm_kernel_rfl`, about 1.5 minutes):

| Theorem | What it establishes |
|---|---|
| `gadgets_are_the_compilation` | `compileGadgets geSourceGadgets = some geArtifact.gadgets`: all 35 gadgets, in order, with their formals |
| `program_is_the_compilation` | the program body likewise |
| `gadgets_no_reuse`, `program_no_reuse` | no body of `GE2021.qppm` reuses an ancilla site or an outcome record, at any parameter point |

The OCaml compiler is therefore not trusted for GE2021's syntax or resource layout. What
remains is the channel semantics of the chain.

**The other papers and the corpus.** The same construction pins `Gidney2025.qppm` (53 of 53
gadgets and the program) and `CainXu2026.qppm` (58 of 58 and the program), in
`Audit/<Paper>/Semantic/Compilation/`. An `#eval` survey finds that the chain also reproduces
every gadget and the program of `primer`, `DJ`, `Grover`, `MeasAdder`, `Lookup`,
`cuccaro`, `gidney`, `modmult` and `90`–`94`. The exceptions are `Shor` and `ShorLegacy`: their
`ctrl` blocks need P2b (control elimination, the `!ctl!` twins), which has no Lean
counterpart in the chain yet.

**Specification transport** (`SpecTransport`, `GroundSpec`). A source contract `SemanticAt`
(valid inputs meeting `assumes` run to states meeting `ensures` and `outcomes`) transports to any
command an observable capsule relates to the source (`transport`). The result,
`ApproxSemanticAt`, says: every valid input meeting `assumes` and clean on the resource pool runs
to a state that no observable on the data tells apart, by more than `ε`, from a valid state
meeting the postcondition.

The outcome columns follow with the error `ε` itself (`outcomes_transport`). A `Pr[…]` line reads
records through a 0/1 diagonal projector (`eventProj`), which is an observable on the data when
its record window lies below `D`. So each probability the source bounds is, in the compiled
program, within `ε` of a value meeting the same bound (`outcomesWithin`).

`endpoint_spec` and `endpoint_outcomes` compose this with `Endpoint`.

**GE2021 end to end** (`Audit/GidneyEkera2021/Semantic/Compilation/ArtifactMeetsSpec.lean`).
**`artifact_meets_spec`**: `GE2021.qppm`, read by `groundDenote` under any certified synthesis
policy, meets the `ge2021Ideal` row approximately, within `ε ≤ Σ eps` over its synthesis requests.
It holds at every parameter point meeting the row's `requires`. It composes three results:

- the pins (`program_is_the_compilation`, `gadgets_are_the_compilation`);
- the pass chain's endpoint (`ground_endpoint_synth`);
- the proved source row (`GERunway.rw_top_semantic` since the multi-piece runway switch of
  2026-09-27; `GEFullStatePilot.top_semantic` before it).

Two per-point hypotheses remain, both computations:

- the admission check (`admitLB`);
- the footprint check (`groundFit`).

It uses only the standard axioms. At the valid point of `TableContractRegression`, both checks
passed by evaluation on the single-piece artifact (35 gadgets). The footprint there was 863,582
ancilla sites and 2,590,746 records. So the theorem's hypotheses were met, with truncation as the
certified policy.

**CainXu2026 end to end** (`Audit/CainXu2026/Semantic/Compilation/ArtifactMeetsSpec.lean`). The
same composition with `CxTop.cx_top_semantic` gives `artifact_meets_spec` for
`CainXu2026.qppm`, under the same two per-point hypotheses.

**A certified Clifford+T policy with a small, checked error** (`PauliQuat`, `ExactQuat`,
`RotBlock`, `CliffordTCerts`, `CliffordTChecks1–3`, `CliffordTPolicy`, `CliffordTSpec`,
`BudgetCount`, `CliffordTEndpoint`). Truncation makes `SynthCert` non-vacuous, but its error is
large. At GE2021's valid point the truncation budget was `Σ 4|sin θ| ≈ 46`, which bounds nothing.
`ctPolicy` replaces each request `exp(∓iπ/2^e P)` by a Clifford+T word:

- depth `e ≤ 3`: the rotation itself, error 0;
- `4 ≤ e ≤ 32`: a certified gridsynth word from a table of 58 words, error at most `10⁻⁹` per word
  (`cert_eps`);
- `e > 32`: dropped, error `2x(x + 1) ≤ 4π/2^e ≤ 2·10⁻⁹`, `x = π/2^e`;
- empty axis: a global phase, error 0.

How the word bound is proved:

- The words are Pauli-rotation lists over the request's own axis `P`, a partner `Q` and
  `Y = iQP`. These act as the unit quaternions of `P`, `Q` (`PauliQuat`).
- `conj_bound` bounds the observable error by `2η + tη + 1/t` whenever
  `1 − ⟨u, v⟩² ≤ η`. This holds for any pair of anticommuting Hermitian involutions, and so
  for any multi-qubit Pauli axis.
- Each word's quaternion is computed exactly over `ℤ[1/2][γ]`, `γ = √(2+√2)` (`ExactQuat`). Its
  inner product with the target is bounded by rational intervals for `γ` and for the nested
  radicals `cos(π/2^(e+1))`.
- Every certificate is checked by `decide +kernel` (`CliffordTChecks1–3`, about 25 minutes each).

The results:

- `ct_cert_checked`: `SynthCert` for `ctPolicy`, with no hypothesis.
- `ctEps_le`: every literal request costs at most `2·10⁻⁹`.
- `ct_budget_le`: an instantiated artifact's budget is at most `2·10⁻⁹` per request.
- `ground_endpoint_ct`: the endpoint with no synthesis hypothesis.
- `Audit/{GidneyEkera2021,CainXu2026}/Semantic/Compilation/ArtifactMeetsSpecCT.lean`,
  `artifact_meets_spec_ct`: each paper's artifact meets its row within
  `2·10⁻⁹ · countAll Gp`. At GE2021's valid point, with 63 requests, that is `1.3·10⁻⁷`.

**Independent numerical validation** (`scripts/cliffordt/`, 2026-09-26). Three checks, none of
which uses the proof:

1. **The certificates are sound and tight.** `indep_words.py` rebuilds each of the 58 words from
   the Lean file at 60 digits. It computes the exact worst-case channel error, the diamond
   distance of the two unitaries. Every certified `eps` is at least that error, with relative
   slack between `4·10⁻¹¹` and `5·10⁻¹⁰`. A certificate for a smaller error would be false.
2. **The compiled artifact is within the proved error.**
   - The source is a 3-qubit QFT-like circuit with controlled `R_z` of depth 3 and 4. It is
     compiled through the chain (`compileK → inst → rsv ctPolicy → scopeL → toCircFresh`) into a
     gate-level circuit: 94,534 lines, 3,555 magic-state sites.
   - `simcirc.py` simulates it on random inputs with sampled measurement outcomes. The worst trace
     distance of the data state to the exact source is `6.2·10⁻¹⁰`. The proved bound is
     `Σ ctEps / 2 = 2.5·10⁻⁹`.
   - The simulator factors out unentangled wires by SVD. The discarded weight, below `5·10⁻¹³`, is
     reported beside each result, so the measured distances are not floating-point noise.
   - The truncation artifact of the same source measures `0.37` against its bound `1.47`.
3. **The test detects errors.** `mutate.py` applies single-gate mutations at executed lines: an
   `R_z` angle halved, or an `R_z`, `CX`, `H` or `X` deleted. 14 of the 15 are flagged.
   - Most give a trace distance above `0.18`.
   - Deleting a `CX` of a parity measurement leaks entanglement, and the simulator reports it.
   - The survivor deletes the final `H` on a discarded magic-state ancilla. It is equivalent to
     the original.

**Admission at every parameter point, by contracts** (`AdmitContract`,
`Audit/{GidneyEkera2021,CainXu2026}/Semantic/Compilation/Admission/`). The endpoints hold where
the source IR is admitted (`AdmitL`): every gate on data wires below `D`, with distinct operands;
every measurement and retained-record branch in range; every call admitted one call level down.
At one point this is the computation `admitLB`. At every point it needs a proof, and a kernel
evaluation at paper scale is out of reach. The proof is modular, as in Hoare logic:

- **Contracts.** Each gadget has a precondition on its formals and a rank. The precondition says
  its registers lie below the quantum width `Q`, its records in `[Q, D)`, and its operand
  registers are pairwise disjoint. It is read off the gadget's declared footprint `[q: …, c: …]`
  and its gates. The rank bounds the call depth. The recursive `unaryQROMSegCoh` has rank `d`,
  and gadgets the program never calls have the precondition `False`.
- **The rule.** `callK_admit` shows that a call site meeting its callee's contract below rank `n`
  is admitted to depth `n`, by induction on `n`. The premise `LibK` asks each gadget body to be
  admitted once, symbolically, under its own precondition.
- **The obligations.** Unfolding a body leaves linear arithmetic over the formals' values, the
  loop indices, and atoms such as `2^k`, `n / 2^s` and `k·w`. `omega` closes these with a few
  supplied facts. One pitfall: `omega` does not know an atom `2^e` is positive, and the `pow_pos`
  tactic adds that fact.
- **The hard cases** are the phase-product release, whose records are indexed by
  `(2^i − 1)·2^(k−i) − i + S − 1`, and the carry-lookahead trees. For the trees, with
  `a = n / 2^(s−2)`, the next two levels are `a / 2` and `a / 4`, so each level's indices stay
  inside the block two levels up.
- **The program body** is admitted at every point meeting the row's layout. The layout is taken
  from the `requires` by the audit's own decoders (`Geometry`/`Conditions` for GE2021,
  `TopGeometry` and window facts for CainXu). The only added assumption is a data width covering
  the declared record register.
- **Coverage.** GE2021: 45 gadgets on the multi-piece runway layout, 10 of them the runway
  construction and folds (`Admission/Runways.lean`). CainXu: 58 gadgets, including the 26 of the
  carry-lookahead adder, 58 local obligations, 90 call sites.

**Both papers end to end** (`Audit/{GidneyEkera2021,CainXu2026}/Semantic/Compilation/EndToEnd.lean`).
`artifact_meets_spec_e2e` composes the pins, `ground_endpoint_ct`, the admission contracts and
the source row. At every parameter point meeting the row's `requires`, and for every machine
layout (data region `D`, then ancilla, record and measurement regions below `dim`):

- the artifact's footprint is computed at some fuel;
- whenever that footprint fits the layout, the `.qppm` on disk, read by `groundDenote`, meets
  the row's contract (`ApproxSemanticAt`: `ensures`, and each `outcomes` probability, within `ε`)
  with `ε ≤ 2·10⁻⁹ · #requests`.

No admission, synthesis or footprint hypothesis remains. Only the standard axioms are used.

**Globals without capture** (`SourceSubst`, `GroundAdmit`). The source elaborator substitutes a
caller's formals away before it elaborates a callee, while `inst` binds them in the environment.
So a callee that reads a program parameter as a global could, in principle, see a caller's
formal of the same name.

`GadgetsOK` used to require every gadget to be closed over its formals, which excluded
Gidney2025. It now asks for a table `S` of transitive globals (`NoCapture`):

- a gadget's own globals lie in its entry;
- a callee's entry lies in its caller's entry;
- no callee's entry meets its caller's formals.

`elab_agree` now assumes agreement on the free names plus the callees' entries. `elab_subst`
assumes that no callee reads a substituted name. `GAt.call_iff` keeps its statement. The checker
`gadgetsOKB` computes the table by bounded iteration and checks the three conditions, so its
soundness needs no fixpoint argument. A closed library has the empty table.

The kernel accepts Gidney2025's 53 gadgets. Six of them read globals, and no call chain
captures one. **`artifact_means_source`**
(`Audit/Gidney2025/Semantic/Compilation/ArtifactMeansSource.lean`) states that, at every
admitted point, `Gidney2025.qppm` is an observable capsule of its source's channel within
`2·10⁻⁹` per request. Its source row is open in the audit, so this is the compiler-side result.

**The printed specification states what is proved** (2026-09-27). A unit compiled through the
chain prints the norm the chain bounds:

    ensures   A  within ||Tr_anc(.)||_1 <= E
    outcomes  Pr[ P ] ≥ q - E

- **The norm.** The observable capsules bound `|tr (O (ρ' − σ))| ≤ E` for every `O` with
  `−1 ≤ O ≤ 1` acting trivially outside the data. By Hölder duality this is the trace norm after
  tracing out the ancillas and records, `anc = [D, dim)`:

      sup { |tr (O Δ)| : −1 ≤ O ≤ 1, O = O_data ⊗ 1_anc }  =  ‖Tr_anc Δ‖₁.

  `TraceNorm.dClose_iff_traceNormLe` proves this in both directions. `‖A‖₁ = Σ |λᵢ(A)|` is the
  trace norm of a Hermitian matrix, and `Tr_anc` is the existing `forgetRest`, which returns
  `Tr_anc(·) ⊗ |0…0⟩⟨0…0|`. The proof pieces are:
  - Hölder, `|tr (O A)| ≤ ‖A‖₁` (`trace_obs_le`);
  - the sign observable `U sign(Λ) U†`, which attains it (`trace_signObs`);
  - the dual of a reset is trivial on the reset wire (`commutesAt_dualC_resetAt`).
- **Meaning.** `TraceNormRow` (`Descent/Passes/TraceNormSpec.lean`) is the meaning at a machine
  layout (data below `D`, fresh resources `pool`). From every valid input `ρ` meeting `assumes`,
  clean on the pool:
  - there is a valid `σ` meeting `ensures` with `‖Tr_anc (C(ρ) − σ)‖₁ ≤ E`;
  - `C(ρ)` meets the `outcomes` clause itself. Its bounds are the exact row's relaxed by `E`
    (`widen`): `≥ q` to `≥ q − E`, `≤ q` to `≤ q + E`.
  - `traceNormRow_of` derives the row from `ApproxSemanticAt` when the error is at most `E` and the
    outcome records are data. There is no dimension factor.
  - It is not the operator-norm reading of `within ||.||` (`approxAssertionHolds`). That reading
    compares whole states, junk on fresh resources included, and the chain does not prove it.
- **Reader.** `QParamSpecPPM/TraceNormSurface.lean` cuts the one suffix from the one `ensures`
  clause, parses `E`, and reads the rest of the row with `SpecParse` unchanged; the relaxed
  outcome is an ordinary `outcomes` clause. `qppm_tracenorm_def` makes the parse of a file's row a
  Lean constant. The strict reader `SpecParse` refuses the suffix, so no consumer of it can take
  such a row for an exact one. Changing `SpecParse` itself would rebuild about 1,650 modules.
- **Emitter.** `progc` prints this form for the paper units (`trace_norm_metric`, set from
  `is_paper`). `widen_outcomes` relaxes each `Pr[…]` conjunct and refuses `=` and `≠`. The other 19
  corpus units are byte-identical. A spec budget prints floor division as `//` for every unit;
  only the paper artifacts had one. Test: `compiler/test/trace_norm_emission.ml`.
- **Counting.** `RequestCount` computes a body's synthesis requests before instantiation.
  - A `CountE` binds loops and calls exactly as `inst` does.
  - A library part checked to request nothing (`LibRotFree`) counts `0` and is not entered.
  - `countOf_sound`: the count of the instantiated body is the `CountE` read at the point.
  - `WindowBudget` evaluates the windowed readout's count, `windowCount`. It bounds the printed
    `E` below by `δ · windowCount` when every `synthEps` entry is at least `δ`.
- **Depths.** `RequestBudget` does the same with each request's depth: a `ReqE` records the
  depth expression of every request, and `reqOf_sound` bounds the instantiated budget by the
  `ReqE` read under any weight `w` of depths with `eps q ≤ w e` for a request of depth `e`.
  - `CliffordTDepth.ctDepthEps e`: `0` for `e ≤ 3`, the larger of the two signs' word certificates
    for `4 ≤ e ≤ 32`, `2x(x + 1)` above, `x = π/2^e`. `ctEps_le_depth` proves every depth-`e`
    request of the policy costs at most that.
  - `WindowBudget.windowLoopR` is the readout's `ReqE`; it reads `windowWeight w`, and
    `windowBound_ge_weight` bounds the printed `E` below by it when `synthEps[d] ≥ w d`.
  - `EndToEnd` now concludes `ε ≤ budget (ctEps aenv) Gp`, the certified budget itself; the
    uniform `2·10⁻⁹ · countAll Gp` follows from it by `ct_budget_le`.
- **CainXu2026** (`Audit/CainXu2026/Semantic/Compilation/PrintedSpec.lean`).
  `artifact_meets_printed_spec` proves the parsed `spec program:` row of `CainXu2026.qppm` for
  the artifact's channel under `ctPolicy`: `‖Tr_anc (ρ' − σ)‖₁ ≤ E` and
  `Pr[ ehGoodPair(…) ∧ … ≠ 0 ] ≥ 1/16 − E`. Its hypotheses are:
  - those of `artifact_meets_spec_e2e`, stated with the parsed row;
  - the context's `synthEps` table is at least the certified error of a request of each depth,
    `synthEps[d] ≥ ctDepthEps d` (it was a uniform `2·10⁻⁹` before 2026-09-27).

  Only the standard axioms are used.
- **Scale.** At an RSA-2048-sized point (`nA = 2048`, 3072 exponent bits, `wExp = 4`), the readout
  makes 7,859,712 synthesis requests, 96.5% of them deeper than 32 and dropped. With
  `synthEps = ctDepthEps`, `E ≈ 1.81·10⁻⁴` and the proved success bound is `Pr ≥ 0.0623`
  (`1/16 − E`). The uniform `2·10⁻⁹` binding gave `E ≈ 0.0157` and `Pr ≥ 0.047`. This point is
  illustrative; the audit's parameter points are smaller. `scripts/cliffordt/iqft_budget.py`
  compares `E` with the exact worst case at small points.
- **GE2021** (`Audit/GidneyEkera2021/Semantic/Compilation/PrintedSpec.lean`), on the multi-piece
  runway source (45 gadgets). The same theorem for `GE2021.qppm`, after porting the admission
  contracts to the runway layout (`Admission/Runways.lean`, and multi-piece `Runway`/`Geo`) and
  `EndToEnd` to `GERunway.rw_top_semantic`.
- **Gidney2025** is not regenerated: its source spec has uncommitted edits by another session,
  and `progc --check` already differs.

### Logical errors on every row: the located noise specification (2026-10-04)

Since 2026-10-04 every unit (the three papers and every `FormalRV/Examples` unit, libraries
included) carries this block, and EVERY spec row states its own synthesis and logical error:

    noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
            prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
            idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
            frame                      : Φ~ = Φ
            N_L = …     N_T = …     N_I = V     NL_g(…) = …     NT_g(…) = …

    spec g:      ensures A  within ||Tr_anc(.)||_1 <= E_g + 2 * (pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I)
                 outcomes Pr[ P ] ≥ q - E_g - (pL * NL_g(xs) + pT * NT_g(xs) + pI * N_I)
    spec program: … E + 2 * (pL * N_L + pT * N_T + pI * N_I) … and the outcomes likewise

`E_g` is left out when the gadget makes no synthesis request; an `=` outcome is printed as its two
relaxed one-sided bounds; a record-conditioned row reads `ensures {{…}} given … within …`.

- **Model** (`Descent/Passes/LocatedNoise.lean`). A *location* is one charged step (measurement,
  `|Y+>`, magic state) or one idle carrier-round. The realised run is the ideal program with a
  channel `N` after each charged step and at each idle location, each within `2p` of the identity
  on every observable (a stochastic fault of probability `p` is). Nothing is assumed about
  independence or about the noise being stochastic. The errors ADD (`LocatedAs.close`): a
  realisation is within `2·(pL·N_L + pT·N_T + pI·N_I)` on every observable, and an outcome
  probability moves by at most half that (`outcomes_transport_half`). This replaces the product
  form below, which was sound but vacuous at realistic rates.
- **No extra hypothesis** (`LocatedIdeal.lean`, `LocatedAdmit.lean`). The well-formedness check
  that makes every located realisation trace-preserving, and the ideal run a located realisation,
  follows from compilation, admission, the layout and the footprint fit
  (`groundOKB_of_admitted`, `located_ideal_of_admitted`).
- **`N_I` is free at this layer.** A `.qppm` has no time, so the number of idle locations is the
  quantity `V`, which the schedule (`.sysprog`, VM location counts) must bound.
- **Program rows proved**: `artifact_meets_printed_spec` in each paper's
  `Semantic/Compilation/PrintedSpec.lean`, for every located realisation; Gidney2025 also at the
  RSA-2048 paper point (`Semantic/Validation/PaperPointEndToEnd.lean`).
- **Gadget rows** (`Descent/Passes/{GadgetRow,GadgetRowGiven,LibRows,LibRowsRead}.lean`,
  `Audit/<paper>/Semantic/Compilation/GadgetRows/`). `gadget_row_located`: a compiled gadget meets
  its printed row wherever its SOURCE row holds and its call is admitted and fits; the per-gadget
  table, freshness and transport facts are kernel-checked over the whole library. Per paper:
  `ge2021_gadget_rows` (45/45 rows), `cainxu2026_gadget_rows` (58/58), `gidney2025_gadget_rows`
  (51/53, the 6 `given` rows included; the 2 rows with no source spec print `ensures unspecified`).
  **Open:** the source-row premise. Most gadget rows of the papers are proved at the source only in
  the weaker `Block` form (no outcomes); full-strength source rows exist for 2 GE2021, 0 CainXu2026
  and 3 Gidney2025 gadgets, which are instantiated.
- **Spec text** (`Descent/Passes/SpecText.lean`, `Audit/<paper>/Semantic/Compilation/SpecText.lean`):
  every row of the artifact is the source row transported by P8 with its own terms (kernel theorem
  on parsed rows, elaboration check on text); no mismatch in any unit.
- **Readers**: `QParamSpecPPM/NoiseSurface.lean` (the four rate lines, `N_I`),
  `QParamSpecPPM/TraceNormSurface.lean` (`given` and `unspecified` rows; `qppm_locrow_def` adds the
  count functions to the row's table), `QParamSpecPPM/SourceRowSurface.lean` (the source's exact
  row beside the artifact's), `Compile/ArtifactRead.lean` (`idle`, `N_I`).
- **Emitter**: `compiler/lib/prog_to_qppm/noise_count.ml` (`gadget_lterm`, the `rev_`/`ctl_` names of derived
  gadgets' count functions), `compiler/lib/prog_to_qppm/progc.ml` (every row, every unit; tests
  `noise_emission`, `trace_norm_emission`).
- `scripts/noise/noise_counts.py --pL --pT --pI --NI` prints the located sum.

### Logical errors: the global noise specification (2026-09-27; superseded 2026-10-04)

A paper artifact now declares, once for all its gadgets, the logical error of each kind of PPM
instruction and the step counts its program is charged for:

    noise   measure, prepare |Y+>      : ||(Φ~ - Φ)(ρ)||_1 <= pL·tr(ρ)
            prepare |T>, prepare |CCZ> : ||(Φ~ - Φ)(ρ)||_1 <= pT·tr(ρ)
            frame                      : Φ~ = Φ
            N_L = …     N_T = …     NL_g(…) = …     NT_g(…) = …

and its program row carries the logical error as its own term, after the synthesis error `E`:

    ensures   A  within ||Tr_anc(.)||_1 <= E + ((1 + pL)^(N_L) * (1 + pT)^(N_T) - 1)
    outcomes  Pr[ P ] ≥ 1/16 - E - ((1 + pL)^(N_L) * (1 + pT)^(N_T) - 1)

- **Model** (`Descent/Passes/LogicalNoise.lean`). `Φ~` is the machine's realisation of one ground
  PPM instruction whose ideal channel is `Φ`: a channel with `‖(Φ~ − Φ)(ρ)‖₁ ≤ p·tr ρ` for every
  state `ρ` of the whole machine, so the error of a step includes the idle qubits while it runs.
  `NoisyAs` composes realisations as the allocator composes the instructions: in sequence, under a
  classically controlled `when` (a record read, which is classical), and under a placement.
- **Accumulation** (`NoisyAs.close`). A realisation is within `F − 1` of the ideal program on every
  observable, `F = Π (1 + p) = (1 + pL)^N_L · (1 + pT)^N_T`. It is a product rather than a sum
  because the ideal leaf commands are only known positive, not trace non-increasing (a `CNOT`
  whose control is its target is not a contraction), so an ideal step may carry the error before
  it forward by its own `1 + p`. `F − 1 ≤ e^{pL·N_L + pT·N_T} − 1`.
- **Counts through the pass chain** (`NoiseCount.lean`, `CliffordTNoise.lean`). Scoping preserves
  the counts; resolution replaces each synthesis request by the policy's block, which for the
  Clifford+T policy has at most `ctDepthL d` steps charged `pL` and `ctDepthT d` magic states
  (1128–1465 and 90–116 for `4 ≤ d ≤ 32`; 3 and 0 at `d = 2`; 8 and 1 at `d = 3`).
- **Counts in the specification language** (`NoiseRender.lean`). `renderLin` writes a body's counts
  as `c + t₁ + …`: leaves summed, a call as its count function, a loop as `Σ` (guarded when it does
  not start at `0`), a decided branch as `if`, a request as `synthBits[d]` / `tSynth[d]`.
  `renderLin_sound` (induction on the instantiation fuel) proves the expression is at least the
  count of the instantiated program, recursion included. The count functions live in the noise
  block, not the file's `define` table, so the row's other clauses are read unchanged.
- **The row** (`NoisySpec.lean`, `NoisyCongr.lean`, `NoisyPrinted.lean`). `NoisyRow` is
  `TraceNormRow` for a realisation. `noisyRow_ext` derives it from the pass chain's contract, read
  in a context that binds `pL`, `pT`, `N_L`, `N_T` (`withNoise`); the other clauses do not read
  them (checked by the kernel on structurally recursive mirrors of `varsOf`, since `SExpr.varsOf`
  is well-founded and does not reduce in the kernel).
- **Emitter** (`compiler/lib/prog_to_qppm/noise_count.ml`, test `compiler/test/noise_emission.ml`). It mirrors
  `renderLin` tree for tree; the kernel pins `noise_tables` and `noise_program` compare the parsed
  block with Lean's rendering of the parsed artifact. The OCaml `.qppm` reader accepts the `noise`
  header (`qppm_parse.ml`).
- **The translation-validation reader** (`Compile/ArtifactRead.lean`, 2026-09-28).
  `ArtifactRead.source` parses the block into `SourceFile.noise` (`QParamQEC.Syntax.NoiseDecl`):
  - the rate lines, as instruction kinds and a bound `rate p` or `exact`;
  - `N_L`, `N_T` and each count function, as `NoiseExpr` trees in exactly the grammar
    `noise_count.ml` prints.

  A malformed block, a second block or a count function named twice fails the whole read. All
  three paper blocks read (90, 116 and 106 count functions for GE2021, CainXu2026 and
  Gidney2025), and every count line prints back to its own text. Test:
  `Examples/CompilerExport/NoiseBlockRead.lean`.
- **Proved** for both paper artifacts: `artifact_meets_printed_spec` in
  `Audit/{GidneyEkera2021,CainXu2026}/Semantic/Compilation/PrintedSpec.lean`, for every
  realisation on a machine with rates `pL, pT ≥ 0`, with `synthBits[d] ≥ ctDepthL d` and
  `tSynth[d] ≥ ctDepthT d`. Only the standard axioms are used.
- **Numbers** (`scripts/noise/`). At an RSA-2048-sized GE2021 point, `N_L = 6.3·10¹²` (random
  tables; `1.2·10¹³` with every table bit set) and `N_T = 2.2·10¹⁰`. The lookups dominate `N_L`:
  each set table bit is a controlled write, compiled to 9 logical measurements. The bound stays
  below `1/16 − E` for `pL ≲ 10⁻¹⁵` together with `pT ≲ 10⁻¹²` (e.g. `L = 0.028` at `10⁻¹⁵`,
  `10⁻¹²`); at `pT = 10⁻¹¹` the magic-state term alone exceeds `1/16`. CainXu2026 at the
  corresponding point: `N_L = 6.9·10¹²` (`1.3·10¹³`), `N_T = 9.5·10¹⁰`, so it needs
  `pT ≲ 10⁻¹³` (`L = 0.017` at `pL = 10⁻¹⁵`, `pT = 10⁻¹³`). The script's evaluation of the printed
  count functions matches Lean's direct count of the instantiated program exactly at a small point.

### Findings (2026-09-26)

The executable checks were run, by evaluation, on:

- DJ, Grover, MeasAdder, Lookup, and the five Pauli examples;
- GE2021 at two points: the zero-table point, and the valid point of
  `TableContractRegression` (`bits = 28`, `N = 437`, 5853 data wires, generated tables);
- a CainXu2026 point derived from it (5910 data wires);
- Gidney2025 at its admissible resource point (35,360 data wires).

Admission passes everywhere. A stricter register-discipline check also passes everywhere: every
gate and measured qubit is below the quantum width, and every record lies in the record register.
So at these points the artifacts mean their sources.

A sweep over 60 layout-consistent points per paper also passes for GE2021 and CainXu2026. The
layouts are packed tightly per `ge2021Layout`/`cxLayout`, with `bits ∈ 3..5`, `wExp, wMul ∈ 1..2`,
`numMults ∈ 2..5`, `ehL ∈ 1..2`, and `W ∈ {2, bits}`. A negative control confirms that the checks
fire: DJ with one data wire too few reports its last record and its branch, and with one quantum
wire too few reports the gates on the ancilla.

1. **The approximate outcome tolerance in the artifacts is vacuous.** The program specs of
   `GE2021`, `Gidney2025`, `CainXu2026` and `Shor` are all annotated
   `within probability <= 2^(2*dim) * Σ synthEps`. The factor comes from
   `OutcomeBudget.conservative_probability_budget`: an operator-norm error times an
   event-enumeration factor up to `2^dim · 2^dim`. At GE2021's valid point, `dim ≥ 5853`, so the
   tolerance is `2^11706 · Σ synthEps`, and the approximate success-probability claim says
   nothing. Under the data-observable metric the same step costs `Σ synthEps` with no dimension
   factor (`outcomes_transport`). **Resolved 2026-09-27** for the paper units: they print the
   success bound relaxed by the budget, `Pr[…] ≥ 1/16 - Σ synthEps`, and the bound is proved for
   CainXu2026 (see "The printed specification states what is proved").
4. **The printed budgets divided exactly.** `progc` printed a spec budget in the body surface,
   where `/` is floor division. The spec reader reads `/` as exact division over ℂ, and floor as
   `//`. So `nA·((m·wExp)/nA)` in the GE2021 and CainXu2026 `within` bounds meant `m·wExp`.
   - The inner range `i + m·wExp − nA·⌊m·wExp/nA⌋` became `i`, and the printed budget became
     `Σ m . Σ i < wExp . 3·i·synthEps[…]`.
   - Whenever `wExp = 1`, as at GE2021's test point, that is `0`. The row then claimed an exact
     channel, while the artifact makes `3·Σ_j (j mod nA)` synthesis requests.
   - Fixed: spec budgets print `//`. `scripts/lean_checks/CheckQppmSpecs.lean` now flags a bare `/` in a
     bound.
2. **Gidney2025's library is not closed.** Six gadgets read program parameters as globals
   (`gPrimes`, `gApproxModexp`, `gOnePrime`, `gUnloop3Round`, `tailAfterPrimes`, `scatterBand`).
   The source elaborator resolves such a variable past the caller's formals, while `inst`
   resolves it through them, so the two semantics differ exactly when a caller's formal has the
   same name. A call-graph check finds no such capture. So the programs are right, but the chain's
   `GadgetsOK` excludes them; relaxing it to "no capture" would cover Gidney2025.
3. **The Gidney2025 artifact's specs are stale.** In the working tree, the `.qppm` specs of
   `maskedPhaseFlips` and `powerProductRelease` differ from the edited source, and two `.qppm`
   specs have no source counterpart. The source has uncommitted edits by another session. The
   pins cover gadget and program bodies only, so spec text in a `.qppm` is not checked.

All modules are built and registered in `FormalRV.lean`. `python
scripts/check_audit_layout.py` reports only the pre-existing missing
`FormalRV/Examples/Shor/Shor_LP2.qppm`.

### Migration

**Production runs on the pass chain (2026-10-02).** `Progc.compile_path` is now
P0 load → P1 `Prog_check.check_file` (any error refuses the unit) → P2 `Progc.elaborate` →
`Passes.to_ppm` (P3–P6) per body → P7/P8 `Progc.assemble`.

- **Deleted:** the fused traversal in `ppmc.ml` (`pending`, `push`, `flush_at`,
  `to_ppm_pending`, `loop_arm`, `Ppmc.to_ppm`) and the record-base fixpoint in `progc.ml`.
  `ppmc.ml` keeps the leaf tables the passes share (dictionary, merge, templates), the
  resource count and the printer.
- **Validation before the switch:**
  - all 22 corpus artifacts byte-identical between the fused and the pass-chain compiler,
    noise blocks included, and line-identical to the stored `.qppm` (`progc --check`);
  - `scripts/check_paper_generation.py`: the three papers `OK`;
  - `prog_passes check` (396 bodies run-maximal, artifacts identical), `ssa` (1,188 ground
    checks, 0 violations), `wf` (0 errors, 2 warnings, 340 obligations);
  - tests `pass_pipeline` (16 P1 negative controls, three of them for the sort `rec`),
    `call_compilation`, `loop_allocation`, `quantum_emission` pass; `fused_cx` prints the same
    output before and after.
- **No oracle is lost that Lean does not hold:** the fused compiler was the OCaml chain's
  regression oracle. The stored artifacts replace it, and Lean pins them to its own chain
  (`ArtifactIsTheCompilation`).

## 7. Next steps, in order

1. ~~Calls~~ — done (`GroundCall`, `ground_endpoint_calls`).
2. ~~Synthesis~~ — done for synthesis-only runs (`GroundSynth`, `ground_endpoint_synth`), with
   the observable error metric (`ObsError`, `ObsCapsule`), under which errors add.
   - ~~Non-vacuity of `SynthCert`~~ — done: truncation with `eps = 2|sin θ|(|sin θ| + |cos θ|)`
     (`SynthWitness`).
   - ~~A small certified error~~ — done: the Clifford+T policy `ctPolicy`, at most `2·10⁻⁹` per
     request, checked in the kernel and validated numerically (`CliffordTEndpoint`,
     `scripts/cliffordt/`).
   - ~~Mixed runs~~, where exact and synthesised rotations are in one merged run: proved
     2026-10-02 (`GroundMixed`: `mixed_sound`, `ground_endpoint_mixed`,
     `ground_endpoint_mixed_ct`). The admission of a run is the run check alone
     (`MixedOK`), and the error is `Σ eps` over its synthesis requests. Installed 2026-10-03.
3. ~~Retained-record branches (`cond`)~~ — done (`OCapsule.cond`, `GP.cond`, `cond_sound`).
   Measuring error by data observables removed the junk from the capsule, so no record
   protection is needed.
4. ~~**Admission, per paper.**~~ Done for GE2021 and CainXu2026.
   - ~~At one parameter point~~ — done: `GroundAdmit` checks admission by evaluation, and
     `groundFit` computes the layout fit. DJ is discharged end to end
     (`dj_artifact_means_source`).
   - ~~At every parameter point~~ — done by contracts (`AdmitContract`, `Admission/`), for both
     papers (`artifact_meets_spec_e2e`).
   - ~~The layout bound~~ — the end-to-end theorems conclude that the footprint exists, and hold
     at every layout it fits.
   - Gidney2025: ~~the "no capture" relaxation of `GadgetsOK`~~ is done (finding 2), and the
     artifact means its source at every admitted point (`artifact_means_source`). The contract
     table for its 53 gadgets, which would remove the admission hypothesis, remains. Its source
     row is open in the audit.
5. ~~Spec transport~~ — done (`SpecTransport`, `GroundSpec`), with GE2021 composed end to end
   (`artifact_meets_spec`).
   - ~~Print the proved bound in place of the vacuous `2^(2*dim)` one (finding 1)~~ — done for
     the paper units: `within ||Tr_anc(.)||_1 <= E` and `Pr[…] ≥ q - E`, proved for CainXu2026
     and GE2021 (`artifact_meets_printed_spec`).
   - ~~Check the spec text of an artifact against its source (finding 3)~~ — done 2026-10-04
     (`SpecText`, every row of every unit, per-paper kernel theorems).
   - ~~Relax `GadgetsOK` to "no capture" to cover Gidney2025 (finding 2)~~ — done (`NoCapture`).
6. **P2b in Lean.** Control elimination (the `!ctl!` twins), for `Shor`/`ShorLegacy`.
   - ~~Pins~~ — installed 2026-10-03 (`Descent/Passes/{P2b,P2bSlots,P2bEndpoint}`,
     `Examples/Shor/{ArtifactIsTheCompilation,GroundEndpoint}`: both artifacts are the chain's
     output after control elimination, 46 gadgets each).
   - ~~Checked slots~~ — the OCaml P1 checks the slots (`Prog_check.slot_diags`,
     `check_elaborated`) instead of trusting the table (owner decision 2026-10-02).
   - The semantic contract `ctrlElim_sound` (exact channel equality on inputs clean on the added
     wires) and `shor_artifact_means_source` (the Shor artifact against `Shor.prog` as written, at
     the witness) are proved in scratch, not installed (both have since been installed, in
     `FormalRV/Descent/Passes/P2bContract/ProgramMain.lean` and
     `FormalRV/Examples/Shor/SourceContract.lean`).
     Open: twin existence is checked per point; `cifPar`/`prim` under control are refused.
7. ~~**P2 hygiene in OCaml.**~~ Done 2026-10-02 (see Migration).
   - ~~Replace the record-base fixpoint with a P1 sort `rec`.~~
   - ~~Retire the fused `Ppmc.to_ppm_pending`.~~
