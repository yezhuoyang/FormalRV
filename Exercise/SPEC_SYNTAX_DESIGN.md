# THE SPECIFICATION SYNTAX — a design, not yet an implementation

**Status 2026-08-19: PROPOSAL.** Nothing here is built. Where this document and
`FormalRV/QParamSpec/Parser.lean` disagree today, the parser wins trivially — it has no spec syntax at all.

**Goal (owner, 2026-08-19):** a human-readable, textbook-style specification syntax living
*in the `.prog` file beside the program it describes*, Dafny-shaped, using Dirac / summation /
tensor notation, with quantifiers and logical operators, plus a dictionary-shaped resource
specification — and **the specification is not defined in Lean anywhere; it is parsed from the
program.**

---

## §0 THE RULING THAT MAKES THE GOAL ACHIEVABLE — read this first

"The spec is not defined in Lean" cannot mean *no Lean code participates*. `Prop` is a Lean type;
a parser emits bytes. Something must turn one into the other. The question is only **what** that
something is, and there is exactly one honest answer, because **the program already answers it.**

```
        THE PROGRAM (shipped, working)              THE SPEC (this design)
        ─────────────────────────────               ──────────────────────
  text  Exercise/programs/DJ.prog                   the SAME file
    │   FormalRV.QParamSpec.Parser.parseFile                   the SAME parser
    ▼
  DATA  Circ                    (an inductive)      SProp / SExpr / SState  (inductives)
    │   ToExpr Circ             (FromProg.lean:96)  ToExpr SProp            (new, same style)
    ▼
  LEAN  prog_def dj from "…"    (FromProg.lean:117) spec_def djSpecs from "…"  (new)
    │   Circ.toBaseCom ∘ c_eval (fixed semantics)   SProp.holds             (fixed semantics)
    ▼
        a channel                                   a Prop
```

`dj` is not "compared to" the parse of `DJ.prog` — it **is** that parse
([FromProg.lean:135-141](FromProg.lean#L135-L141)). The identical arrangement is available for
specs. What lives in Lean is **one fixed interpreter of the assertion language**, written once and
generic over every spec — exactly as `Circ.toBaseCom` is written once and generic over every
program. No `dj_W`, no `dj_S`, no `dj_A`, no `dj_R_count` is written in Lean ever again; each
becomes a projection of parsed data.

⇒ **`FormalRV/QParamSpec/DJ.lean`'s seven spec definitions get DELETED and become text in `DJ.prog`.**
That deletion is the deliverable and the acceptance test. If at the end of this work a `def dj_S`
still exists in Lean, the work failed.

★ **This is the only defensible answer to `SPEC_NORM.md:3`**, which is a standing owner ruling
reading *"Not a new assertion language."* This design must be justified as **making a missing spec
line a refusal, and binding each spec clause to its circuit at the surface** — not as expressive
power. Concretely (§6): omission of a category becomes a parse error; the spec and the program are
the same parse by construction; and four vacuity guards that no human writes get auto-emitted.
Every one of those is a *refusal mechanism*, not a notation. Adopting the notation without the
refusals would be re-litigating a closed ruling.

---

## §1 THE SURFACE

A `spec <unit>:` block is a top-level sibling of `gadget …:` and `program[…]:` — one new arm in
`parseFile`'s pass-2 dispatch ([Parser.lean:644-666](Parser.lean#L644-L666)). It is **not** nested
inside a gadget body: `parseBlock` returns `Circ × List String`
([Parser.lean:386](Parser.lean#L386)) and threading spec lines through it would change that type at
four recursive sites for no gain.

Lines are Dafny-shaped, one keyword per line, indented two spaces, **conjoined implicitly**.
Unicode is canonical, ASCII is accepted for every load-bearing token (the convention every tool
surveyed follows). `#` is unavailable — it opens a comment in this grammar.

### 1.1 The five categories, as five keywords

`SPEC_NORM.md`'s W → S → A → R → N becomes, in order:

| keyword | category | meaning |
|---|---|---|
| `requires` | W | parameter well-formedness. Pure arithmetic on `params`. |
| `assumes` | W′ | the **input-state** precondition. A separate keyword because `GadgetSpec.W : Nat → VarEnv → Prop` has **no state argument** — three incompatible spellings ship today. |
| `ensures` | S | the state action, as a Hoare post-condition or a Born probability. |
| `clean` / `not clean` | A | ancilla cleanliness, and its honest negative. |
| `resource { … }` | R | the dictionary. |
| `distinguishes` | N₁ | **non-vacuity, part 1.** Two parameter points the spec must tell apart — proof that the circuit *does something*. |
| `must fail at` | N₂ | **non-vacuity, part 2.** A named configuration where the spec is FALSE, *proved* false. |

⚠ **`distinguishes` / `must fail at` replace `SPEC_NORM.md`'s `moves` / `false at`, which are
jargon.** The concepts are the repo's single highest-value guard — it has adjudicated ~20
obligations as vacuous or refuted — but the names do not say what they mean, so they get spelled
out here:

* **`distinguishes`** blocks a spec that a **do-nothing program satisfies**. `Circ.skip` satisfies
  an astonishing number of plausible-looking postconditions; `groverProg.comReady = true` and
  "the zero cost vector must be REJECTED" are shipped limbs of exactly this. It is an `∃`, so it
  cannot be discharged by a tautology, and it names *both* lowerings, so it cannot be discharged
  without the circuit. ⚠ It must not be a mere instance of `ensures` — DJ's was, until a `CB ≠ CC`
  conjunct was added ([Spec/DJ.lean:591-599](Spec/DJ.lean#L591-L599)): without it the field followed
  from `S` by instantiation and guarded nothing.
* **`must fail at`** is the falsifiability requirement: *if you cannot name a configuration where
  your spec is false, you have not written a spec.* The polarity is fixed — the clause states the
  **claim**, and the record field is its **refutation** (`N_refuted : ¬ N_false_at`) — so a name
  reading as the negation is wrong, a collision already documented at
  [Spec/MeasAdder.lean:1232](Spec/MeasAdder.lean#L1232).

**Every one of the six must be present.** `none` is a legitimate value
(`clean none borrowed`); *omission is a parse error* (§6, `Err.specMissingCategory`). That is the
mechanism `GadgetSpec`'s 20 mandatory fields provide in Lean, lifted to the surface.

### 1.2 The state assertion language — Dirac, and what it desugars to

#### "Parametric" means THREE different things, and the notation must carry all three

| sense | example | mechanism |
|---|---|---|
| in the **program parameters** | `n`, `a`, `bits`, `N` | free — they are `GExpr` variables read from `VarEnv`, exactly as the circuit reads them. |
| in the **summation binder** | `Σ x < 2^n` | `sumOver`, whose bound is itself an `SExpr`, so the sum has `2^n` terms at symbolic `n`. |
| in the **amplitude family** | `∀ α. Σ x < 2^d. α(x)·\|x⟩` | an **amplitude binder**. This is the one that gets forgotten, and it is what makes composition and iteration legal. |

★ **The amplitude binder is not optional.** Lookup's `S` is `∀ (α : Nat → ℂ), c_eval C (pureVec dim
(inVec … α f)) = pureVec dim (outVec … α f)` ([Spec/Lookup.lean:509](Spec/Lookup.lean#L509)) —
"whatever superposition you hand it, the amplitudes come through untouched", *which is linearity and
is the whole content of the line*. Grover's per-iteration contract is `∀ α, conjBy G (superOf … α …)
= superOf … (l1Update n s α) …`; without the `∀ α` you cannot apply the iterate `k` times. A ket
grammar with only concrete amplitudes cannot state either.

#### The grammar is LAYERED, and the layering is what makes `⊗` sound

```
  ⟨band⟩   ::= q[e₁, e₂)  |  q[e]  |  c[e₁, e₂)  |  c[e]     -- half-open wire slice / one wire

  ⟨writer⟩ ::= |⟨sexpr⟩⟩_⟨band⟩         -- register holds a value
             | |0⟩_⟨band⟩  |  |1⟩_⟨band⟩
             | ⟨writer⟩ ⊗ ⟨writer⟩       -- ASCII: (x)   — bands must be DISJOINT

  ⟨ket⟩    ::= ⟨writer⟩
             | ⟨sexpr⟩ · ⟨ket⟩                        -- scalar amplitude (ℂ-valued)
             | Σ ⟨v⟩ < ⟨sexpr⟩ . ⟨ket⟩                -- ASCII: sum v < e .
             | ⟨ket⟩ + ⟨ket⟩
             | ⟨ampvar⟩( ⟨sexpr⟩ )                    -- an amplitude-family application

  ⟨assert⟩ ::= {{ ⟨ket⟩ }}  |  forall amp ⟨ampvar⟩. ⟨assert⟩
```

★★★ **`⊗` IS LEGAL BETWEEN WRITERS ONLY, AND THAT RESTRICTION IS THE DESIGN.** A writer denotes a
**band-writing function** `(Nat → Bool) → (Nat → Bool)` — it sets its own band and *leaves every
other wire alone*. That is literally `writeAddr`:

```lean
def writeAddr (addrBase d k : Nat) (f : Nat → Bool) : Nat → Bool :=
  fun w => if addrBase ≤ w ∧ w < addrBase + d then k.testBit (w - addrBase) else f w
```

so **`⊗` on writers is function composition**, and it is total, associative, and needs no Kronecker
product. `⊗` between two *superpositions* would be a genuine tensor, which §1.2's opening paragraph
shows does not exist in this repo — so the grammar **cannot express it**, by construction rather
than by a check. The user is pushed to the form the repo can prove things about:

```
    (Σ x<N. α(x)·|x⟩_A) ⊗ (Σ y<M. β(y)·|y⟩_B)      -- REFUSED: ⊗ between kets
    Σ x<N. Σ y<M. α(x)·β(y) · (|x⟩_A ⊗ |y⟩_B)      -- WRITTEN THIS WAY; inside the binders
                                                    -- both operands are writers, so ⊗ is legal
```

#### The denotation, in three lines

```lean
  ⟦·⟧_w : SWriter → VarEnv → ArrEnv → (Nat → Bool) → (Nat → Bool)
  ⟦·⟧_k : SState  → VarEnv → ArrEnv → (dim : Nat) → (Nat → Bool) → StateVec dim

  ⟦ W ⟧_k        dim f = f_to_vec dim (⟦W⟧_w f)
  ⟦ e · K ⟧_k    dim f = ⟦e⟧_ℂ • ⟦K⟧_k dim f
  ⟦ Σ x<N. K ⟧_k dim f = ∑ x ∈ Finset.range ⟦N⟧, ⟦K⟧_k dim f     -- with x bound in env
```

and `{{ P }} g {{ Q }}` at the density boundary is
`∀ f, ⟨assumes⟩ f → c_eval C (pureVec dim (⟦P⟧ dim f)) = pureVec dim (⟦Q⟧ dim f)`.

**This is `inVec` / `outVec` generalised and nothing more** — Lookup's pair
([Spec/Lookup.lean:436-442](Spec/Lookup.lean#L436-L442)) is the one worked instance in the tree and
is exactly `Σ k < 2^d. α(k) · |k⟩_q[addrBase,addrBase+d)` in this notation.

★ **THE `f` ARGUMENT IS THE FRAME, and it is why gadget-local specs are possible at all.** It is the
basis state of every wire the assertion does not mention. A writer preserves it; that is what lets
`spec djOracle` constrain `q[0,n)` and `q[n]` and say nothing about the rest of the machine. Drop it
and every spec becomes a whole-device spec.

⚠ **`|+⟩` and `|−⟩` ARE NOT WRITERS — they are sugar for one-bit sums**, and an earlier draft of
§1.3 wrote `|x⟩_A ⊗ |−⟩_B`, which does not typecheck in this grammar. It desugars to

```
    Σ b < 2. ((-1)^b / sqrt 2) · ( |x⟩_q[0,n) ⊗ |b⟩_q[n] )
```

which is legal, because inside the binder both operands are writers. Whether the surface keeps
`|−⟩` as *display* sugar is a taste call; it must not be a grammar primitive, or `⊗`'s soundness
argument collapses. ⚠ And note `|+⟩` has no named form in the repo at all — only the lemma name
`H_zero_eq_plus`.

⚠ **NORMALISATION IS NOT ASSUMED, DELIBERATELY.** `superOf` assumes neither normalisation nor
injectivity of the label map ([CircPairRail.lean:259-264](../FormalRV/Shor/ProgramAdapters/Semantics/Pair/CircPairRail.lean#L259-L264)),
and Lookup drops `∑|α k|² = 1` because both sides of `S` are degree-2 homogeneous in `α` — so no
proof can quietly lean on it. The DSL inherits this: a `1/sqrt(2^n)` factor is *written* when it
matters and carries no side condition.

⚠ **INJECTIVITY IS A NON-VACUITY GUARD, NOT A SIDE CONDITION.** Nothing in the denotation needs
`Σ x<2^n. |x⟩_A` to have `2^n` *distinct* terms — but if it does not, the sum silently collapses to
a shorter one. `bandAssign_inj` is the shipped "anti-collapse" theorem
([Ex1_ParallelH.lean:211](../FormalRV/QParam/Ex1_ParallelH.lean#L211)). ⇒ **auto-emit it** (§6) for
every `Σ` over a band, rather than making the author write it.

★★★ **THE TENSOR IS NOT A TENSOR, AND THIS IS THE DESIGN'S CENTRAL TECHNICAL COMMITMENT.**
`kron_vec` ([QuantumLib.lean:172](../FormalRV/Core/QuantumLib.lean#L172)) is **prefix-split only**
(`Fin (2^(a+b))`, index `i = high·2^b + low`); it *cannot* tensor two arbitrary disjoint bands
inside a `dim`-qubit register, and the repo has no `PiTensor`, no Mathlib `TensorProduct` on
states, and no separability predicate. So `⊗` **must desugar to a single band-writer over one
`Nat → Bool` assignment**, never to a `⊗` in Lean:

```
    ⟦ |x⟩_q[0,n) ⊗ |0⟩_q[n,n+k) ⟧  =  fun f => writeBand 0 n x (writeBand n k 0 f)
```

This is not a compromise — it is the repo's own idiom, already worked once in
`Lookup.lean`'s `inVec`/`outVec` pair ([Lookup.lean:436](Spec/Lookup.lean#L436)). The design
generalises that pair into a band-writer algebra and nothing more.

Consequently `⊗` between **overlapping** bands is a **parse-time refusal**, not a silent
approximation — `Err.specOverlappingTensor`. The syntax looks like a tensor product; it means a
disjoint-band assignment, and the disjointness is checked, not assumed.

⚠ **ENDIANNESS MUST BE FIXED IN THE GRAMMAR, NOT INFERRED.** `funbool_to_nat` puts `f 0` at the
**MSB** of the whole register ([QuantumLib.lean:33](../FormalRV/Core/QuantumLib.lean#L33)), while
`bandAssign`/`writeAddr` are **LSB-first within a band**, and `recValueAt` reads big-endian off the
basis *index*. Six unconnected encodings across three endiannesses ship today. The grammar takes
`|x⟩_q[a,b)` to mean **LSB-first within the band** (wire `a` is bit 0), matching `writeAddr`, and
offers `|x⟩^R_q[a,b)` for the reversed reading. A spec that does not fix this is false by one bit,
silently.

### 1.3 Worked example — DJ, the whole file

```
params  n, a, rec

gadget djOracle[q: n+1](n, a):
  for 0 <= i < n:
    if (a >> i) % 2 = 1:
      CX(i, n)

spec djOracle:
  requires  n + 1 <= dim
            -- ⚠ CORRECTED BY THE CENSUS.  This line read `0 < n and a < 2^n`; NO oracle-level
            --   theorem consumes either.  `a < 2^n` is consumed EXACTLY ONCE in the whole
            --   column, at the LAST step of the PROGRAM's S.  See FormalRV/QParamSpec/Corpus/DJ/10_DJ.prog.
  assumes   none
  ensures   forall x < 2^n:
              {{ |x⟩_q[0,n) ⊗ |−⟩_q[n] }}
              {{ (-1)^(djF(n, a, x)) · |x⟩_q[0,n) ⊗ |−⟩_q[n] }}
              -- ⚠ |−⟩ is DISPLAY SUGAR: it is not a writer, so it desugars to the
              --   one-bit sum  Σ b<2. ((-1)^b/sqrt 2) · (|x⟩_q[0,n) ⊗ |b⟩_q[n]).  See §1.2.
              -- ⚠⚠ CORRECTED: this line named `bitDot`, WHICH DOES NOT EXIST IN THE TREE.  The
              --   repo's function is `djF n a x : Bool`.  And the shape itself is NOT SHIPPED:
              --   the shipped oracle fact is the OPERATOR identity `oracle_eq_zprod` on the
              --   |−⟩ eigenspace, because when the oracle fires the input band is |+…+⟩, not a
              --   basis state.  The triple is derivable but is not a theorem.
  clean     none borrowed
  resource  { clifford: popCountBelow(n, a) }
  distinguishes  n = 1, a = 1  from  n = 1, a = 0
  must fail at   refused because no gadget-level spec object for djOracle ships at all
            -- ⚠⚠ CORRECTED: this line read `n = 1, a = 2`, which the repo's own facts REFUTE.
            --   There the oracle emits NO CX (#guard) and `djF 1 2 x = false`, so a djF-phrased
            --   oracle contract is TRUE at that point.  W5 falsifies the PROGRAM's S — whose RHS
            --   branches on `a = 0` rather than on "f_a is constant" — not the oracle's.

program[q: rec + n, c: n]:
  ...

spec program:
  requires  0 < n  and  n + 1 <= dim  and  rec + n + n <= dim
            and  n < rec  and  a < 2^n
  assumes   {{ |0⟩_q[0,dim) }}
  ensures   Pr[ c[0,n) = a ] = 1
  clean     q[0,n) returns |0⟩
            q[n]   returns |−⟩
            not clean q[n] as |0⟩
  resource  { clifford: 3*n + 2 + popCountBelow(n, a),  meas: n,
              depth:   refused because the shipped value is a CASE SPLIT and the RHS has no
                       conditional; the repo states that folding the two cases would be FALSE,
              qubits:  [0, n+1),  records: [rec+n, rec+2*n) }
            -- ⚠⚠ CORRECTED TWICE.  This read `depth: cite djDepth(n,a) on elaborate`.
            --   (a) `djDepth` DOES NOT EXIST.  (b) WRONG OBJECT: DJ's counts AND depth are both
            --   proved on `Circ.pevalAt` with loops SYMBOLIC, so DJ is single-object and owes NO
            --   weld — and `on elaborate` is the only object annotation, so the surface cannot
            --   say so.  See §10.2.
  distinguishes  n = 3, a = 1  from  n = 3, a = 0
  must fail at   n = 1, a = 2, rec = 2
```

★★★ **NOTE WHAT THE `ensures` LINE IS NOT.** The shipped `dj_S`
([Spec/DJ.lean:444](Spec/DJ.lean#L444)) reads

```lean
    probAllRecordsZero … = if djA env = 0 then 1 else 0
```

and that conditional is **an artifact of a weak spec, not a fact about Deutsch–Jozsa.** For the
linear oracle `f_a(x) = a·x`, `H^n U_f H^n |0⟩` is `|a⟩` *deterministically* — so the honest
statement is `Pr[c[0,n) = a] = 1`, which is strictly stronger, has no case split, and is
∀-parametric with no branch. The shipped form only asks about the **all-zeros outcome**, and asking
about one outcome instead of the distribution is exactly what forces the `if`. DJ.lean's own authors
felt this: `dj_decides_constancy` ([:815](Spec/DJ.lean#L815)) exists solely to recover the
conditional-free `↔` ("record band all-zero ⟺ `f_a` constant") from it.

⇒ **DESIGN RULE: a conditional in a spec RHS is a smell.** It nearly always means the spec is
asking about one outcome rather than stating the distribution law. `Pr[c = e(params)] = 1`, or a
total law `Pr[c = y] = f(y)`, first; a case split only when the *program* genuinely branches on a
compile-time parameter. The grammar permits `if`, and §6's checker should *flag* it in `ensures`
position — not refuse it, but make an author justify it.

Note also `ensures` on the *program* is a **Born probability**, not a ket — because the program
measures. That is forced, not chosen (§5.1).

---

## §2 THE LEAN ARCHITECTURE

Four new inductives, **all under `FormalRV/QParamSpec/`, none in the frozen tree.**

| type | purpose | notes |
|---|---|---|
| `SExpr` | spec-side arithmetic, ℝ and ℂ | embeds `GExpr` as a **leaf**, so the shipped `ToExpr GExpr` ([FromProg.lean:53](FromProg.lean#L53)) is reused verbatim. Adds what `GExpr` cannot express and must not gain (frozen): `popCount`, `sumRange`, `sqrt`, `sin`, `pi`, `ifThenElse`. Every constructor's denotation is a **shipped** function. |
| `SProp` | the logic | `rel` (`= ≠ < ≤`), `and or not imp iff`, `forallLt`, `existsNat`, plus semantic leaves the parser cannot otherwise reach (`bornBand`, `cleanAt`, `stateEq`, `chanEq`, `costKey`, `depthKey`, `spaceKey`). ⚠ NO `cite` — deleted, §4. |
| `SState` | the Dirac fragment | `ket`, `tensor`, `sumOver`, `scale`, `named`. |
| `SpecDecl` | one `spec` block | `{ unit, requires, assumes, ensures, clean, resource, moves, falseAt }`. |

All four `deriving Repr, DecidableEq` — needed by the round-trip gate and by `#guard`.
`ProgFile` gains `specs : List SpecDecl := []`, **defaulted**, so its `Inhabited` instance
([Parser.lean:163](Parser.lean#L163)) survives untouched. Nothing touches `GadgetDecl.toDef`
([Parser.lean:147](Parser.lean#L147)), so `GadgetDef` and `ProgramsQ`'s five `rfl` theorems are
untouched.

### 2.1 The denotation — the one piece of hand-written Lean

New leaf module `FormalRV/QParamSpec/SpecAST.lean`, containing **only** `Prop`- and value-valued `def`s
(so `check_semantics_rails.py`'s ratchet is satisfied even when `FormalRV/QParamSpec/` is brought inside
`SCAN_DIRS` — which it is not today, a known hole):

```lean
def SExpr.evalN : SExpr → VarEnv → ArrEnv → Nat
def SExpr.evalR : SExpr → VarEnv → ArrEnv → ℝ
def SExpr.evalC : SExpr → VarEnv → ArrEnv → ℂ

def SProp.holds  : SProp → Nat → VarEnv → ArrEnv → Prop
def SProp.holdsC : SProp → ∀ dim : Nat, VarEnv → ArrEnv → BaseCom dim → Prop
```

★ **The quantifier arm is the whole trick, and it is already shipped.**
`WireObligation.holds`/`underBinders` ([Parser.lean:868-875](Parser.lean#L868-L875)) is the repo's
only Prop-carrying-data precedent, and it is exactly this shape:

```lean
  | .forallLt v n b, dim, env, aenv =>
      ∀ x, x < n.evalN env aenv → SProp.holds b dim ((v, x) :: env) aenv
```

That single arm produces genuine nested `∀ x, x < n → …` propositions with **no `Expr` surgery** —
no `mkForallFVars`, no `mkSort levelZero`. There is no `Prop`-valued reflection anywhere in the
project to copy, and this is why none is needed.

⚠ **`holds` and `holdsC` must be split.** `GadgetSpec.W` has no state argument and
`GadgetSpec.A` has no `C` argument; a single denotation would not typecheck against the record's
fixed field arities.

### 2.2 Reflection and the command — clone `elabProgDef` exactly

`ToExpr SExpr / SProp / SState / SpecDecl` in the same one-line-per-constructor style as the five
shipped instances. A constructor added without a line is a **compile error at the `match`**, not a
silent omission ([FromProg.lean:36-38](FromProg.lean#L36-L38)). Then `spec_def name from "…"`,
identical in shape to `prog_def`. Three details are load-bearing and all three are already
verified in the shipped code:

- the hard-coded `"FormalRV/QParamSpec/"` prefix ([FromProg.lean:125](FromProg.lean#L125)) — builds run from
  the repo root;
- **`addAndCompile`, not `addDecl`** — otherwise `#eval`/`#guard` fail with "Failed to find LCNF
  signature" and every consumer becomes `noncomputable`;
- the **explicit universe level** `mkConst ``List [levelZero]`
  ([FromProg.lean:174](FromProg.lean#L174)) — omitting it is a *kernel* error, not an elaboration
  one.

★★ **Declare the DATA, not a bare `Prop`.** `spec_def` declares `djSpecs : List SpecDecl`; the
`Prop` is obtained in Lean as `(specOf djSpecs "program").W`. Do **not** declare a constant with
`type := mkSort levelZero`. Three reasons: whether `addAndCompile` accepts a `Sort 0`-typed value
is untested (it would need `addDecl`, losing LCNF); the data route keeps the object
`Repr`/`DecidableEq`-able, so `theorem specs_are_the_parsed_file : djSpecs = … := rfl` and `#guard`
remain possible; and the data route is the shipped `WireObligation` idiom.

### 2.3 Binding the spec to its circuit

```lean
noncomputable def specOf (ss : List SpecDecl) (unit : String)
    (prog : Circ) (genv : GadgetEnv) (aenv : ArrEnv) (o : Obligations) : GadgetSpec
```

called as `specOf djSpecs "program" FormalRV.QParamSpec.Programs.dj …`, where `FormalRV.QParamSpec.Programs.dj` is the
constant `prog_def` declared **from the same file**. The spec and the circuit are therefore the
same parse *by construction* — this is the mechanised form of "a spec carries its circuit".

⚠ Add a `rfl` pin so the binding breaks **loudly** if the program moves.
`FormalRV/QParamSpec/GroverRead.lean` was EXIT 0, every `#verify_clean` ACCEPT, every theorem true — and
proved nothing, because its `hC` hypothesis had become unsatisfiable at `Programs.grover`.

The eight *proof* fields stay a Lean-side `Obligations → GadgetSpec` function with slot pins for
partial progress. The spec is parsed; the **proofs** are of course still Lean.

---

## §3 THE RESOURCE DICTIONARY

`Cost` has exactly five fields, all defaulting to `0`
([GateLang.lean:1572-1582](../FormalRV/Shor/Program/GateLang.lean#L1572-L1582)) — so a dictionary
with omitted keys meaning zero is already the Lean syntax. `MeasAdder.lean:870` is *literally* a
dictionary today.

⚠ **THE FROZEN FIELD NAMES ARE NOT THE SURFACE KEYS.** `Cost`'s fields are `t`, `toff`, `cliff`,
`rot`, `meas`, where **`cliff` means Clifford gates (X / CX / H)** — an abbreviation that is not
self-describing and should never have reached a human-facing syntax. The surface spells them out
and the parser maps them:

| surface key | `Cost` field | meaning |
|---|---|---|
| `toffoli:` | `toff` | **Toffoli count — the headline metric.** |
| `t:` | `t` | T gates (7 per Toffoli, this repo's convention). |
| `rot:` | `rot` | `Rz` rotations. |
| `meas:` | `meas` | measurements. |
| `clifford:` | `cliff` | X / CX / H. |

★ **`toffoli` has its own field for a reason, and it is the reason it must be the primary key.**
`GateLang.lean:1574-1578` records it: with `Rz` costed by index, a `T` gate contributes `t = 1`
without being a Toffoli, so **`t / 7` is not the Toffoli count in any program containing rotations**
— and the semi-classical QFT is nothing but rotations. Gidney21/25 and GE2021 all headline
Toffolis. Any resource spec for those columns leads with `toffoli:`.

⚠ **AND DJ IS A BAD FLAGSHIP EXAMPLE FOR EXACTLY THIS REASON.** DJ is Clifford-only: `djCost` is
`{ cliff := 3n+2+popCountBelow n a, meas := n }` with **zero** Toffoli and zero T. It was chosen in
§1.3 because it is the one *closed* exercise, not because it is representative. The resource
grammar must be validated against MeasAdder (`{ t := 7n, toff := n, cliff := 14n-6, meas := n }`,
[Spec/MeasAdder.lean:870](Spec/MeasAdder.lean#L870)) and Shor, which is where the interesting keys
and the `≤` relations live.

⚠ **`popcount(a, n)` IS NOT A GRAMMAR BUILT-IN, AND WAS WRONGLY SHOWN AS ONE IN AN EARLIER DRAFT.**
It is `popCountBelow n a` — "the number of set bits of `a` below bit `n`"
([Spec/DJ.lean:507](Spec/DJ.lean#L507)) — a *DJ-specific* helper that exists because that oracle
emits one `CX` per set bit of the secret. Lifting one exercise's counting function into the shared
grammar is precisely the mistake `SPEC_NORM.md` rule 7 warns about ("no ad-hoc abbreviations, no
private per-author vocabulary"). It reaches the surface as a **`define`** (§4), written out in the
file: `define popCountBelow(n, a) = sum i < n . (a >> i) mod 2`. The grammar's arithmetic is only `+ - · / ^ mod`, `sumRange`, and comparisons.

```
  resource { toffoli: e, t: e, clifford: e, rot: e, meas: e,  -- Cost keys, on the pevalAt object
             depth: e on elaborate,  width: e on elaborate,   -- Layering, on the elaborated object
             qubits: [e₁, e₂),  records: [e₁, e₂),            -- footprint, two-sided
             toffoli: <= e,  t: >= e,                         -- relations, not just equalities
             t: refused }                                     -- an honest "no entry"
```

Four things this must get right, each forced by a compiled fact:

1. **Relations, not just `=`.** Shor's `R` mixes `=` and `≤` in one conjunction
   ([Spec/Shor.lean:518](Spec/Shor.lean#L518)). Without `key: <= e` Shor is unstatable.
2. **A first-class `refused` state.** `cost_is_not_total_on_lowerable` is a *theorem* — `ctrl 0 (H 1)`
   lowers and has **no** cost; `xCtrlCost 3 = none` makes `costSym` `none` on the *entire* vanilla
   Shor program. A dictionary that defaults a missing key to `0` re-erects the
   `Circ.cost`/`supportsOf` `.getD` defect at the surface. `resource { toff: refused }` must be
   writable, and a program whose cost is `none` must be *required* to say so.
3. **Two objects, and a weld.** `cliff:`/`meas:` are proved on `Circ.pevalAt` (loops **symbolic**);
   `depth:`/`qubits:` are proved on `elabAt` (loops **unrolled**). Mixing them in one dictionary
   without a weld describes **two different circuits**. The surface carries `on elaborate` per key
   and the elaborator **auto-emits** the weld obligation when a block mixes objects — the
   `measAdder_R_same_object` pattern ([Spec/MeasAdder.lean:1037](Spec/MeasAdder.lean#L1037)), which
   `GadgetSpec` has no field for.
   ⚠ And loop bounds must **never** enter `rknown`: `Grover.lean:725` records that moving them
   yields a green record claiming a five-qubit Grover costs zero Toffoli.
4. **Space is two-sided.** An upper bound alone is satisfied by a gadget touching one wire. The
   `qubits:`/`records:` keys auto-emit **both** the bound and the covering clause, and must use
   `Circ.qubitWires`, never `Circ.wires` — that merge made the previous `measAdder_R_space`
   unsatisfiable.

**Keys that must be REFUSED, not approximated:** magic-state count, T-depth, ancilla *peak*,
wallclock/cycles, and any expected/probabilistic count. `Cost` has no probabilistic field and
`costN?` charges a `cif` body unconditionally, so every number is worst-case;
`MeasAdder.lean:846` records that inventing an expectation field "would be a second cost model".
An explicit refusal now stops a future author inventing one.

---

## §3.5 THE PROBABILISTIC SPEC — and why `Pr[c = e] = e'` is NOT enough

**The `Pr[…] = …` form shown in §1.3 is a special case and would not survive contact with the real
targets.** Checked against the one shipped spec that is actually shaped like Gidney21/25's
deliverable — `shor_S` ([Spec/Shor.lean:440](Spec/Shor.lean#L440)):

```lean
def shor_S (dim : Nat) (env : VarEnv) (C : BaseCom dim) : Prop :=
  ∀ r : Nat, FormalRV.SQIRPort.Order (look env "a") r (look env "N") →
    shorKappa / (Nat.log 2 (look env "N") : ℝ) ^ 4 ≤ shorSuccessProb dim env C r
```

where `shorSuccessProb = ∑ y ∈ Finset.range (2^m), r_found y m r a N * recProb dim m (rec+m) ρ y`
([:424](Spec/Shor.lean#L424)). Four features, **none** of which `Pr[c[0,n) = 0] = e` has:

1. **An inequality**, not an equation. Success bounds are `≥`, always. Nobody computes the exact
   success probability of period-finding.
2. **A sum over the whole outcome range**, weighted by a **classical post-processor predicate**
   (`r_found` — is `y` continued-fraction-good?) that is an external Lean function, not surface
   arithmetic.
3. **A quantified external hypothesis** (`Order a r N`) that pins a number-theoretic object.
4. **A different Born read-off**: `recProb` is a **density-diagonal sum under a big-endian band
   decoder** (`recValueAt`, [:208](Spec/Shor.lean#L208)) — *not* DJ's `probAllRecordsZero`.

⇒ **The event grammar must be:**

```
  ⟨prob⟩  ::= Pr[ ⟨event⟩ ] ⟨rel⟩ ⟨sexpr⟩            rel ∈ { = , <= , >= }
            | E[ ⟨sexpr-of-c⟩ ] ⟨rel⟩ ⟨sexpr⟩        -- expectation, for fidelity-shaped bounds
  ⟨event⟩ ::= c[⟨band⟩] = ⟨sexpr⟩
            | ⟨name⟩( c[⟨band⟩], ⟨sexpr⟩… )          -- a `define`d predicate on the outcome
            | ⟨event⟩ and ⟨event⟩ | ⟨event⟩ or ⟨event⟩ | not ⟨event⟩
```

`Pr[pred(c[…], args)]` denotes exactly `∑ y ∈ Finset.range (2^k), (if pred y args then 1 else 0) * recProb … y`,
which is `shorSuccessProb`'s shape with `r_found` in the hole. So Shor's `S` becomes surface text:

```
spec program:
  requires  exists r. Order(a, r, N)  and  …
  ensures   forall r. Order(a, r, N) ->
              Pr[ r_found(c[0,m), r, a, N) ]  >=  shorKappa / (log2 N)^4

  define Order(a, r, N)  = 0 < r  and  a^r mod N = 1
                           and  forall s < r. 0 < s -> a^s mod N != 1
  define r_found(y, r, a, N) = …   -- ⚠ the continued-fraction post-processor, and the
                                   --   single hardest `define` the ruling demands (§4.4.1)
```

★ **THIS, NOT DJ, IS THE SPEC THAT SHOULD DRIVE THE DESIGN**, and three consequences follow:

* **Canonicalise on `recProb`.** §5.5 notes three incompatible Born read-offs ship with no bridge
  theorems. The choice should be made by what Gidney21/25 and GE2021 need, which is the
  band-decoder form — **not** by DJ's `probAllRecordsZero`, which is a single-outcome special case.
  This reverses the tentative lean of the previous draft.
* **`r_found`, `Order`, `OF_post` must be `define`d** (§4). An earlier draft called them
  irreducibly external; the owner ruling of 2026-08-19 forbids that, and `Order` turns out to be
  three lines of ordinary arithmetic. `r_found` is the hard one — see §4.4.1.
* **`E[…]` is speculative.** Gidney25's headline is an infidelity bound, and the audit records
  that the paper's own `eq:max-infidelity` is **FALSE** (correct constant `2ε/S`,
  [Audit/Gidney2025/MainTheorem.lean:48](../FormalRV/Audit/Gidney2025/MainTheorem.lean#L48)).
  Before `E[…]` enters the grammar somebody must say which shipped Lean object it denotes; there is
  no expectation read-off in the tree today, and `Cost` has no probabilistic field. **Leave `E[…]`
  out of v1** and add it only against a named target theorem.

⚠ **HONEST LIMIT.** Whether this grammar covers *all* of Gidney21/25 is **not established** — those
columns were surveyed for state and cost vocabulary, not for a spec-shape census. The four features
above are what one shipped Shor-shaped spec demands. Before phase 5 commits, someone must do for
`FormalRV/Audit/Gidney2025/` and the GE2021 column what §1's requirement set did for the five
exercises: enumerate every distinct `S`-shape and check it against this grammar. **That census is a
prerequisite, not a follow-up.**

---

## §4 ⚠⚠ NO ESCAPE HATCH — `cite` IS DELETED, `define` REPLACES IT

**Owner ruling, 2026-08-19:** *"No escape hatch allowed. Everything must be explicitly defined
syntactically. Everything in the spec must be independent from Lean and well defined explicitly."*

An earlier draft of this section proposed `SProp.cite (name : String) (args : List SExpr)`, an
elaborator-resolved reference to any Lean declaration. **It is deleted.** The `QParamSpec/` census used
it **157 times** across 8 files, which is the evidence that it was not a pressure valve but
load-bearing structure — a grammar that names Lean is not a specification language, it is a
bibliography.

### 4.0 THE BOUNDARY, STATED PRECISELY

"Independent from Lean" means **no spec *text* may name a Lean declaration.** It cannot mean *no
Lean participates*: a parser emits bytes and `Prop` is a Lean type, so the *meaning* of
`{{P}} g {{Q}}`, `Pr[…]` and `returns |0⟩` is given by **one fixed interpreter, written once**
(§2.1) — exactly as `Circ`'s meaning is given by `toBaseCom ∘ c_eval`. What the ruling removes is
**per-spec** Lean dependence, and that is entirely achievable.

⇒ **Test to apply to any proposed construct:** *could a reader who has never opened this repository
determine what the spec asserts?* If the answer requires reading a `.lean` file, the construct is
illegal.

### 4.1 `define` — a small TOTAL functional language

```
  define <name>(<params>) = <sexpr>
  define <name>(0, …)     = <sexpr>          -- structural recursion: base case
  define <name>(k+1, …)   = <sexpr>          -- …and step, on the FIRST argument only
```

⚠ **RECURSION IS REQUIRED, NOT OPTIONAL.** `sum` and `fold` are not enough: `djF`
([Spec/DJ.lean:190-192](Spec/DJ.lean#L190-L192)) is structurally recursive, and so are `vFwd`,
`pyLoop2`, `loop2Step` and every value model in the Gidney columns. Accepting the ruling therefore
accepts a **small total functional language** in the spec layer. Owner-confirmed, 2026-08-19:
*"make it functional and easy to verify."*

**Totality is by construction, not by a termination checker:** recursion is permitted only on the
**first** argument, only in the `0` / `k+1` shape. That is `Nat.rec`, so every `define` is total and
the interpreter is a structural recursion with no fuel and no well-founded obligation.

Worked, faithful to the shipped Lean:

```
  define popCountBelow(n, a)  = sum i < n . (a >> i) mod 2
  define carryIdx(i)          = 3*i + 2
  define lt(x, c)             = if x < c then 1 else 0
  define Order(a, r, N)       = 0 < r  and  a^r mod N = 1
                                and  forall s < r. 0 < s -> a^s mod N != 1
  define djF(0,   a, x)       = 0
  define djF(k+1, a, x)       = ((a >> k) mod 2) * ((x >> k) mod 2)  xor  djF(k, a, x)
```

`Order` is **verbatim** `OrderAndContinuedFractionDefs.lean:11`, and `djF` is verbatim
`DJ.lean:190-192` — so the two hardest-looking citations in the suite are ordinary definitions.

### 4.2 WHAT THE 157 CITATIONS BECOME

| category | count | becomes |
|---|---:|---|
| **A** layout arithmetic (`carry_idx`, `pAt`, `bitAt`) | ~25 | **strided bands** + ordinary arithmetic. These were never escapes — they were cited only because `q[e₁,e₂)` cannot name a stride-3 register (§10.4). |
| **B** reference functions (`djF`, `popCountBelow`, `vFwd`, `pyLoop2`, `Order`, `Encodes`, …) | ~90 | **`define`**. |
| **C** circuit-term predicates (`dFrag`, `dSem`) | ~10 | **`refused`** — and this is a *correction*, not a loss. `dFrag : Circ → Bool` matches on AST constructors ([CircMzFragment.lean:751](../FormalRV/Shor/ProgramAdapters/Semantics/Measured/CircMzFragment.lean#L751)); `SPEC_NORM.md` rule 3 already forbids specs demanding a compiled term shape. |
| **D** the semantics itself (`c_eval`, `ProgramChannelMatchesMeasuredOracle`) | ~3 | the **channel-equation `ensures` form** (§10.4). `cite c_eval(c) = cite c_eval(embedU …)` in `60_GE2021.prog` was never a citation — it was the missing fifth form wearing one. |

### 4.3 THE RULING IMPROVES THE SPECS — a worked case

`50_Shor.prog`'s `ctrlCompare` read:

```
  ensures  forall basis f. {{ |f> }} … {{ |sqir_controlledCompareConst(f, …)⟩ }}   -- OLD, with `cite`
```

*"this circuit computes whatever that SQIR function computes."* It names a Lean declaration **and**
it is a reference-implementation spec, which `SPEC_NORM.md` rule 2 independently forbids. Written
explicitly it becomes a **value** statement:

```
  ensures  forall x < 2^bits. forall v < 2:
             {{ |x⟩_q[q+2, q+2·bits : 2] ⊗ |v⟩_q[flag] ⊗ |1⟩_q[ctrl] }}
             {{ |x⟩_q[q+2, q+2·bits : 2] ⊗ |v ⊕ lt(x, c)⟩_q[flag] ⊗ |1⟩_q[ctrl] }}
```

Strictly more informative, and readable without opening a `.lean` file.

### 4.4 ⚠ WHAT THIS COSTS — stated before anyone starts

1. **Number theory moves into the `.prog` file.** `EHGoodPair` (Ekerå–Håstad's continued-fraction
   good-pair predicate) and `BasicSettingRelaxed` must be written out in `define`. Definable, but a
   substantial block of arithmetic in a program file.
2. **The interpreter grows.** `SProp.holds` must now also evaluate a user-defined recursive function
   environment. Still one fixed interpreter, but no longer a small one.
3. **A definition can be WRONG, and nothing checks it against the Lean it replaces.** `define
   djF(…)` that mis-transcribes `DJ.lean:190` yields a spec that is self-consistent and false of the
   intended function. ⇒ **A `define` must carry a `#guard`-shaped agreement test** at small
   parameters against nothing at all — or the migration must be done once, per definition, with a
   one-off Lean equality theorem that is then deleted (the `dj_is_unchanged` pattern,
   `Programs.lean:27`). This is the single largest new risk the ruling introduces and it is not
   optional.
4. **~10 units lose their `ensures` entirely** (category C), and must be honest refusals.

### 4.5 NOTATION FIX — `⊗`, not `(x)`

The ASCII alias `(x)` for the tensor is **withdrawn**. It collides visually with a binder named `x`,
which is the most common binder in the suite, producing lines like
`sum x < 2^n . |x⟩_q[0,n) (x) |0⟩_q[n]`. The repo already uses `·  →  ⨾  ★  ⚠` freely. **`⊗` is the
only spelling.**

---

## §5 WHAT THIS CANNOT DO — the honest limits, stated before any code is written

These are compiled facts about the current tree, not pessimism. Each would have to be closed by
*new mathematics*, not by parser work.

1. **Ket post-conditions cannot cross a measurement — and all five programs measure.**
   `toBaseCom` maps `.measure`/`.cif` to `Com.meas`, whose `c_eval` is a **sum** of two projected
   branches. `BasisPred` is provably not closed under `+`, and `htriple_cif` demands additivity.
   ⇒ A gadget's `ensures` may be a ket **only up to its first measurement**; the program-level
   `ensures` is a Born probability or a `bandMix`. This is why DJ's program spec above reads
   `Pr[c[0,n) = 0] = …` and not a ket. The pure form was already found *unsatisfiable* once the
   lowering honoured the record index — hence `bandMix`.

2. **`(-1)^{f(x)}` on a superposed input has no state-level form.** Only the *operator* identity
   exists (`cnot_minusProj`); `DJ.lean:1631` records the state form as unusable and a `2^n`-term
   sum as judged so. The `forall x < 2^n` basis-indexed form in §1.3 is the usable one — and by
   linearity it is the right specification of an oracle — but the *superposition* reading is a
   theorem someone must prove, not something the syntax delivers.

3. **Symbolic depth and width do not exist.** `Layering.opSupports` refuses `.call` and *evaluates*
   every loop bound. `depth:` and `width:` can therefore only ever be a ∀-quantified family of
   measurements on elaborated circuits — a different altitude from `cliff:`. Three of five
   exercises already carry this weakening and label it `⚠ELAB`. **Not repairable inside
   `FormalRV/QParamSpec/`**: the fix is a symbolic `opSupports`, and `FormalRV/` is frozen.

4. **Loop invariants at intermediate points are not attachable.** `elabAt` **is**
   `Circ.instantiate`, which unrolls every `forRange` into a `.seq` chain — the elaborated term has
   no loop to hang an invariant on. `HoareDensity` has 7 rules for a 17-constructor language, with
   **no leaf rule for X/CX/CCX/H/Rz** and none for `.measure`, `.ctrl`, `.ite`. Qafny's per-locus
   `invariant`+`separates` split is the most attractive idea in the external survey and lands on
   the weakest machinery in the repo. **Explicitly out of scope for v1.**

5. **Three incompatible Born read-offs and two incompatible cleanliness spellings ship, with no
   bridge theorems.** `Tr(PρPᴴ).re` over a band (DJ), `Tr(Pρ)` in ℂ (Grover), a density-diagonal
   sum under a big-endian decoder (Shor); and `P ρ Pᴴ = ρ` (DJ, Lookup) vs `P ρ = ρ` (Grover,
   MeasAdder). A single surface `Pr[…]` and a single `returns |0⟩` **must pick one each** — which
   is a genuine benefit of this work, since it forces the unification — but somebody then owes the
   agreement theorems on the states the specs actually reach.

6. **No partial trace over a non-prefix band.** `ptraceFirst` is prefix-only with zero consumers.
   `returns |0⟩` therefore means *projector support*, not a subsystem state. The syntax must not
   suggest otherwise.

---

## §6 WHAT THE ELABORATOR MUST GENERATE THAT NO AUTHOR EVER WRITES

This section is the justification against `SPEC_NORM.md:3`. None of Dafny, Qafny, Qbricks, SQIR,
CoqQ or qrhl-tool emits any of these, and an author writing Dafny-shaped clauses will not write
them by hand.

| # | auto-emitted with | the clause | the hazard it blocks |
|---|---|---|---|
| X1 | every `ensures` | `∃ C, … = some C ∧ 0 < comOps C` | `forRange "i" 0 2 skip` lowers to nested `useq`, is `≠ cskip`, and has **zero gates**. A shape test is documented as insufficient. |
| X2 | every state clause | the `∃ C` conjunct | `∀ C, lowering = some C → …` is **true the moment the lowering is `none`**. Added to Lookup by adversarial review, 2026-08-14. |
| X3 | every `depth:`/`width:` | `(opSupports …).isSome = true` | `supportsOf = (opSupports …).getD []`, so a refused walk gives `circDepth = 0` — a green depth number for a circuit nobody analysed. Compiled as `circDepth_is_vacuous_on_an_uninlined_call`. |
| X4 | every `qubits:`/`records:` | the **covering** clause beside the bound | an upper bound alone is met by a gadget touching one wire. |
| X5 | a mixed `resource` block | the R-count/R-depth **weld** | otherwise the two halves describe different circuits. |
| X6 | every gadget spec | the **frame** clause from the declared `q:`/`c:` footprint | Dafny's `modifies`. Owed by every gadget contract; stated today only inside MeasAdder's `∃ g`. |
| X7 | every `Σ` over a band | the **anti-collapse** injectivity fact (`bandAssign_inj`-shaped) | a `2^n`-term sum whose label map is not injective silently *is* a shorter sum, and every amplitude claim about it is then about a different state. |

Plus, at parse time (§7): **free-variable scope checking**, which does not exist today —
`ProgFile.params`/`arrays` are parsed and stored and their *only* consumer in the entire tree is
`Show.renderFile`. `GExpr.eval` returns `0` for an unknown name, so a spec asserting `∀ n, …` over
an undeclared `n` would silently be a statement **about zero**. This is the single most valuable
check in the design and it is nearly free.

---

## §7 REFUSALS, PRINTER, CI

Every new check is a **named `Err` constructor** with an arm in `Err.pretty` — a non-exhaustive
match is a compile error, so neither can be forgotten ([Parser.lean:896-979](Parser.lean#L896-L979)) —
and every refusal needs an **attributable** negative control in a new `ParserCheck` §11 that
**names the clause** and differs from an accepted fixture by exactly one token.

New refusals: `specMissingCategory`, `specUnknownKey`, `specFreeVar`, `specSlotOutOfRange`,
`specOverlappingTensor`, `specUnstatableRHS`, `specMixedObjectNoWeld`, `specRefusedKeyApproximated`.

**Three CI facts that constrain the whole design:**

- `check_one_grammar.py` fails on a second `parseFile` or `render`/`renderFile` under `FormalRV/QParamSpec/`
  **even if never called** — verified. ⇒ the spec parser lives *inside* `FormalRV/QParamSpec/Parser.lean` as
  `private` helpers named `parseSpecBlock`/`parseSProp`/`parseSExpr`, and prints from
  `FormalRV/QParamSpec/Show.lean`.
- `Show.roundTrips`'s comparison tuple ([Show.lean:155-162](Show.lean#L155-L162)) must gain
  `f.specs == f2.specs`. Without it **the printer can silently drop a spec** and the gate cannot
  see it. Unprintable shapes emit `<<UNPRINTABLE>>` so the round-trip goes RED rather than emitting
  plausible-looking illegal text.
- The acceptance gate runs as **`lake env lean FormalRV/QParamSpec/SpecCheck.lean`, never `lake build`.**
  Lake's module trace is the source hash plus imports' traces; a `.prog` edit does not invalidate
  the olean of a module using `spec_def`, and `include_str` was measured and does **not** fix it.
  A stale `spec_def` means a **stale spec**, which is strictly worse than a stale program.
- `check_prog_sole_source.py` gets a sibling, `check_spec_sole_source.py`, refusing any Lean
  `def <x>_W/_S/_A/_R_count/_R_depth/_N_moves/_N_false_at` under `FormalRV/QParamSpec/`. As with its model,
  this cannot be a Lean theorem — "no Lean definition of `dj_S` exists" is a statement about source
  text.

---

## §8 STAGING — each phase independently landable, each turns something red or green

| # | phase | deliverable | acceptance |
|---|---|---|---|
| **1** | `requires` only | `SExpr` + `SProp` (arithmetic/logic only), `ToExpr`, `spec_def`, `SProp.holds`, printer, round-trip, scope check | `dj_W`'s five clauses **deleted from Lean**, `spec_def`-sourced, and `dj_W_is_satisfiable` still proves. One negative control per new `Err`. |
| **2** | `resource` | the dictionary, `refused`, relations, the two objects + auto-welded | `djCost` and `dj_R_count` deleted; `measAdder_R_count`'s literal record becomes surface text. `#guard`s pass at the same points. |
| **3** | `clean` / `not clean` | `cleanAt` leaves; **pick one** of the two cleanliness spellings and prove the bridge | `dj_A`'s A1/A2/A3 deleted. The bridge theorem is the real work. |
| **4** | `moves` / `false at` | witness environments as data; the polarity convention enforced | `dj_N_moves`, `djEnvOverflow` deleted. |
| **5** | `ensures`, Born form | ⚠ **gated on the Gidney21/25 + GE2021 `S`-shape census (§3.5)**, which must run FIRST. Then: the `Pr[…] rel e` event grammar, `cite`d outcome predicates, canonicalise on `recProb`, prove the read-off agreements | `dj_S` deleted **and replaced by the stronger conditional-free `Pr[c = a] = 1`**; `shor_S` expressible as surface text. DJ closes end-to-end with **zero** spec definitions in Lean. |
| **6** | `assumes` + `ensures`, ket form | `SState`, the band-writer algebra, endianness fixed and proved | `djOracle`'s gadget-level triple. Grover's `superOf` transport. Lookup's `inVec`/`outVec` become surface text. |
| **7** | *(gated on 1-6)* | `GadgetSpec` repair: add `R_space` + `R_space_holds` + the weld field | SPECS.md calls `R_space` "the highest-priority repair". ⚠ Adding it retroactively invalidates all five existing slot pins, so it should land **with** this work, not after. |

**Phase 1 is the whole bet.** If `dj_W` cannot be deleted and re-sourced from `DJ.prog` with the
round-trip and the negative controls green, the architecture is wrong and the remaining phases
should not start. It touches no semantics, no frozen tree, and no proof — it is purely
parse → reflect → denote, and it either works in a week or it does not work.

---

## §9 RISKS

1. **The ket layer (phase 6) is the only phase requiring new mathematics**, and §5.1 means it can
   never cover a measuring program end-to-end. If the owner's mental model is "Dirac notation for
   the whole program", that model is refuted by `htriple_cif`, and it is better to know now.
   Phases 1–5 deliver the Dafny-shaped goal *completely* without it.
2. **Scope creep into a fourteenth semantics.** `check_semantics_rails.py`'s ratchet may only
   shrink, and it does **not** scan `FormalRV/QParamSpec/` — a known hole. This design must be built as if it
   did: `SpecAST.lean` defines `Prop`s and values only, never a `Circ → <semantic object>` map.
3. **Picking one Born read-off and one cleanliness spelling breaks existing proofs** in whichever
   lanes lose the coin-toss. Budget the agreement theorems; do not assume `simp` closes them.
4. **The build-cost figure in project memory is wrong and should not drive decisions.** The
   "3017 modules / 18 hours" number came from counting `.olean` mtimes, which undercounts >10×
   because Lake replays without rewriting. The measured full rebuild is ~40 min / ~8654 jobs, and
   `lake build Exercise` is ~14 min cold. The real argument against frozen-tree edits is **review
   surface**, not latency — which is why §7's `GadgetSpec` repair is schedulable at all.
5. **`SPEC_NORM.md:3` is a standing ruling.** If §6's refusal mechanisms are dropped as
   "polish", this work becomes exactly the new assertion language the ruling forbids. The refusals
   are the deliverable; the notation is the wrapper.
6. **★ THE DESIGN WAS ANCHORED ON THE WRONG EXERCISE, and this is the risk most likely to sink
   it.** DJ was used throughout the first draft because it is the one *closed* exercise — but it is
   Clifford-only (zero Toffoli), single-outcome, and its `S` is an equation, so it exercises
   neither the headline resource key (`toffoli:`), nor inequalities, nor summed events, nor cited
   post-processors, nor the band-decoder read-off. Every one of those is load-bearing for
   Gidney21/25 and GE2021, which are the actual targets. §3.5 corrects the probability grammar
   against `shor_S`; **the full `S`-shape census of the Gidney and GE2021 columns has not been
   done, and phase 5 must not start until it has.** Validate each phase against MeasAdder and Shor,
   not DJ.

---

## §10 ⚠⚠ WHAT THE `QParamSpec/` CENSUS REFUTED — corrections to this document

`QParamSpec/` transcribes **110 units across 8 columns** — all five exercises, both Gidney programs,
and a 12-gadget primer — every line anchored to a shipped `file:line`. It found **167 gaps**.
Synthesis: [`FormalRV/QParamSpec/QParam/99_GAPS.md`](../QParamSpec/99_GAPS.md). This section records what it proved
**wrong in this document**. Nothing below is a plan; it is an erratum.

### 10.1 ⚠⚠ WITHDRAWN — "§3.5 widens the probability grammar for Gidney21/25"

§3.5 widened `Pr[…]` specifically so it would survive contact with the Gidney columns, reasoning
from `shor_S`. **It does not reach Gidney 2025 at all.** That column has **no Born rail**: `c_eval`
yields a `DensityMat` and nothing maps it to an outcome probability; `probability_of_outcome` exists
only for state *vectors* (`MainTheorem.lean:116-121`). A missing **definition**, not a missing proof.
⇒ `program`, `gApproxModexp` and `gQftMeasure` all carry `ensures refused`, and the probabilistic
layer is validated against **exactly one column** (vanilla Shor). The §3.5 recommendation to
canonicalise on `recProb` stands for Shor and is unvalidated beyond it.

### 10.2 CORRECTED IN PLACE — four errors in this document's own DJ example

`bitDot` **does not exist** in the tree (the function is `djF n a x : Bool`); `djDepth` does not
exist either; `on elaborate` was the **wrong object** (DJ's counts *and* depth are both on
`pevalAt`, loops symbolic, so DJ is single-object and owes no weld); and `must fail at n = 1, a = 2`
for `djOracle` is **refuted by the repo's own facts** — there the oracle emits no CX and
`djF 1 2 x = false`, so a `djF`-phrased contract is *true* there. Also: `dim` is not a `params`
name, yet three of five `requires` clauses need it, so **§6's own free-variable check would reject
the DJ spec** unless `dim` is reserved.

### 10.3 ⚠ THE JUSTIFICATION IN §0 IS NECESSARY BUT NOT SUFFICIENT

§0 argues this work earns its place against `SPEC_NORM.md:3` by making a **missing line a refusal**.
The census found the obligations most in need of refusal **pass the grammar unchanged**:

```
  RelocUsesHighScratch n addBase       := addBase + n ≥ addBase + n      -- an x ≥ x
  MaskedPhaseFlipsNeedsPhaseClause     := ∀ f, f = f
  MulAccUsesShiftedConstant            := ∀ i, X = X
  ControlDisciplineIrrelevant k A B    := ∀ x, A x = B x                 -- satisfied by B := A
```

GE2021's own ledger splits that column's parameter-only obligations **14 content-free / 5 live**.
⇒ **A content-free line is not a missing line**, and nothing in six lines detects an `x ≥ x` or
records which side of an `ensures` is prover-supplied. The refusal argument must be widened to a
**content check**, or §0 overclaims.

### 10.4 GRAMMAR CHANGES NOW FORCED (each blocks real, shipped units)

| change | forced by | blast radius |
|---|---|---|
| **`clean … refused because …`** | six Gidney-2025 units | ★ do first — without it a missing cleanliness fact is silently spelled `none borrowed`, the exact failure this design exists to prevent |
| **a fifth `ensures` form: channel equation** `∀ρ, c_eval C ρ = …` | `probeSpec.S` (**the norm's own reference spec**), `uncompute_channel`, GE2021's `Stage5_RealisesRef` | all four current forms are basis-frame-indexed |
| **strided bands** `q[b, e : s]` | Gidney-2025's stride-3 frame | `q[e1,e2)` names **no** register in that column; `⊗`-soundness must be rechecked under it |
| **absolute record slots, or `mz(q)` as a primitive** | `Circ.mz q` uses the wire **as** the slot | the surface cannot spell the most common instruction in two columns; G25's feed-forward needs slots surviving gadget boundaries |
| **`distinguishes` over program/gadget substitution** | `hLayerCollapsed` vs `nparH`, the permuted-Toffoli `MAJ`, `eWin := m` vs `eWin := 0` | the repo's **best** controls are program-shaped, not parameter points |
| **per-key conditional resource values** | `rzLadder` is `{clifford:n}`/`{t:n}`/`{rot:n}` by `j`; `rungCell` `{t:2}`/`{rot:2}` by `k` | **both splits are theorems**; a flat dictionary is *wrong* at one branch |
| **an evidence tier per resource key** | GE2021Paper's entire resource column is `#guard` | printing `624` with no tier is a stronger claim than the repo makes |
| **a structural / circuit-valued category** | `G25ProgramSpec`'s head/tail laws | the **only** spec in the G25 column the program can falsify |

⚠ Also unstatable and *not* scheduled: expected-cost units (Gidney-2025's table is **expected**
Toffolis; `costN?` is worst-case — three different numbers at `rsaD`), comparative claims
("measured uncompute costs the compute Toffolis **plus nothing** vs **twice**"), errata
("this was false before the repair"), and global cross-gadget invariants ("every deferred phase is
paid exactly once", spanning four gadgets).

### 10.5 STAGING, REVISED

Phase 1 (`requires` only) is **unaffected** and remains the right first bet — no semantics, no
frozen tree, no proofs. Phases 3–6 must absorb §10.4 **before** they start; in particular phase 3
gains `clean … refused`, phase 5 gains the channel-equation form and cannot claim Gidney coverage,
and phase 6 gains strided bands. The `S`-shape census that §9 risk 6 said was a prerequisite **has
now been done** — this section is its result.

---

## §11 ⚠⚠ `refused` IS DELETED — a spec states what is TRUE, not what is PROVED

**Owner ruling, 2026-08-19:** *"I don't understand why there should be `refused`. Everything should
be explicitly syntactically defined. No need to be proved immediately!"*

**Adopted, and the ruling is correct.** `refused` was a **category error** and it was mine.

### 11.1 THE ERROR

`SPEC_NORM.md` is spec-first: you write the obligation, **then** discharge it. A specification
therefore has no business knowing whether a proof exists. But `refused` says exactly that —
*"nobody has established this yet"* — which is the state of the **proof effort**, not a property of
the **program**.

The tell is in the files themselves. `FormalRV/QParamSpec/Corpus/DJ/10_DJ.prog` carried

```
  depth:  refused because … on that object the value is
          if popCountBelow(n, a) = 0 then 4 else popCountBelow(n, a) + 5, and that number is
          not re-established for this key's object
```

⇒ **The content was written inside the refusal.** The circuit *has* a depth; the spec's job is to
say what it is. Whether the current tree can prove it on the right object is a different column.

### 11.2 THE SCALE OF IT

**435 `refused` lines across 8 files.** By line:

| line | count | what it must become |
|---|---:|---|
| `depth:` / `width:` / `qubits:` / `records:` | 187 | the value the program **has** |
| `ensures` | 28 | what the gadget **does** — `qubitSwap` is `{{\|u⟩_q[a] ⊗ \|v⟩_q[b]}} … {{\|v⟩_q[a] ⊗ \|u⟩_q[b]}}`, unproved but **true** |
| gate counts (`t:`, `clifford:`, …) | 37 | the count, obtained by counting the body |
| `must fail at` | 15 | **forbidden to refuse** — `SPEC_NORM.md`: *if you cannot name a configuration where your spec is false, you have not written a spec* |
| `distinguishes` | 8 | a real separation, or the `program … from program …` form |
| `clean` | 4 | the cleanliness property |

### 11.3 WHERE IT CAME FROM, SO IT IS NOT REINTRODUCED

§3 argued for "a first-class *refused* state" so that a missing cost could not default to `0` —
correct reasoning about the **cost model's partiality** (`cost_is_not_total_on_lowerable` is a
theorem). I then let it metastasise onto `ensures`, `clean` and both `N` lines, where it has no
such justification. ⇒ The `.getD`-defect argument justifies **not defaulting to zero**; it never
justified a general "unknown" value in a specification language.

### 11.4 WHAT REPLACES IT

* **Proof status** → the Lean side, where it already lives: §2.3's `Obligations → GadgetSpec`
  function with **slot pins**, so "4 of 10 discharged" is a *type*, not a tally.
* **Language limits** (higher-order `l1Update`, list `length`) → `99_GAPS.md`, and the grammar gets
  extended. §11.5 records the extensions this forced.
* **Circuit-term predicates** (`dFrag`, `LoadActUnloadPalindrome`, `ThreeLegChain`, `classicalFree`,
  `comOps`, `applyNatDefined`) → **deleted outright**. `SPEC_NORM.md` rule 3 forbids a spec that
  demands a compiled term shape; these were never specifications and refusing them dignified them.

### 11.5 GRAMMAR EXTENSIONS THE RULING FORCED

| extension | forced by |
|---|---|
| real leaf `exp e` | `shorKappa = 4·exp(−2)/π²` |
| **integer** leaf `floorLog2 e`, distinct from the real `log2 e` | Shor's bound divides by `(Nat.log 2 N)^4` — the **integer floor** log. **Different function**; a `define` using `log2` would read correctly and be **false** |
| a `define` may take and return an **amplitude family** | Grover's `l1Update : (Nat → ℂ) → (Nat → ℂ)` |
| `MIX <band> weights <e> of {{…}}` | a Z-basis measure-and-reset has branch weights equal to the input state's own squared amplitudes; the uniform `MIX` could not express it |
| array arity as a **property**, not a length: `∀ k. k ≥ 2^d → T[k] = 0` | `arrays` are total functions; there is no list type and no `length` |

### 11.6 ⚠ THE NEW RISK THE RULING INTRODUCES, STATED PLAINLY

`refused` was a **safe fallback**. Without it every line must commit, and

> **a stated property that is FALSE is far worse than one that is merely unproved.**

The exposure is concentrated in the 187 depth/width/footprint conversions: a depth is not a gate
count, and a claimed depth *below* the true one is a false parallelism claim that looks like a
result. Every such number must be **derived from the body or computed at small parameters**, never
guessed — and what was checked must be recorded. This replaces the old vacuity risk with a
soundness risk, which is a better trade only if the checking is real.

### 11.7 THE DEEPER LESSON

`QParamSpec/` was built as a **transcription of what the repo has proved**, which made it a proof
ledger wearing spec syntax — that is *why* it was 435 refusals deep. Written as specifications, the
files get **fuller, shorter and more useful**, and the gaps move to where they belong. The owner's
question exposed a framing error, not a notation preference.

---

## §12 ⚠⚠ `distinguishes` AND `must fail at` ARE DELETED — THE SURFACE IS FIVE LINES

**Owner ruling, 2026-08-19:** *"I don't think this is something a user cares about … If they are
necessary — for example to guarantee that the proof is non-vacuous — then these should be
IMPLICITLY GENERATED BY OUR SYSTEM, instead of by the user. The user just focuses on reading and
verifying the specification that really matters."*

**Adopted.** This is the same argument that killed `refused` (§11), applied one level up: a
non-vacuity witness is a statement about **the specification's quality**, not about the program.

### 12.1 `distinguishes` WAS ALREADY IMPLIED

DJ's spec says `Pr[c[0,n) = 0] = 1` at `a = 0` and `= 0` at `a ≠ 0`. Suppose the two lowered
programs were identical, `CB = CC`. Same circuit, same input `|0…0⟩`, same read-off band ⇒ **the
same probability** — contradicting `1` and `0`.

⇒ **`CB ≠ CC` — the very conjunct added to stop `N_moves` being a mere instance of `S`
([Spec/DJ.lean:591-599](Spec/DJ.lean#L591-L599)) — is itself a consequence of `S`.** And `Circ.skip`
plainly fails `Pr[c = 0] = 0`. **A positively and completely stated spec is non-vacuous by
construction.**

The repo needed the line only because its obligations are frequently *refusal-satisfiable*
(`∀ C, lowering = some C → …` is TRUE whenever the lowering is `none`) or guarded by a `W` nobody
showed satisfiable. That is a defect in how an obligation is **phrased**, and the repair is
structural (§12.3), not a line the author writes.

### 12.2 `must fail at` WAS THE WRONG SHAPE

It is *not* implied by the spec — a `requires` clause can be wholly redundant and the spec stay
true. Shor's `W5` is exactly that: provably a theorem of `0 < bits`, a precondition excluding
nothing ([Spec/Shor.lean:251](Spec/Shor.lean#L251)). But a **single** falsifying configuration does
not catch it either. The sharp property is **per clause**, and it too is generated, not written
(§12.3, obligation 2).

### 12.3 ★ WHAT THE SYSTEM GENERATES — the complete list

The author writes **five lines**. The elaborator emits every obligation below, and the author never
sees them unless one fails:

| # | generated obligation | the failure it blocks |
|---|---|---|
| 1 | **`requires` is SATISFIABLE** — `∃ dim env, requires dim env` | an unsatisfiable precondition makes *every* other line vacuously true. ⚠ This was **missing** from DJ until adversarial review added `dj_W_is_satisfiable` ([:667](Spec/DJ.lean#L667)). |
| 2 | **each `requires` clause is LOAD-BEARING** — for clause *i*, a configuration violating **only** *i* at which the spec fails | Shor's `W5`. This is DJ's attributable control `djEnvOverflow_violates_exactly_W5` ([:678](Spec/DJ.lean#L678)), generalised from one clause to all. Strictly stronger than the old `must fail at`. |
| 3 | **the program lowers and does something** — `∃ C, … = some C ∧ 0 < comOps C` | `forRange "i" 0 2 skip` lowers to nested `useq`, is `≠ cskip`, and has **zero gates**. A shape test is documented as insufficient. |
| 4 | **the `∃ C` plug on every state clause** | `∀ C, lowering = some C → …` is refusal-satisfiable. |
| 5 | **`(opSupports …).isSome`** on every `depth:` / `width:` / `ops:` key | `supportsOf = (opSupports …).getD []`, so a refused walk reports depth `0` — a green number for a circuit nobody analysed. |
| 6 | **two-sidedness** on every `qubits:` / `records:` key | an upper bound alone is met by a gadget touching one wire. |
| 7 | **anti-collapse injectivity** on every `sum` over a band | a non-injective label map silently shortens a `2^n`-term sum. |
| 8 | **the weld** when a `resource` block mixes `pevalAt` and `elabAt` keys | otherwise the two halves describe different circuits. |

⇒ **The `N` category does not disappear — it stops being the author's job.** Obligations 1–3 are
`SPEC_NORM.md`'s non-vacuity requirement, mechanised.

### 12.4 THE SURFACE, FINAL

```
spec <unit>:
  requires   <sprop> [and <sprop>]*
  assumes    <assert> | none
  ensures    <ensures-form>
  clean      <clean-line>+ | none borrowed
  resource   { … }
```

Five lines, all present, all about **the program**. Nothing about proofs, nothing about the
specification's own quality, nothing the user must invent to satisfy a checker.

⚠ **The mandatory-presence rule still holds** and is still the design's core refusal mechanism
(§0): omission of any of the five is a parse error, and `none` / `none borrowed` are legitimate
values. What changed is that the two lines the author could not honestly fill are gone.

---

## §13 THE GRAMMAR IS HARDENED — symbols, exact arithmetic, precedence, scope

**Owner ruling, 2026-08-19:** *"I don't really like the idea of using words such as `and`, `exists`
— directly use logic symbols. Only use words when really necessary. There must be unique meaning
for every symbol, and clear precedence or associativity rule."* Confirmed on the symbol set:
`∧ ∨ ¬ ∀ ∃ → ↔ ⊕ ⊗ Σ Π •`.

Definitive grammar: [`FormalRV/QParamSpec/QParam/00_GRAMMAR.md`](../QParamSpec/00_GRAMMAR.md). Four changes, each forced
by a defect an audit found in the previous draft.

### 13.1 ⚠⚠ EVERY OPERATOR IS NOW EXACT — this fixes FALSE CLAIMS, not a style complaint

The previous grammar reused `-` for **ℕ-truncated** subtraction and `/` for **floor** division, one
spelling each. Consequences found in shipped files:

| site | written | actually meant | actually said |
|---|---|---|---|
| `01_primer:145`, `20_Grover:85,147,176,227` | `ω(0 − n, …)`, `(0 − 2)·α(s)` | phase `−n`, coefficient `−2` | **`ω(0,…) = 1`, coefficient `0`** — Grover's reflection vanished |
| `70_Gidney2025:89` | `1 − 2^(Δ+2) / (2^(2t_B)·2^τ)` | a real factor | a **constant** |
| `70_Gidney2025:133` | `1 − 3/2^τ` | a success factor | **identically 1** for τ ≥ 2 |
| `60_GE2021` `ehFactor` | `sqrt` (real) | `Nat.sqrt` (floor) | a different function off the perfect-square locus |

⇒ **Six live postconditions were false**, produced *by the grammar*, within one rewriting pass.
This is precisely the risk §11.6 named when `refused` was deleted — and it landed immediately.

The repair is a numeric tower **ℕ ⊆ ℤ ⊆ ℝ ⊆ ℂ** in which nothing truncates silently:

```
  -    true subtraction; unary minus exists; negatives are ordinary values
  /    exact division        //   floor division        %    modulus
  sqrt log2   REAL leaves    isqrt ilog2   INTEGER leaves — different names, different functions
  bit(e,k)    the only bit accessor        max(0,e)    how you clamp, explicitly
```

⚠ Shor's success bound divides by `(Nat.log 2 N)^4` — the **integer** floor log. Writing `log2`
there is a false statement that reads correctly. That is why the two have separate names.

### 13.2 A PRECEDENCE TABLE EXISTS

Fifteen levels with associativity stated for each (card §3). Previously **none** was defined, so
`bit(a,k) * bit(x,k) ⊕ djF(k,a,x)` had two readings and the card fixed neither — disqualifying
under ruling 2 on its own.

⚠ `.` is now **only** a binder separator (`∀ v < e . P`); scalar-times-ket is `•`. The two shared a
symbol before.

### 13.3 EVERY NAME MUST BE BOUND — and `dim` is RESERVED

`dim` was applied in **7 of 8 files** while bound by nothing: `10_DJ.prog` declares
`params n, a, rec` and then uses `dim` nine times. It is now a **reserved** name — the ambient
device width, always in scope, never a `params` entry. It cannot be a parameter because it is not
the program's property; it is the machine's.

Every *other* free name is a parse error. That catches `off`, `i`, `Tanf`, `Pmod`, `Pm1`, all of
which appeared unbound. **Array indexing `T[e]` is now in the grammar** (it was used but absent),
and `arrays` must declare the name.

⇒ This is the first mechanised enforcement of ruling 2. A spec containing a free name cannot be
evaluated by *anyone*, which is the precise failure ruling 2 exists to prevent — and §6's
free-variable check, proposed long ago and never built, is what would have caught it.

### 13.4 WORDS THAT SURVIVE, AND WHY

`bit`, `max`, `min`, `isqrt`, `ilog2`, `sqrt`, `log2`, `exp`, `sin`, `cos`, `pi` — these are
**functions**, not operators, and are applied as `f(…)`. `requires` / `assumes` / `ensures` /
`clean` / `resource`, `define`, `params`, `arrays`, `none borrowed`, `returns`, `MIX … of`,
`acts as channel of` are **keywords**. Neither class is an operator, so neither needs a symbol.

### 13.5 THE STANDING LESSON

Three rulings in one session — delete `cite`, delete `refused`, delete the two `N` lines — each
removed a construct that let an author write something *other than a specification*. §13 removes
the last class: constructs that let an author write a specification that **means something other
than what it reads as**. An overloaded operator is a silent lie, and this grammar had four.
