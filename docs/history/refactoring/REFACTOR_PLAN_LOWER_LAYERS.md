# REFACTOR PLAN — PPM / QEC / System: parametric source files, bundled proofs, resource specs

**Written 2026-08-21.** Sibling of [`REFACTOR_PLAN_SOURCE_BOUND_DSL.md`](REFACTOR_PLAN_SOURCE_BOUND_DSL.md),
which covers the logical layer. Same rules: *measured* claims name their command; everything else is
a judgement and says so. **Nothing here has been implemented.**

## The owner's requirement, as it governs this document

> *Always separate spec/program from the Lean proof. Keep program and spec in a separate,
> **parametric**, human-readable syntax, and make sure they are **bundled together**.*
> *Layers: Logical → PPM → QEC → System (with syscalls). A spec language at PPM too, sharing the
> logical layer's infrastructure. **No semantic spec below PPM** — below PPM, resource only.*
> *A separate resource spec syntax per layer.*

## ⚠ NAMING (2026-08-21) — filename and namespace deliberately disagree

**QParam** = the parametric program syntax. **QParamSpec** = the specification language. On disk:
files are `FormalRV/QParamSpec/QParam*.lean`, the corpus is `FormalRV/QParamSpec/QParam/`, the namespace stays
`FormalRV.QParamSpec.QParamSpec`, and the commands stay `qparmspec_def` / `qparmspec_defs`. **The
divergence is deliberate — do not "fix" one to match the other.** Full table in the sibling plan §1.0.

⇒ The four surfaces this document designs are named **QParam** (logical, existing), **QParam-PPM**,
**QParam-QEC**, **QParam-Sys**, with one shared spec language **QParamSpec** carrying a per-layer
resource key set. That is the naming R-2 implies: one language family, four leaf alphabets.

---

## §0 THE FINDING THAT DECIDES THE WHOLE DESIGN

**Every layer already has a parametric AST. No layer below the logical one has a parser.** The
arrows in this tree all point *outward* — AST → text. The owner wants them to point *inward*.

| layer | parametric AST | ground object | renderer | **parser** | binding cmd |
|---|---|---|---|---|---|
| Logical | `Circ` (`GateLang.lean:401`) | `BaseCom` | `Show.lean` + `roundTrips` (`:236`) | ✅ `Parser.lean` | ✅ `prog_def` |
| **PPM** | `PPMSym` (`Descent/Parametric.lean:40`)<br>`PPMSymN` (`Descent/CoherentPPM.lean:152`) | `PPMProg` (`PPM/Syntax/Program.lean:113`) | partial (`Notation.lean:116`) | ❌ | ❌ |
| **QEC** | `QecProgS`/`QecStmtS`/`IdxExpr` (`QEC/Parametric/Syntax.lean:121,100,42`)<br>`PhysProgS` (`PhysProg.lean:63`) | flat surgery (`SurgeryFlat.lean`) | ✅ `Render.lean:142` + `RenderCheck.lean` | ❌ | ❌ |
| **System** | `SysProg` | ground `.sysprog` | ✅ (emits both forms) | ❌ (Python only) | ❌ |

⇒ **The refactor at these layers is to INVERT THE RENDERERS, not to invent languages.** The logical
layer already demonstrates the full pattern — parser + printer + round-trip + a reflection command
that makes the constant *be* the parse. Everything below reuses that shape.

### ★★ And the parametric human-readable syntax the owner wants ALREADY EXISTS at the System layer

`ftq_vm/listings/shor_full.sysprog` — **1,296 bytes**, verbatim:

```
# schedule d=27 react=10 factories=1
# holds gate1q=1 gate2q=27 measure=27 transit=27 request_ancilla=1 request_magic=29 decode_syndrome=27 pauli_frame_update=1
for j in 0 ..< R every A*(T*1080)cy:
  for a in 0 ..< A every T*1080cy:
    for t in 0 ..< T every 1080cy:
      @0*135cy  request_magic  factory=0  adaptive=1  [q[j], q[R + t], q[R + T + a], q[R + T + A + 0]]
      …
```

Against `ftq_vm/listings/ge2021_coherent_lp_greedy.sysprog` — **4,839,046 bytes** of

```
@0cy  measure  basis=0  [q[0], q[902]]
@14cy  decode_syndrome  rounds=14  [q[0], q[902]]
```

Same layer, same printer family. One is **parametric** (loops stay loops, `R`/`A`/`T` stay symbolic,
addresses are expressions); the other is a **specialization**. The listings directory totals **27 MB**.

★ **This is the cleanest available resolution of the provenance conflict** (the one that says a
`.sysprog` cannot become a Lean source without collapsing the ftq_vm independence argument):

* **the PARAMETRIC form becomes the SOURCE** — Lean parses it, proofs bind to it;
* **the GROUND form stays an OUTPUT** — ⚠ *`DumpListings.lean` is NOT the sole writer today
  (§2.6 C4); repair or restate that before leaning on it* — it remains the intended writer, `ftq_vm/backend/parse_listing.py` keeps reading the printed text, and the two-implementation
  cross-check is untouched.

They are related by the same elaborate-at-a-parameter-point step that `PPMSym.elab` already performs
one layer down. Nothing has to give.

### ★ The System layer's *vocabulary* is written down — but the resource line itself is missing

```
# schedule d=27 react=10 factories=1
# holds gate1q=1 gate2q=27 measure=27 transit=27 request_ancilla=1 request_magic=29 decode_syndrome=27 pauli_frame_update=1
```

⚠ **Read these correctly — I first read them wrong.** `holds` (`DumpListings.lean:88`) is
`Compile.opHold d k` per syscall kind: the **hold duration in cycles at distance d**, not a count of
anything in the program. Both lines are **machine provenance**, recorded so the listing cannot be
priced against the wrong machine — the docstring at `:96` gives the incident: *"the same text ran
against a `d = 51` machine and was priced without complaint — a d=27 schedule accepted as a d=51
schedule… the UNIT travelled with the magnitude and the DISTANCE did not."*

So what these lines actually give the plan is **the syscall alphabet** — `gate1q`, `gate2q`,
`measure`, `transit`, `requestAncilla`, `requestMagic`, `decodeSyndrome`, `pauliFrameUpdate` — and a
**precedent**: `# schedule` is *checked* (the VM raises `ScheduleMismatch` on disagreement), `# holds`
is *reported*. **A System `resource:` line — counts, makespan, factories, peak ancilla — does not
exist yet and is genuinely new work.**

---

## §1 THE OWNER'S "NO SEMANTIC SPEC BELOW PPM" IS NOT A SCOPING CHOICE — IT IS FORCED BY A THEOREM

`measure_occ_depends_only_on_qubits` (`FormalRV/System/PPMBridge.lean` §5) **proves** that a
commuting and an anticommuting width-2 layer emit the **same** `Trace`. The VM cannot see Pauli data.

⇒ **No `.sysprog`-level artifact can carry a correctness claim, as a matter of proof, not policy.**
And `Compile.lean`'s own header says what is not proved: *"that the schedule computes anything."*
The System layer is resources and causality by construction.

The same argument runs at QEC: `QEC/Parametric/COMPILER_DESIGN.md` §2 records **BLOCKER 1 — "the
∀-length certificate is INDIFFERENT TO THE PROGRAM"**. A certificate that does not depend on the
program is not a correctness spec, whatever it is called.

⇒ The owner's rule is the honest reading of the tree. **Write it into `TRUST_BOUNDARY.md` as a
consequence with its citation**, so that nobody re-opens it as an oversight.

⚠ **The corollary the rule creates, and which must be stated:** if no layer below PPM certifies
correctness, then **every semantic claim about the shipped Gidney artifacts has to be discharged at
PPM or above, and the descent below PPM must be resource-faithful rather than meaning-faithful.**
That is what §3.4's refinement spine is for.

---

## §2 GROUND TRUTH PER LAYER

### 2.1 PPM — the parametric object is `PPMSym`/`PPMSymN`, **not** `PPMProg`

```lean
inductive PPMSymN where            -- Descent/CoherentPPM.lean:152
  | gate (g : GateS) | rot (r : RotSym) | meas (q c : GExpr) | cond (c : GExpr) (body : PPMSymN)
  | nop | app (a b : PPMSymN) | embed (off : GExpr) (body : PPMSymN)
  | ite (cond : GPred) (thenB elseB : PPMSymN)
  | forRange (loopVar : String) (lo hi : GExpr) (body : PPMSymN)
  | forRangeH … | forRangeDown …
```

★ **Its constructor set is `Circ`'s**, minus `call`/`prim`, plus `rot`. Its docstring says it: *"The
`Circ` skeleton — loops stay loops, `m` stays `m`."* It reuses `GExpr`, `GPred` and `GateS` — the
**logical layer's own expression language**. So a PPM surface grammar is the `.prog` grammar with a
different leaf alphabet, and the whole QParamSpec binding apparatus transfers.

* `Circ.toPPMSymN` (`CoherentPPM.lean:197`) is structure-preserving with **explicit refusals**:
  `.prim`, `.call` and a general `.ctrl` return `none`; only `.ctrl _ (.Rz _ _)` is admitted, because
  *"`Gate.ctrlBy` cannot express it and silently costing the body unchanged is the exact under-count
  `costN?`'s docstring warns about."*
* `PPMSym.elab` (`Parametric.lean:86`) is the elaborator to ground `PPMProg`.
* ⚠ **`PPMSymN` has no gadget/`call` constructor today.** ★ **Ruled 2026-08-21: it gains one**
  (R-1, §3.0) — so this is Phase L0, not a limitation to design around.
* ⚠ The commuting square `paramPPM = groundPPM` is **four `#guard`s** (`Parametric.lean`), under a
  header that says *"VALIDATION FIRST"*. It is corroboration, not a theorem.
* ⚠ `groundPPM` ends in `.getD []` — a failed compilation silently yields the **empty** program and
  every count taken from it passes.
* `PPMProg` is `List PPMStmt` with 8 constructors and **positional, global** slot binding
  (`PPMStmt.wfAt`, `Program.lean:126`: a measurement binds *exactly the next* slot). Gadget-local or
  loop-local outcome names in a surface language need a renumbering pass, and naive concatenation of
  two well-formed programs is **not** well-formed.
* ⚠ `FormalRV/PPM/Syntax/Program.lean` is a **zero-import leaf** allowlisted at
  `check_layering.py:106` for `FormalRV/Resource/**`. Adding **any** import to it is a hard R3
  violation for every resource counter. ★ Placing the PPM surface on `PPMSymN` in `FormalRV/Descent/`
  **avoids this entirely** — one more reason the parametric object is the right target.

### 2.2 QEC — a parametric physical program with a renderer and a render *check*

`FormalRV/QEC/` is 276 files: `LatticeSurgery/` 54, `Semantics/` 44, `Kernel/` 41, `Gidney21/` 34,
`Parametric/` 25, `Codes/` 25, `LogicalLayout/` 17, `Circuit/` 5, plus `Syscall/`, `SyscallStudy/`,
`Time/`, `Homology/`.

`FormalRV/QEC/Parametric/` (5,201 lines) is the layer's IR and is already shaped like a compiler:
`Syntax.lean` (`IdxExpr:42`, `LogicalOp:88`, `QecStmtS:100`, `QecProgS:121`), `PhysProg.lean`
(`PBasis:49`, `PhysStmtS:56`, `PhysProgS:63`), `Wellformed.lean`, `Lower.lean`, `LoopSound.lean`,
`Render.lean` (`render:142`), `RenderCheck.lean`, `ResourceLayers.lean`, `PhysicalResource.lean`,
`RoutingContract.lean`, `Surgery{,Correct,Flat}.lean`, and `COMPILER_DESIGN.md`.

★ **`RenderCheck.lean` already states two of the properties this refactor exists to enforce:**

* **the blindness detector** — *"if the lowering is still program-blind, `useT` and `measure` PRINT
  IDENTICALLY"*, turning a read-it-yourself acceptance test into a machine check;
* **parameter-independence** — *"the listing is PARAMETER-INDEPENDENT in size while the resource
  count is not — which is precisely what 'parametric' has to mean here."*

⚠ **And it names a live defect in shipped output:** `GExpr.prettyP` (`GateLang.lean:71`) *"has
exactly that bug live in shipped output"* — a precedence printer that drops parentheses, so the
printed text denotes a **different number** from the one the program computes. **A printed form with
a precedence bug cannot become a source until that is fixed**; it is the first thing a round-trip
would catch.

⚠ `IdxExpr` is a **fourth** index-expression language, alongside `GExpr` (programs), `SExpr`
(QParamSpec), and whatever the System surface uses. Consolidation question (§5, Q2).

### 2.3 System — two printed forms, one resource line, no parser

* One printer, `SysProg.SysProg.pretty`, and **the parametric/ground split is a choice of argument,
  not a choice of printer**: `scripts/DumpListings.lean:117,119,121,123` pass the **`*P` parametric
  schedules** (`ShorSchedule.adderLoopP`, `modExpLoopP`, `iqftLoopP`, `shorFullP`), while `:113,115`
  pass ground instantiations (`adderLoop 8 4 27 0 0 4`). Both go through the same `pretty`.
  ⇒ **A single parser for `pretty`'s output serves both forms**, and the parametric ones are the
  sources.
* **22 of the 26 listings are committed to git**, including both parametric ones
  (`shor_full.sysprog`, `shor_adder_symbolic.sysprog`). They are machine-produced, in-tree, and
  ~1 KB — exactly the "parametric human-readable syntax" the owner is asking for.
* ★ **One header field is ALREADY a checked claim, and it is the precedent to follow.**
  `provenance d react F` (`DumpListings.lean:107`) writes `# schedule d=… react=… factories=…`, and
  the VM *"reads this header and raises `ScheduleMismatch` when it disagrees with the machine."*
  ⇒ There is already a working pattern here: **a line in the printed text that an independent
  implementation checks.** A System `resource:` line should be checked the same way — by the VM as
  well as in Lean — rather than merely printed.
* ⚠ Both header lines are **machine parameters, not program resources** (see §0). The System
  `resource:` key set has to be built from what the layer actually counts: per-syscall-kind counts,
  makespan/wall-clock, factory count, peak ancilla, syndrome load. Recon on
  `FormalRV/System/Compile*.lean` must supply the Lean function for each before any key is written.
* 27 MB of listings; the GE2021 ones ~4.8 MB each.
* `scripts/DumpListings.lean` claims **sole-writer** status at `:6` — ⚠ **it does not have it**
  (`DumpGE2021Coherent.lean` also writes here; §2.6 C4). Emitting a full listing needs
  `LEAN_NUM_THREADS=1 lake env lean --tstack=40000 --run` because `lowerFlat` recurses once per
  rotation and the oracle has 9,909 of them.
* `ftq_vm/backend/parse_listing.py` reads the **printed** form on purpose, so the Lean side and the
  Python VM stay independent implementations.
* `FormalRV/Codegen/DeviceProgramParse.lean` parses a **superseded** flat, loop-free `List SysCall` —
  it is the closest thing to an existing System parser and it is aimed at the wrong syntax.
* ⚠ `scripts/checks/check_system_ledger.py` **fails today** (exit 1, measured; CI step 4).
* ⚠ The System layer is **frozen** under an errata policy; changing `SysProg`'s syntax invalidates
  the `#verify_clean` theorems in `Compile.lean` and the shipped listings.

### 2.4 ⚠⚠ THE PRINTED FORMS ARE LOSSY ABOUT RESOURCES — measured, in-tree

* `FormalRV/Audit/GidneyEkera2021/ParametricPPMSurgery.lean:270` — *"the magic-state demand proved
  in §2 does **not** survive into the `.sysprog` text."*
* `:42-43` — *"the emitted `.sysprog` listing carries only TWO of the three"*, measured on shipped
  artifacts.
* `FormalRV/Audit/GidneyEkera2021/FullSyscallListing.lean:9` — *"a resource number read off the
  listing reported **ZERO** magic states for a program"* that demonstrably uses them.

⇒ **This is precisely the owner's diagnosis — "the proofs are not bundled to these programs" —
in its sharpest form: a resource fact PROVED in Lean is ABSENT from the artifact that gets read.**
Any plan that binds resource specs to the printed form must fix the emitter first, or the spec will
be about a text that has already dropped the quantity.

### 2.5 The refinement spine already exists, and it has exactly the right two parts

| what | where | status |
|---|---|---|
| `ParametricSquare` for `Circ.toPPMSym` | `Contract/Instances/CompilerIR.lean:343` | `#verify_clean` (`:533`) |
| semantic square, elaborated | `Descent/ParametricDenote.lean:68` `toPPMSym_elab_denote` | proved, assumptions (A1)-(A4) declared |
| ★ **resource anchor** | `Descent/ParametricDenote.lean:94` `toPPMSym_elab_magicT` | proved |

```lean
theorem toPPMSym_elab_magicT … :
    FormalRV.Resource.countMagicT (PPMSym.elab env aenv off a s p)
      = FormalRV.Framework.Gate.tcount g
```

Its docstring states the design principle this whole plan should generalise:

> *"A semantic theorem alone does not stop an ERASING compiler: one that emits `skip` for every leaf
> satisfies every composition law. `toPPM?_magicT` blocks that by computing the magic budget FROM THE
> SOURCE. The right-hand side mentions only `g`, so an emitter that dropped work could not satisfy it."*

★ **That is the template for every cross-layer resource obligation in this plan**: the lower layer's
count, equated to a quantity computed from the **upper** layer's program. One such theorem per
(layer, key) pair is the deliverable.

---

## §2.6 ⚠ CORRECTIONS FROM THE DEEP RECON — three of them overturn text above

**C1. `shor_full.sysprog` is HAND-WRITTEN, and the System layer has the logical layer's own disease.**
`ShorSchedule.lean:514` — `def shorFullP (d F) : SysProg := .seq (modExpLoopP d F) (iqftLoopP d F)` —
is a hand-authored Lean term, **not** the compiler's output. `shor_compiled.sysprog`
(`DumpListings.lean:131`) is the compiled one, from `Compile.sched … shorI`. ⚠ **They differ 1.92× on
qubit-cycles**, and the *reported* figures come from the hand-written one while the *theorems* are
about the compiled one.
★ This does not weaken §0's recommendation — it sharpens it. A hand-written program term standing in
for the compiled one is exactly the defect `check_prog_sole_source.py` exists to prevent at the
logical layer, reappearing unpoliced at the System layer. **But it changes which artifact is the
exemplar:** the `.sys` source must be the one the compiler produces *or* the one the theorems are
about, and today those are two different files. **Resolve that before Phase L3, not during.**

**C2. `Anchored` cannot express the owner's constraint 6 as it stands.** `Anchored`/`Anchored.comp`
force a **single** resource-profile type `P` across source, middle and target — so "a separate
resource vocabulary per layer" is not statable. The minimal fix, and it is the single most important
new definition in this plan:

```lean
AnchoredVia (φ : P_src → P_tgt) (srcCost tgtCost) (Pre) (f) :=
  ∀ s t, Pre s → f s = some t → tgtCost t = φ (srcCost s)
```

⇒ §3.4's spine is `AnchoredVia`, with one `φ` per edge. `toPPMSym_elab_magicT` is its first instance
(`φ = id` on the T-count).

**C3. Two machine-checked facts that constrain every cross-layer resource claim.**
* `erasing_compiler_is_not_anchored` (`Contract/Transfer.lean:1096`) — **any** per-layer resource
  spec whose right-hand side is not computed from the layer **above** is satisfied by a compiler that
  emits nothing. ⇒ the anchor is mandatory, not decorative.
* `cost_does_not_descend_along_refines` (`:519`) — **machine-checked FALSE**: resources do **not**
  travel along a semantic refinement. ⇒ **resources must ride the compiler function**, never the
  refinement relation. Design the spine around `f`, not around `⊑`.
* `compilesSoundly_not_compilesTo` (`~:1040`) — the biconditional form of compiler soundness is
  false (empty loop: `rots?` gives `some []`, `toPPMSym` gives `none`). State each new arrow's
  soundness one-directionally.

**C4. Retractions of my own text above.**
* §1 said the Gidney-2025 column has *no Born rail*. **Refuted** — `GAPS.md` is a snapshot and at
  least three of its findings are contradicted by the files it describes (the `Pr[…]` grammar *is*
  used at three G25 units; `min`/`max` *are* used; a Born rail *does* exist). Treat `GAPS.md` as a
  re-verification checklist, not a gap list. The "no semantic spec below PPM" ruling stands on
  `measure_occ_depends_only_on_qubits` alone, which is unaffected.
* §0 said `DumpListings.lean` is the **only** authorised writer. **False** —
  `DumpGE2021Coherent.lean` also writes to `ftq_vm/listings/`, and `DumpListings.lean:6` asserts a
  sole-writer status it does not have. The provenance argument must be **repaired or restated**
  before it is leaned on.
* The sibling plan's "14 `#verify_clean` theorems in `Compile.lean`" is **stale by 2.4×** —
  `Compile.lean` carries **33**; the audited closure carries **112**. Re-price any SysProg impact
  estimate accordingly.

**C5. Blockers to fold into the phases.**
* ⚠ `check_semantics_rails.py` (in CI) lists `PPMProg, PPMSym, PPMSymN, Rot, QecProgS, LProg` as
  rival target IRs — **a new `Circ → PPM`-shaped declaration fails CI**, and detector C also catches
  an untyped alias. Phase L0/L1 must amend the allowlist in the same diff, with the argument.
* ⚠ `useT`/`useCCZ` denote the **identity matrix** (`Lowering.lean:78-79`), so magic injection is
  semantically inert on the live IR: **no theorem can tie "costs N magic states" to "implements U"**.
  A PPM `resource` key on magic is therefore resource-only by construction — which suits R-5, but
  means the PPM *semantic* column must not claim to cover injection.
* ⚠ `countMagicCCZ` has **no source anchor** (nothing compiles to `.useCCZ`) and `countMagicT`
  **under-counts** non-|T⟩ magic. A PPM key set of `{meas, t, ccz, width, cwidth}` inherits both.
* ⚠ QEC's `surgeries` / `progMerges` / `progRounds` are **proved unsound on triangular nests**, and
  the committed printed listing consumes them. Bind a QEC spec to `Kernel/Resource`'s exact-sum rail
  instead; and reuse the `Column` record (`ShorD25.lean:360`), which is already a proved resource
  meta-rule set (`seq_add` + `loop_exact`) for `QECProg`.
* ⚠ `Circ.cost?` is **already `none`** on `shorProgram` (3 `prim`s + a `ctrl` over `CCX`;
  `Gate.ctrlBy .CCX = none`). The *logical* resource spec is vacuous on the flagship program — fix
  before extending the pattern downward.
* ⚠ **CI is red on two counts today:** `check_system_ledger.py` exits 1, and the four
  `ge2021_coherent_*.sysprog` listings (**19.5 MB**) are **untracked and not gitignored** while five
  pytest regressions depend on them — a fresh clone cannot run them.
* ⚠ `scripts/emitters/EmitGidneyPrograms.lean` is **17 days behind two breaking `GateLang` changes**, so the
  two Gidney `PROGRAM_*_EXACT.txt` dumps **cannot be regenerated**. Any plan binding proofs to those
  texts is binding to an unreproducible artifact.
* ⚠ `check_spectem.py` has been **silently vacuous since the QParam rename** — and it is the only
  mechanical check over the 1,947-line GE2021/G25 `.prog` corpus.

---

## §3 THE DESIGN

### 3.0 ★★★ THE OWNER'S FOUR RULINGS (2026-08-21) — and what each costs

> **R-1. Gadgets at PPM: yes.**
> **R-2. Use as few languages as possible. Only define a new language if really necessary.**
> **R-3. Never use `..`. The conditional language and `@map` are updated to be the SAME as the top
> layer's.**
> **R-4. PPM still needs `assumes`/`ensures`.**

Together these collapse the design to **one grammar, one program expression language, one spec
language, four leaf alphabets.** Consequences, priced:

**R-1 — `PPMSymN` gains `call`.** `Circ` already carries `.call nm args (m : MapExpr)` and `.embed`.
`PPMSymN` must gain the same constructor and reuse `MapExpr` verbatim, and `Circ.toPPMSymN`
(`CoherentPPM.lean:197`) must map `.call → .call` **structure-preservingly** instead of returning
`none`. ★ This is a *simplification*: today `toPPMSymN` refuses `.call`, so every logical program
must be fully instantiated before it can descend — which is fuel-bounded and loses the loop
structure the parametric layer exists to keep. Preserving calls makes the square hold on
un-inlined programs. **Cost:** one constructor on a `Descent/` inductive + its arms in
`PPMSymN.rots`/`elab`/`events`; blast radius is `Descent/` and `Contract/Instances/CompilerIR.lean`.
⚠ `PPMProg`'s slot binding is **positional and global** (`Program.lean:126`), so a gadget's
measurements renumber on inlining — the elaborator needs a slot-offset pass, exactly the thing
`Circ`'s record band already solves. Reuse that solution, do not invent a second.

**R-2 — one expression language.** `IdxExpr` (`QEC/Parametric/Syntax.lean:42`) is a *fourth*
arithmetic language and is **deleted**, merged into `GExpr`. Specs stay on `SExpr`. `ResKey` becomes
one family parameterised by layer (§3.3), not four inductives. ★ This is the repo's own standing
rule (`check_one_grammar.py`, `check_spec_one_home.py`) extended to the lower layers rather than
excepted for them.

**R-3 — one surface spelling, everywhere.** `for lo ≤ v < hi:`, `if p:` / `else:`, `when c[k]:`,
`@ shift(m):` — the `.prog` spellings — replace `for v in lo ..< hi every …:` in the printed forms.
⚠⚠ **This is the one ruling with a real, three-sided cost, and it is more than cosmetic:**

* **11 listings** contain `..<` (30 occurrences); all must be regenerated.
* `ftq_vm/backend/parse_listing.py:14` documents the grammar and `:138` hard-codes
  `_LOOP = re.compile(r"for (\S+) in (.+?) \.\.< (.+?) every (.+?)(cy|ns):$")`.
* ⚠⚠ **The arithmetic semantics change, not just the spelling.** `parse_listing.py:126` states the
  Python side mirrors `IdxExpr.eval` *"exactly, including the silent 0 for an unbound name and
  truncated subtraction."* Those are precisely the two defect classes `GRAMMAR.md` §1 eliminated
  from the top-layer language (*"there is no truncated subtraction and no silent floor division
  anywhere in this language"*), and the scope check exists to refuse a name that reads as `0`.
  **Adopting the top layer's language therefore changes what an unbound name and a subtraction MEAN
  at the System layer** — which is the right change, and is a coordinated Lean-printer +
  Python-parser + regenerated-artifact commit that must land atomically with the VM's differential
  harnesses re-run.
* ⚠ The System layer is **frozen under an errata policy**; this is exactly the kind of change that
  policy governs. It needs an errata entry, not a quiet edit.

**R-4 — PPM keeps all five spec lines. ⚠ My first reading of the cost was WRONG; see §3.6 D3.**
I claimed the ket sort transfers unchanged because `toPPMSym_elab_denote` (`ParametricDenote.lean:68`)
gives a state-vector semantics per branch. It does — but `progDenote` composes `projHalf`
(`ToPPM/TBlock.lean:36`), which is **not unitary**, so the branch output is sub-normalised and a ket
**equality is false by the branch scalar**. The correct PPM state sort is a **stabilizer assertion**,
which is scale-invariant and therefore immune to it.
★ R-2 still holds: that is **one new sort inside the one language**, not a second language — and the
spec *reader* is free either way (§3.6 D2). ⚠ A signed-Pauli `Writer` constructor is **rejected**: it
would widen the *logical* grammar to fit a PPM program (standing rule 4).

### 3.1 One AST family, four surfaces, one spec language

```
  .prog   → Circ        → BaseCom          (logical: semantics + resource)
  .ppm    → PPMSymN     → PPMProg          (PPM:     semantics + resource)   ← lowest semantic layer
  .qec    → QecProgS    → PhysProgS/flat   (QEC:     RESOURCE ONLY)
  .sys    → SysProg     → ground .sysprog  (System:  RESOURCE ONLY)
```

Each surface: a parser, the existing printer, a `roundTrips` check, and a `*_def` reflection command
that makes the Lean constant **be** the parse. Four instances of one pattern that already works.

★ **Per R-2 and R-3 this is ONE GRAMMAR WITH FOUR LEAF ALPHABETS, not four grammars.** Everything
structural is shared verbatim — `for lo ≤ v < hi:`, `if p:`/`else:`, `when c[k]:`, `ctrl e:`,
`@ shift(m):`, `gadget g[q: W, c: K](…)`, `measure e ↦ c[e']`, `params`/`arrays`/`define`, and the
`GExpr` arithmetic inside every index. Only the **leaves** differ:

| layer | leaf alphabet |
|---|---|
| logical | `X H Z CX CZ CCX Rz` |
| PPM | `measure P` · `measureSel` · `measureSel2` · `frame P` · `correct` · `correctQ` · `useT` · `useCCZ` |
| QEC | lattice-surgery ops over patches (`QecStmtS`) |
| System | syscalls (`gate1q gate2q measure transit request_ancilla request_magic decode_syndrome pauli_frame_update`) + the `@…cy` timing annotation |

⇒ A reader who knows one layer can read all four, which is the point of R-2.

⚠ **The one-home ratchet is the binding constraint, and it is the right one.**
`check_spec_one_home.py` refuses a second `SExpr`/`SProp`/interpreter/parser/printer under
`FormalRV/QParamSpec/`, and it **already refuses today** (sibling plan §1.3). The four surfaces must be
**one parser family parameterised by the leaf alphabet**, not four parsers — and
`check_one_grammar.py`'s one-parser clause must be widened both to see `parseSpecFile` (its regex
misses it) and to police the lower layers, which it currently does not scan at all.

### 3.2 The PPM spec language — which of the five lines survive

Per **R-4**, all five lines survive, and per **R-2** none of them needs a new sort:

| line | at PPM | meaning |
|---|---|---|
| `requires` | ✅ unchanged | arithmetic precondition on parameters — same `SExpr`, same interpreter |
| `assumes` / `ensures` | ✅ kept, ⚠ **new SORT** | ~~kets transfer unchanged~~ — **corrected, see §3.6 D3**: `progDenote` composes the non-unitary `projHalf`, so a branch output is sub-normalised and a ket *equality* is **false by the branch scalar**. The PPM state sort is a **stabilizer assertion** (`axisMat d P · ψ = ±ψ`), which is scale-invariant. One new sort inside the existing language, not a second language |
| `outcomes` | ✅ | PPM binds classical slots `c0, c1, …` **by construction** (`PPMStmt.wfAt` forces the next slot), so the record discipline is stronger here than at the logical layer |
| `resource` | ✅ **different key set** | §3.3 |

★ **Two obligations, not one.** The PPM column should carry *both*:
1. the **absolute** claim, in the five lines above — what this PPM program does, stated without
   reference to any other layer; and
2. the **square** — that this PPM program *is* the image of the named logical program under
   `toPPMSymN`, with the anti-erasure anchor attached (`toPPMSym_elab_magicT`'s shape).

(2) is what stops a `.ppm` file drifting away from the `.prog` it is supposed to realise, and it is
the reason the manifest carries a refinement edge (§3.4, Phase L6). (1) is what makes the `.ppm`
file readable on its own — the ★ test from `GRAMMAR.md`: *could a reader who has never opened
this repository determine what it asserts?*

### 3.3 The per-layer resource key sets — derived from what each layer computes, not invented

| layer | keys | source of the list |
|---|---|---|
| logical | `toffoli t clifford rot meas depth toffdepth` (+ unmeant `width ops qubits`) | `QParamAst.lean` `ResKey`; 7 of 10 have meaning functions |
| PPM | measurement count · magic-T (`Resource.countMagicT`) · magic-CCZ · frame updates · selective-measurement count · slot count · parallel rounds | `PPMStmt` constructors + `FormalRV/Resource/` |
| QEC | code distance `d` · rounds · patches · syndrome-extraction cost · logical cycle · routing footprint | `QEC/Parametric/{ResourceLayers,PhysicalResource}.lean`, `QEC/Time/LogicalCycle.lean` |
| System | counts per syscall kind (`gate1q gate2q measure transit request_ancilla request_magic decode_syndrome pauli_frame_update`) · makespan/wall-clock · factory count · peak ancilla · syndrome load | the **syscall alphabet** is read off `DumpListings.lean:88`; the **counting functions** must be located in `FormalRV/System/Compile*.lean` before any key is written (⚠ `d`, `react`, `factories` are machine parameters, **not** resource keys — §0) |

**Data model.** Do **not** create four `ResKey` inductives, and do **not** use open string keys.
Parameterise: one `ResKey` **per layer** in one place, with the existing
`resKeyHasMeaning : ResKey → Bool` / `resourceIsFullyMeant` pattern applied per layer. That pattern
is the anti-vacuity gate — *"a block satisfies this when every key it WRITES is a key something can
CHECK"* — and it is exactly what stops a new layer manufacturing free green obligations. Without it,
adding `qubits: 0` to any file is a free pass.

⚠ **Exact vs bounds.** The logical layer already needs a **sandwich** (Shor's `R_count`), and the
grammar can only write `=`. The `ResKey × CmpOp × SExpr` widening in the sibling plan (§2.5 item 4)
is a **shared prerequisite** — do it once, for all four layers.

⚠ **The `# holds` line is currently a comment.** Making it a checked `resource` line means every key
needs a meaning function against the *elaborated* program. `request_magic` is the natural first one
because `countMagicT` and `toPPMSym_elab_magicT` already exist.

### 3.4 The refinement spine — the minimal honest statement

Given no semantic correctness below PPM, a cross-layer resource claim cannot be justified by
"the compiler is correct". It must be justified the way `toPPMSym_elab_magicT` justifies its own:
**equate the lower layer's count to a quantity computed from the upper layer's program.**

```
  logical .prog  --toPPMSymN-->  PPM .ppm  --lower-->  QEC .qec  --schedule-->  System .sys
       R_L                          R_P                  R_Q                      R_S
        \___________________________/\__________________/\________________________/
              anchor theorem              anchor theorem        anchor theorem
        (countMagicT = Gate.tcount, generalised one key at a time)
```

Each edge gets **one anchor theorem per key**, as an `AnchoredVia φ` (§2.6 C2) — the layer-changing
`φ` is what makes a *separate vocabulary per layer* expressible, which plain `Anchored` cannot do:

```lean
tgtCost (compile s) = φ (srcCost s)          -- φ : P_layerN → P_layerN+1
```

★ **Three machine-checked facts pin this shape** (§2.6 C3): an unanchored resource spec is satisfied
by a compiler that emits nothing; resources do **not** descend along a semantic refinement, so the
spine must ride the **compiler function**; and compiler soundness is not a biconditional. Start from
the one anchor that already exists, `toPPMSym_elab_magicT` (`φ = id`).

### 3.5 Source or output — the decision table

| artifact | verdict | why |
|---|---|---|
| parametric `.sysprog` (`shor_full`, `shor_adder_symbolic`) | **SOURCE** | parametric, human-readable, ~1 KB; nothing reads it as an independence check |
| ground `.sysprog` (GE2021 4.8 MB, `shor_fullsyscall_*`) | **OUTPUT** | preserves the `DumpListings` → `parse_listing.py` two-implementation argument |
| QEC `Render.lean` output | **SOURCE candidate** — after `GExpr.prettyP` is fixed | its `RenderCheck` already tests blindness and parameter-independence |
| PPM | **new SOURCE** on `PPMSymN` | no existing artifact to invert; the in-Lean macro covers 5 of 8 constructors |
| `PROGRAM_*_EXACT.txt` | **OUTPUT** (and known to go stale silently) | snapshots, not programs |

---

## §3.6 DESIGN RESULTS — three findings that settle the architecture, and one that corrects R-4

**D1. Constraint 4 is FREE, and the measurement proves it.** `FormalRV/QParamSpec/QParamExpr.lean` — home
of `SExpr`(:175), `CmpOp`(:123), the `@[reducible] CmpOp.rel`(:141), `toI`(:110), `Ctx`(:66) and
`SExpr.evalF`(:380) — has **zero `import FormalRV` lines** (5 imports, all Mathlib +
`Lean.Elab.Command`). PPM, QEC and System can share the **entire** expression/comparison surface with
no FormalRV coupling and no R1/R2 exposure. `Ket`/`Superposition`/`Ket.denote` live one module *up*
in `QParamAst.lean:155` and never descend — so **constraint 5 costs nothing**: nothing below PPM ever
sees a state space. ⚠ The same fact bars this family from `FormalRV/Resource/**` **permanently**
(`Lean.Elab.Command` is not on R3's allowlist). The arrow is **spec → counter → leaf IR**, never the
reverse.

**D2. The PPM spec half is free too.** `parseSpecFile` (`QParamParser.lean:919`) **never reads the
program half** — only `params`/`amps`/`define`/`spec` blocks and the `[q:…]` header. The one
layer-specific thing in it is `resKeyOf` (:564), a **10-entry string table**. Parameterise that table
by layer and the whole spec reader serves all four surfaces unchanged. ⇒ `.ppm` is a `.prog` with a
`layer ppm` header plus exactly **three** PPM-only objects: a statement sublanguage, a key set, and a
state sort.

**D3. ⚠⚠ CORRECTION TO R-4 — KETS ARE WRONG AT PPM, AND THE REASON IS PROVABLE.** I wrote in §3.0
that `assumes`/`ensures` transfer unchanged because `progDenote`/`stateOver` give a state-vector
semantics. **That was too fast.** `progDenote` composes `projHalf` (`ToPPM/TBlock.lean:36`), which is
**not unitary** — a branch output is *sub-normalised*, so a ket **equality** is false by the branch
scalar. A **stabilizer** claim `axisMat d P · ψ = ±ψ` is **scale-invariant**, so the branch scalar is
harmless.
⇒ **R-4 stands (PPM keeps `assumes`/`ensures`) but the state SORT is a stabilizer assertion, not a
ket.** This is still one new *sort* inside the existing language — not a second language — so R-2
holds. ★ And a `Writer` constructor for signed Paulis is **rejected**: it would widen the *logical*
grammar to fit a PPM program, which is standing rule 4.

**D4. The PPM printer already exists and has no reader.** `PPMProg.render` (`Notation.lean:121-140`)
prints **all 8** `PPMStmt` constructors and has **zero consumers** — the write half of a round trip
with no read half. Build the read half; the ground fragment's law is `parse ∘ render = id`, the
`Show.roundTrips` discipline the QParamSpec rail lacks entirely. **One edit needed**:
`s!"c{dst}"` → `s!"c[{dst}]"`, which breaks nothing because nothing consumes it.
⚠ `render` also prints `.correct` and `.correctQ` **ambiguously** — the surface needs `ifQ` for the
monomial form, or a normaliser. Fix the printer before inverting it.

**D5. Ten PPM keys, and all ten have a shipped function** — unlike the logical layer where three are
unbacked: `meas correct magicT magicCCZ magic patches slots stmts` over the program, `layers
layerwidth` over the schedule, mirroring `specCostOK`(5) / `specLayeringOK`(2) exactly. Two cross-key
welds are **already theorems**: `magic = magicT + magicCCZ` (`PPMCount.lean:73`, `rfl`) and
`slots = meas` (`cwidth_eq_countMeas`, :119).
⚠ Two keys are compromised on arrival: `magicT` **under-counts** (a depth-≥4 rotation consumes e−3
further magic states with no `.useT`), and `magicCCZ` has **no source anchor** — no `Circ→PPM` arrow
emits `.useCCZ`, so `magicCCZ: 0` is satisfied by every compiled program and the key is
refusal-satisfiable in practice. Ship both with the bound form (`≥`) or not at all.

**D6. SOURCE-hood is decided by the DEFINIENS, not by the file format.** A file is a SOURCE iff the
Lean object is obtained *from* it by parsing; an OUTPUT iff the object is defined elsewhere and the
file is printed from it. ★ **Making an OUTPUT parseable does not collapse ftq_vm independence** —
that argument is about how the *numbers* are derived (Lean symbolically, Python by expanding text). A
Lean re-read that compares the parsed AST to the Lean term touches neither derivation. Collapse
requires exactly two things, and **`SOURCE_BINDING.md` should forbid exactly these two**:
1. a hand edit to the artifact that changes the Lean program;
2. a Lean resource number computed from a parse of it.

⇒ Classification today: **all 26 `.sysprog` are OUTPUT** (their Lean objects are defined in Lean);
the 13 `.prog` files are SOURCE; a new PPM source covers the **hand-written** PPM programs only.
⚠ **This refines §0**: the parametric `.sysprog` is not a source *yet* — flipping it requires
**deleting the hand-written `shorFullP`** (§2.6 C1), which is the same defect
`check_prog_sole_source.py` polices upstairs. That deletion is the deliverable, not the parse.

**D7. ★ A kernel text-equality canary IS possible below 500 B.** `demoParallel_listing:286` at
**331 B** is a working existence proof — and simultaneously the ceiling (§2.4's wall starts at 2 KB).
Keep **one ≤500 B canary per layer** as a live proof that the mechanism works, and use the
committed-snapshot + CI digest (M4) for everything real, since staleness is the measured #1 defect.

**D8. ⚠⚠ THE FOUR-LAYER CHAIN IS BROKEN AT PPM→QEC AND NO DESIGN HIDES IT.** There is **no
`PPMProg → QecProgS`** and **no `PPMProg → QECProg`** anywhere in the tree. The shipped System listing
descends from `QEC.Kernel.ShorIndexed.shorI` — a **hand-written QEC-layer program** — not from any
PPM program the logical layer compiled to. ⇒ The refinement spine has a **missing edge**, and until
it exists a QEC or System resource spec cannot be anchored to anything above it. **Decide before
Phase L4** whether to build the arrow or to declare QEC/System anchored only to the hand-written QEC
program and say so in `TRUST_BOUNDARY.md`.

**D9. Two designs disagree, and the owner should pick.** For the per-layer key sets: a `ResVocab`
typeclass over `K` (derives `resourceIsFullyMeant`, printer and round-trip generically; fixes the
four-site duplication) **versus** a tagged `ResKey` sum `.logical/.ppm/...` (because
`deriving Lean.ToExpr` does **not** handle a type parameter, so reflection would need a hand-written
`[ToExpr K]` instance). ⇒ **Recommend the tagged sum for the reflected `ResKey`, with the `ResVocab`
class layered on top for the derived predicates** — it gets both properties, at the cost of one
`keyOf : Layer → String → Option ResKey`.

---

## §4 PHASES

These run **after** the sibling plan's Phases 0–3 (recover the tree, one spec language, Lake input
tracking, one-read/one-parse). They share its infrastructure and must not fork it.

### Phase L0 — `PPMSymN` GAINS `call` *(R-1; 1 session; do this first)*
Add `| call (nm : String) (args : List GExpr) (m : MapExpr)` to `PPMSymN`, arms in
`rots`/`elab`/`events`, and change `Circ.toPPMSymN`'s `.call` arm from `none` to structure-preserving.
Reuse `Circ`'s record-band slot discipline for the renumbering `PPMProg`'s positional binding forces.
**Exit:** `Circ.toPPMSymN` commits on an un-inlined program; the four `paramPPM = groundPPM` `#guard`s
still hold; `Contract/Instances/CompilerIR.lean`'s `ParametricSquare` still `#verify_clean`s.

### Phase L1 — THE PPM SURFACE *(the vertical slice; 2–3 sessions)*
Parser `.ppm` → `PPMSymN`, **reusing `Parser.lean`'s statement grammar and `GExpr` unchanged** (R-2,
R-3) and swapping only the leaf alphabet; the printer; a `roundTrips`; a `ppm_def` reflection
command. First program: **`shorArith`**, because `Circ.toPPMSym` already commits on it and the four
`#guard` tuples give an immediate cross-check.
**Exit:** `ppm_def shorArithPPM from "…"` and `Circ.toPPMSymN shorArith = shorArithPPM` by `rfl`.

### Phase L2 — THE PPM SPEC COLUMN *(2 sessions)*
`requires` + `resource` first (both reuse QParamSpec unchanged); the frame-assertion sort for
`assumes`/`ensures` second. Bind the PPM `ResKey` set with `resKeyHasMeaning` and prove
`request_magic`/`countMagicT` via the existing anchor.
**Exit:** one PPM gadget with a parsed `resource` line proved through `specCostOK`'s analogue, and a
discriminating control (delete the line → red).

### Phase L3 — THE SYSTEM SURFACE *(2 sessions)*
⚠ **Sequence this as two commits, because R-3 crosses the Lean/Python boundary.**

**L3a — the spelling and the semantics (errata event).** Change `SysProg.pretty` to emit the
top-layer spellings (`for lo ≤ v < hi:`, `if`/`else`, `when`, `@ shift(m):`); update
`ftq_vm/backend/parse_listing.py:14,138`; regenerate the **11** listings carrying `..<`;
⚠ and decide §5's open question 1 — removing truncated subtraction and the silent-`0` changes what
the System evaluator *means*, and `parse_listing.py:126` mirrors the current behaviour on purpose.
Re-run the differential harnesses at their documented case counts (**do not lower them** — the CI
file records that the last three engine disagreements only reproduce at the higher counts). File the
errata entry.

**L3b — the parser and the resource line.** One parser for `SysProg.pretty`'s output, serving
**both** parametric and ground forms (they differ only in the argument: `shorFullP` vs
`adderLoop 8 4 …`). Then a **new** `resource:` line (counts / makespan / factories — §3.3), keeping
`# schedule` and `# holds` as the machine-provenance header they already are.
**Exit:** `shor_full.sysprog` parses and re-prints identically (round-trip); one `resource:` key is
proved against its Lean counting function; the ground listings are byte-unchanged and `ftq_vm` still
passes its CI.

### Phase L4 — THE QEC SURFACE *(2 sessions)*
Fix `GExpr.prettyP`'s precedence bug **first** (a printed form with that bug cannot be a source).
Then invert `Render.lean:142` into a parser for `QecProgS`, and keep `RenderCheck`'s blindness and
parameter-independence tests as the acceptance gates.
**Exit:** round-trip green on the rendered QPE-round example; `RenderCheck`'s detectors still fire.

### Phase L5 — THE ANCHOR THEOREMS *(ongoing)*
One `count_K (elab p) = f_K (source)` per (edge, key), starting from `toPPMSym_elab_magicT`.
⚠ **Fix the lossy emitter first** (§2.4) for any key whose value does not survive into the artifact.

### Phase L6 — BUNDLES AND THE MANIFEST *(1 session)*
Extend the sibling plan's bundle to carry a `layer:` header and a **refinement edge**: which upper
bundle this one realises, and which anchor theorems discharge it.

---

## §5 DECIDED, AND WHAT REMAINS OPEN

All four questions were ruled on 2026-08-21 and are recorded in §3.0. **Do not re-open them.**

| # | question | ruling |
|---|---|---|
| 1 | gadgets at PPM? | **yes** — `PPMSymN` gains `call`, reusing `MapExpr` |
| 2 | four index languages or one? | **as few as possible** — `IdxExpr` merges into `GExpr`; a new language only if genuinely necessary |
| 3 | `..<` or `lo ≤ v < hi`? | **never `..`** — conditional language and `@map` unified with the top layer |
| 4 | `assumes`/`ensures` at PPM? | **yes** — and it is free, `progDenote` already gives PPM a state semantics |

**What is genuinely still open, and needs an answer before Phase L3:**

1. ⚠ **The System arithmetic change (R-3's sting).** Unifying on the top-layer language removes
   truncated subtraction and the silent-`0`-for-an-unbound-name that `parse_listing.py:126`
   deliberately mirrors. Two options: **(a)** change both sides together and re-run the differential
   harnesses — correct, and it is an errata-policy event for a frozen layer; or **(b)** keep the
   System evaluator's current semantics and accept that `.sys` arithmetic is *not* the top layer's,
   violating R-2/R-3 in the one place it bites. **Recommend (a)**, staged as its own commit.
2. **Does the QEC layer have a program object at all** to hang a `.qec` surface on, or is
   `QecProgS`/`PhysProgS` the only candidate? (Recon in flight.)
3. **Which of the four rival PPM program types** is authoritative once `PPMSymN` gains `call` —
   this plan assumes `PPMSymN` and says so, but the other three still exist with no stated relation.

---

## §6 WHAT THIS PLAN DOES NOT ATTEMPT

* **Any semantic obligation at QEC or System** — forbidden by the owner and, at System, blocked by
  `measure_occ_depends_only_on_qubits`.
* **Making a ground listing a source** — it would collapse the ftq_vm independence argument, and a
  4.8 MB flat trace is not a parametric human-readable program.
* **Changing `SysProg`'s syntax** — frozen under an errata policy; it invalidates `Compile.lean`'s
  `#verify_clean` theorems and the shipped listings. The parser must accept the syntax as printed.
* **Adding imports to `FormalRV/PPM/Syntax/Program.lean`** — hard R3 violation for every resource
  counter. The surface targets `PPMSymN` in `Descent/` instead.
* **Unifying the four rival PPM program types** — out of scope; pick `PPMSymN` and say so. ⚠ Note
  this strands three rivals' proved content (the basis-model ICX transfer, the `teleportCCX` magic
  contract, and `PPM/Resource/*`'s QasmOp-based rail). Record what is stranded; do not pretend it
  isn't.
* **Closing the open mathematics** of Grover (`mcz` semantics, de Moivre) or Shor (`hR`, and the
  cost-walk/lowering-domain mismatch behind it). These are missing *definitions*; source binding does
  not produce one. ⚠ The "Gidney-2025 has no Born rail" claim is **retracted** — §2.6 C4.
* **Carrying resources along a semantic refinement** — `cost_does_not_descend_along_refines` is
  machine-checked **false** (§2.6 C3). Resources ride the compiler function.
* **Binding anything to `PROGRAM_*_EXACT.txt`** — its emitter is 17 days behind two breaking
  `GateLang` changes, so those dumps cannot be regenerated (§2.6 C5).
