# The GE2021 program — BNF of the AST, and the program itself

**Object.** `FormalRV.Shor.Program.GE2021Paper.ge2021FullShor : Circ`
(`FormalRV/Shor/Program/GE2021Paper.lean:1079`) — this repo's transcription of the circuit of
**Gidney & Ekerå, "How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits"**
(arXiv:1905.09749).

**Two halves.** §§1–5 define the *language* — a BNF of the abstract syntax read off the Lean
inductives, plus the grammar of the printed form. §6 is the *program*, generated from the real AST
by `scripts/emitters/print_ge2021.lean`. §§7–8 say what the object is and, more importantly, what it is not.

**Regenerate** (never run two Lean builds at once on this machine):

```
LEAN_NUM_THREADS=2 lake env lean scripts/emitters/print_ge2021.lean   # -> docs/GE2021_PROGRAM.pp.txt
python scripts/generators/assemble_ge2021_doc.py                        # -> docs/GE2021_PROGRAM.md
```

Every claim below cites `file:line`. An adversarial pass over an earlier draft overturned four
statements; the corrections, not the originals, are what appear, and each is marked ⚠.

---

## 1. Abstract syntax — BNF

Three `inductive`s and one `structure`, all in `FormalRV/Shor/Program/GateLang.lean`:

| type | declared at | `deriving` | constructors |
|---|---|---|---|
| `GExpr` | `:40` | `Repr, DecidableEq` (`:52`) | **9** |
| `GPred` | `:105` | `Repr, DecidableEq` (`:112`) | **3** |
| `Circ` | `:142` | `Repr, DecidableEq` (`:193`) | **18** |
| `GadgetDef` | `:397` | — | 4 fields |

All three inductives are directly recursive, non-parameterised, non-mutual and non-indexed, so
`Circ` is a plain first-order term algebra and its `DecidableEq` is structural. (The `Circ`
docstring at `:138` claims "Eighteen constructors" — **checked by enumeration, the claim is true**.)

Metavariables: `<nat>` is a Lean `Nat`; `<ident>` and `<string>` are Lean `String`s, **lexically
unconstrained** — the empty string is a legal variable name (§4, "Identifiers and shadowing").

### 1.1 Parameter expressions

```bnf
<gexpr> ::= var  <ident>                    -- scalar parameter or loop binder
          | lit  <nat>                      -- literal
          | add  <gexpr> <gexpr>
          | sub  <gexpr> <gexpr>            -- TRUNCATED Nat subtraction
          | mul  <gexpr> <gexpr>
          | div  <gexpr> <gexpr>            -- Nat division
          | pow  <gexpr> <gexpr>
          | mod  <gexpr> <gexpr>
          | idx  <ident> <gexpr>            -- array parameter,  name[i]
```

### 1.2 Parameter predicates

```bnf
<gpred> ::= testBit <gexpr> <gexpr>         -- testBit c n : bit n of the constant c is set
          | isZero  <gexpr>
          | nonzero <gexpr>
```

Predicates are over **parameters**, never over qubit values (`GateLang.lean:103-104`). The language
keeps three kinds of branching apart, and so does the grammar: on a qubit → `ctrl`; on a classical
bit → `cif`; on a parameter → `ite`.

### 1.3 Circuits

```bnf
<circ> ::= skip                                            -- no-op
         | X            <gexpr>                            -- Pauli-X on qubit q
         | CX           <gexpr> <gexpr>                    -- CNOT: control a, target b
         | CCX          <gexpr> <gexpr> <gexpr>            -- Toffoli: controls a b, target c
         | H            <gexpr>                            -- Hadamard
         | Rz           <gexpr> <gexpr>                    -- Rz q k : phase exp(-i*pi/2^k) on |1>
         | measure      <gexpr> <gexpr>                    -- measure qubit q INTO classical bit c
         | cif          <gexpr> <circ>                     -- run body if classical bit c is set
         | prim         <ident> <gexpr-list>               -- a NAMED defined unitary + args
         | call         <ident> <gexpr-list>               -- gadget call + args
         | ctrl         <gexpr> <circ>                     -- body, quantum-controlled on a qubit
         | embed        <gexpr> <circ>                     -- body with every QUBIT index shifted by off
         | ite          <gpred> <circ> <circ>              -- COMPILE-TIME branch on a parameter
         | seq          <circ> <circ>                      -- sequential composition
         | forRange     <ident> <gexpr> <gexpr> <circ>     -- for v in lo ..< hi   (accumulate shape)
         | forRangeH    <ident> <gexpr> <gexpr> <circ>     -- for v in lo ..< hi   (head-first shape)
         | forRangeDown <ident> <gexpr> <circ>             -- for v = hi-1 down to 0 (accumulate)
         | inv          <circ>                             -- run body backwards

<gexpr-list> ::= epsilon | <gexpr> <gexpr-list>
```

Three constructor-level facts a reader will otherwise get wrong:

* `forRange` and `forRangeH` are **distinct productions with the same action** and different
  translation shape — `forRange` accumulates `((I ; c₀) ; c₁) ; …`, `forRangeH` is head-first
  `c₀ ; (c₁ ; (… ; I))` (`:177-182`, translations at `:300-305`).
* `forRangeDown` takes **only `hi`** — there is no lower bound (`:186`).
* `inv` is a *constructor*, not a meta-level function, because reversal must happen **after**
  inlining; a structural `reverse` cannot descend into an unexpanded `call` and would silently
  return the forward circuit (`:187-191`).

⚠ **`embed` shifts qubit indices only.** The constructor docstring says "every qubit index"
(`:169-172`) and `denote` honours exactly that: `:932-935` shifts `s.1` (the qubit array) and passes
`inner.2` (the classical array) through unchanged, and `measure`/`cif` at `:928-930` apply no offset
to the classical index. `runAt` agrees (`:885`). **The `Com` lowering disagrees**:
`GateLangLower.lean:78` and `:82` add `off` to the classical index too, because there a classical
slot *is* a wire. The two lowerings are inequivalent under `embed`; a one-line gloss that says
"every index" hides this.

### 1.4 Gadget definitions and environments

```bnf
<gadget-def> ::= { name   := <ident>
                 , params := <ident-list>
                 , body   := <circ>
                 [, doc   := <string> ] }              -- doc defaults to ""

<ident-list> ::= epsilon | <ident> <ident-list>
<gadget-env> ::= epsilon | <gadget-def> <gadget-env>   -- List GadgetDef
```

### 1.5 Value environments

```bnf
<var-env> ::= epsilon | ( <ident> , <nat> ) <var-env>       -- List (String x Nat)
<arr-env> ::= epsilon | ( <ident> , <nat-fn> ) <arr-env>    -- List (String x (Nat -> Nat))
<nat-fn>  ::= *** NOT SYNTAX ***                            -- any Lean term of type Nat -> Nat
```

`<nat-fn>` is the one place the grammar bottoms out in something that is not a term of this
language: `ArrEnv` (`:34`) binds a name to a **Lean function** — an opaque semantic value with no
syntax. That is why `GExpr`/`GPred`/`Circ` all derive `DecidableEq` and `ArrEnv` cannot.

### 1.6 Programs

```bnf
<program> ::= <gadget-env> <arr-env> <var-env> <circ>
```

⚠ **There is no `Program` type in this repo.** `grep -rEn "(structure|inductive|abbrev|def)\s+Program\b"` over the tree returns nothing. `<program>` above is a *convention*, not a declaration:
it is the argument tuple that the language's entry points actually consume together —
`Circ.instantiate genv aenv fuel env c` (`:1154`), and the `(env, aenv, c)` prefix of `Circ.denote`
(`:916`), `Circ.cost?` (`:1132`), `Circ.wires` (`:705`), `Circ.toGate?` (`:979`).

---

## 2. Correspondence tables — every constructor

### 2.1 `GExpr` — 9 constructors (`GateLang.lean:40`)

| production | constructor | arity & types | line |
|---|---|---|---|
| `var <ident>` | `GExpr.var` | 1 — `(s : String)` | `:41` |
| `lit <nat>` | `GExpr.lit` | 1 — `(n : Nat)` | `:42` |
| `add <gexpr> <gexpr>` | `GExpr.add` | 2 — `(a b : GExpr)` | `:43` |
| `sub <gexpr> <gexpr>` | `GExpr.sub` | 2 — `(a b : GExpr)` | `:44` |
| `mul <gexpr> <gexpr>` | `GExpr.mul` | 2 — `(a b : GExpr)` | `:45` |
| `div <gexpr> <gexpr>` | `GExpr.div` | 2 — `(a b : GExpr)` | `:46` |
| `pow <gexpr> <gexpr>` | `GExpr.pow` | 2 — `(a b : GExpr)` | `:47` |
| `mod <gexpr> <gexpr>` | `GExpr.mod` | 2 — `(a b : GExpr)` | `:48` |
| `idx <ident> <gexpr>` | `GExpr.idx` | 2 — `(name : String) (i : GExpr)` | `:51` |

### 2.2 `GPred` — 3 constructors (`GateLang.lean:105`)

| production | constructor | arity & types | line |
|---|---|---|---|
| `testBit <gexpr> <gexpr>` | `GPred.testBit` | 2 — `(c n : GExpr)` | `:107` |
| `isZero <gexpr>` | `GPred.isZero` | 1 — `(e : GExpr)` | `:109` |
| `nonzero <gexpr>` | `GPred.nonzero` | 1 — `(e : GExpr)` | `:111` |

### 2.3 `Circ` — 18 constructors (`GateLang.lean:142`)

| production | constructor | arity & types | line |
|---|---|---|---|
| `skip` | `Circ.skip` | 0 | `:144` |
| `X <gexpr>` | `Circ.X` | 1 — `(q : GExpr)` | `:146` |
| `CX <gexpr> <gexpr>` | `Circ.CX` | 2 — `(a b : GExpr)` | `:148` |
| `CCX <gexpr> <gexpr> <gexpr>` | `Circ.CCX` | 3 — `(a b c : GExpr)` | `:150` |
| `H <gexpr>` | `Circ.H` | 1 — `(q : GExpr)` | `:152` |
| `Rz <gexpr> <gexpr>` | `Circ.Rz` | 2 — `(q : GExpr) (k : GExpr)` | `:154` |
| `measure <gexpr> <gexpr>` | `Circ.measure` | 2 — `(q c : GExpr)` | `:156` |
| `cif <gexpr> <circ>` | `Circ.cif` | 2 — `(c : GExpr) (body : Circ)` | `:158` |
| `prim <ident> <gexpr-list>` | `Circ.prim` | 2 — `(name : String) (args : List GExpr)` | `:163` |
| `call <ident> <gexpr-list>` | `Circ.call` | 2 — `(name : String) (args : List GExpr)` | `:166` |
| `ctrl <gexpr> <circ>` | `Circ.ctrl` | 2 — `(control : GExpr) (body : Circ)` | `:168` |
| `embed <gexpr> <circ>` | `Circ.embed` | 2 — `(off : GExpr) (body : Circ)` | `:172` |
| `ite <gpred> <circ> <circ>` | `Circ.ite` | 3 — `(cond : GPred) (thenB elseB : Circ)` | `:174` |
| `seq <circ> <circ>` | `Circ.seq` | 2 — `(a b : Circ)` | `:176` |
| `forRange <ident> <gexpr> <gexpr> <circ>` | `Circ.forRange` | 4 — `(loopVar : String) (lo hi : GExpr) (body : Circ)` | `:179` |
| `forRangeH <ident> <gexpr> <gexpr> <circ>` | `Circ.forRangeH` | 4 — same | `:182` |
| `forRangeDown <ident> <gexpr> <circ>` | `Circ.forRangeDown` | 3 — `(loopVar : String) (hi : GExpr) (body : Circ)` | `:186` |
| `inv <circ>` | `Circ.inv` | 1 — `(body : Circ)` | `:192` |

### 2.4 `GadgetDef` and the environments

| production component | field / abbrev | type | line |
|---|---|---|---|
| `name := <ident>` | `GadgetDef.name` | `String` | `:398` |
| `params := <ident-list>` | `GadgetDef.params` | `List String` | `:399` |
| `body := <circ>` | `GadgetDef.body` | `Circ` | `:400` |
| `doc := <string>` | `GadgetDef.doc` | `String := ""` (defaulted ⇒ optional) | `:402` |
| `<gadget-env>` | `GadgetEnv` | `abbrev := List GadgetDef` | `:405` |
| `<var-env>` | `VarEnv` | `abbrev := List (String × Nat)` | `:29` |
| `<arr-env>` | `ArrEnv` | `abbrev := List (String × (Nat → Nat))` | `:34` |

---

## 3. Sugar — notation and derived gates, **not** constructors

These are `def`s and one `infixr`. They are definitionally equal to their expansions and invisible
to `Repr`, `DecidableEq` and every recursor: a proof, a guard, and the printer all see only the
expansion. They are listed so the grammar above is not mistaken for an incomplete one.

| surface form | expands to | line |
|---|---|---|
| `a ⨾ b` (`infixr:25`) | `Circ.seq a b` | `:195` |
| `Circ.Z q` | `Circ.Rz q (.lit 0)` | `:200` |
| `Circ.CZ a b` | `Circ.ctrl a (Circ.Rz b (.lit 0))` | `:202` |
| `Circ.cphase a b k` | `Circ.ctrl a (Circ.Rz b k)` | `:204` |
| `Circ.cphaseC c b k` | `Circ.cif c (Circ.Rz b k)` | `:206` |
| `Circ.mz q` | `Circ.seq (Circ.measure q q) (Circ.cif q (Circ.X q))` | `:209` |
| `Circ.mzRecord q rec` | `Circ.seq (Circ.measure q q) (Circ.cif q (Circ.seq (Circ.CX q rec) (Circ.X q)))` | `:222-223` |

⚠ **`mz` and `mzRecord` measure `q` into classical bit `q`, and that identification is REQUIRED, not
a coincidence.** `Circ.classicalOK` (`:685`, arm `:692`) is `| .measure q c => q == c` — it *rejects*
any `measure q c` with `q ≠ c`. Its docstring (`:673-679`) records that the precondition was stated
in `GateLangLower` and enforced nowhere, so *every* measurement site in the library violated it, and
that the breach "corrupts the semi-classical feed-forward, not just the reset". The reason is that
`cif c` lowers to `Com.meas c …`, which measures **wire** `c` (`GateLangLower.lean:22-26`) — the
classical slot and the wire are the same object. So `mzPeepOf q c` with `c ≠ q`
(`ProgramAdapters/CircEGateBridge.lean:98`) is legal *syntax* that fails that guard.

`Circ.mz q = mzPeepOf q q` is proved by `rfl` at `CircEGateBridge.lean:101`.

---

## 4. What the grammar does **not** capture

A term derivable from §1 is a syntactically legal program and nothing more. Every property below is
a `Bool` or a `Prop` defined elsewhere, deliberately kept out of the syntax — `GateLang.lean:554-562`:
*"Every partial entry point below is paired with a decidable guard, so a program that leaves an
entry point's domain is REFUSED rather than silently read as an identity or a zero cost."*

| guard | where | what it means |
|---|---|---|
| `Circ.basisDefined` | `:566` | contains no `H`, `call`, `inv`, `prim` |
| `Circ.classicalFree` | `:574` | no `measure` and no `cif`: uses no classical register |
| `Circ.ctrlFree` | `:582` | no quantum `ctrl` (`cif` is still allowed) |
| `Circ.classicalOK` | `:685` | every `measure q c` has `c = q` |
| `Circ.hasCall` | `:440` | an un-inlined `call` remains (the partial evaluator's fixpoint test) |
| `Circ.noCall` | `:533` | no `call` **and** no unresolved `inv` (`prim` does not block it) |
| `Circ.reverseOk` | `:592` | `reverse` really inverts: no `measure`, `Rz`, `call`, `prim` |
| `Circ.wireBound` / `wellTypedWithin` | `:768` / `:774` | index bound; `!hasCall && wireBound ≤ n` |
| `Circ.wellScoped` | `:789` | every variable read is a declared parameter or binder |
| `Circ.callsWellFormed` / `GadgetEnv.wellFormed` | `:640` / `:654` | gadget-call **arity** |
| `Circ.applyNatDefined` | `:795` | `basisDefined && classicalFree && arrSyms.isEmpty` |
| `Circ.costDefined` | `:1135` | `cost?` is total here |
| `Circ.comReady` | `GateLangLower.lean:48` | the fragment `toBaseCom` accepts |
| `mzFragment` | `CircEGateBridge.lean:142` | `basisDefined && mzOnly c && ctrlFree` — the measured fragment's classical discipline |

⚠ **`basisDefined` does not mean "lowerable to `Gate`"**, despite the docstring at `:564`. Its
arms are `| .H _ | .call _ _ | .inv _ | .prim _ _ => false` then `| _ => true` (`:566-571`) — there
is **no `measure` or `cif` arm**, so both pass. `Circ.toGate?` still refuses them (`:984`).
Independent evidence that they pass: `mzFragment := basisDefined && mzOnly && ctrlFree`
(`CircEGateBridge.lean:142`) together with `mzFragment_mzPeepOf` (`:149`), where `mzPeepOf` is built
from `measure` and `cif`. `basisDefined` gates `runOn?` (`:911-912`) and `denote?` (`:954-956`), not
`toGate?`.

Four more things the grammar cannot see:

* **Index sorts.** `<gexpr>` is the only index sort. Nothing distinguishes a qubit index from a
  classical-bit index from an `Rz` level `k` from an `embed` offset; only the constructor *position*
  says which array of `St` (`:855-857`) an index selects. Nor is any index bounded.
* **Loop bounds and termination.** Nothing forces `lo ≤ hi`; `applyNat` computes
  `hi.eval - lo.eval` in truncated `Nat` (`:257`), so `hi < lo` is an empty loop, not an error.
  `expand`/`instantiate` are fuel-driven (`:434`, `:1154`), and `:430-433` records that a recursive
  gadget simply *runs out of fuel*, leaving `call`s behind — a purely dynamic failure. **This is
  live in the GE2021 program**: `unaryQROMSeg` is self-recursive (`GidneyPrograms.lean:158, :164`).
* **Identifiers and shadowing.** `<ident>` is an arbitrary `String`. A loop binder may collide with
  a parameter; a gadget name may collide with a `prim` name. Shadowing is handled *semantically*, by
  `Circ.substE` filtering the binder out of the substitution inside a loop body (`:390, :392, :394`).
* **Arity.** `substE` zips `params` against `args` and `List.zip` **truncates**, so a 7-for-8 call
  silently shifts every later argument. `:631-637` records that this bug actually shipped in
  `GE2021Paper` §3. `callsWellFormed` is the guard.

---

## 5. The printed syntax — and where it is ambiguous

§6 is produced by `scripts/emitters/print_ge2021.lean`, whose `renderX` is the shipped `Circ.renderG`
(`GateLang.lean:492`) with **two arms repaired**; every other arm is byte-identical, Unicode
included.

| repair | shipped | here |
|---|---|---|
| `.skip` | prints nothing (`:312` / `:493`) | prints `skip` |
| `.forRange` / `.forRangeH` | **identical lines** (`:330-338`) | each carries a `‹…›` shape tag |

The second repair is not hypothetical: `cuccaroMajChain` (`GidneyPrograms.lean:466`) is a
`forRangeH` and its sibling `cuccaroUmaChainRev` (`:476`) is a `forRangeDown`, so in the repo's
other dump (`FormalRV/Shor/Program/PROGRAM_GE2021_EXACT.txt`) the head-first chain is
indistinguishable from an accumulate loop. Both repairs are exercised by a self-test that prints its
own result in §6's STATS block.

### 5.1 Grammar of the output

```bnf
<listing>     ::= <gadget-decl>*
<gadget-decl> ::= "gadget " <ident> "(" <ident> {", " <ident>} ")" [ "   -- " <string> ] NL <block>
<block>       ::= <line>+                       -- children indented two spaces past their parent
<line>        ::= INDENT <stmt> NL

<stmt> ::= "skip"
         | "X("   <e> ")"
         | "CX("  <e> ", " <e> ")"
         | "CCX(" <e> ", " <e> ", " <e> ")"
         | "H("   <e> ")"
         | "Rz("  <e> ", -π/2^" <e> ")"
         | "measure(" <e> ") → c[" <e> "]"
         | "if c[" <e> "]:"                                        -- cif        , then a <block>
         | "reverse:"                                              -- inv        , then a <block>
         | "controlled by qubit " <e> ":"                          -- ctrl       , then a <block>
         | "at offset " <e> ":"                                    -- embed      , then a <block>
         | "if " <p> ":"                                           -- ite, skip else-branch
         | "unless " <p> ":"                                       -- ite, skip then-branch
         | "if " <p> ":" <block> "else:" <block>                   -- ite, general
         | <ident> "(" [ <arg> {", " <arg>} ] ")"                  -- call (or prim)
         | "for " <ident> " in " <e> " ..< " <e> " do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›"
         | "for " <ident> " in " <e> " ..< " <e> " do    ‹forRangeH — HEAD-FIRST: c₀ ; (c₁ ; (… ; I))›"
         | "for " <ident> " = " <e> "-1 down to 0 do"

<arg> ::= <ident> "=" <e>        -- when the callee is in `env`: parameter name = argument
        | <e>                    -- otherwise

<e> ::= <ident> | <nat> | <e> "+" <e> | <e> "-" <e> | <e> "·" <e> | <e> "/" <e>
      | <e> "^(" <e> ")" | <e> " mod " <e> | <ident> "[" <e> "]" | "(" <e> ")"
<p> ::= "bit " <e> " of " <e> | <e> " = 0" | <e> " ≠ 0"
```

### 5.2 ⚠ The printed text does **not** determine the AST

Three ambiguities survive. This was found by adversarially checking an earlier header that claimed
losslessness; that claim was false and has been removed from both the script and the listing.

| # | ambiguity | responsible arm | live instance in §6 |
|---|---|---|---|
| 1 | **expression association** — `GExpr.prettyP` parenthesises neither child of `.add`/`.sub` (`:76-77`), and `sub` is *truncated* `Nat` subtraction (`:60`), so the two readings are different functions | `GateLang.lean:76-77` | `Rz(expWire+i, -π/2^m·wExp+i-t+1)` in `gExpWindowPrep` — the source (`GE2021Paper.lean:403`) is `((m·wExp+i)−t)+1`, which is 1 at `m=i=t=0` where the other reading is 0. Also `if bit W-1-j of T[…]` in `unaryQROMSeg` — source `GidneyPrograms.lean:176` is `(W−1)−j`, differing from `W−(1−j)` at every `j ≥ 1` |
| 1b | a literal-`0` operand of `.add` is **deleted** | `:74-75`, by its own comment "display-only" | — |
| 2 | `seq` is **flattened**, so `seq a (seq b c)` and `seq (seq a b) c` print alike | `:329` | pervasive. Note the irony: seq-association is exactly what `forRange`/`forRangeH` encode, so the renderer now shows the association of *loops* but not of hand-written `⨾` chains |
| 3 | `prim n args` would print exactly as `call n args` does | `:321-322` | none — this program contains no `prim`, and §6's unresolved-call count is 0 |

**Read the AST when it matters.** The listing is for orientation and review, not for re-deriving the
program.

---

## 6. The program

Generated by `scripts/emitters/print_ge2021.lean` from `FormalRV.Shor.Program.GE2021Paper.ge2021FullShor`.
Gadget level: loops stay rolled and gadget calls stay calls. Section C lists the **32 reachable
gadgets in dependency order** (callees before callers), which is a valid topological order —
verified in-script, 0 violations.

<!-- BEGIN GENERATED — scripts/emitters/print_ge2021.lean, do not hand-edit -->

```text
============================================================================================
GE2021 (arXiv:1905.09749) — FormalRV.Shor.Program.GE2021Paper.ge2021FullShor
reachable gadgets: 32
============================================================================================
Generated by scripts/emitters/print_ge2021.lean — do not hand-edit.
Renderer: script-local `renderX`, = the shipped `Circ.renderG`
(FormalRV/Shor/Program/GateLang.lean:492) with TWO arms repaired:
  * `skip` prints `skip` (shipped: prints nothing).
  * `forRange` / `forRangeH` carry a ‹…› shape tag (shipped: identical lines).
Every other arm is byte-identical to the shipped renderer.
⚠ THIS RENDERING IS NOT LOSSLESS.  Three ambiguities remain; the printed text
  does NOT determine the AST.  Read the AST when it matters.
  1. EXPRESSION ASSOCIATION.  `GExpr.pretty` parenthesises neither child of
     `.add`/`.sub` (GateLang.lean:76-77), so `(A-t)+1` and `A-(t+1)` both print
     `A-t+1` — and under truncated ℕ subtraction (:60) they differ.  Two live
     instances below, both real gadget arguments: the `Rz(expWire+i, …-t+1)` in
     `gExpWindowPrep` (source GE2021Paper.lean:403 = ((m·wExp+i)−t)+1) and the
     `bit W-1-j` guard in `unaryQROMSeg` (source GidneyPrograms.lean:176 =
     (W−1)−j).  `GExpr.prettyP` also DROPS a literal-0 `.add` operand (:74-75).
  2. `seq` is FLATTENED (GateLang.lean:329): seq-ASSOCIATION is not shown.
  3. `prim n args` would print as `call n args` does.  Moot here: this program
     contains no `prim`, and the unresolved-call count in STATS below is 0.
This is the GADGET-LEVEL program: loops stay rolled and gadget calls stay calls.
The instantiated circuit (`ge2021FullShorInst`, GE2021Paper.lean:1220) is NOT
printed.  At `fullEnvG`'s toy parameters it is small (node count in STATS below);
at the paper's parameters (bits=2048, numMults=246, numWin=1024) it is
astronomically large, and only the rolled form above is readable at all.

--------------------------------------------------------------------------------------------
SECTION B — ge2021FullShor (top level)
--------------------------------------------------------------------------------------------
cosetPrepFromZero(bits=bits, cm=cm, N=N, Ninv=Ninv, k=1, regBase=pBase, accBase=accBase, addBase=addBase)
cosetPrepFromZero(bits=bits, cm=cm, N=N, Ninv=Ninv, k=0, regBase=wBase, accBase=accBase, addBase=addBase)
X(ctrl)
gModExpRwLoaded(wExp=wExp, wMul=wMul, W=W, bits=bits, gSep=gSep, pieceLen=pieceLen, pBase=pBase, wBase=wBase, addrZone=addrZone, expWire=expWire, recBase=recBase, numMults=numMults, numWin=numWin, tSize=tSize, ctrl=ctrl, cb=cb)
for i in 0 ..< ((bits+gSep-1)/gSep)·(2·pieceLen+1) do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
  measure(pBase+(numMults mod 2)·(wBase-pBase)+i) → c[pBase+(numMults mod 2)·(wBase-pBase)+i]
  if c[pBase+(numMults mod 2)·(wBase-pBase)+i]:
    X(pBase+(numMults mod 2)·(wBase-pBase)+i)

--------------------------------------------------------------------------------------------
SECTION C — the 32 reachable gadgets, DEPENDENCY ORDER
             (callees strictly before callers; each gadget exactly once)
--------------------------------------------------------------------------------------------

order: hadamards, cPrepMasked, cuccaroMAJ, relocMajChain, cuccaroUMA, relocUmaChainRev, relocAdder, ctrlAddConst, mulAccConst, cxCascade, accYSwapG, mulInPlaceConst, cPrepConst, addConstInto, cosetPrepFromZero, gExpWindowPrep, copyWindowTo, unaryQROMSeg, cuccaroMajChain, cuccaroUmaChainRev, cuccaroAdder, gRunwayAdd, powerProduct, maskedPhaseFlips, powerProductRelease, ge2021Unlookup, gLaRunwayAt, gLaRwAtLoaded, gMultiplyAddRwLoaded, gMultiplicationRwLoaded, gExpWindowMeasure, gModExpRwLoaded

gadget hadamards(base, n)   -- npar_H — was a `prim`, is a loop of H
  for i in 0 ..< n do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    H(base+i)

gadget cPrepMasked(ctrlIdx, addBase, c, n)
  for i in 0 ..< n do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    if bit i of c:
      CX(ctrlIdx, addBase+i)

gadget cuccaroMAJ(a, b, c)   -- MAJ a b c = CX c b ; CX c a ; CCX a b c
  CX(c, b)
  CX(c, a)
  CCX(a, b, c)

gadget relocMajChain(n, accBase, addBase)
  for k in 0 ..< n do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    if k ≠ 0:
      cuccaroMAJ(a=addBase+k-1, b=accBase+k, c=addBase+k)
    else:
      cuccaroMAJ(a=addBase+n, b=accBase, c=addBase)

gadget cuccaroUMA(a, b, c)   -- UMA a b c = CCX a b c ; CX c a ; CX a b
  CCX(a, b, c)
  CX(c, a)
  CX(a, b)

gadget relocUmaChainRev(n, accBase, addBase)
  for k in 0 ..< n do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    if n-1-k ≠ 0:
      cuccaroUMA(a=addBase+n-1-k-1, b=accBase+n-1-k, c=addBase+n-1-k)
    else:
      cuccaroUMA(a=addBase+n, b=accBase, c=addBase)

gadget relocAdder(n, accBase, addBase)   -- relocatedAdderCircuit: Cuccaro on a contiguous accumulator + contiguous addend
  relocMajChain(n=n, accBase=accBase, addBase=addBase)
  relocUmaChainRev(n=n, accBase=accBase, addBase=addBase)

gadget ctrlAddConst(bits, c, ctrlIdx, accBase, addBase)   -- acc += c iff ctrlIdx: masked load ; relocated add ; unload
  cPrepMasked(ctrlIdx=ctrlIdx, addBase=addBase, c=c, n=bits)
  relocAdder(n=bits, accBase=accBase, addBase=addBase)
  cPrepMasked(ctrlIdx=ctrlIdx, addBase=addBase, c=c, n=bits)

gadget mulAccConst(bits, c, srcBase, accBase, addBase)   -- acc += c * src  (shift-and-add over the source bits)
  for i in 0 ..< bits do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    ctrlAddConst(bits=bits, c=(c·2^(i)) mod 2^(bits), ctrlIdx=srcBase+i, accBase=accBase, addBase=addBase)

gadget cxCascade(n, cStride, cBase, tStride, tBase)   -- CX from a source register to a target register, arbitrary strides
  for i in 0 ..< n do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    CX(cBase+cStride·i, tBase+tStride·i)

gadget accYSwapG(bits, aBase, aStride, yBase, yStride)   -- accYSwap: three CX cascades transposing the accumulator with the y register
  cxCascade(n=bits, cStride=aStride, cBase=aBase, tStride=yStride, tBase=yBase)
  cxCascade(n=bits, cStride=yStride, cBase=yBase, tStride=aStride, tBase=aBase)
  cxCascade(n=bits, cStride=aStride, cBase=aBase, tStride=yStride, tBase=yBase)

gadget mulInPlaceConst(bits, c, cinv, regBase, accBase, addBase)   -- reg := c * reg mod 2^bits, in place (needs c odd): compute ; swap ; uncompute
  mulAccConst(bits=bits, c=c, srcBase=regBase, accBase=accBase, addBase=addBase)
  accYSwapG(bits=bits, aBase=regBase, aStride=1, yBase=accBase, yStride=1)
  mulAccConst(bits=bits, c=(2^(bits)-cinv) mod 2^(bits), srcBase=regBase, accBase=accBase, addBase=addBase)

gadget cPrepConst(addBase, c, n)
  for i in 0 ..< n do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    if bit i of c:
      X(addBase+i)

gadget addConstInto(bits, c, accBase, addBase)   -- acc += c (unconditional): load ; relocated add ; unload
  cPrepConst(addBase=addBase, c=c, n=bits)
  relocAdder(n=bits, accBase=accBase, addBase=addBase)
  cPrepConst(addBase=addBase, c=c, n=bits)

gadget cosetPrepFromZero(bits, cm, N, Ninv, k, regBase, accBase, addBase)   -- |0..0> -> (1/sqrt 2^cm) sum_{j<2^cm} |k + j*N>  -- the runway prep, as a circuit
  hadamards(base=regBase, n=cm)
  mulInPlaceConst(bits=bits, c=N, cinv=Ninv, regBase=regBase, accBase=accBase, addBase=addBase)
  addConstInto(bits=bits, c=k, accBase=regBase, addBase=addBase)

gadget gExpWindowPrep(wExp, expWire, recBase, m)   -- introduce a fresh group of wExp exponent qubits: semi-classical phase corrections from every previously recorded outcome, then H
  for i in 0 ..< wExp do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    for t in 0 ..< m·wExp+i do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
      if c[recBase+t]:
        Rz(expWire+i, -π/2^m·wExp+i-t+1)
    H(expWire+i)

gadget copyWindowTo(w, yBase, j, addrBase)   -- copy exponent window j into the lookup address register
  for i in 0 ..< w do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    CX(yBase+j·w+i, addrBase+i)

gadget unaryQROMSeg(d, W, addrBase, ancBase, posBase, posStride, segLen, segStride, ctrl, base, tOff, cb)   -- unary-iteration QROM read onto a SEGMENT-MAJOR output layout; 2^d - 1 Toffoli
  if d ≠ 0:
    CCX(ctrl, addrBase+d-1, ancBase+d-1)
    unaryQROMSeg(d=d-1, W=W, addrBase=addrBase, ancBase=ancBase, posBase=posBase, posStride=posStride, segLen=segLen, segStride=segStride, ctrl=ancBase+d-1, base=base+2^(d-1), tOff=tOff, cb=cb)
    CX(ctrl, ancBase+d-1)
    unaryQROMSeg(d=d-1, W=W, addrBase=addrBase, ancBase=ancBase, posBase=posBase, posStride=posStride, segLen=segLen, segStride=segStride, ctrl=ancBase+d-1, base=base, tOff=tOff, cb=cb)
    CX(ctrl, ancBase+d-1)
    measure(ancBase+d-1) → c[ancBase+d-1]
    if c[ancBase+d-1]:
      X(ancBase+d-1)
  else:
    for j in 0 ..< W do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
      if bit W-1-j of T[tOff+base]:
        CX(ctrl, posBase+segStride·((W-1-j)/segLen)+posStride·((W-1-j) mod segLen))

gadget cuccaroMajChain(n, q)   -- MAJ on the triple at q+2k, ascending; HEAD-FIRST to match cuccaro_maj_chain
  for k in 0 ..< n do    ‹forRangeH — HEAD-FIRST: c₀ ; (c₁ ; (… ; I))›
    cuccaroMAJ(a=q+2·k, b=q+2·k+1, c=q+2·k+2)

gadget cuccaroUmaChainRev(n, q)   -- UMA on the triple at q+2k, DESCENDING k; matches cuccaro_uma_chain_reverse's tail-first recursion
  for k = n-1 down to 0 do
    cuccaroUMA(a=q+2·k, b=q+2·k+1, c=q+2·k+2)

gadget cuccaroAdder(n, q)   -- the n-bit Cuccaro adder: forward MAJ chain, then reverse UMA chain
  cuccaroMajChain(n=n, q=q)
  cuccaroUmaChainRev(n=n, q=q)

gadget gRunwayAdd(bits, gSep, pieceLen, q)   -- ceil(bits/gSep) disjoint Cuccaro adds of width pieceLen, stride 2*pieceLen+1
  for p in 0 ..< (bits+gSep-1)/gSep do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    cuccaroAdder(n=pieceLen, q=q+p·(2·pieceLen+1))

gadget powerProduct(k, addrBase, ppBase)   -- pp[S] = prod_{i in S} addr[i], for every subset S of the k address bits; 2^k - k - 1 Toffoli
  X(ppBase)
  CX(addrBase, ppBase+1)
  for i in 1 ..< k do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    CX(addrBase+i, ppBase+2^(i))
    for S in 1 ..< 2^(i) do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
      CCX(ppBase+S, addrBase+i, ppBase+S+2^(i))

gadget maskedPhaseFlips(kL, kH, ppLow, ppHigh, tOff)   -- CZ(L*[mL], H*[mH]) for each set bit of Tbar; Clifford
  for mL in 0 ..< 2^(kL) do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    for mH in 0 ..< 2^(kH) do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
      if bit mH of Tbar[tOff+mL]:
        controlled by qubit ppLow+mL:
          Rz(ppHigh+mH, -π/2^0)

gadget powerProductRelease(k, addrBase, ppBase)   -- paper-faithful uncompute: X-basis measure each |S|>=2 product with its CZ fixup; Clifford for the copies
  for i = k-1 down to 0 do
    for S in 1 ..< 2^(i) do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
      H(ppBase+S+2^(i))
      measure(ppBase+S+2^(i)) → c[ppBase+S+2^(i)]
      if c[ppBase+S+2^(i)]:
        controlled by qubit ppBase+S:
          Rz(addrBase+i, -π/2^0)
        X(ppBase+S+2^(i))
  for i in 0 ..< k do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    CX(addrBase+i, ppBase+2^(i))
  X(ppBase)

gadget ge2021Unlookup(W, posBase, posStride, segLen, segStride, w, addrBase, ppLow, ppHigh)   -- GE2021/Gidney2019 measured unlookup: X-basis measure the output, then the outcome-conditioned phase fixup
  for i in 0 ..< W do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    H(posBase+segStride·(i/segLen)+posStride·(i mod segLen))
    measure(posBase+segStride·(i/segLen)+posStride·(i mod segLen)) → c[posBase+segStride·(i/segLen)+posStride·(i mod segLen)]
  powerProduct(k=w/2, addrBase=addrBase, ppBase=ppLow)
  powerProduct(k=w-w/2, addrBase=addrBase+w/2, ppBase=ppHigh)
  for i in 0 ..< W do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    if c[posBase+segStride·(i/segLen)+posStride·(i mod segLen)]:
      maskedPhaseFlips(kL=w/2, kH=w-w/2, ppLow=ppLow, ppHigh=ppHigh, tOff=i·2^(w/2))
  powerProductRelease(k=w/2, addrBase=addrBase, ppBase=ppLow)
  powerProductRelease(k=w-w/2, addrBase=addrBase+w/2, ppBase=ppHigh)
  for i in 0 ..< W do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    if c[posBase+segStride·(i/segLen)+posStride·(i mod segLen)]:
      X(posBase+segStride·(i/segLen)+posStride·(i mod segLen))

gadget gLaRunwayAt(w, W, bits, gSep, pieceLen, addrBase, ancBase, ppLow, ppHigh, q, ctrl, tOff, cb)   -- GE2021 lookup-addition: segmented unary read ; one Cuccaro per runway piece ; measured release ; deferred phase correction
  unaryQROMSeg(d=w, W=W, addrBase=addrBase, ancBase=ancBase, posBase=q+2, posStride=2, segLen=gSep, segStride=2·pieceLen+1, ctrl=ctrl, base=0, tOff=tOff, cb=cb)
  gRunwayAdd(bits=bits, gSep=gSep, pieceLen=pieceLen, q=q)
  ge2021Unlookup(W=W, posBase=q+2, posStride=2, segLen=gSep, segStride=2·pieceLen+1, w=w, addrBase=addrBase, ppLow=ppLow, ppHigh=ppHigh)

gadget gLaRwAtLoaded(wExp, wMul, W, bits, gSep, pieceLen, srcBase, tgtBase, addrZone, eBase, eWin, m, k, ctrl, tOff, cb)   -- load exponent window m and multiplier window k of srcBase into one address; runway lookup-add into tgtBase; unload
  copyWindowTo(w=wExp, yBase=eBase, j=eWin, addrBase=addrZone+k·(2·(wExp+wMul)+2^((wExp+wMul)/2)+2^(wExp+wMul-(wExp+wMul)/2)))
  copyWindowTo(w=wMul, yBase=srcBase, j=k, addrBase=addrZone+k·(2·(wExp+wMul)+2^((wExp+wMul)/2)+2^(wExp+wMul-(wExp+wMul)/2))+wExp)
  gLaRunwayAt(w=wExp+wMul, W=W, bits=bits, gSep=gSep, pieceLen=pieceLen, addrBase=addrZone+k·(2·(wExp+wMul)+2^((wExp+wMul)/2)+2^(wExp+wMul-(wExp+wMul)/2)), ancBase=addrZone+k·(2·(wExp+wMul)+2^((wExp+wMul)/2)+2^(wExp+wMul-(wExp+wMul)/2))+wExp+wMul, ppLow=addrZone+k·(2·(wExp+wMul)+2^((wExp+wMul)/2)+2^(wExp+wMul-(wExp+wMul)/2))+2·(wExp+wMul), ppHigh=addrZone+k·(2·(wExp+wMul)+2^((wExp+wMul)/2)+2^(wExp+wMul-(wExp+wMul)/2))+2·(wExp+wMul)+2^((wExp+wMul)/2), q=tgtBase, ctrl=ctrl, tOff=tOff, cb=cb)
  copyWindowTo(w=wMul, yBase=srcBase, j=k, addrBase=addrZone+k·(2·(wExp+wMul)+2^((wExp+wMul)/2)+2^(wExp+wMul-(wExp+wMul)/2))+wExp)
  copyWindowTo(w=wExp, yBase=eBase, j=eWin, addrBase=addrZone+k·(2·(wExp+wMul)+2^((wExp+wMul)/2)+2^(wExp+wMul-(wExp+wMul)/2)))

gadget gMultiplyAddRwLoaded(wExp, wMul, W, bits, gSep, pieceLen, pBase, wBase, addrZone, eBase, eWin, m, pass, numWin, tSize, ctrl, cb)   -- one scaled addition: target += source * k (mod N), over the source's numWin windows
  for k in 0 ..< numWin do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    gLaRwAtLoaded(wExp=wExp, wMul=wMul, W=W, bits=bits, gSep=gSep, pieceLen=pieceLen, srcBase=pBase+((m+pass) mod 2)·(wBase-pBase), tgtBase=pBase+((m+pass+1) mod 2)·(wBase-pBase), addrZone=addrZone, eBase=eBase, eWin=eWin, m=m, k=k, ctrl=ctrl, tOff=((2·m+pass)·numWin+k)·tSize, cb=cb)

gadget gMultiplicationRwLoaded(wExp, wMul, W, bits, gSep, pieceLen, pBase, wBase, addrZone, eBase, eWin, m, numWin, tSize, ctrl, cb)   -- one windowed modular multiplication at exponent window m: two scaled additions, registers alternating
  gMultiplyAddRwLoaded(wExp=wExp, wMul=wMul, W=W, bits=bits, gSep=gSep, pieceLen=pieceLen, pBase=pBase, wBase=wBase, addrZone=addrZone, eBase=eBase, eWin=eWin, m=m, pass=0, numWin=numWin, tSize=tSize, ctrl=ctrl, cb=cb)
  gMultiplyAddRwLoaded(wExp=wExp, wMul=wMul, W=W, bits=bits, gSep=gSep, pieceLen=pieceLen, pBase=pBase, wBase=wBase, addrZone=addrZone, eBase=eBase, eWin=eWin, m=m, pass=1, numWin=numWin, tSize=tSize, ctrl=ctrl, cb=cb)

gadget gExpWindowMeasure(wExp, expWire, recBase, m)   -- measure the live exponent group, record the outcomes, and free the qubits for reuse
  for i in 0 ..< wExp do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    measure(expWire+i) → c[expWire+i]
    if c[expWire+i]:
      CX(expWire+i, recBase+m·wExp+i)
      X(expWire+i)

gadget gModExpRwLoaded(wExp, wMul, W, bits, gSep, pieceLen, pBase, wBase, addrZone, expWire, recBase, numMults, numWin, tSize, ctrl, cb)   -- ★ GE2021's modular exponentiation as SHIPPED: recycled semi-classical QFT interleaved with carry-runway windowed multiplications
  for m in 0 ..< numMults do    ‹forRange — ACCUMULATE: ((I ; c₀) ; c₁) ; …›
    gExpWindowPrep(wExp=wExp, expWire=expWire, recBase=recBase, m=m)
    gMultiplicationRwLoaded(wExp=wExp, wMul=wMul, W=W, bits=bits, gSep=gSep, pieceLen=pieceLen, pBase=pBase, wBase=wBase, addrZone=addrZone, eBase=expWire, eWin=0, m=m, numWin=numWin, tSize=tSize, ctrl=ctrl, cb=cb)
    gExpWindowMeasure(wExp=wExp, expWire=expWire, recBase=recBase, m=m)

--------------------------------------------------------------------------------------------
SECTION D — the parameter environment `fullEnvG` (GE2021Paper.lean:1124)
--------------------------------------------------------------------------------------------
  w = 3
  wExp = 2
  wMul = 1
  W = 5
  bits = 6
  gSep = 3
  pieceLen = 4
  pBase = 0
  wBase = 20
  addrZone = 40
  qStart = 0
  numWin = 2
  tSize = 32
  cb = 0
  ctrl = 900
  cm = 2
  N = 15
  Ninv = 47
  kOff = 7
  regBase = 300
  accBase = 320
  addBase = 340
  expWire = 400
  recBase = 500
  numMults = 3
  nExp = 6

  (array parameters come from `GidneyPrograms.arrs`; `wellScoped` declares the
   single array symbol "T" — GE2021Paper.lean:1149)

--------------------------------------------------------------------------------------------
SECTION E — STATS
--------------------------------------------------------------------------------------------
  reachable gadgets                  : 32
  total gadgets in env               : 122
  gadgets in env NOT reachable       : 90
  called-but-undefined gadget names  : 0
  dependency-order violations        : 0
  ge2021FullShor.hasCall             : true
  ge2021FullShor.noCall              : false
  ge2021FullShor AST nodes           : 13

  renderer self-test — the TWO repaired arms, measured not asserted:
    shipped renderG  `X(0) ⨾ skip`  vs  `X(0)`     collide : true
    renderX          `X(0) ⨾ skip`  vs  `X(0)`     collide : false
    shipped renderG  forRange vs forRangeH         collide : true
    renderX          forRange vs forRangeH         collide : false
    (each repair must read  shipped=true / renderX=false.  This exercises ONLY
     the two repaired arms; it cannot see the three residual ambiguities above.)
  ge2021FullShorInst hasCall/noCall   : false / true, 9266 AST nodes   (70 ms)
  (ge2021FullShorInst = Circ.instantiate env arrs 60000 fullEnvG ge2021FullShor,
   GE2021Paper.lean:1220 — forcing it is the only expensive computation here)
  total printed lines (this file)    : 297
============================================================================================
```

<!-- END GENERATED -->

---

## 7. Reading the program

### 7.1 The five stages, and which of them emit gates

`ge2021FullShor` carries five numbered comment stages, but **only three emit gates**. Stages (2) and
(5) are comments recording that an earlier construction was *removed*; stage (5)'s slot is now
occupied by a different circuit.

| stage | emits | what | paper |
|---|---|---|---|
| (1) | 2 calls | `cosetPrepFromZero` twice — the product register `p` prepared to the coset of 1, the workspace `w` to the coset of 0, each with an oblivious carry runway | **main.tex:1008-1010**, quoted at `GE2021Paper.lean:1081-1084` |
| (2) | **nothing** | up-front exponent superposition, *removed*: each group of `wExp` exponent qubits is introduced, phased, used and measured **inside** the modexp, so only `wExp` are ever live | main.tex:485 (`:1089-1093`) |
| (3) | 1 gate | `X(ctrl)` — holds the lookup control at \|1⟩. Every `unaryQROM` AND-tree is conditioned on it; leaving it low makes the whole modexp write **nothing** | this file's §3b (`:1094-1096`) |
| (4) | 1 call | `gModExpRwLoaded` — the address-loaded, **carry-runway** windowed modular exponentiation. Not the flat `gModExpLoaded`: splitting the accumulator into runway pieces is the paper's title result | **main.tex:1012-1016, 530-534** (`:1098-1109`) |
| (5) | 1 `mz` loop | the B9 readout — measure `pieceCount·(2·pieceLen+1)` wires of whichever register holds the product (`pBase` if `numMults` is even, `wBase` if odd). The trailing `scIQFT` is *removed*; the semi-classical transform is interleaved with the multiplications, which is what makes recycling possible | **main.tex:1019-1021**, quoted at `:1116-1121` |

So the top level makes exactly **three calls to two distinct gadgets**; everything else is one `X`
and one `forRange` of `Circ.mz`.

### 7.2 Reachability

| | count |
|---|---|
| gadgets in `env = ge2021Gadgets ++ gidneyGadgets` (`GE2021Paper.lean:440`) | **122** |
| reachable from `ge2021FullShor` | **32** |
| not reachable | **90** |
| called-but-undefined names | **0** |
| duplicate names (either list, or across them) | **0** |

The 90 unreachable gadgets are not dead weight in a single program — `env` is shared. They bucket
as: Gidney-2025's loop1/loop2/loop4 and loop3 families (**36**), GE2021's *other* QROM (the X-flip
enumeration lookup, 7) and the windowed multiplier built on it (9), the flat non-runway variants of
each fold level, the superseded trailing/per-bit semi-classical IQFT (5), the one-hot phaseup family
deleted 2026-07-27 (5, including `phaseupPP`), and the old `cosetPrep` (1).

⚠ **`env`'s `++` order is currently inert but is a latent hazard.** `GadgetEnv.find` is first-match
(`GateLang.lean:408`), so an entry added to `ge2021Gadgets` under a name already in `gidneyGadgets`
would silently shadow it for every caller in the shipped program. Today no name collides.

### 7.3 The parameter environment `fullEnvG` (`GE2021Paper.lean:1124-1143`)

26 bindings; **21 are used** by `ge2021FullShor` and **5 are not** (`w`, `qStart`, `kOff`,
`regBase`, `nExp` — leftovers of the flat chain and of the single-register coset prep).

These are **toy parameters for evaluation**, not the paper's. `bits = 6`, `N = 15`, `cm = 2`,
`numMults = 3`, `numWin = 2`, `W = 5`, `gSep = 3`, `pieceLen = 4`; registers at `pBase = 0`,
`wBase = 20`, `addrZone = 40`, `expWire = 400`, `recBase = 500`, `ctrl = 900`. The paper's are
`bits = 2048`, `numMults = 246`, `numWin = 1024`.

`Ninv = 47` because `15 · 47 = 705 ≡ 1 (mod 2^6)`; this binding was `4111` until it was corrected
this session, and the file now carries arithmetic `#guard`s pinning it (`:1175-1181`).

At `fullEnvG` the instantiated circuit `ge2021FullShorInst` (`:1220`) is **9,266 AST nodes** and
takes ~90 ms to force — see §6's STATS. At the paper's parameters it is astronomically large, and
only the rolled form in §6 is readable at all.

---

## 8. What this program is — and is not

Read this before citing anything above.

### 8.1 Nothing here is verified

**No theorem anywhere in the repo mentions `ge2021FullShor` or `ge2021FullShorInst`.**
`GE2021Paper.lean` contains **0 theorems and 99 `#guard`s**. A `#guard` is an evaluator check at one
configuration, not a proof; it says nothing at the paper's parameters and nothing about semantics.
The `#guard`s that do exist are mostly structural (wire counts, costs, well-formedness) at
`fullEnvG`'s toy values.

Certificates *do* exist, but they are about **gadgets**, in
`FormalRV/Shor/ProgramAdapters/GE2021/` (140 `#verify_clean` gates): the cost and footprint of
`gRunwayAdd`, the composite Toffoli count of `ge2021Unlookup`, the QROM read's functional and
workspace obligations at the shipped configuration. See `HANDOFF_GE2021_PLAN.md` for the reuse map
and the work list.

### 8.2 The unlookup fixup is Gidney-2025's construction, not GE2021's

⚠ Three of the 32 reachable gadgets — `powerProduct` (`GidneyPrograms.lean:278`),
`powerProductRelease` (`:318`), `maskedPhaseFlips` (`:335`) — are **Gidney 2025**'s power-product
phaseup, per that file's own section header at `:248-250` ("THE PAPER'S PHASEUP … Gidney 2025
§Phaseup Operation, main.tex:1455-1462"). They are reached through `gLaRunwayAt` → `ge2021Unlookup`
(`GidneyPrograms.lean:574`, calls at `:588-597`).

`GidneyPrograms.lean:389-390` states it plainly: **GE2021 (1905.09749) "contains NO phaseup at all
(zero occurrences of phaseup / power product / masked phase)"**. GE2021's own fixup
(main.tex:595-598) recycles the measured output register at essentially zero net ancillae; the
construction shipped here allocates `2^(w/2) + 2^(w−w/2)` fresh wires instead. So this is a
**cross-paper import**: a Gidney-2025 family wired to serve the Gidney-2019 measured-unlookup fixup
that GE2021 cites at main.tex:583.

The consequence for the resource claim: `GE2021Paper.lean:938-946` reconciles this program's
per-lookup-add cost against the paper's own `anc/estimate_costs.py` only via **two opposite-signed
substitutions** — a `+2` adder excess and a `−10` phaseup saving (`phaseupToff 10 = 52` against the
script's `2√(2^10−1) = 62`). The totals agree; the objects do not.

### 8.3 Two further scope limits

* **`gExpWindowPrep` applies its phase corrections before the `H`**, i.e. to a `|0⟩`-supported wire,
  where `Rz` is a global phase; and group `m` reads record slots that `gExpWindowMeasure` writes only
  afterwards. The repo has already diagnosed this defect class on its own objects
  (`RecycledLadderCapstone.lean:62-72` carries a live "⚠️ ABANDONED — DEGENERATE" banner). Treat the
  exponent arm of §6 as *not yet correct*, not merely unproved.
* **The paper's own assumptions stay named.** Even the circuit-level results this repo does have
  (`ge2021_from_zero_end_to_end`) rest on GE2021's Assumption 1 (`EHNoWrap`) and Assumption 2 as
  hypotheses. Nothing in this document changes that.
