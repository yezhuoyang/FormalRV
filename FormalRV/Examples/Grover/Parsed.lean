/-
  FormalRV.Examples.Grover.Parsed — **GROVER'S `R_count` COLUMN, STATED AND PROVED AS THE PARSE.**

  ## THE LAW THIS FILE EXISTS TO OBEY

  *"You cannot define any proof obligation in Lean.  All proof obligations are parsed from the
  `.prog` files."*

  `FormalRV/QParamSpec/FormalRV.Examples.DJ.Parsed.lean` did this for DJ's `A` column — the first of the tree's 35.  This is
  the second, and it is the first on the RESOURCE rail: until now `FormalRV/QParamSpec/QParamMeaning.
  specCostOK` had **no consumer at all**, because no shipped `.prog` file carried a `resource` line.
  A meaning function with no consumer is green and dead.

  ## ⚠⚠ AND THE COLUMN IT REPLACES WAS **VACUOUSLY TRUE**, NOT MERELY UNPARSED

  `specCostOK` is `∀ (k, v) ∈ b.resource, …`.  With no `resource` line the list is `[]` and the
  quantifier is empty, so `specCostOK groverReq …` held of **every** cost — including a cost that
  disagreed with the program at every parameter point.  `grover_resource_is_not_empty` below is the
  pin that this is no longer so; it is the whole reason the line had to be written before anything
  could be proved about it.

  ## WHAT IS DIFFERENT FROM `FormalRV/QParamSpec/Grover.lean`'s `groverRcount`

  `groverRcount` (`Grover.lean:455`) is a Lean `def` quantified over a `CostExpr`.  `grover_R_count`
  (`:775`) is a Lean `def` naming `groverCost` (`:449`), a Lean `def`.  Nothing in that chain reads
  the shipped file, so all of it could drift from `FormalRV/Examples/Grover/GroverLegacy.prog` without a single
  build going red.  The content of `grover_R_count_parsed` below is instead
  `FormalRV/Examples/Grover/GroverLegacy.prog`'s own `resource` line, read by `FormalRV/QParamSpec/QParamParser.lean`,
  reflected by `qparmspec_def`, and given meaning by `specCostOK`.  Delete the line from the file and
  `grover_resource_is_the_parse` goes RED.  That is the whole point.

  ## AND THE EXISTING PROOF IS REUSED, NOT REDONE

  `grover_R_count_holds` (`Grover.lean:2310`, `#verify_clean`) already prices the elaborated
  program at every parameter point with `2 ≤ n`.  Everything below it is arithmetic: the parsed
  expressions are evaluated in ℂ and shown equal to `groverCost`'s ℕ fields.  The one real step is
  `evalF_popcount` (§2), because the shipped file inlines `zeroBits` as a `Σ`.
-/
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.Examples.Grover.Depth
import FormalRV.QParamSpec.QParam.QParamLayering
-- ★★★ 2026-08-22: the per-wire release facts for the WHOLE `ensures` band `[0, rec+n)`.  This
-- import is what lets the `A` column be discharged HERE rather than described here.
import FormalRV.Examples.Grover.Readout
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Parsed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Grover.Spec

/-! ## §1 THE CONTEXT — Grover's five `params`, in the spec language's ℂ-valued form

★ **THE RECORD BASE COMES FROM THE FILE.**  `ctxOf` reads `groverReq.qWidth`, i.e. the `q:`
expression of `GroverLegacy.prog`'s own `program[q: rec + n, c: n]` line, so `c[j]` is wire `rec + n + j`
— which is exactly the band `groverS` reads (`Grover.lean:391`, `readsProb dim (rec + n) n s`).
⚠ `preAt` must NOT be used for anything touching `c[…]`: it never sets `rbase`, so the record band
would silently name `[0, n)` — the DATA band.  That is the DJ bug recorded at
`QParamBinding.lean:159`. -/

/-- Grover's environment, as a spec-language `Ctx`. -/
noncomputable def groverCtx (dim n k s anc rec : Nat) : Ctx :=
  ctxOf groverReq dim [("n", n), ("k", k), ("s", s), ("anc", anc), ("rec", rec)]

/-- ⚠ The `params` reach `Ctx.vars` in file order, under `Nat.cast` — so `toI_natCast` applies and
    `omega`/`push_cast` can see through every clause. -/
theorem groverCtx_vars (dim n k s anc rec : Nat) :
    (groverCtx dim n k s anc rec).vars
      = [("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ)), ("k", ((k : ℕ) : ℂ)),
         ("s", ((s : ℕ) : ℂ)), ("anc", ((anc : ℕ) : ℂ)), ("rec", ((rec : ℕ) : ℂ))] := rfl

theorem lookup_n (dim n k s anc rec : Nat) :
    (groverCtx dim n k s anc rec).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, groverCtx_vars]

theorem lookup_k (dim n k s anc rec : Nat) :
    (groverCtx dim n k s anc rec).lookupVar "k" = ((k : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, groverCtx_vars]

theorem lookup_s (dim n k s anc rec : Nat) :
    (groverCtx dim n k s anc rec).lookupVar "s" = ((s : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, groverCtx_vars]

/-! ### §1b THE EVALUATOR ARMS AND THE POPCOUNT LIVE IN THE CORE

⚠ THEY USED TO LIVE HERE, AND DJ'S `resource` LINE NEEDED THE IDENTICAL SET.  A second copy is how
a tree ends up with two evaluators, so they moved to `FormalRV/QParamSpec/QParamEval.lean` — `evalF_add'`
… `evalF_sum'`, `foldl_cast_list`, `toI_intCast`, `toI_of_natCast_eq`, `popCount`, `evalF_bit` and
`evalF_popcount`, all generalised over the `DefEnv` and over the variable NAMES.  What stays below
is the part that is genuinely Grover's: `zeroBits`, which is `Grover.lean`'s own function. -/

/-! ## §2 THE ONE REAL ARITHMETIC STEP — the inlined `zeroBits`

`FormalRV/Examples/Grover/GroverLegacy.prog` writes `n - (Σ i < n . (s >> i) % 2)` where the design corpus
writes `zeroBits(n, s)`, because `FormalRV/QParamSpec/Parser.lean` refuses a recursive `define` twice over.
The two are the same function, and this section is the proof of that rather than the assertion of
it.  ⚠ `Σ` is `SExpr.sum`, whose body is evaluated under `Ctx.withVar`, so the summand's `s` must
still resolve past the freshly bound `i`. -/


/-- ★ **`zeroBits` AND `popCount` PARTITION THE BAND.**  `Grover.lean:424`'s `zeroBits` counts the
    complement of this file's `popCount` over the same `List.range n`. -/
theorem zeroBits_succ (s m : Nat) :
    zeroBits s (m + 1) = zeroBits s m + (if s.testBit m then 0 else 1) := by
  simp only [zeroBits, List.range_succ, List.filter_append, List.length_append]
  cases h : s.testBit m <;> simp [h]

theorem zeroBits_add_popCount (s n : Nat) : zeroBits s n + popCount s n = n := by
  induction n with
  | zero => simp [zeroBits, popCount]
  | succ m ih =>
      rw [zeroBits_succ, popCount_succ]
      cases h : s.testBit m <;> simp [h] <;> omega

theorem zeroBits_eq_sub (s n : Nat) : zeroBits s n = n - popCount s n := by
  have := zeroBits_add_popCount s n; omega

/-- ⚠ `popCount` is the CORE's (`FormalRV/QParamSpec/QParamEval.lean`); only `zeroBits`, which is
    `Grover.lean:424`'s own function, is Grover's. -/
theorem popCount_le (s n : Nat) : popCount s n ≤ n := by
  have := zeroBits_add_popCount s n; omega

/-! ## §3 THE `resource` LINE **IS** THE PARSE — the drift detectors

⚠ These are `rfl`, and they are load-bearing rather than decorative.  `groverReq` is an opaque
`qparmspec_def` constant with no equation lemmas, so `simp` cannot unfold it; rewriting with these is
what lets `specCostOK`'s membership test reduce.  And they are the DELETION CONTROL: remove the
`resource` line from `FormalRV/Examples/Grover/GroverLegacy.prog` and this theorem is the one that goes red. -/

/-- ★★★★★ **THE FIVE KEYS, AS THE FILE WRITES THEM.** -/
theorem grover_resource_is_the_parse :
    groverReq.resource =
      [ (ResKey.toffoli, .mul (.mul (.lit 4) (.var "k")) (.sub (.var "n") (.lit 2)))
      , (ResKey.t,       .mul (.mul (.lit 28) (.var "k")) (.sub (.var "n") (.lit 2)))
      , (ResKey.clifford,
          .add (.mul (.lit 2) (.var "n"))
            (.mul (.var "k")
              (.add
                (.add (.mul (.lit 4) (.var "n"))
                  (.mul (.lit 2)
                    (.sub (.var "n")
                      (.sum "i" (.var "n")
                        (.mod (.shr (.var "s") (.var "i")) (.lit 2))))))
                (.lit 6))))
      , (ResKey.rot,  .lit 0)
      , (ResKey.meas, .var "n")
      , (ResKey.toffdepth, .mul (.mul (.lit 4) (.var "k")) (.sub (.var "n") (.lit 2))) ] := rfl

/-- ⚠⚠ **THE ANTI-VACUITY PIN.**  `specCostOK` is `∀ (k,v) ∈ resource, …`.  Before the line
    existed the list was `[]` and the column held of EVERY cost — a green claim about nothing.
    This is the statement that the quantifier now has something to range over. -/
theorem grover_resource_is_not_empty : groverReq.resource ≠ [] := by
  rw [grover_resource_is_the_parse]; simp

/-- ⚠ …and the record base is `GroverLegacy.prog`'s own declared qubit width, `rec + n`. -/
theorem grover_qWidth_is_the_declaration :
    groverReq.qWidth = some (SExpr.add (.var "rec") (.var "n")) := rfl

/-- ★ `c[j]` is wire `rec + n + j` — the band `groverS` reads, not `[rec, rec+n)`. -/
theorem grover_rbase_is_the_declared_width (dim n k s anc rec : Nat) :
    (groverCtx dim n k s anc rec).rbase = rec + n := by
  simp only [groverCtx, ctxOf, grover_qWidth_is_the_declaration]
  simp [natEnv, toN, toI, Ctx.lookupVar, SExpr.evalF]
  omega

/-! ## §4 ★★★★★ THE OBLIGATION — **THIS IS THE PARSE, NOT A `def`**

★ Note what is NOT here: no `groverCost`, no `groverRcount`.  Those are `Grover.lean`'s words.
This statement's content is one line of a `.prog` file.

⚠⚠ **THE `∃ cost, … = some cost` IS LOAD-BEARING AND MUST NOT BE WEAKENED TO `∀ cost, … → …`.**
`Circ.cost?` returns `none` on any un-inlined `call`, any `prim` and any unresolved `inv`, so the
`∀`-shaped wrapper inside `Meaning.specSat` is satisfied by a program that REFUSES TO PRICE.  That
is the `supportsOf`-`getD` failure class exactly.  Carrying the witness is what makes the column a
claim about THIS program rather than about the walk's willingness to run. -/
noncomputable def grover_R_count_parsed (dim n k s anc rec : Nat) : Prop :=
  ∃ cost : Cost,
    Circ.cost? (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = some cost
      ∧ specCostOK groverReq groverDefs 64 (groverCtx dim n k s anc rec) cost

/-- ★★★ **THE PARSED `clifford` EXPRESSION EVALUATES TO THE SHIPPED COST'S `cliff` FIELD.**
Factored out of the theorem below because the negative control in §4b consumes it too: a control
that re-derives its own arithmetic is not testing the same thing the claim asserts. -/
theorem evalF_res_clifford (dim n k s anc rec : Nat) :
    SExpr.evalF groverDefs 64 (groverCtx dim n k s anc rec)
        (.add (.mul (.lit 2) (.var "n"))
          (.mul (.var "k")
            (.add
              (.add (.mul (.lit 4) (.var "n"))
                (.mul (.lit 2)
                  (.sub (.var "n")
                    (.sum "i" (.var "n")
                      (.mod (.shr (.var "s") (.var "i")) (.lit 2))))))
              (.lit 6))))
      = (((groverCost n k s).cliff : ℕ) : ℂ) := by
  -- ★ THE `simp` SET DESCENDS THROUGH `+ - *` AND STOPS AT THE `Σ` (§1b), so `evalF_popcount`
  --   still has something to fire on.  `SExpr.evalF` itself is deliberately NOT in it.
  have hpop := evalF_popcount groverDefs (groverCtx dim n k s anc rec) "s" "n" n s
    (lookup_n dim n k s anc rec) (lookup_s dim n k s anc rec) (by decide)
  have hzsub : ((n : ℕ) : ℂ) - ((popCount s n : ℕ) : ℂ) = ((zeroBits s n : ℕ) : ℂ) := by
    rw [zeroBits_eq_sub, Nat.cast_sub (popCount_le s n)]
  simp only [evalF_add', evalF_mul', evalF_sub', evalF_var', evalF_lit',
    lookup_n, lookup_k, hpop, hzsub, groverCost]
  push_cast; ring

/-- ★★★★★ **GROVER'S `R_count` COLUMN, AS THE PARSED OBLIGATION, HOLDS** — from
`grover_R_count_holds`, the lane's own proof, carried across.

⚠ `2 ≤ n` is the ONLY hypothesis, exactly as in `grover_R_count_holds`: the resource rail mentions
no `dim`, no `BaseCom` and no state, so it does not consume the precondition.  `dim` appears only
because `groverCtx` carries it. -/
theorem grover_specCostOK_at_groverCost (dim n k s anc rec : Nat) (hn : 2 ≤ n) :
    specCostOK groverReq groverDefs 64 (groverCtx dim n k s anc rec) (groverCost n k s) := by
  intro key val hmem
  rw [grover_resource_is_the_parse] at hmem
  have hnsub : ((n : ℕ) : ℂ) - ((2 : ℕ) : ℂ) = (((n - 2 : ℕ) : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · -- toffoli : 4*k*(n-2)
    refine toI_of_natCast_eq (m := (groverCost n k s).toff) ?_
    simp only [evalF_mul', evalF_sub', evalF_var', evalF_lit',
      lookup_n, lookup_k, hnsub, groverCost]
    push_cast; ring
  · -- t : 28*k*(n-2)
    refine toI_of_natCast_eq (m := (groverCost n k s).t) ?_
    simp only [evalF_mul', evalF_sub', evalF_var', evalF_lit',
      lookup_n, lookup_k, hnsub, groverCost]
    push_cast; ring
  · -- clifford : 2*n + k*(4*n + 2*zeroBits(n,s) + 6)
    exact toI_of_natCast_eq (evalF_res_clifford dim n k s anc rec)
  · -- rot : 0
    refine toI_of_natCast_eq (m := (groverCost n k s).rot) ?_
    simp only [evalF_lit', groverCost]
  · -- meas : n
    refine toI_of_natCast_eq (m := (groverCost n k s).meas) ?_
    simp only [evalF_var', lookup_n, groverCost]
  · -- ⚠ `toffdepth` is NOT `specCostOK`'s key — it dispatches to `True` here and is the business
    --   of `specLayeringOK` (§4c).  This arm is where the two meaning functions hand over.
    trivial

/-- ★★★★★ **GROVER'S `R_count` COLUMN, AS THE PARSED OBLIGATION, HOLDS** — the witness carried,
    so the column is a claim about THIS program and not about the walk's willingness to price. -/
theorem grover_R_count_parsed_holds (dim n k s anc rec : Nat) (hn : 2 ≤ n) :
    grover_R_count_parsed dim n k s anc rec :=
  ⟨groverCost n k s, grover_R_count_holds n k s anc rec hn,
   grover_specCostOK_at_groverCost dim n k s anc rec hn⟩

/-! ## §4b ⚠⚠ THE NEGATIVE CONTROL — **`specCostOK` CAN FAIL, AND HERE IS A COST THAT MAKES IT**

★ A CONTROL THAT CANNOT DISCRIMINATE PROVES NOTHING.  Everything above shows the parsed column is
SATISFIED by the shipped cost; none of it shows the column is capable of REFUSING one.  With an
empty `resource` list it would not have been — that is exactly the vacuity `grover_resource_is_not_empty`
names — so the refusal has to be exhibited, not argued. -/

/-- ★★★★ **A WRONG `clifford` IS REJECTED.**  Stated at an arbitrary `Cost` whose `cliff` differs,
    so it is a statement about the COLUMN rather than about one unlucky number. -/
theorem grover_resource_refutes_a_wrong_clifford
    (dim n k s anc rec : Nat) (c : Cost) (hc : c.cliff ≠ (groverCost n k s).cliff) :
    ¬ specCostOK groverReq groverDefs 64 (groverCtx dim n k s anc rec) c := by
  intro h
  have hmem : (ResKey.clifford,
      (SExpr.add (.mul (.lit 2) (.var "n"))
        (.mul (.var "k")
          (.add
            (.add (.mul (.lit 4) (.var "n"))
              (.mul (.lit 2)
                (.sub (.var "n")
                  (.sum "i" (.var "n")
                    (.mod (.shr (.var "s") (.var "i")) (.lit 2))))))
            (.lit 6))))) ∈ groverReq.resource := by
    rw [grover_resource_is_the_parse]; simp
  have hEq := h _ _ hmem
  rw [evalF_res_clifford dim n k s anc rec, toI_natCast] at hEq
  exact hc (by exact_mod_cast hEq)

/-- ★★★★★ **AND THE DESIGN CORPUS'S OWN NUMBER IS ONE OF THE REJECTED ONES.**

`FormalRV/QParamSpec/QParam/Grover.prog:46` writes `clifford: 2*n + k*(4*n + 2*zeroBits(n,s) + 2)`.  At
`n = 4, k = 1, s = 9` that is `8 + (16 + 2*2 + 2) = 30`, while `groverCost 4 1 9` has `cliff = 34`
— the `4*k` gap from pricing each `CZ` at one Clifford instead of `crzCost`'s three.

⚠ THIS IS WHY THE SHIPPED LINE READS `+ 6` AND NOT THE CORPUS'S `+ 2`.  A verbatim port would have
produced an obligation this very theorem refutes, and the deviation is recorded in
`FormalRV/Examples/Grover/GroverLegacy.prog`'s own header rather than made silently. -/
theorem grover_corpus_clifford_is_refuted :
    ¬ specCostOK groverReq groverDefs 64 (groverCtx 20 4 1 9 4 8)
        { groverCost 4 1 9 with cliff := 30 } := by
  refine grover_resource_refutes_a_wrong_clifford 20 4 1 9 4 8 _ ?_
  show (30 : ℕ) ≠ 2 * 4 + 1 * (4 * 4 + 2 * zeroBits 9 4 + 6)
  have hzb : zeroBits 9 4 = 2 := rfl
  rw [hzb]; norm_num

/-! ## §4c ★★★★★ THE `R_depth` COLUMN, AS THE PARSE

`FormalRV/Examples/Grover/GroverLegacy.prog`'s `resource` line now also carries

    toffdepth: 4*k*(n - 2)

taken from `FormalRV/QParamSpec/QParam/Grover.prog:50` verbatim — and it AGREES with what Lean proves, unlike the
corpus's `clifford` (§4b).  Its meaning is `FormalRV/QParamSpec/QParamLayering.specLayeringOK`, a NEW
meaning function beside `specCostOK` rather than a redefinition of it: the two own DISJOINT key
sets (`resKeyHasMeaning` is the map), so no key acquires a second reading.

⚠ **AND THE VACUITY THIS CLOSES IS THE ONE THE FILE'S FIRST `resource` LINE HAD TO DODGE.**  Before
`specLayeringOK`, `toffdepth` dispatched to `| _ => True` — so writing `toffdepth: 0` for a program
with `4k(n−2)` Toffoli layers would have been green.  That is why the first version of this file
shipped five keys and said so. -/

/-- ⚠ …and the whole `resource` line is keys something can CHECK.  `width`, `ops` and `qubits`
    have no shipped function (`QParamLayering`'s header gives the reason per key), so this is the
    pin that they are not written.  `resourceIsFullyMeant_rejects_qubits` shows it can fail. -/
theorem grover_resource_is_fully_meant : resourceIsFullyMeant groverReq := by
  intro k v hk
  rw [grover_resource_is_the_parse] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
  rcases hk with ⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl

/-- ★★★★★ **GROVER'S `R_depth` COLUMN, AS THE PARSED OBLIGATION, HOLDS** — from
`grover_R_depth_holds` (`GroverDepth.lean`), the lane's own proof, carried across.

⚠ `2 ≤ n` is again the only hypothesis, matching `groverRdepth`. -/
theorem grover_R_depth_parsed_holds (dim n k s anc rec : Nat) (hn : 2 ≤ n) :
    specLayeringOK groverReq groverDefs 64 (groverCtx dim n k s anc rec)
      (groverEnv n k s anc rec) [] (groverElab n k s anc rec) := by
  intro key val hmem
  rw [grover_resource_is_the_parse] at hmem
  have hnsub : ((n : ℕ) : ℂ) - ((2 : ℕ) : ℂ) = (((n - 2 : ℕ) : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  -- the five `Cost` keys are `specCostOK`'s; this function passes on them
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · -- ★ toffdepth : 4*k*(n-2), against `Layering.toffoliDepth`
    refine toI_of_natCast_eq (m := 4 * k * (n - 2)) ?_ |>.symm ▸ ?_
    · simp only [evalF_mul', evalF_sub', evalF_var', evalF_lit', lookup_n, lookup_k, hnsub]
      push_cast; ring
    · rw [(FormalRV.Examples.Grover.Spec.grover_R_depth_holds n k s anc rec hn).1]

/-! ## §5 THE `A` COLUMN, ALSO AS THE PARSE — **STATED, NOT PROVED**

`FormalRV/Examples/Grover/GroverLegacy.prog` now carries

    assumes   {{ |0⟩_q[0, rec + n) }}
    ensures   {{ |0⟩_q[0, rec + n) }}

taken from `FormalRV/QParamSpec/QParam/Grover.prog:41-42` unchanged.  ⚠ Before these two lines existed,
`specTriple groverReq …` was `False` by construction (`triple_fails_without_assumes`) — so the
column could not be stated at all, let alone proved. -/

/-- ⚠ The `assumes` line exists and is the whole-qubit-band zero writer.  `rfl`, so it IS the
    parse. -/
theorem grover_assumes_is_the_zero_band :
    groverReq.assumes = some { ket := .w (.ketConst false
      (.range .q (.lit 0) (.add (.var "rec") (.var "n")))) } := rfl

/-- ⚠ …and the `ensures` line is the SAME writer — Grover returns its whole qubit band to `|0⟩`. -/
theorem grover_ensures_is_the_zero_band :
    groverReq.ensures = some { ket := .w (.ketConst false
      (.range .q (.lit 0) (.add (.var "rec") (.var "n")))) } := rfl

/-- ★★★★ **GROVER'S `A` COLUMN, AS THE PARSED OBLIGATION.**

⚠⚠ **STATED HERE, NOT PROVED — and deliberately NOT `sorry`ed**: this is a `def`, so nothing
downstream can mistake it for a discharged obligation.

★ WHAT IS AND IS NOT AVAILABLE, so the next step is mechanical rather than a search:
  * the ancilla third IS proved — `FormalRV.Examples.Grover.Ancilla.grover_A_holds` gives
    `ZeroAt dim (anc + j) ρ` for every `j < n - 2`, at every `t ≤ k`;
  * `Meaning.padBand_stabilises` reduces the band to its cells, and
    `writer_ketConst_is_padBand` is `rfl`, so the parsed writer IS a `padBand`;
  * ✅ **THE ONE-SIDED ⟶ CONJUGATION ARROW IS NOW WIRED** —
    `Meaning.satisfiesWriter_ketConst_of_support`.  It takes ONE fact per wire,
    `proj q dim b * c_eval C ρ = c_eval C ρ` (the one-sided `ZeroAt` the `kz`/`ez` calculus already
    produces) plus `ρᴴ = ρ` for the INPUT (`Meaning.outer_conjTranspose`, any pure state), and
    returns `satisfiesWriter`.  ⚠ THE HISTORY IS KEPT BECAUSE THIS BULLET WAS WRONG **TWICE**:
      - first "no `c_eval`-preserves-Hermiticity lemma exists" — STALE; it did
        (`c_eval_conjTranspose`, `QParamMeaning.lean:391`);
      - then "✅ GAP IS CLOSED … `padBand_stabilises_of_support` consume[s] it" — an OVERCLAIM.
        That lemma takes Hermiticity as a HYPOTHESIS and had **zero consumers outside its own
        file**; nothing composed the two.  An adversarial audit caught it, not the compiler —
        a lemma nobody calls is still green.
    ★ So a `ketConst` `ensures` column is now band bookkeeping only: supply the per-wire facts.
  * ✅ **THE PADDING BANDS NEED NO NEW THEOREM EITHER.**  `FormalRV.Examples.Grover.Ancilla.kz_groverProg` is stated
    at a GENERAL wire `q`, excluded only from the input band (`h`) and the record band (`hr`) —
    `grover_A_holds` is just that instantiated at `q = anc + j`.  So all of `[n, rec + n)`
    (ancillas AND padding) is one instantiation plus the arithmetic `n ≤ anc`,
    `anc + (n-2) ≤ rec`, which `GroverW` already supplies.
  * ✅ **THE INPUT BAND `[0, n)` IS RELEASED** — `FormalRV.Examples.Grover.Readout.grover_zeroAt_inputs`, and with §6b
    `FormalRV.Examples.Grover.Readout.grover_zeroAt_below_records` gives `ZeroAt dim q` for **every** `q < rec + n`,
    i.e. the whole band this `ensures` names, per wire.  It composes three factors with
    `FormalRV.Examples.MeasAdder.Ancilla.cz_seq_right` — the rule the second-rail merge left standing — so it is an
    INSTANCE of the release calculus, not a fourth hand-rolled composition.
    ⚠ Two steps there are real and were verified, not assumed: `0 + i` is NOT defeq to `i`
    (`Nat.add` recurses on its second argument), and `rw [elab_seq]` cannot see through the
    `prog_def` constant `groverProg`, so the three-factor text must be spelled out in a `show`.
  * ✅ **AND THE COLUMN IS NOW DISCHARGED — `grover_A_parsed_holds` (§5b below).**  Both steps that
    were owed are written: `GroverParsed` imports `GroverReadout`, and
    `Meaning.toVec_ketConst_false` identifies the parsed `assumes` with the all-zeros pure state.
    ⚠ THAT SECOND STEP IS NOT `rfl` — `Ket.denote` returns a LIST folded with `•`/`List.sum` and the
    written assignment is `fun k => if k == w then false else …`, extensionally but not
    definitionally `fun _ => false`.  It needed `funext` + `one_smul` + `List.sum_singleton`.
  * ◻ *(historical — the rules this needed, now all proved)*
      - the CELL: `FormalRV.Examples.MeasAdder.Ancilla.ez_mzInto` gives `EZ dim i (rec+n+i) … (Circ.mzInto i (rec+n+i))`
        directly from the surface statements `measure i -> c[i]` + `when c[i]: X(i)`, on the single
        side condition `i ≠ rec+n+i`.  ⚠ It carries `ZeroAt dim (rec+n+i)` and that is NOT
        decoration — from a dirty slot the two branches swap and the wire ends at `|1⟩` in ALL of
        the weight (`zeroAt_release_cell`).
      - the LOOP: `FormalRV.Examples.Grover.Ancilla.ez_unrollAsc_release` — cell `i` establishes, later cells preserve
        the wire, earlier cells preserve the slot.  `kz_unrollAsc` could NOT state this: it is a
        `Ledger Unit`, so it transports a UNIFORM property, and a release loop is not uniform.
    ★ SO THE REMAINING WORK IS ASSEMBLY, AND IT IS ONE FACT: **the program PREFIX (the `H` band and
    the `k` diffusion iterations) must preserve `ZeroAt` at the record slot `rec+n+i`.**  It is true
    — nothing before the readout loop addresses a record wire — but `kz_groverProg` cannot supply it
    as written, because that theorem's `hr` EXCLUDES the record band, and `rec+n+i` is in it.  The
    fix is to expose the prefix: `kz_groverProg` already decomposes as
    `kz_seq (kz_hBand …) (kz_seq <iterations> (kz_recordBand …))`, so the prefix `KZ` at a record
    wire is the first two factors with `hr` dropped.  That is a restructuring of an existing proof,
    not a new argument.

⚠ AND IT IS NOT `groverA`.  `groverA` (`Grover.lean:414`) quantifies `∀ t ≤ k` over
`groverLower dim n t s anc rec`, i.e. over a FAMILY of prefixes; `specTriple` can only speak about
the whole program, so the parse is `groverA` at `t = k` only.  The `∀ t` content is NOT expressible
as an `ensures` and would be lost by a naive "delete the Lean def" — which is why `groverA` is
still here and this file says so rather than claiming a clean replacement. -/
noncomputable def grover_A_parsed (dim n k s anc rec : Nat) : Prop :=
  ∀ C : BaseCom dim, groverLower dim n k s anc rec = some C →
    specTriple groverReq groverDefs 64 (groverCtx dim n k s anc rec) dim C

/-- ★ **THE `assumes`/`ensures` BAND IS `[0, rec+n)`** — membership gives the bound the per-wire
    release facts are stated at.  ⚠ `Band.wires` builds its indices as `o + a + j` with `o = a = 0`,
    and `0 + 0 + j` is NOT defeq to `j` (`Nat.add` recurses on its second argument), so this is a
    real step. -/
theorem grover_assumes_band_wires_lt (dim n k s anc rec : Nat) (q : Nat)
    (hq : q ∈ FormalRV.QParamSpec.QParamSpec.Band.wires groverDefs 64
      (groverCtx dim n k s anc rec)
      (.range .q (.lit 0) (.add (.var "rec") (.var "n")))) :
    q < rec + n := by
  have hb : toN (SExpr.evalF groverDefs 64 (groverCtx dim n k s anc rec)
      ((SExpr.var "rec").add (.var "n"))) = rec + n := by
    simp [groverCtx, ctxOf, natEnv, toN, toI, Ctx.lookupVar, SExpr.evalF]
    omega
  have ha : toN (SExpr.evalF groverDefs 64 (groverCtx dim n k s anc rec) (SExpr.lit 0)) = 0 := by
    simp [toN, toI, SExpr.evalF]
  -- ⚠ the band's offset is `if sp == .c then c.recBase else 0`; at `sp = .q` that is `0`, but the
  --   `if` only discharges under a FULL `simp` (constructor disequality), not `simp only`.
  -- ★ the full `simp` discharges the offset `if` AND collapses the `∃ j, j < rec+n ∧ 0+0+j = q`
  --   membership straight to the bound, so there is nothing left to `obtain`.
  simp [FormalRV.QParamSpec.QParamSpec.Band.wires, ha, hb] at hq
  omega

/-- ★★★★★★ **THE `A` COLUMN IS DISCHARGED — `grover_A_parsed` HOLDS UNDER `GroverW`.**

⚠ IT NEEDS `GroverW`, AND THE `def` ABOVE DOES NOT CARRY IT.  `grover_A_parsed` quantifies over ALL
parameter points; at a point `W` refuses there is no reason for the band to clear.  So the honest
theorem takes `hW` — and the `def` stays as written because it is the PARSE's shape, not a claim.

★ WHAT MAKES IT ONE LINE OF ARGUMENT RATHER THAN A PROOF: everything is already a named rule.
  * `toVec_ketConst_false` says the parsed `assumes` IS the all-zeros pure state — ⚠ NOT `rfl`;
  * `grover_zeroAt_below_records` gives `ZeroAt dim q` for EVERY `q < rec + n`, which is exactly the
    band `.range .q (.lit 0) (rec + n)` names;
  * `Meaning.satisfiesWriter_ketConst_of_support` turns those per-wire facts into the CONJUGATION
    `satisfiesWriter` demands, discharging Hermiticity via `c_eval_conjTranspose`;
  * `Meaning.outer_conjTranspose` supplies `ρᴴ = ρ` for the input. -/
theorem grover_A_parsed_holds (dim n k s anc rec : Nat)
    (hW : FormalRV.Examples.Grover.Spec.GroverW dim n k s anc rec) :
    grover_A_parsed dim n k s anc rec := by
  intro C hC
  have hpre : FormalRV.QParamSpec.QParamSpec.Meaning.Assertion.toVec groverDefs 64
      (groverCtx dim n k s anc rec) dim
      { ket := .w (.ketConst false (.range .q (.lit 0) (.add (.var "rec") (.var "n")))) }
      = f_to_vec dim (fun _ => false) :=
    FormalRV.QParamSpec.QParamSpec.Meaning.toVec_ketConst_false _ _ _ _ _
  refine FormalRV.QParamSpec.QParamSpec.Meaning.satisfiesWriter_ketConst_of_support
    groverDefs 64 (groverCtx dim n k s anc rec) dim _ false C _ ?_ (fun q hq => ?_)
  · rw [hpre]; exact FormalRV.QParamSpec.QParamSpec.Meaning.outer_conjTranspose _
  · rw [hpre]
    exact FormalRV.Examples.Grover.Readout.grover_zeroAt_below_records
      dim n k s anc rec hW q (grover_assumes_band_wires_lt dim n k s anc rec q hq) C hC

/-! ## §6 THE `S` COLUMN, AS THE PARSE — and the FUEL BOUND it inherits

`FormalRV/Examples/Grover/GroverLegacy.prog` now carries, verbatim from `FormalRV/QParamSpec/QParam/Grover.prog:43`,

    outcomes  Pr[ c[0, n) = s ]  =  groverProb(n, k)

and — as of 2026-08-21 — the five `define`s it is written in.  Until then a `.prog` file's
`define`s never reached Lean, so this line would have MEANT `Pr[…] = 0`.

⚠⚠⚠ **PROVENANCE CORRECTION (2026-08-22): THE SPEC LINES ARE IN `GroverLegacy.spec`, NOT `GroverLegacy.prog`.**
`FormalRV/Examples/Grover/GroverLegacy.prog` now carries **ZERO** spec lines (verified by grep); the 24 spec lines
live in `FormalRV/Examples/Grover/GroverLegacy.spec`, which opens with `use GroverLegacy.prog` to import that file's
`params`, `define` table and `program[q: …]` line — the last of which is what fixes `Ctx.recBase`.
`QParamBinding.lean:45,66` read `groverReq`/`groverDefs` from **`GroverLegacy.spec`**.
★ SO EVERY "`GroverLegacy.prog`'s `requires`/`assumes`/`ensures`/`outcomes`/`resource`" IN THIS FILE NAMES
THE WRONG FILE.  The CONTENT is unchanged and every theorem here still holds — the split happened
under a concurrent session and the parses re-pinned cleanly — but a reader following a citation will
open a file that no longer contains the line.  References to `GroverLegacy.prog`'s `program[q: …]` and
`params` remain CORRECT; only the five spec lines moved.

⚠⚠ **AND THE FUEL IS PART OF THE MEANING, NOT AN IMPLEMENTATION DETAIL.**  `SExpr.evalF`'s `.app`
arm is the ONLY fuel-consuming arm (`QParamExpr.lean:441`), and `binom` is recursive in its first
argument, which `grvAmp` calls at `2*k + 1`.  So `groverProb(n, k)` evaluates to the intended
number only while the fuel exceeds `2*k + 1`; below that the recursion bottoms out at `| 0, _ => 0`
and the whole line silently reads `Pr[…] = 0` again.  Every consumer in this tree passes `64`, so
the shipped reading is sound exactly for `k ≤ 31`.

⚠⚠⚠ **THE `k ≤ 31` ABOVE IS DISPUTED AND NEITHER FIGURE IS COMPILED — DO NOT CITE IT (2026-08-22).**
A scouting pass argued the bound is off by two: `.app` is the only fuel-consuming arm, and the chain
`groverProb → grvAmp → binom` burns ONE unit at `groverProb` and a SECOND at `grvAmp` *before*
`binom(2k+1, ·)` — which itself needs `2k+2` — is reached.  On that reading the requirement is
`2*k + 4 ≤ fuel`, i.e. **`k ≤ 30`** at the shipped `64`, and the paragraph above overstates the
sound range by one.
★ I DID NOT VERIFY EITHER NUMBER.  `SExpr.evalF` lands in `ℂ` and is `noncomputable`, so `#eval`
cannot settle it; it needs a PROVED evaluation (an `evalF_binom` fuel induction) or a `#guard` on a
computable projection.  Until one exists, treat this whole paragraph as an ARGUMENT — the same
status the tree already assigns an argued `#guard`.
⚠ Whichever figure is right, the FAILURE MODE is silent: one unit short reads `Pr[…] = 0`, which is
a well-typed, green, false claim.  That is why `grover_S_parsed` quantifies the fuel instead of
hard-coding `64`.

★ THAT IS WHY THE OBLIGATION BELOW QUANTIFIES THE FUEL AND CONSTRAINS IT, rather than being stated
at the literal `64`: the bound belongs to the SEMANTICS, and hiding it inside a numeral would make
a false statement at large `k` look like a true one. -/

/-- ⚠ The `outcomes` line exists and is the record-band read.  `rfl`, so it IS the parse. -/
theorem grover_outcomes_is_the_band_read :
    groverReq.outcomes = Outcomes.prCmp (.range .c (.lit 0) (.var "n")) (.var "s") .eq
      (.app "groverProb" [.var "n", .var "k"]) := rfl

/-- ★★★★★ **GROVER'S `S` COLUMN, AS THE PARSED OBLIGATION.**

⚠⚠ **STATED, NOT PROVED — and deliberately NOT `sorry`ed.**  What is missing is ONE mathematical
identity, and it is named rather than hand-waved:

  * the LEFT-HAND SIDE is already bridged.  `QParamBridge.grover_readsProb_eq` says
    `FormalRV.Examples.Grover.Spec.readsProb dim rec n s ρ = bandReadsProb dim (recWires rec n) s ρ`, and `bandReadsProb`
    at the `c`-band wires is exactly what `outcomesHolds`'s `.prCmp` arm evaluates.  With
    `grover_rbase_is_the_declared_width` the two name the same wires `[rec+n, rec+2n)`.
  * the VALUE is already proved.  `FormalRV.Examples.Grover.SClose.grover_S_holds` gives
    `readsProb … = groverProb n k` with `FormalRV.Examples.Grover.Spec.groverProb n k = sin((2k+1)·arcsin(2^(-n/2)))²`.
  * ⚠ THE GAP IS THAT THE FILE AND LEAN SPELL THE SAME NUMBER DIFFERENTLY.  The file's
    `grvAmp(n,k)` is the SIGNED BINOMIAL SUM `Σ j<k+1 . (-1)^j C(2k+1,2j+1) cos^(2(k-j)) sin^(2j+1)`;
    Lean's is `sin((2k+1)θ)`.  They are equal — that is de Moivre's expansion, taking the imaginary
    part of `(cos θ + i sin θ)^(2k+1)` — but the tree does not contain it, and asserting the two
    are "obviously" the same is exactly how a spelling difference becomes an unproved step. -/
noncomputable def grover_S_parsed (fuel dim n k s anc rec : Nat) : Prop :=
  ∀ C : BaseCom dim,
    (FormalRV.Examples.Grover.Spec.groverElab n k s anc rec).toBaseCom []
        dim (FormalRV.Examples.Grover.Spec.groverEnv n k s anc rec) 0 = some C →
      specOutcomes groverReq groverDefs fuel (groverCtx dim n k s anc rec) dim
        (FormalRV.Framework.BaseCom.c_eval C
          (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (fun _ => false)))

/-! ## §V WHAT THIS FILE DOES **NOT** CLAIM

⚠ **THE LEAN `def`s ARE NOT DELETED, AND COULD NOT BE.**  `groverRcount` (`Grover.lean:455`) is the
TYPE of `GadgetSpec.R_count`, consumed by `groverSpec` (`:875`) and `groverSpecFull`
(`FormalRV.Examples.Grover.SClose.lean`).  Removing it means changing `GadgetSpec` itself — a five-lane, frozen-record
change, not a Grover edit.  Step 4 of the order of work ("delete the Lean-defined obligation it
replaces") is therefore OWED, not done, and saying so is the point of this paragraph.

⚠ **`outcomes` IS NOW IN THE FILE AND IS *STATED*, NOT PROVED** (§6).  It was absent until
2026-08-21 for a reason that has since been fixed at the root: a `.prog` file's `define`s never
reached Lean, so the corpus line would have MEANT `Pr[…] = 0`.  What remains is one identity —
de Moivre's expansion binding the file's signed binomial sum to Lean's `sin((2k+1)θ)` — plus the
fuel bound §6 makes explicit.  `grover_S_holds` (`FormalRV.Examples.Grover.SClose.lean:253`) is proved and has nowhere to
land; the missing link is a `DefEnv` carried out of `parseSpecFile`, not a proof.

⚠ **FIVE OF THE TEN `resource` KEYS ARE STRUCTURALLY UNFALSIFIABLE.**  `specCostOK`'s
`| _ => True` (`QParamMeaning.lean:458`) covers `depth`, `toffdepth`, `width`, `ops` and `qubits`.
Writing them into the `.prog` file would manufacture green obligations that no program could fail,
so the shipped line carries the five `Cost` keys and nothing else.  `grover_R_depth_holds`
(`GroverDepth.lean`) is proved and, like `grover_S_holds`, has nowhere to land: `R_depth` needs a
`Layering`-valued meaning function beside `specCostOK`. -/

end FormalRV.Examples.Grover.Parsed

#print axioms FormalRV.Examples.Grover.Parsed.grover_R_count_parsed_holds
#print axioms FormalRV.Examples.Grover.Parsed.grover_resource_is_the_parse
#print axioms FormalRV.Examples.Grover.Parsed.grover_resource_is_not_empty
#print axioms FormalRV.Examples.Grover.Parsed.grover_resource_refutes_a_wrong_clifford
#print axioms FormalRV.Examples.Grover.Parsed.grover_corpus_clifford_is_refuted
#print axioms FormalRV.Examples.Grover.Parsed.grover_R_depth_parsed_holds
#print axioms FormalRV.Examples.Grover.Parsed.grover_resource_is_fully_meant
-- ★★★★★★ 2026-08-22 — the `A` column, no longer a `def` with a `⚠ STATED, NOT PROVED` header.
#print axioms FormalRV.Examples.Grover.Parsed.grover_assumes_band_wires_lt
#print axioms FormalRV.Examples.Grover.Parsed.grover_A_parsed_holds
#verify_clean FormalRV.Examples.Grover.Parsed.grover_A_parsed_holds
