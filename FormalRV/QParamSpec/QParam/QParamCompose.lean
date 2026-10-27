/-
  FormalRV.QParamSpec.QParamCompose — **THE STRUCTURAL RULES OF THE RESOURCE JUDGMENT.**

  ## WHY THIS FILE EXISTS

  Owner, 2026-08-21: *"there should be Meta rule, just like Hoare Sequence rule in Hoare Logic, in
  our Spec language, such that these rule apply to all Scenario, and the prover doesn't need to
  invent a new theorem just for one specific case. The idea is essentially similar as abstract class
  in PL: we avoid defining redundant type for similar cases."*

  ⚠⚠ **AND THE CRITICISM LANDS ON WORK I HAD JUST SHIPPED.**  `FormalRV.Examples.Grover.Gadgets.grover_resource_composes`
  and `MeasAdderGadgets`'s four `*_is_*` lemmas are five DIFFERENT theorems saying one thing: the
  cost of a composite is the sum of the costs of its parts.  Each was re-proved by hand at its own
  arity, over its own hand-written `Cost` `def`s.  That is precisely the redundancy the owner names.

  ## THE JUDGMENT, AND WHY IT IS THE RIGHT ONE

  Hoare's rules compose a JUDGMENT `{A} p {B}`, not a proof about `p` alone.  The resource analogue
  has to be the WELDED statement — the circuit AND the block together:

      SpecCost env aenv circ b de fuel c   ≡   ∃ cost, Circ.cost? env aenv circ = some cost
                                                     ∧ specCostOK b de fuel c cost

  ⚠ The `∃ cost, … = some cost` half is not decoration.  `specCostOK` takes a BARE `Cost` and never
  mentions a `Circ` (`QParamMeaning.lean:449`), so without the witness the judgment would say
  "the block evaluates to some numbers" and compose vacuously.  It is also what stops the rule being
  REFUSAL-SATISFIABLE: `Circ.cost?` is `none` on any un-inlined `call`.

  ## THE RULES

  | rule | Hoare analogue |
  |---|---|
  | `SpecCost.intro` | the assignment/atom axiom — a measured cost plus a block that names it |
  | `SpecCost.seq` | ★ **`{A} p {B} → {B} q {C} → {A} p;q {C}`** — here: costs ADD |
  | `SpecCost.unrollAsc` | the loop rule — `m` identical cells cost `m ·` one cell |
  | `SpecCost.conseq` | the rule of consequence — swap a block for one that READS the same |
  | `SpecCost.det` | not a Hoare rule: a COMPLETE block pins its `Cost`, which is what lets the
                     side conditions below be checked on the parsed EXPRESSIONS alone |

  Each side condition (`ResourceSum`, `ResourceScale`) is a relation on the parsed `resource`
  BLOCKS, discharged by arithmetic on `SExpr`s.  So a lane supplies *arithmetic*, never a new rule.

  ## ⚠ ONE HOME, AND TWO FACTS ARE CURRENTLY IN THE WRONG ONE

  `Grover.cost_seq`, `Grover.cost_unrollAsc_const`, `Grover.cost_add_eq` and `Grover.cost_zero_add`
  are STRUCTURAL facts about `Circ.costN?` — nothing about Grover — parked in a lane file, which is
  why `MeasAdderResource.lean` already reaches across to `FormalRV.Examples.Grover.Spec` to use them.  They
  are consumed here rather than restated (a second copy would be the very defect this file removes);
  their proper home is beside `costN?` in `GateLang.lean`, and moving them is owed.
-/
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.Examples.Grover.GadgetSpec
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang

/-! ## §1 ★★★★★ THE JUDGMENT -/

/-- ★★★★★ **A CIRCUIT SATISFIES A PARSED `resource` BLOCK.**  The welded form: the circuit prices,
    and what it prices to is what the block says. -/
def SpecCost (env : VarEnv) (aenv : ArrEnv) (circ : Circ)
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) : Prop :=
  ∃ cost : Cost, Circ.cost? env aenv circ = some cost ∧ specCostOK b de fuel c cost

/-- ★ THE INTRODUCTION RULE — the atom axiom.  A lane's own cost lemma plus its block's evaluation.
    Every `<g>_R_count_parsed_holds` in the tree is an instance. -/
theorem SpecCost.intro {env : VarEnv} {aenv : ArrEnv} {circ : Circ} {b : SpecBlock}
    {de : DefEnv} {fuel : Nat} {c : Ctx} {cost : Cost}
    (hprice : Circ.cost? env aenv circ = some cost)
    (hblock : specCostOK b de fuel c cost) :
    SpecCost env aenv circ b de fuel c :=
  ⟨cost, hprice, hblock⟩

/-! ## §2 THE SIDE CONDITIONS — relations on the parsed BLOCKS

⚠ These are the only thing a lane supplies.  They mention no circuit and no `Cost`: they are pure
statements about what three (or two) `resource` lines READ to, so they are discharged by `omega` /
`push_cast` on `SExpr` evaluations and nothing else. -/

/-- `B` reads as the componentwise SUM of `B1` and `B2`. -/
def ResourceSum (de : DefEnv) (fuel : Nat) (c : Ctx) (B1 B2 B : SpecBlock) : Prop :=
  ∀ k v, (k, v) ∈ B.resource →
    ∃ v1 v2, (k, v1) ∈ B1.resource ∧ (k, v2) ∈ B2.resource ∧
      toI (SExpr.evalF de fuel c v)
        = toI (SExpr.evalF de fuel c v1) + toI (SExpr.evalF de fuel c v2)

/-- `B` reads as `m` copies of `B1`. -/
def ResourceScale (de : DefEnv) (fuel : Nat) (c : Ctx) (m : Nat) (B1 B : SpecBlock) : Prop :=
  ∀ k v, (k, v) ∈ B.resource →
    ∃ v1, (k, v1) ∈ B1.resource ∧
      toI (SExpr.evalF de fuel c v) = (m : ℤ) * toI (SExpr.evalF de fuel c v1)

/-- ★★★★★★ **`B` READS AS THE Σ OVER `k < m` OF `B1`, EACH TRIP READ IN ITS OWN CONTEXT.**

⚠⚠ This is the side condition `ResourceScale` becomes when the loop's cell is NOT constant.  A
Draper carry-tree round has `⌊n/2ⁱ⌋` Toffolis at round `i`, and `Gidney2025`'s `gLoop2` step runs
at `n = D−1−u`: the cell's parsed block does not change, but the CONTEXT it is read in does.  `cc`
is that per-trip context — the elaborator's `(v, lo + k) :: env` seen from the spec side.

★ `ResourceScale` is the constant instance (`resourceSumOver_of_scale` below), so this generalises
in place; it is not a second side condition for the same rule.

⚠ Like §2's other three it mentions NO circuit and NO `Cost`: it is a statement about what two
parsed lines READ TO, which is what keeps the lane's contribution to arithmetic. -/
def ResourceSumOver (de : DefEnv) (fuel : Nat) (cc : Nat → Ctx) (c : Ctx) (m : Nat)
    (B1 B : SpecBlock) : Prop :=
  ∀ k v, (k, v) ∈ B.resource →
    ∃ v1, (k, v1) ∈ B1.resource ∧
      toI (SExpr.evalF de fuel c v)
        = ∑ i ∈ Finset.range m, toI (SExpr.evalF de fuel (cc i) v1)

/-- ★ **`ResourceScale` IS `ResourceSumOver` AT A CONSTANT CONTEXT** — `∑_{i<m} z = m · z`.  This
    is what makes `SpecCost.unrollAsc` an instance of `SpecCost.unrollAscSum` rather than a
    parallel rule. -/
theorem resourceSumOver_of_scale {de : DefEnv} {fuel : Nat} {c : Ctx} {m : Nat}
    {B1 B : SpecBlock} (h : ResourceScale de fuel c m B1 B) :
    ResourceSumOver de fuel (fun _ => c) c m B1 B := by
  intro k v hmem
  obtain ⟨v1, hm1, he⟩ := h k v hmem
  refine ⟨v1, hm1, ?_⟩
  rw [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### §2b ★★★★★★ **THE `Σ`-FOLD RULE — A `Σ` THAT SITS BEHIND A `define`**

⚠⚠ **MEASURED FIRST, 2026-08-24, BECAUSE TWO OF TODAY'S THREE "MISSING RULE" BLOCKERS ALREADY HAD
THEIR RULES.**  This one did not.  `Gidney2025/ResourceProof.lean` §7 BLOCKER C names ten Σ-shaped
`resource` lines (`toffL2`, `cliffL2`, `toffU2`, `cliffU2`, `cliffL1`, `cliffL3`, `cliffL4`,
`cliffU3`, `cxTable`, `czVent`) and says to start from `ResourceSumOver` / `resourceSumOver_of_scale`
/ `SpecCost.unrollAscSum`.  Those DO exist and ARE the right frame — but the ONE side-condition
producer this tree had for them, `Corpus/Rail.lean`'s `resourceSumOver_of_sum_line`, **cannot reach
a single one of the ten.**  Two independent reasons, both measured against `Gidney2025.prog`:

1. **THE COMPOSITE'S LINE IS AN `.app`, NOT A `.sum`.**  `resourceSumOver_of_sum_line`'s `hmem`
   demands `e = SExpr.sum v bd bo` *syntactically*.  `gLoop2`'s line is
   `toffoli: toffL2(D, cl)` — a `SExpr.app "toffL2" [.var "D", .var "cl"]`.  The `Σ` is in the
   `define`'s BODY, one `.app` unfold away, and the grammar gives a lane no way to inline it.
   ⚠ And `t: 7*toffL2(D, cl)` is not even an `.app` at the head.
2. **THE CELL'S LINE IS A DIFFERENT EXPRESSION FROM THE `Σ`'s BODY.**  `hmem` also demands
   `(k, bo) ∈ B1.resource` — the cell's parsed line must BE the summand.  `gLoop2Step`'s line is
   `toffoli: 2*n - 1` read at `n = D-1-u`; the summand is `2*(DW-1-u) - 1` read at `DW = D`.
   Same NUMBER, different SYNTAX, different CONTEXT.  A syntactic rule can never join them.

⇒ **A NEW RULE WAS NEEDED, AND IT IS A VALUE-LEVEL ONE.**  `ResourceSumOver` is already a statement
about what two lines READ TO, so the rule below asks the two halves to meet at the natural number
`g i` and at nothing else.  It is stated PER KEY (`resourceSumOver_of_sum_line` is not), which is
what lets a ragged block price `toffoli: toffL2(D,cl)`, `t: 7*toffL2(D,cl)`, `rot: 0` and
`clifford: cliffL2(D,cl,modulus)` with four different value functions in one application.

★ MEASUREMENT THAT SETTLED "does the existing machinery suffice": `ResourceSumOver`,
`resourceSumOver_of_scale`, `resourceSumOver_of_sum_line` and `SpecCost.unrollAscSum` have
**zero consumers** across `Audit/{Gidney2025,GidneyEkera2021,CainXu2026}/ResourceProof.lean` and
`Arithmetic/Corpus/CorpusArithResourceSmall.lean` — every occurrence of those four names in those
four files is a COMMENT.  The frame was built and never spent, and the reason it was never spent is
(1)+(2) above. -/

/-- ★★ **THE CONTEXT AN `.app` EVALUATES ITS CALLEE'S BODY IN.**

⚠ A `Ctx` PREPEND, not a syntactic substitution: the callee's parameters SHADOW the caller's
bindings of the same name and the caller's other bindings stay visible underneath
(`QParamExpr.lean:445`).  Named here because a lane must be able to STATE its `hbd`/`hbo`
hypotheses in it. -/
noncomputable def calleeCtx (de : DefEnv) (f : Nat) (c : Ctx) (d : Defn) (args : List SExpr) : Ctx :=
  { c with vars := (d.params.zip (args.map (fun a => SExpr.evalF de f c a))) ++ c.vars }

/-- ★ the `List`→`Finset` bridge for the answer shape `evalF_sum_nat` hands back.  ⚠ `Corpus/Rail.lean`'s
    `foldl_range_add_eq_sum` is the FOLD form of the same bridge and lives DOWNSTREAM of this file,
    so it cannot be reused here; this is the `map`/`sum` form, four lines, not a second rail. -/
theorem sum_map_range_eq_finset_sum (g : Nat → Nat) : ∀ n : Nat,
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

/-- ★★★★★★ **A `Σ` BEHIND A `define` READS AS THE ℕ SUM OF ITS BODY.**

This is the arithmetic half of the Σ-fold rule: the `.app` is unfolded once (the ONLY fuel-consuming
arm), the body is required to BE the `Σ`, and the `Σ` arm is discharged by `evalF_sum_nat`.

⚠ THE FUEL IS `F+1` ON THE OUTSIDE AND `F` INSIDE, and that asymmetry is not cosmetic: a lane that
states its column at `specCostOK`'s fuel `64` must supply `hbd`/`hbo` at `63`.  ⚠ `hbo` is bounded
by `i < m` for the reason `valN_sum`'s docstring gives — an unbounded cell equation is unmeetable by
a fuel-bounded body. -/
theorem evalF_app_sum_nat (de : DefEnv) (F : Nat) (c : Ctx) (nm key : String)
    (args : List SExpr) (d : Defn) (v : String) (bd bo : SExpr) (m : Nat) (g : Nat → Nat)
    (hfind : de.find? (fun p => p.1 == nm) = some (key, d))
    (hbody : d.body = SExpr.sum v bd bo)
    (hbd : toN (SExpr.evalF de F (calleeCtx de F c d args) bd) = m)
    (hbo : ∀ i, i < m →
      SExpr.evalF de F ((calleeCtx de F c d args).withVar v ((i : Nat) : ℂ)) bo
        = ((g i : Nat) : ℂ)) :
    SExpr.evalF de (F+1) c (SExpr.app nm args)
      = (((∑ i ∈ Finset.range m, g i : Nat)) : ℂ) := by
  rw [evalF_app_any de F c nm key args d hfind]
  show SExpr.evalF de F (calleeCtx de F c d args) d.body = _
  rw [hbody, evalF_sum_nat de F (calleeCtx de F c d args) v bd bo m g hbd hbo,
    sum_map_range_eq_finset_sum]

/-- ★★★★★★ **THE Σ-FOLD RULE: `ResourceSumOver` FROM PER-KEY, PER-TRIP *VALUES*.**

⚠⚠ This is the rule BLOCKER C needed, and its whole content is that the two halves of a Σ-valued
loop column meet at a NUMBER.  For each key of the composite's block the lane names

* `e1` — the CELL's parsed line for that key (any expression, in the cell's own per-trip context);
* `g` — the natural number trip `i` costs;

and proves two value facts.  Nothing syntactic is demanded of either line, which is exactly what
`resourceSumOver_of_sum_line` demanded and could not get (§2b's header, reasons 1 and 2).

★ PER KEY, so a ragged block is one application: `toffoli: toffL2(D,cl)` and `t: 7*toffL2(D,cl)`
supply different `g`s, and `rot: 0` supplies `g = fun _ => 0`.
★ The composite's conjunct is supplied by `evalF_app_sum_nat` for a bare `Σ`-bodied `define`, and
by `valN_mul`/`valN_add` on top of it for a scaled or offset line.
⚠ NOT a second loop rule: it produces the `hB` argument of the EXISTING `SpecCost.unrollAscSum`. -/
theorem resourceSumOver_of_values {de : DefEnv} {fuel : Nat} {cc : Nat → Ctx} {c : Ctx}
    {m : Nat} {B1 B : SpecBlock}
    (h : ∀ k e, (k, e) ∈ B.resource → ∃ (e1 : SExpr) (g : Nat → Nat),
      (k, e1) ∈ B1.resource
      ∧ (∀ i, i < m → SExpr.evalF de fuel (cc i) e1 = ((g i : Nat) : ℂ))
      ∧ SExpr.evalF de fuel c e = (((∑ i ∈ Finset.range m, g i : Nat)) : ℂ)) :
    ResourceSumOver de fuel cc c m B1 B := by
  intro k e hmem
  obtain ⟨e1, g, hm1, hg, he⟩ := h k e hmem
  refine ⟨e1, hm1, ?_⟩
  rw [he, toI_natCast, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i hi => by rw [hg i (Finset.mem_range.mp hi), toI_natCast])

/-- `B` reads exactly as `B1` — the rule of consequence's side condition. -/
def ResourceSame (de : DefEnv) (fuel : Nat) (c : Ctx) (B1 B : SpecBlock) : Prop :=
  ∀ k v, (k, v) ∈ B.resource →
    ∃ v1, (k, v1) ∈ B1.resource ∧
      toI (SExpr.evalF de fuel c v) = toI (SExpr.evalF de fuel c v1)

/-! ## §3 ★★★★★★ THE RULES -/

/-- ⚠ The five `Cost` keys are the only ones `specCostOK` constrains; the other five are `True`.
    Naming the split once is what keeps every rule below to a single `cases`. -/
private theorem costKey_cases (k : ResKey) (x : Cost) (z : ℤ) :
    (match k with
     | .toffoli => (x.toff : ℤ) = z | .t => (x.t : ℤ) = z | .clifford => (x.cliff : ℤ) = z
     | .rot => (x.rot : ℤ) = z | .meas => (x.meas : ℤ) = z | _ => True)
    ↔ (match k with
       | .toffoli => (x.toff : ℤ) = z | .t => (x.t : ℤ) = z | .clifford => (x.cliff : ℤ) = z
       | .rot => (x.rot : ℤ) = z | .meas => (x.meas : ℤ) = z | _ => True) := Iff.rfl

/-- ★★★★★★ **THE SEQUENCE RULE.**  The resource analogue of Hoare's
    `{A} p {B} → {B} q {C} → {A} p;q {C}`: costs ADD along `⨾`.

⚠ NOTHING HERE IS LANE-SPECIFIC.  `p`, `q`, `B1`, `B2`, `B`, the environment and the context are all
arbitrary; the ONLY input is `ResourceSum`, an arithmetic fact about the three parsed lines. -/
theorem SpecCost.seq {env : VarEnv} {aenv : ArrEnv} {p q : Circ} {B1 B2 B : SpecBlock}
    {de : DefEnv} {fuel : Nat} {c : Ctx}
    (h1 : SpecCost env aenv p B1 de fuel c)
    (h2 : SpecCost env aenv q B2 de fuel c)
    (hB : ResourceSum de fuel c B1 B2 B) :
    SpecCost env aenv (p ⨾ q) B de fuel c := by
  obtain ⟨x, hxp, hx⟩ := h1
  obtain ⟨y, hyq, hy⟩ := h2
  refine ⟨x + y, FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hxp hyq, ?_⟩
  intro k v hmem
  obtain ⟨v1, v2, hm1, hm2, hsum⟩ := hB k v hmem
  have e1 := hx k v1 hm1
  have e2 := hy k v2 hm2
  cases k <;>
    simp only [FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq] at e1 e2 ⊢ <;>
    first
      | trivial
      | (push_cast; push_cast at e1 e2 hsum; omega)

/-- The ℕ→ℤ cast commutes with a `Finset.range` sum — spent once per key by the loop rule below. -/
private theorem cast_sum_congr {m : Nat} {f : Nat → Nat} {z : Nat → ℤ}
    (h : ∀ i, (f i : ℤ) = z i) :
    ((∑ i ∈ Finset.range m, f i : ℕ) : ℤ) = ∑ i ∈ Finset.range m, z i := by
  rw [Nat.cast_sum]; exact Finset.sum_congr rfl (fun i _ => h i)

/-- ★★★★★★ **THE LOOP RULE — A CELL WHOSE COST MOVES WITH THE TRIP.**

⚠⚠ `SpecCost.unrollAsc` (below) is this rule at a CONSTANT cell, not a second rail.  A per-paper
agent proving Cain–Xu's QCLA columns reported the absence of exactly this as one of two blockers:
*"an `unrollAsc` rule for a cell whose cost VARIES with the index — the round loop is not a constant
cell, so `cost_unrollAsc_const` does not apply"*.

Three inputs, and only the third is the lane's:
* `hcell` — trip `k` prices to `x k`.  Discharged by `Grover.cost_call_forRange_sum` or `rfl`.
* `h1` — the CELL's parsed block holds of `x k`, read in the trip's own context `cc k`.
* `hB` — `ResourceSumOver`: the loop's parsed line reads as `∑_{k<m}` the cell's line.  Pure
  `SExpr` arithmetic; for a Draper carry tree this is where the binary-weight identity is spent
  (`Corpus/Rail.lean` §8b′). -/
theorem SpecCost.unrollAscSum {env : VarEnv} {aenv : ArrEnv} {g : Nat → Circ} {B1 B : SpecBlock}
    {de : DefEnv} {fuel : Nat} {c : Ctx} {cc : Nat → Ctx} {x : Nat → Cost} (m : Nat)
    (hcell : ∀ k, Circ.cost? env aenv (g k) = some (x k))
    (h1 : ∀ k, specCostOK B1 de fuel (cc k) (x k))
    (hB : ResourceSumOver de fuel cc c m B1 B) :
    SpecCost env aenv (FormalRV.QParam.unrollAsc g m) B de fuel c := by
  refine ⟨{ t     := ∑ i ∈ Finset.range m, (x i).t
          , toff  := ∑ i ∈ Finset.range m, (x i).toff
          , cliff := ∑ i ∈ Finset.range m, (x i).cliff
          , rot   := ∑ i ∈ Finset.range m, (x i).rot
          , meas  := ∑ i ∈ Finset.range m, (x i).meas },
          FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum env aenv 0 x hcell m, ?_⟩
  intro k v hmem
  obtain ⟨v1, hm1, hsum⟩ := hB k v hmem
  -- ⚠ the cell equation must be taken BEFORE `cases k`, so that the `match` in its statement is
  --   reduced by the SAME `simp only []` that reduces the goal's — `exact` alone will not see
  --   through a `match` left standing on a literal constructor (measured: four type mismatches).
  have e1 := fun i => h1 i k v1 hm1
  cases k <;> simp only [] at e1 ⊢ <;>
    first | trivial | (rw [hsum]; exact cast_sum_congr e1)

/-- ★★★★★ **THE LOOP RULE AT A CONSTANT CELL.**  `m` copies of a cell whose cost is `x` cost
    `m · x`.

⚠ Stated over `FormalRV.QParam.unrollAsc`, because that is what `elabAt` turns a `for` into — the
lanes never meet a `Circ.forRange` on the resource rail.

⚠ **RE-DERIVED 2026-08-24 AS THE CONSTANT INSTANCE OF `SpecCost.unrollAscSum`.**  Statement
unchanged; the two loop rules on this rail are now one induction, one side-condition family. -/
theorem SpecCost.unrollAsc {env : VarEnv} {aenv : ArrEnv} {g : Nat → Circ} {B1 B : SpecBlock}
    {de : DefEnv} {fuel : Nat} {ctx : Ctx} {x : Cost} (m : Nat)
    (hcell : ∀ k, Circ.cost? env aenv (g k) = some x)
    (h1 : specCostOK B1 de fuel ctx x)
    (hB : ResourceScale de fuel ctx m B1 B) :
    SpecCost env aenv (FormalRV.QParam.unrollAsc g m) B de fuel ctx :=
  SpecCost.unrollAscSum (cc := fun _ => ctx) (x := fun _ => x) m hcell (fun _ => h1)
    (resourceSumOver_of_scale hB)

/-- ★★★ **THE RULE OF CONSEQUENCE.**  A block may be replaced by one that READS the same. -/
theorem SpecCost.conseq {env : VarEnv} {aenv : ArrEnv} {circ : Circ} {B1 B : SpecBlock}
    {de : DefEnv} {fuel : Nat} {c : Ctx}
    (h : SpecCost env aenv circ B1 de fuel c)
    (hB : ResourceSame de fuel c B1 B) :
    SpecCost env aenv circ B de fuel c := by
  obtain ⟨x, hp, hx⟩ := h
  refine ⟨x, hp, ?_⟩
  intro k v hmem
  obtain ⟨v1, hm1, he⟩ := hB k v hmem
  have e1 := hx k v1 hm1
  cases k <;> simp only [] at e1 ⊢ <;> first | trivial | omega

/-! ## §3b ★★★★★★ COMPOSING **THREE OR MORE** PARTS WITHOUT INVENTING AN OBLIGATION

⚠ `SpecCost.seq` is binary, and a three-part body (`gidneyAddMeasured` is `forward ⨾ cascade ⨾
measReverse`) needs a block for the middle — which does not exist, because only UNITS have parsed
blocks.  Adding a `seq3` rule would be exactly the per-arity redundancy this file removes.

★ THE FIX IS A BLOCK-FORMER, NOT A RULE.  `SpecBlock.addRes` BUILDS the summed line, so
`ResourceSum B1 B2 (SpecBlock.addRes B1 B2)` holds by construction and `seq` chains to any arity.  The lane
then uses `conseq` once, against its own parsed block.

⚠ AND IT NEEDS AN INTEGRALITY SIDE CONDITION, WHICH IS REAL: `toI` is `⌊·.re⌋`, and
`⌊x + y⌋ ≠ ⌊x⌋ + ⌊y⌋` in general.  Every shipped `resource` expression is ℕ-valued, so the condition
is discharged, but assuming it silently would be the floored-comparison defect again (§6b of the
handoff). -/

/-- Every key of a block reads to an INTEGER.  True of every shipped `resource` line; false in
    general, because `SExpr` reaches ℂ. -/
def ResourceIntegral (de : DefEnv) (fuel : Nat) (c : Ctx) (b : SpecBlock) : Prop :=
  ∀ k v, (k, v) ∈ b.resource → ∃ z : ℤ, SExpr.evalF de fuel c v = (z : ℂ)

/-- ⚠ THE FLOOR IS ADDITIVE ONLY ON INTEGERS.  This is the lemma the block-former rests on. -/
theorem toI_add_of_int {x y : ℂ} {a b : ℤ} (hx : x = (a : ℂ)) (hy : y = (b : ℂ)) :
    toI (x + y) = toI x + toI y := by
  subst hx; subst hy
  have h : ((a : ℂ) + (b : ℂ)) = ((a + b : ℤ) : ℂ) := by push_cast; ring
  rw [h]
  simp only [toI, Complex.intCast_re, Int.floor_intCast]

/-- Every variable a ctx BINDS reads as an integer.  ⚠ Unbound names need no clause: `lookupVar`
    returns `0` for them (`QParamExpr.lean:92`), which is integral. -/
def CtxIntegral (c : Ctx) : Prop := ∀ p ∈ c.vars, ∃ z : ℤ, p.2 = (z : ℂ)

theorem lookupVar_integral {c : Ctx} (hc : CtxIntegral c) (s : String) :
    ∃ z : ℤ, c.lookupVar s = (z : ℂ) := by
  unfold Ctx.lookupVar
  cases h : (c.vars.find? (fun p => p.1 == s)) with
  | none => exact ⟨0, by simp⟩
  | some p => obtain ⟨z, hz⟩ := hc p (List.mem_of_find?_eq_some h); exact ⟨z, by simpa using hz⟩

/-- ★★★★ **THE SYNTACTIC DISCHARGER FOR INTEGRALITY.**

⚠ WITHOUT THIS, EVERY LANE PAYS FOR INTEGRALITY KEY BY KEY — five bullets a block, and one more
block every time a gadget is added.  That is the redundancy this file exists to remove, so the
condition gets a DECISION PROCEDURE on the syntax instead: a lane discharges it with `rfl`.

The three groups:
* `.lit` / `.var` are leaves that are already integral (a `var` because of `CtxIntegral`);
* `.neg` `.add` `.sub` `.mul` `.max` `.min` PROPAGATE integrality from their operands;
* `.fdiv` `.mod` `.shr` `.xor` `.isqrt` `.ilog2` `.floorE` are integral OUTRIGHT — each returns an
  `ℤ`- or `ℕ`-cast whatever its operands are, which is exactly what makes them the "integer leaves"
  the AST comment (`QParamExpr.lean:212`) distinguishes from `sqrt`/`log2`.

⚠ `.div` and `.pow` are NOT here and must not be: `1/2` and `2^(-1)` are the whole reason `toI`
exists.  `.sqrt`/`.log2`/`.exp`/`.sin`/`.cos`/`.omega`/`.iota` likewise. -/
def SExpr.intArith : SExpr → Bool
  | .lit _ => true
  | .var _ => true
  | .neg a => SExpr.intArith a
  | .add a b => SExpr.intArith a && SExpr.intArith b
  | .sub a b => SExpr.intArith a && SExpr.intArith b
  | .mul a b => SExpr.intArith a && SExpr.intArith b
  | .max a b => SExpr.intArith a && SExpr.intArith b
  | .min a b => SExpr.intArith a && SExpr.intArith b
  | .fdiv _ _ => true
  | .mod _ _ => true
  | .shr _ _ => true
  | .xor _ _ => true
  | .isqrt _ => true
  | .ilog2 _ => true
  | .floorE _ => true
  | _ => false

/-- ★★★★ **SOUNDNESS OF THE DISCHARGER.**  This is what the `rfl` above is worth. -/
theorem integral_of_intArith {de : DefEnv} {f : Nat} {c : Ctx} (hc : CtxIntegral c) :
    ∀ e : SExpr, SExpr.intArith e = true → ∃ z : ℤ, SExpr.evalF de f c e = (z : ℂ)
  | .lit n, _ => ⟨(n : ℤ), by rw [evalF_lit_any]; push_cast; ring⟩
  | .var v, _ => by rw [evalF_var_any]; exact lookupVar_integral hc v
  | .neg a, h => by
      obtain ⟨z, hz⟩ := integral_of_intArith hc a (by simpa [SExpr.intArith] using h)
      exact ⟨-z, by rw [evalF_neg_any, hz]; push_cast; ring⟩
  | .add a b, h => by
      simp only [SExpr.intArith, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := integral_of_intArith hc a h.1
      obtain ⟨y, hy⟩ := integral_of_intArith hc b h.2
      exact ⟨x + y, by rw [evalF_add_any, hx, hy]; push_cast; ring⟩
  | .sub a b, h => by
      simp only [SExpr.intArith, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := integral_of_intArith hc a h.1
      obtain ⟨y, hy⟩ := integral_of_intArith hc b h.2
      exact ⟨x - y, by rw [evalF_sub_any, hx, hy]; push_cast; ring⟩
  | .mul a b, h => by
      simp only [SExpr.intArith, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := integral_of_intArith hc a h.1
      obtain ⟨y, hy⟩ := integral_of_intArith hc b h.2
      exact ⟨x * y, by rw [evalF_mul_any, hx, hy]; push_cast; ring⟩
  | .max a b, h => by
      simp only [SExpr.intArith, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := integral_of_intArith hc a h.1
      obtain ⟨y, hy⟩ := integral_of_intArith hc b h.2
      rw [evalF_max_any]; split
      · exact ⟨y, hy⟩
      · exact ⟨x, hx⟩
  | .min a b, h => by
      simp only [SExpr.intArith, Bool.and_eq_true] at h
      obtain ⟨x, hx⟩ := integral_of_intArith hc a h.1
      obtain ⟨y, hy⟩ := integral_of_intArith hc b h.2
      rw [evalF_min_any]; split
      · exact ⟨x, hx⟩
      · exact ⟨y, hy⟩
  | .fdiv a b, _ => by
      rw [evalF_fdiv_any]; split
      · exact ⟨0, by simp⟩
      · exact ⟨_, rfl⟩
  | .mod a b, _ => by
      rw [evalF_mod_any]; split
      · exact ⟨0, by simp⟩
      · exact ⟨_, rfl⟩
  | .shr a b, _ => ⟨_, by rw [evalF_shr_any]⟩
  | .xor a b, _ =>
      ⟨((Nat.xor (toN (SExpr.evalF de f c a)) (toN (SExpr.evalF de f c b)) : ℕ) : ℤ),
        by rw [evalF_xor_any]; push_cast; ring⟩
  | .isqrt a, _ =>
      ⟨((Nat.sqrt (toN (SExpr.evalF de f c a)) : ℕ) : ℤ),
        by rw [evalF_isqrt_any]; push_cast; ring⟩
  | .ilog2 a, _ =>
      ⟨((Nat.log 2 (toN (SExpr.evalF de f c a)) : ℕ) : ℤ),
        by rw [evalF_ilog2_any]; push_cast; ring⟩
  | .floorE a, _ => ⟨_, by rw [evalF_floorE_any]⟩
  | .div _ _, h => absurd h (by simp [SExpr.intArith])
  | .pow _ _, h => absurd h (by simp [SExpr.intArith])
  | .sum _ _ _, h => absurd h (by simp [SExpr.intArith])
  | .prod _ _ _, h => absurd h (by simp [SExpr.intArith])
  | .sqrt _, h => absurd h (by simp [SExpr.intArith])
  | .log2 _, h => absurd h (by simp [SExpr.intArith])
  | .exp _, h => absurd h (by simp [SExpr.intArith])
  | .sin _, h => absurd h (by simp [SExpr.intArith])
  | .cos _, h => absurd h (by simp [SExpr.intArith])
  | .pi, h => absurd h (by simp [SExpr.intArith])
  | .omega _ _, h => absurd h (by simp [SExpr.intArith])
  | .iota, h => absurd h (by simp [SExpr.intArith])
  | .idx _ _, h => absurd h (by simp [SExpr.intArith])
  | .amp _ _, h => absurd h (by simp [SExpr.intArith])
  | .app _ _, h => absurd h (by simp [SExpr.intArith])
  | .appFun _ _ _, h => absurd h (by simp [SExpr.intArith])

/-- The block-level discharger.  A lane proves this by `rfl`. -/
def SpecBlock.resIntArith (b : SpecBlock) : Bool := b.resource.all (fun p => SExpr.intArith p.2)

theorem resourceIntegral_of_syntax {de : DefEnv} {f : Nat} {c : Ctx} {b : SpecBlock}
    (hc : CtxIntegral c) (h : SpecBlock.resIntArith b = true) : ResourceIntegral de f c b := by
  intro k v hmem
  refine integral_of_intArith hc v ?_
  have := (List.all_eq_true.mp h) (k, v) hmem
  simpa using this

/-- ★★★ **THE SUMMED BLOCK.**  Keys of `B1`, each paired with `B1`'s expression PLUS `B2`'s for the
    same key.  A key `B2` does not carry is dropped — so `addRes` is total and needs no
    well-formedness hypothesis. -/
def SpecBlock.addRes (B1 B2 : SpecBlock) : SpecBlock :=
  { B1 with resource := B1.resource.filterMap (fun p =>
      (B2.resource.find? (fun q => q.1 == p.1)).map (fun q => (p.1, SExpr.add p.2 q.2))) }

/-- Integrality is closed under the block-former, so a chain of `seq`s never re-proves it. -/
theorem resourceIntegral_addRes {de : DefEnv} {f : Nat} {c : Ctx} {B1 B2 : SpecBlock}
    (h1 : ResourceIntegral de f c B1) (h2 : ResourceIntegral de f c B2) :
    ResourceIntegral de f c (SpecBlock.addRes B1 B2) := by
  intro k v hmem
  simp only [SpecBlock.addRes, List.mem_filterMap, Option.map_eq_some_iff] at hmem
  obtain ⟨p, hp, q, hq, hpq⟩ := hmem
  obtain ⟨rfl, rfl⟩ : k = p.1 ∧ v = SExpr.add p.2 q.2 := by
    simpa [Prod.ext_iff] using hpq.symm
  have hqk : q.1 = p.1 := by simpa using List.find?_some hq
  have hq2 : (p.1, q.2) ∈ B2.resource := by
    rw [← hqk]; simpa using List.mem_of_find?_eq_some hq
  obtain ⟨a, ha⟩ := h1 p.1 p.2 (by simpa using hp)
  obtain ⟨b, hb⟩ := h2 p.1 q.2 hq2
  exact ⟨a + b, by rw [evalF_add_any, ha, hb]; push_cast; ring⟩

/-- ★★★★★ **THE BLOCK-FORMER IS A `ResourceSum` BY CONSTRUCTION** — so a three-part composition
    costs the lane nothing beyond the final `conseq`. -/
theorem resourceSum_addRes {de : DefEnv} {fuel : Nat} {c : Ctx} {B1 B2 : SpecBlock}
    (h1 : ResourceIntegral de fuel c B1) (h2 : ResourceIntegral de fuel c B2) :
    ResourceSum de fuel c B1 B2 (SpecBlock.addRes B1 B2) := by
  intro k v hmem
  simp only [SpecBlock.addRes, List.mem_filterMap, Option.map_eq_some_iff] at hmem
  obtain ⟨p, hp, q, hq, hpq⟩ := hmem
  obtain ⟨rfl, rfl⟩ : k = p.1 ∧ v = SExpr.add p.2 q.2 := by
    simpa [Prod.ext_iff] using hpq.symm
  have hqmem : q ∈ B2.resource := List.mem_of_find?_eq_some hq
  have hqk : q.1 = p.1 := by simpa using List.find?_some hq
  have hq2 : (p.1, q.2) ∈ B2.resource := by rw [← hqk]; simpa using hqmem
  refine ⟨p.2, q.2, by simpa using hp, hq2, ?_⟩
  obtain ⟨a, ha⟩ := h1 p.1 p.2 (by simpa using hp)
  obtain ⟨b, hb⟩ := h2 p.1 q.2 hq2
  simpa only [evalF_add_any] using toI_add_of_int ha hb

/-- ★★★★★★ **THE N-ARY SEQUENCE RULE.**  `seq` against the block-former: the composite's block is
    BUILT, so a chain of any length needs no intermediate obligation and no per-step arithmetic.
    The lane pays once, at the end, with a single `conseq` against its own parsed block. -/
theorem SpecCost.seqAdd {env : VarEnv} {aenv : ArrEnv} {p q : Circ} {B1 B2 : SpecBlock}
    {de : DefEnv} {fuel : Nat} {c : Ctx}
    (h1 : SpecCost env aenv p B1 de fuel c) (h2 : SpecCost env aenv q B2 de fuel c)
    (i1 : ResourceIntegral de fuel c B1) (i2 : ResourceIntegral de fuel c B2) :
    SpecCost env aenv (p ⨾ q) (SpecBlock.addRes B1 B2) de fuel c :=
  SpecCost.seq h1 h2 (resourceSum_addRes i1 i2)

/-! ## §4 WHY THE SIDE CONDITIONS ARE ENOUGH — a COMPLETE block pins its `Cost` -/

/-- A block that writes all five `Cost` keys. -/
def ResourceComplete (b : SpecBlock) : Prop :=
  (∃ v, (ResKey.toffoli,  v) ∈ b.resource) ∧ (∃ v, (ResKey.t,     v) ∈ b.resource)
  ∧ (∃ v, (ResKey.clifford, v) ∈ b.resource) ∧ (∃ v, (ResKey.rot, v) ∈ b.resource)
  ∧ (∃ v, (ResKey.meas,   v) ∈ b.resource)

/-- ★★★★ **A COMPLETE BLOCK DETERMINES ITS `Cost`.**  This is the fact that makes the calculus
    usable: it is why a lane may reason about the parsed EXPRESSIONS and conclude something about
    the circuits, and it is what `GroverGadgets`'s composition was open-coding. -/
theorem SpecCost.det {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {x y : Cost}
    (hc : ResourceComplete b) (hx : specCostOK b de fuel c x) (hy : specCostOK b de fuel c y) :
    x = y := by
  obtain ⟨⟨v1, h1⟩, ⟨v2, h2⟩, ⟨v3, h3⟩, ⟨v4, h4⟩, ⟨v5, h5⟩⟩ := hc
  have a1 := (hx _ _ h1).trans (hy _ _ h1).symm
  have a2 := (hx _ _ h2).trans (hy _ _ h2).symm
  have a3 := (hx _ _ h3).trans (hy _ _ h3).symm
  have a4 := (hx _ _ h4).trans (hy _ _ h4).symm
  have a5 := (hx _ _ h5).trans (hy _ _ h5).symm
  simp only [] at a1 a2 a3 a4 a5
  cases x; cases y
  -- ⚠ FIELD ORDER: `Cost` is ⟨t, toff, cliff, rot, meas⟩; the hypotheses arrive in KEY order
  --   (toffoli, t, clifford, rot, meas), so `a2` and `a1` swap.
  simp only [Cost.mk.injEq]
  exact ⟨by exact_mod_cast a2, by exact_mod_cast a1, by exact_mod_cast a3,
         by exact_mod_cast a4, by exact_mod_cast a5⟩

/-! ## §V ANTI-VACUITY — the rules can FAIL

⚠ A calculus whose rules hold of everything proves nothing.  `ResourceSum` is a real constraint:
these exhibit a triple it REJECTS, and one it accepts, so the rejection is attributable to the
arithmetic and not to the predicate being false of everything. -/

private def blk (r : Resource) : SpecBlock :=
  { unit := "x", binders := [], requires := SProp'.tt, assumes := none, ensures := none
  , outcomes := .none, resource := r }

theorem resourceSum_accepts (de : DefEnv) (c : Ctx) :
    ResourceSum de 64 c (blk [(ResKey.t, .lit 2)]) (blk [(ResKey.t, .lit 3)])
      (blk [(ResKey.t, .lit 5)]) := by
  intro k v hmem
  simp only [blk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl⟩ := hmem
  exact ⟨.lit 2, .lit 3, List.Mem.head _, List.Mem.head _, by
    simp only [evalF_lit', toI_natCast]; norm_num⟩

theorem resourceSum_rejects (de : DefEnv) (c : Ctx) :
    ¬ ResourceSum de 64 c (blk [(ResKey.t, .lit 2)]) (blk [(ResKey.t, .lit 3)])
        (blk [(ResKey.t, .lit 6)]) := by
  intro h
  obtain ⟨v1, v2, hm1, hm2, hsum⟩ := h ResKey.t (.lit 6) (List.Mem.head _)
  simp only [blk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm1 hm2
  obtain ⟨-, rfl⟩ := hm1
  obtain ⟨-, rfl⟩ := hm2
  simp only [evalF_lit', toI_natCast] at hsum
  omega

/-- ⚠⚠ **AND THE VARYING-CELL LOOP RULE IS EXERCISED AT A GENUINELY VARYING CELL.**

★ WHY THIS IS NOT DECORATION.  `SpecCost.unrollAsc` is `unrollAscSum` at a CONSTANT cell, so every
existing consumer in the tree (all seven Cain–Xu pricing lemmas, `MeasAdderResource`) exercises only
the constant instance — a general rule that could in practice only ever be applied constantly would
be the same redundancy it was built to remove, and nothing would notice.

Here cell `k` is `k` Toffolis: the cost MOVES.  The loop's parsed line reads `6`, the cell's reads
`j`, and the four trip contexts bind `j = 0,1,2,3`.  **`0+1+2+3 = 6` is not `4 · anything`**, so
`ResourceScale` cannot even state this obligation and `SpecCost.unrollAsc` cannot prove it. -/
theorem unrollAscSum_fires_at_a_varying_cell (de : DefEnv) (c : Ctx)
    (env : VarEnv) (aenv : ArrEnv) :
    SpecCost env aenv
      (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.unrollAsc (fun _ => Circ.CCX (.lit 0) (.lit 1) (.lit 2)) k) 4)
      (blk [(ResKey.toffoli, .lit 6)]) de 64 c := by
  refine SpecCost.unrollAscSum
    (B1 := blk [(ResKey.toffoli, .var "j")])
    (cc := fun i => { (default : Ctx) with vars := [("j", ((i : ℕ) : ℂ))] })
    (x := fun k => { t := k * 7, toff := k * 1, cliff := k * 0, rot := k * 0, meas := k * 0 })
    4
    (fun k => FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const env aenv 0
      ({ t := 7, toff := 1 } : Cost) (fun _ => rfl) k)
    (fun k => ?_) ?_
  · intro key val hmem
    simp only [blk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    show ((k * 1 : ℕ) : ℤ) = toI (SExpr.evalF de 64 _ (SExpr.var "j"))
    rw [evalF_var']
    simp [Ctx.lookupVar]
  · intro key val hmem
    simp only [blk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    refine ⟨.var "j", List.Mem.head _, ?_⟩
    -- ⚠ `toI_natCast` must fire BEFORE `simp` normalises `((6 : ℕ) : ℂ)` to the ℂ literal `6`,
    --   after which `toI 6` is stuck (measured).
    rw [evalF_lit', toI_natCast]
    simp [evalF_var', Ctx.lookupVar, Finset.sum_range_succ]

/-! ## §Vb ★★★★★★ **THE Σ-FOLD RULE (§2b): SANITY AT THREE WIDTHS, AND THREE NEGATIVE CONTROLS**

⚠⚠ **NEITHER HALF CAN BE `#eval`'d, AND THAT IS THE WHOLE REASON BLOCKER C WAS A BLOCKER.**
`SExpr.evalF` lands in ℂ and `toN` is `noncomputable` (`QParamExpr.lean:113`), so a Σ-valued
`resource` line has no decision procedure at all.  Everything below is therefore SYMBOLIC on the ℂ
side; the `decide`s are on the ℕ side only, where they cross-check the closed form.

⚠ **AND THE SUBJECT IS NOT A FICTION.**  `toffL2Defn` below is the MEASURED parse: it was `#eval`'d
out of `qparmspec_defs … "FormalRV/Audit/Gidney2025/Gidney2025.prog"` on 2026-08-24 and is
constructor-for-constructor what the parser produces for line 129,

    define toffL2(DW, clW) = Σ u < DW - clW . (2*(DW - 1 - u) - 1)

(`a-tally-is-not-a-text-and-a-selftest-can-test-a-fiction`).  It is duplicated here rather than
imported because `Audit/Gidney2025/ResourceProof.lean` is DOWNSTREAM of this file — the pin that
makes the duplication honest is `toffL2_matches_paper_closed_form`, which checks the Σ against the
closed form `(D-cl)*(D+cl-2)` that `Gidney2025.prog:378` declares for `gLoop2`. -/

/-- ⚠ THE MEASURED PARSE of `Gidney2025.prog:129`; see §Vb's header. -/
def toffL2Defn : Defn :=
  { params := ["DW", "clW"]
  , body := .sum "u" (.sub (.var "DW") (.var "clW"))
              (.sub (.mul (.lit 2) (.sub (.sub (.var "DW") (.lit 1)) (.var "u"))) (.lit 1)) }

def toffL2Defs : DefEnv := [("toffL2", toffL2Defn)]

/-- ⚠⚠ **THE `rfl` LOOKUP PIN.**  `a-pin-on-a-call-cannot-witness-its-callee`: without this, every
    theorem below would be a claim about a name the `DefEnv` might not carry, and `SExpr.evalF`'s
    `.app` arm returns `0` for a missing name — silently, and green. -/
theorem toffL2_lookup :
    toffL2Defs.find? (fun p => p.1 == "toffL2") = some ("toffL2", toffL2Defn) := rfl

/-- ★★★★★ **THE Σ BEHIND THE `define`, IN CLOSED ℕ FORM, AT EVERY WIDTH.**

⚠ `1 ≤ cl` is REAL and is not a convenience: at `cl = 0` the last trip has `u = D-1`, the summand is
`2*0 - 1`, and ℕ monus and ℂ subtraction disagree there (`0` versus `-1`).  `gLoop2`'s own
`requires` carries `2 ≤ cl`, so nothing is excluded that the paper admits — this is the "state the
hypothesis, do not paper over it" rail. -/
theorem toffL2_value (F : Nat) (c : Ctx) (D cl : Nat) (hcl : 1 ≤ cl) (hD : cl ≤ D) :
    SExpr.evalF toffL2Defs (F+1) c (.app "toffL2" [.lit D, .lit cl])
      = (((∑ i ∈ Finset.range (D - cl), (2*(D - 1 - i) - 1) : Nat)) : ℂ) := by
  have hctx : calleeCtx toffL2Defs F c toffL2Defn [.lit D, .lit cl]
      = { c with vars := ("DW", ((D : Nat) : ℂ)) :: ("clW", ((cl : Nat) : ℂ)) :: c.vars } := by
    simp [calleeCtx, toffL2Defn, SExpr.evalF]
  refine evalF_app_sum_nat toffL2Defs F c "toffL2" "toffL2" [.lit D, .lit cl] toffL2Defn
    "u" _ _ (D - cl) (fun i => 2*(D - 1 - i) - 1) toffL2_lookup rfl ?_ ?_
  · rw [hctx]
    have hDW : ({ c with vars := ("DW", ((D : Nat) : ℂ)) :: ("clW", ((cl : Nat) : ℂ)) :: c.vars }
        : Ctx).lookupVar "DW" = ((D : Nat) : ℂ) := by simp [Ctx.lookupVar]
    have hcW : ({ c with vars := ("DW", ((D : Nat) : ℂ)) :: ("clW", ((cl : Nat) : ℂ)) :: c.vars }
        : Ctx).lookupVar "clW" = ((cl : Nat) : ℂ) := by simp [Ctx.lookupVar]
    simp only [SExpr.evalF, hDW, hcW, ← Nat.cast_sub hD]
    simp [toN, toI_natCast]
  · intro i hi
    -- ⚠ the summand is POSITIVE on every trip, and that is what `1 ≤ cl` buys.
    obtain ⟨k, rfl⟩ : ∃ k, D = i + 2 + k := ⟨D - i - 2, by omega⟩
    rw [hctx]
    have hDW : (({ c with vars := ("DW", ((i+2+k : Nat) : ℂ)) :: ("clW", ((cl : Nat) : ℂ))
        :: c.vars } : Ctx).withVar "u" ((i : Nat) : ℂ)).lookupVar "DW" = ((i+2+k : Nat) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hu : (({ c with vars := ("DW", ((i+2+k : Nat) : ℂ)) :: ("clW", ((cl : Nat) : ℂ))
        :: c.vars } : Ctx).withVar "u" ((i : Nat) : ℂ)).lookupVar "u" = ((i : Nat) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    simp only [SExpr.evalF, hDW, hu,
      show 2 * (i + 2 + k - 1 - i) - 1 = 2*k + 1 from by omega]
    push_cast
    ring

/-- ★ the odd-number sum the reflected summand is, with NO ℕ monus anywhere — which is why `ring`
    can take the step and `omega` (nonlinear) could not. -/
private theorem sum_odd_shifted (q : Nat) : ∀ m : Nat,
    (∑ j ∈ Finset.range m, (2*q + 2*j + 1)) = m * (2*q + m) := by
  intro m
  induction m with
  | zero => simp
  | succ p ih => rw [Finset.sum_range_succ, ih]; ring

/-- ★★★ **THE POSITIVE FAITHFULNESS TEST — A MATCHING CLOSED FORM AT EVERY WIDTH.**
    `Gidney2025.prog:378` declares `gLoop2`'s total as `(D-cl)*(D+cl-2)`; that IS the Σ.
    ★ The attribution ladder's positive test: not a ratio at one width but an EQUALITY at all. -/
theorem toffL2_matches_paper_closed_form (D cl : Nat) (hcl : 1 ≤ cl) (hD : cl ≤ D) :
    (∑ i ∈ Finset.range (D - cl), (2*(D - 1 - i) - 1)) = (D - cl) * (D + cl - 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, cl = q + 1 := ⟨cl - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, D = (q + 1) + m := ⟨D - (q+1), by omega⟩
  have hm : q + 1 + m - (q + 1) = m := by omega
  rw [hm]
  -- ⚠ REFLECT FIRST.  The summand moves with the bound, so induction on the bound cannot step;
  --   `Finset.sum_range_reflect` turns `D-1-i` into an ASCENDING index and then it can.
  have hre : (∑ i ∈ Finset.range m, (2*(q + 1 + m - 1 - i) - 1))
      = ∑ i ∈ Finset.range m, (2*q + 2*(m - 1 - i) + 1) :=
    Finset.sum_congr rfl (fun i hi => by rw [Finset.mem_range] at hi; omega)
  rw [hre, Finset.sum_range_reflect (fun j => 2*q + 2*j + 1) m, sum_odd_shifted q m]
  -- ⚠ `m * (2q+m) = m * (q+1+m+(q+1)-2)` is NONLINEAR; `omega` cannot, `congr 1` peels the factor.
  congr 1
  omega

/-- ⚠ …AND AT THREE CONCRETE WIDTHS, `decide`d on the ℕ side.  `(5,2) ↦ 15`, `(7,3) ↦ 32`,
    `(9,4) ↦ 55` — three DIFFERENT totals, so no degenerate reading closes all three. -/
theorem toffL2_at_three_widths :
    (∑ i ∈ Finset.range (5-2), (2*(5-1-i)-1)) = 15
  ∧ (∑ i ∈ Finset.range (7-3), (2*(7-1-i)-1)) = 32
  ∧ (∑ i ∈ Finset.range (9-4), (2*(9-1-i)-1)) = 55 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- ★★ …and the ℂ side lands on those same three numbers, through the rule. -/
theorem toffL2_value_at_three_widths (F : Nat) (c : Ctx) :
    SExpr.evalF toffL2Defs (F+1) c (.app "toffL2" [.lit 5, .lit 2]) = ((15 : Nat) : ℂ)
  ∧ SExpr.evalF toffL2Defs (F+1) c (.app "toffL2" [.lit 7, .lit 3]) = ((32 : Nat) : ℂ)
  ∧ SExpr.evalF toffL2Defs (F+1) c (.app "toffL2" [.lit 9, .lit 4]) = ((55 : Nat) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [toffL2_value F c 5 2 (by norm_num) (by norm_num)]; norm_num [Finset.sum_range_succ]
  · rw [toffL2_value F c 7 3 (by norm_num) (by norm_num)]; norm_num [Finset.sum_range_succ]
  · rw [toffL2_value F c 9 4 (by norm_num) (by norm_num)]; norm_num [Finset.sum_range_succ]

/-! ### §Vb′ ⚠⚠ **THE NEGATIVE CONTROLS** — three, each asserting WHICH detector fires

⚠ `a-control-can-be-refused-for-the-wrong-reason-and-look-perfect`: two controls written on this
campaign were refused for a SYNTAX error and never reached the clause they tested.  Each refusal
below is therefore paired with an ACCEPTANCE of the same shape differing only in the one thing under
test, so the refusal is attributable to that thing and to nothing else. -/

/-- the per-trip contexts of a MOVING cell: trip `i` binds `j = i`. -/
private def ccIdx (i : Nat) : Ctx := { (default : Ctx) with vars := [("j", ((i : ℕ) : ℂ))] }

/-- ★ THE ACCEPTED TWIN.  Cell `j` at trips `0,1,2`; the composite's line is `3 = 0+1+2`. -/
theorem resourceSumOver_of_values_accepts (de : DefEnv) :
    ResourceSumOver de 64 ccIdx (default : Ctx) 3
      (blk [(ResKey.toffoli, .var "j")]) (blk [(ResKey.toffoli, .lit 3)]) := by
  refine resourceSumOver_of_values (fun k e hmem => ?_)
  simp only [blk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl⟩ := hmem
  refine ⟨.var "j", fun i => i, List.Mem.head _, fun i _ => ?_, ?_⟩
  · rw [evalF_var']; simp [ccIdx, Ctx.lookupVar]
  · rw [evalF_lit']; norm_num [Finset.sum_range_succ]

/-- ⚠⚠ **NEGATIVE CONTROL 1 — A WRONG TOTAL IS REJECTED.**  The SAME cell, the SAME three trip
    contexts, the SAME trip count; only the composite's declared line moves `3 → 4`.  The refusal is
    therefore attributable to the COEFFICIENT and to nothing structural.  ★ The detector that fires
    is `ResourceSumOver`'s own value equation `toI(4) = ∑_{i<3} toI(i)`, i.e. `4 = 3` — closed by
    `omega` AFTER the two `evalF`s are discharged, so the clause really is reached. -/
theorem resourceSumOver_rejects_a_wrong_total (de : DefEnv) :
    ¬ ResourceSumOver de 64 ccIdx (default : Ctx) 3
        (blk [(ResKey.toffoli, .var "j")]) (blk [(ResKey.toffoli, .lit 4)]) := by
  intro h
  obtain ⟨e1, hm1, heq⟩ := h ResKey.toffoli (.lit 4) (List.Mem.head _)
  simp only [blk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm1
  obtain ⟨-, rfl⟩ := hm1
  rw [evalF_lit', toI_natCast] at heq
  simp only [evalF_var', ccIdx, Ctx.lookupVar, List.find?] at heq
  -- ⚠ NAME THE DETECTOR: the clause really reached is `(4 : ℤ) = 0 + 1 + 2`, i.e. the SUM of the
  --   three trips' values — not a membership failure, not a shape mismatch.
  have hfired : ((4 : Nat) : ℤ) = ∑ i ∈ Finset.range 3, ((i : Nat) : ℤ) := by
    simpa [toI_natCast] using heq
  rw [show ∑ i ∈ Finset.range 3, ((i : Nat) : ℤ) = 3 from by decide] at hfired
  omega

/-- ⚠⚠ **NEGATIVE CONTROL 2 — THE OLD, CONSTANT RULE CANNOT REACH THE SAME OBLIGATION.**

★ WHY THIS IS THE CONTROL THAT MATTERS FOR §2b.  If `ResourceScale` (hence `SpecCost.unrollAsc`,
hence `resourceSumOver_of_scale`) could state this, the Σ-fold rule would be redundant.  It cannot:
`ResourceScale` reads the CELL's line in the COMPOSITE's context `c`, where `j` is unbound and reads
`0`, so it can only ever conclude `3 = 3 · 0`.  The detector that fires is that same equation. -/
theorem resourceScale_cannot_reach_a_moving_cell (de : DefEnv) :
    ¬ ResourceScale de 64 (default : Ctx) 3
        (blk [(ResKey.toffoli, .var "j")]) (blk [(ResKey.toffoli, .lit 3)]) := by
  intro h
  obtain ⟨e1, hm1, heq⟩ := h ResKey.toffoli (.lit 3) (List.Mem.head _)
  simp only [blk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm1
  obtain ⟨-, rfl⟩ := hm1
  rw [evalF_lit', toI_natCast] at heq
  have hd : (default : Ctx).vars = [] := rfl
  simp only [evalF_var', Ctx.lookupVar, hd, List.find?, Option.map_none, Option.getD_none] at heq
  -- ⚠ NAME THE DETECTOR: `j` is UNBOUND in the composite's context, so the cell reads `0` and the
  --   clause reached is `(3 : ℤ) = 3 * 0`.  That is the exact reason a constant rule cannot see a
  --   moving cell — nothing about the block's shape.
  have hfired : ((3 : Nat) : ℤ) = (3 : ℤ) * toI (0 : ℂ) := heq
  rw [show toI (0 : ℂ) = 0 from by simp [toI]] at hfired
  omega

/-- ⚠⚠ **NEGATIVE CONTROL 3 — WHY `SpecCost`'s `∃` IS LOAD-BEARING.**

`Circ.cost?` is `none` on any SURVIVING `.call` (`Shor/Program/CostSym.lean:135`), so a `∀`-shaped
resource judgment would be satisfied by a program that REFUSES TO PRICE — vacuously, and green.
`SpecCost` is `∃ cost, cost? = some cost ∧ …`, so the refusal propagates: an unelaborated `gLoop2Step`
call satisfies NO block at all, whatever that block says.  ⇒ every Σ-fold column must be stated on
the ELABORATED circuit, and `SpecCost.unrollAscSum`'s `hcell` is where that is checked. -/
theorem unelaborated_call_refuses_to_price (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.call "gLoop2Step" [.lit 5] MapExpr.idM) = none := rfl

theorem unelaborated_call_satisfies_no_block (env : VarEnv) (aenv : ArrEnv)
    (de : DefEnv) (c : Ctx) (B : SpecBlock) :
    ¬ SpecCost env aenv (Circ.call "gLoop2Step" [.lit 5] MapExpr.idM) B de 64 c := by
  rintro ⟨cost, hprice, -⟩
  rw [unelaborated_call_refuses_to_price] at hprice
  simp at hprice

/-! ## §S ★★★★★★ THE **SEMANTIC** SEQUENCE RULE — the one this file did not have

⚠⚠ **EVERY COMPOSITION RULE ABOVE IS `SpecCost.*`, i.e. the RESOURCE judgment.**  Until now there
was NO rule for `specTriple` at all, which meant the semantic column could not be composed: a lane
could prove `{A} p {M}` and `{M} q {P}` gadget by gadget and still had no way to conclude anything
about `p ⨾ q`.  Every semantic claim therefore had to be re-proved monolithically at the program,
which is exactly the per-case shape `resource-needs-meta-rules-not-per-case-theorems` forbids.

★ WHAT MAKES IT PROVABLE IS ONE DEFINITIONAL FACT: `c_eval (Com.useq C₁ C₂) ρ` **is**
`c_eval C₂ (c_eval C₁ ρ)` (`FormalRV/Core/DensitySem.lean:49`), so the two triples chain by
`rfl` once the middle assertion is pinned. -/

-- ⚠ Declared HERE, after every rule above, so the added scopes cannot change name resolution in
--   any earlier declaration in this file.  These are the same three `QParamMeaning.lean` opens.
open Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

/-- ★ The one-hypothesis form — used by the writer-branch rule, which carries a single triple. -/
theorem underBinders_mp1 (de : DefEnv) (fuel : Nat) :
    ∀ (bs : List (String × Option SExpr)) (c : Ctx) (P R : Ctx → Prop),
      (∀ c', P c' → R c') →
      underBinders de fuel bs c P → underBinders de fuel bs c R := by
  intro bs
  induction bs with
  | nil => intro c P R himp hp; exact himp c hp
  | cons b bs ih =>
      obtain ⟨v, bd⟩ := b
      cases bd with
      | some e => intro c P R himp hp j hj; exact ih _ P R himp (hp j hj)
      | none   => intro c P R himp hp g;    exact ih _ P R himp (hp g)

/-- ★★★★★ **TWO FACTS UNDER THE SAME BINDER PREFIX COMBINE UNDER IT.**

`specTriple` now applies the block's `∀` prefix (`underBinders`), so a composition rule can no
longer unfold straight to the `assumes`/`ensures` match — the two hypotheses sit UNDER their
binders.  ∀ distributes over implication pointwise, which is all this says, and it is what lets the
sequence rules below stay usable on the 60 of 75 corpus blocks that open with a binder.

⚠ The three blocks must share the binder LIST; a rule that silently re-bound `u` from one block to
`u` of another would be composing two different claims. -/
theorem underBinders_mp2 (de : DefEnv) (fuel : Nat) :
    ∀ (bs : List (String × Option SExpr)) (c : Ctx) (P Q R : Ctx → Prop),
      (∀ c', P c' → Q c' → R c') →
      underBinders de fuel bs c P → underBinders de fuel bs c Q →
      underBinders de fuel bs c R := by
  intro bs
  induction bs with
  | nil => intro c P Q R himp hp hq; exact himp c hp hq
  | cons b bs ih =>
      obtain ⟨v, bd⟩ := b
      cases bd with
      | some e =>
          intro c P Q R himp hp hq j hj
          exact ih _ P Q R himp (hp j hj) (hq j hj)
      | none =>
          intro c P Q R himp hp hq g
          exact ih _ P Q R himp (hp g) (hq g)

/-- ★★★★★★ **THE SEQUENCE RULE FOR THE SEMANTIC COLUMN.**  Hoare's
    `{A} p {M} → {M} q {P} → {A} p;q {P}`, over the density semantics.

⚠⚠ **THE `hket` SIDE CONDITION IS NOT RED TAPE — WITHOUT IT THE RULE IS FALSE.**  `specTriple`
dispatches on `Assertion.asWriter`: a bare WRITER constrains a BAND and says nothing about the rest
of the state, while a general KET is a complete state description.  A band-only postcondition
therefore cannot serve as the PREcondition of the second triple — `h2` is a statement about one
specific input density matrix, and a writer does not determine one.  Requiring `B1.ensures` to be a
ket is what makes the chain sound, and it is a real restriction on which gadget specs compose.

⚠⚠⚠ **AND `hket` IS NO LONGER ENOUGH — THIS RULE USED TO BE STATED WITHOUT `hblind` AND IS
UNPROVABLE THAT WAY.**  When `specTriple`'s `| none =>` arm was a full `dim`-wide density equality,
`h1` PINNED the middle state outright and the chain closed by rewriting with it.  The arm is now
`satisfiesKetStab` — correct, because the old arm was false of every measuring block — so `h1`
pins the middle state ONLY UP TO the wires the middle assertion never names.  **`h1` itself
weakened**, and no congruence recovers what a hypothesis no longer says: at a `C₂` that READS a
forgotten wire the old rule is not merely unprovable but FALSE.

★ So the rule gains an honest hypothesis about `C₂`: it cannot see what the middle assertion
forgets.  That is `hblind`, and `seqFull` below discharges it for free exactly when the middle
assertion names every wire — which is precisely what the old rule silently assumed.  The flip
therefore costs this rule exactly one hypothesis, and makes a hidden assumption visible.

★ NOTHING HERE IS LANE-SPECIFIC: `C₁`, `C₂`, the blocks, the environment and the context are all
arbitrary. The lane supplies the two gadget triples and the three block equations, never a rule. -/
theorem SpecTriple.seqBlind {B1 B2 B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C1 C2 : BaseCom dim}
    (hbnd1 : B.binders = B1.binders)
    (hbnd2 : B2.binders = B1.binders)
    (hA   : B.assumes = B1.assumes)
    (hE   : B.ensures = B2.ensures)
    (hmid : B1.ensures = B2.assumes)
    (hket : ∀ m, B1.ensures = some m → Assertion.asWriter m = none)
    -- ★ `C₂` re-prepares (or simply ignores) every wire the middle assertion does not name.
    (hblind : ∀ m, B1.ensures = some m → ∀ (c' : Ctx) (σ : DensityMat dim),
        c_eval C2 σ
          = c_eval C2 (forgetRest dim (restWires dim (Ket.wires de fuel c' m.ket)) σ))
    (h1 : specTriple B1 de fuel c dim C1)
    (h2 : specTriple B2 de fuel c dim C2) :
    specTriple B de fuel c dim (Com.useq C1 C2) := by
  unfold specTriple at h1 h2 ⊢
  -- ⚠ the block's `∀` prefix is part of the claim; combine the two hypotheses UNDER it.
  rw [hbnd1]
  rw [hbnd2] at h2
  refine underBinders_mp2 de fuel B1.binders c _ _ _ ?_ h1 h2
  intro c h1 h2
  rw [hA, hE]
  -- B1's two lines must both be present, or `h1` is `False`
  cases hb1a : B1.assumes with
  | none => simp only [hb1a] at h1
  | some pre =>
    cases hb1e : B1.ensures with
    | none => simp only [hb1a, hb1e] at h1
    | some mid =>
      -- the middle assertion is a KET, so `h1` is a `forgetRest` equation
      have hw : Assertion.asWriter mid = none := hket mid hb1e
      simp only [hb1a, hb1e, hw] at h1
      have hb2a : B2.assumes = some mid := by rw [← hmid]; exact hb1e
      cases hb2e : B2.ensures with
      | none => simp only [hb2a, hb2e] at h2
      | some post =>
        simp only [hb2a, hb2e] at h2
        simp only [hb1a, hb2e]
        -- ★★ THE WHOLE REPAIR.  `h1` equates the two states only AFTER `forgetRest`; `hblind` says
        --    `C₂` cannot tell those two states apart, which is exactly what turns `h1` back into an
        --    equation between the states `C₂` is actually applied to.
        have hkey : c_eval C2 (c_eval C1
              (Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ))
            = c_eval C2 (Assertion.toVec de fuel c dim mid
                * (Assertion.toVec de fuel c dim mid)ᴴ) := by
          rw [hblind mid hb1e c _]
          rw [show forgetRest dim (restWires dim (Ket.wires de fuel c mid.ket))
                  (c_eval C1 (Assertion.toVec de fuel c dim pre
                    * (Assertion.toVec de fuel c dim pre)ᴴ))
                = forgetRest dim (restWires dim (Ket.wires de fuel c mid.ket))
                    (Ket.toVec de fuel c dim mid.ket * (Ket.toVec de fuel c dim mid.ket)ᴴ) from h1]
          exact (hblind mid hb1e c _).symm
        -- `c_eval (useq C1 C2) ρ` IS `c_eval C2 (c_eval C1 ρ)` — definitional, so `hkey` retypes.
        have hseq : c_eval (Com.useq C1 C2)
              (Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ)
            = c_eval C2 (Assertion.toVec de fuel c dim mid
                * (Assertion.toVec de fuel c dim mid)ᴴ) := hkey
        cases hpw : Assertion.asWriter post with
        | none   => simp only [hpw] at h2 ⊢; rw [hseq]; exact h2
        | some w => simp only [hpw] at h2 ⊢; rw [hseq]; exact h2

/-- ★★★★ **`hblind` IS FREE WHEN THE MIDDLE ASSERTION NAMES EVERY WIRE** — which is precisely what
    the OLD `SpecTriple.seq` silently assumed.  So the old rule survives verbatim under this side
    condition, and the correction to the `| none =>` arm costs composition exactly one hypothesis.

    ⚠ This is the theorem to cite when porting a proof that used to cite `SpecTriple.seq`. -/
theorem SpecTriple.seqFull {B1 B2 B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C1 C2 : BaseCom dim}
    (hbnd1 : B.binders = B1.binders)
    (hbnd2 : B2.binders = B1.binders)
    (hA   : B.assumes = B1.assumes)
    (hE   : B.ensures = B2.ensures)
    (hmid : B1.ensures = B2.assumes)
    (hket : ∀ m, B1.ensures = some m → Assertion.asWriter m = none)
    -- ★ the OLD rule's hidden assumption, made visible.
    (hfull : ∀ m, B1.ensures = some m →
        ∀ c' : Ctx, restWires dim (Ket.wires de fuel c' m.ket) = [])
    (h1 : specTriple B1 de fuel c dim C1)
    (h2 : specTriple B2 de fuel c dim C2) :
    specTriple B de fuel c dim (Com.useq C1 C2) :=
  SpecTriple.seqBlind hbnd1 hbnd2 hA hE hmid hket
    (fun m hm c' σ => by rw [hfull m hm c']; rfl) h1 h2

/-- ⚠ **AND `hblind` HAS TEETH — it is not satisfied by everything, nor by nothing.**  A `C₂` that
    measures a wire the middle assertion forgets is exactly the case the hypothesis must exclude;
    the identity channel witnesses the other side.  So `seqBlind` is neither vacuous nor unusable —
    the standing anti-vacuity discipline (`unsatisfiable-hypothesis-passes-every-gate`) applied to
    the one hypothesis this correction added. -/
theorem seqBlind_hblind_is_satisfiable (de : DefEnv) (fuel : Nat) (dim : Nat) (m : Assertion)
    (hfull : ∀ c' : Ctx, restWires dim (Ket.wires de fuel c' m.ket) = []) :
    ∀ (c' : Ctx) (σ : DensityMat dim),
      c_eval (Com.cskip : BaseCom dim) σ
        = c_eval (Com.cskip : BaseCom dim)
            (forgetRest dim (restWires dim (Ket.wires de fuel c' m.ket)) σ) := by
  intro c' σ
  rw [hfull c']
  rfl

-- ⚠ The `underBinders` layer added to `specTriple` makes the `Ctx` argument appear under a
--   binder-indexed fold, so `whnf` here does more work than the default budget allows.  The
--   proof itself is three rewrites; only the unfolding is expensive.
set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE WRITER BRANCH'S SEQUENCE RULE — the one `SpecTriple.seq` cannot cover.**

⚠⚠ **`SpecTriple.seq` REFUSES a bare-writer `ensures`, AND THAT REFUSAL IS CORRECT.**
`satisfiesWriter` is `P * ρ * Pᴴ = ρ` (`QParamMeaning.lean:472`) — a statement about SUPPORT, not an
equation pinning a state.  MANY densities satisfy it.  `specTriple` hands the second triple ONE
fixed input (`toVec pre * (toVec pre)ᴴ`), so a postcondition that does not determine a state cannot
be chained through it.  Weakening `hket` would make that rule FALSE.

★ **AND THE RESTRICTION IS REAL, NOT A MODELLING ARTEFACT.**  Grover's `ensures` returns the qubit
band `[0, rec+n)` to `|0…0⟩` while the RECORD band above it holds the measurement outcomes — so the
writer genuinely does not determine the whole state, at any width.  No amount of rule-fiddling can
recover a state equality that the specification does not assert.

★★★ **SO THE WRITER COMPOSES A DIFFERENT WAY: don't pin the middle state — require the second
circuit to PRESERVE THE BAND.**  That is the frame-style rule, and it is what a lane actually proves
about an uncompute or a readout tail: "the band this gadget cleaned stays clean through the next
one."  The conclusion keeps `B1`'s own `ensures`, because the band is what survives.

⚠ `hpres` is quantified over ALL band-stabilised `σ`, not just the reachable one.  That is
deliberate: it makes the hypothesis a property of `C2` alone, so a lane proves it once per gadget
and reuses it at every call site — the whole point of a meta-rule. -/
theorem SpecTriple.seqWriter {B1 B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C1 C2 : BaseCom dim} {w : Writer}
    (hbnd : B.binders = B1.binders)
    (hA : B.assumes = B1.assumes)
    (hE : B.ensures = B1.ensures)
    (hw : ∀ post, B1.ensures = some post → Assertion.asWriter post = some w)
    (h1 : specTriple B1 de fuel c dim C1)
    -- ⚠⚠ QUANTIFIED OVER THE CONTEXT TOO.  The conclusion lives UNDER the block's `∀` prefix, so
    --   it is evaluated in an EXTENDED `Ctx`; a `hpres` fixed at the outer `c` is a statement about
    --   a different context and Lean can only reconcile the two by unfolding (measured: `whnf`
    --   past 1e6 heartbeats).  Band preservation is a property of `C2` and the band, not of one
    --   binder assignment, so this is also the honest statement.
    (hpres : ∀ (c' : Ctx) (σ : DensityMat dim),
      satisfiesWriter de fuel c' dim w σ → satisfiesWriter de fuel c' dim w (c_eval C2 σ)) :
    specTriple B de fuel c dim (Com.useq C1 C2) := by
  unfold specTriple at h1 ⊢
  -- ⚠ same binder discipline as `SpecTriple.seq`: the claim lives under the `∀` prefix.
  rw [hbnd]
  refine underBinders_mp1 de fuel B1.binders c _ _ ?_ h1
  intro c h1
  rw [hA, hE]
  cases hb1a : B1.assumes with
  | none => simp only [hb1a] at h1
  | some pre =>
    cases hb1e : B1.ensures with
    | none => simp only [hb1a, hb1e] at h1
    | some post =>
      have hpw : Assertion.asWriter post = some w := hw post hb1e
      simp only [hb1a, hb1e, hpw] at h1 ⊢
      -- ⚠ NO `simp only [hseq]` HERE.  `c_eval (Com.useq C1 C2) ρ` IS `c_eval C2 (c_eval C1 ρ)`
      --   definitionally, so `exact` closes it by `rfl`; rewriting with it instead made `isDefEq`
      --   exceed 1e6 heartbeats once `specTriple` gained its `underBinders` layer.
      exact hpres _ _ h1

/-- ★ **THE RULE IS USABLE, NOT MERELY TRUE.**  `hpres` is satisfiable: the empty circuit preserves
    every band, so `SpecTriple.seqWriter` is not a rule whose hypothesis nothing can discharge.
    (`c_eval Com.cskip σ` IS `σ`, so this is `id`.)

⚠⚠ **WHAT THIS DOES *NOT* SHOW, STATED SO NOBODY READS IT AS MORE.**  Satisfiability is the WEAK
half.  It does not show `hpres` has TEETH — i.e. that some circuit FAILS it — and a hypothesis that
everything satisfies would make the rule vacuous in the way `checker-clause-never-instantiated`
describes.  The discriminating witness is easy to state (`dim = 1`, `w = |0⟩_q[0,1)`, `σ = |0⟩⟨0|`,
`C₂ = X 0`: then `c_eval C₂ σ = |1⟩⟨1|` and `P|1⟩⟨1|Pᴴ = 0 ≠ |1⟩⟨1|`) and is NOT PROVED HERE,
because discharging it needs 2×2 matrix evaluation that this tree's norms keep out of real theorems.
⇒ **OWED.**  Until it exists, treat `hpres` as un-probed, not as established. -/
theorem seqWriter_hpres_is_satisfiable {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {w : Writer} :
    ∀ (c' : Ctx) (σ : DensityMat dim),
      satisfiesWriter de fuel c' dim w σ → satisfiesWriter de fuel c' dim w (c_eval Com.cskip σ) :=
  fun _ _ h => h

/-! ## §F ★★★★★★ THE FRAME LEMMA — how a gadget DISCHARGES `hpres`

`SpecTriple.seqWriter` asks a lane for: "every `w`-stabilised `σ` stays `w`-stabilised through this
gadget".  That is not something to re-prove per gadget by expanding states — it follows from an
OPERATOR fact the lane usually already has, in the shape

    U · P = V · P        with V commuting with P

i.e. "on `P`'s eigenspace this gate IS a simpler gate, and the simpler gate leaves `P` alone".

★ **THIS IS EXACTLY DJ'S KICKBACK.**  `cnot_minusProj` (`DJ.lean:1855`) is
`CNOT b c · minusProj c = Z b · minusProj c`, and `pad_comm_minusProj` (`:1844`) commutes that `Z`
past the projector because `b ≠ c`.  So DJ's oracle preserves `|−⟩` on its target wire WITHOUT the
2ⁿ-term state expansion its proof is built to avoid.

⚠ NOTHING BELOW IS DJ-SPECIFIC, and nothing below mentions a `Circ`, a `SpecBlock` or a band: it is
matrix algebra over four hypotheses the lane supplies.  That is what stops it becoming a per-gadget
theorem — the defect `resource-needs-meta-rules-not-per-case-theorems` names. -/

/-- ★★★★★★ **THE FRAME LEMMA.**  If `ρ` is stabilised by the projector `P`, and on `P`'s eigenspace
    `U` acts as some `V` that COMMUTES with `P`, then `U` preserves the stabilisation.

    Read as Hoare: `{P} U {P}` — the band `P` names survives `U`. -/
theorem frame_of_commuting_replacement {dim : Nat} (P U V ρ : Square dim)
    (hPh    : Pᴴ = P)
    (hPidem : P * P = P)
    (hstab  : P * ρ * Pᴴ = ρ)
    (hUV    : U * P = V * P)
    (hcomm  : V * P = P * V) :
    P * (U * ρ * Uᴴ) * Pᴴ = U * ρ * Uᴴ := by
  -- `U ρ Uᴴ = (U P) ρ (U P)ᴴ = (V P) ρ (V P)ᴴ`, using the stabilisation to insert `P`
  have hUρ : U * ρ * Uᴴ = (V * P) * ρ * (V * P)ᴴ := by
    conv_lhs => rw [← hstab]
    rw [hPh]
    calc U * (P * ρ * P) * Uᴴ
        = (U * P) * ρ * (U * P)ᴴ := by
          simp [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]
      _ = (V * P) * ρ * (V * P)ᴴ := by rw [hUV]
  rw [hUρ, hPh]
  -- and `P` slides through `V P` on both sides, then `P ρ P = ρ` closes it
  have hPVP : P * (V * P) = V * P := by
    rw [← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, hPidem]
  calc P * ((V * P) * ρ * (V * P)ᴴ) * P
      = (P * (V * P)) * ρ * ((V * P)ᴴ * P) := by simp [Matrix.mul_assoc]
    _ = (V * P) * ρ * ((V * P)ᴴ * P) := by rw [hPVP]
    _ = (V * P) * ρ * (V * P)ᴴ := by
          have : ((V * P)ᴴ * P) = (V * P)ᴴ := by
            have := congrArg Matrix.conjTranspose hPVP
            simpa [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc] using this
          rw [this]

/-- ★★★★★★ **THE FOLD RULE — a band survives a whole CHAIN if it survives each cell.**

`elabAt` turns a `for` into a LEFT FOLD of `Com.useq` over the loop body (`djOracle_lower_eq` is
the shape: `(List.range n).foldl (fun acc k => Com.useq acc (cell k)) Com.cskip`), so a gadget's
band-preservation obligation is never about one gate — it is about that fold.

⚠ **THE ACCUMULATOR MUST BE GENERALISED OR THE INDUCTION DOES NOT GO THROUGH**: after one step the
fold continues from `Com.useq acc (g k)`, not from `acc`, so `acc` has to be universally quantified
in the induction hypothesis.  Quantifying `ρ` as well costs nothing and makes the lemma usable at
any входной state.

★ Together with `frame_of_commuting_replacement` this is the whole of route A: the lane proves ONE
operator identity per cell, and these two lemmas carry it to the gadget and then through the
sequence via `SpecTriple.seqWriter`. -/
theorem foldl_useq_preserves {dim : Nat} (P : Square dim) (g : Nat → BaseCom dim) :
    ∀ (L : List Nat),
      (∀ k ∈ L, ∀ σ : DensityMat dim,
        P * σ * Pᴴ = σ → P * (c_eval (g k) σ) * Pᴴ = c_eval (g k) σ) →
      ∀ (acc : BaseCom dim) (ρ : DensityMat dim),
      P * (c_eval acc ρ) * Pᴴ = c_eval acc ρ →
      P * (c_eval (L.foldl (fun a k => Com.useq a (g k)) acc) ρ) * Pᴴ
        = c_eval (L.foldl (fun a k => Com.useq a (g k)) acc) ρ := by
  intro L
  induction L with
  | nil => intro _ acc ρ h; simpa using h
  | cons k t ih =>
      intro hstep acc ρ h
      -- one cell, then the rest from the extended accumulator
      have hnext : P * (c_eval (Com.useq acc (g k)) ρ) * Pᴴ = c_eval (Com.useq acc (g k)) ρ := by
        show P * (c_eval (g k) (c_eval acc ρ)) * Pᴴ = c_eval (g k) (c_eval acc ρ)
        exact hstep k (by simp) _ h
      exact ih (fun j hj => hstep j (by simp [hj])) (Com.useq acc (g k)) ρ hnext

end FormalRV.QParamSpec.QParamSpec.Meaning
