import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.Basis.CostAlgebra

/-!
# Structural rules of the spec resource judgment

This module states the resource judgment `SpecCost`, which says a circuit's cost meets a parsed
block's `resource` column, and its structural rules, so that the cost of a composite follows from
its parts without a new theorem per case. The side conditions are relations between parsed blocks
(`ResourceSum`, `ResourceScale`, `ResourceSumOver`), and the rules are `SpecCost.seq`,
`SpecCost.unrollAscSum`, `SpecCost.unrollAsc`, `SpecCost.conseq` and `SpecCost.seqAdd`;
`SpecCost.det` shows that a complete block pins its cost. It also gives the semantic sequence rules
`SpecTriple.seqBlind`, `SpecTriple.seqFull` and `SpecTriple.seqWriter`, and a frame lemma
(`frame_of_commuting_replacement`), with negative controls throughout.

The judgment welds the circuit to the block: `SpecCost env aenv circ b de fuel c` is
`∃ cost, Circ.cost? env aenv circ = some cost ∧ specCostOK b de fuel c cost`. `specCostOK` takes a
bare `Cost` and never mentions a circuit, so without the witness the judgment would only say that
the block evaluates to some numbers and would compose vacuously.

## The rules and their Hoare analogues

* `SpecCost.intro`: the atom axiom, a measured cost plus a block that names it;
* `SpecCost.seq`: the sequence rule `{A} p {B} → {B} q {C} → {A} p;q {C}`, with costs adding;
* `SpecCost.unrollAsc`: the loop rule, `m` identical cells cost `m ·` one cell
  (`SpecCost.unrollAscSum` for a cell whose cost varies with the trip);
* `SpecCost.conseq`: the rule of consequence, replacing a block by one that reads the same;
* `SpecCost.det`: not a Hoare rule; a complete block pins its `Cost`, which is what lets the side
  conditions be checked on the parsed expressions alone.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang

/-! ## §1 The judgment -/

/-- **A circuit satisfies a parsed `resource` block.**  The welded form: the circuit prices,
    and what it prices to is what the block says. -/
def SpecCost (env : VarEnv) (aenv : ArrEnv) (circ : Circ)
    (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) : Prop :=
  ∃ cost : Cost, Circ.cost? env aenv circ = some cost ∧ specCostOK b de fuel c cost

/-- The introduction rule — the atom axiom.  A proof's own cost lemma plus its block's evaluation.
    Every `<g>_R_count_parsed_holds` in the tree is an instance. -/
theorem SpecCost.intro {env : VarEnv} {aenv : ArrEnv} {circ : Circ} {b : SpecBlock}
    {de : DefEnv} {fuel : Nat} {c : Ctx} {cost : Cost}
    (hprice : Circ.cost? env aenv circ = some cost)
    (hblock : specCostOK b de fuel c cost) :
    SpecCost env aenv circ b de fuel c :=
  ⟨cost, hprice, hblock⟩

/-! ## §2 The side conditions — relations on the parsed blocks

These are the only thing a proof supplies.  They mention no circuit and no `Cost`: they are pure
statements about what three (or two) `resource` lines read to, so they are discharged by `omega` /
`push_cast` on `SExpr` evaluations and nothing else. -/

/-- `B` reads as the componentwise sum of `B1` and `B2`. -/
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

/-- `B` reads as the sum over `k < m` of `B1`, each trip read in its own context.

This is the side condition for a loop whose cell is not constant. Trip `u` of `gLoop2` in
`Gidney2025.prog`, for example, runs its step at `n = D-1-u`: the cell's parsed block is the same at
every trip, and the context it is read in changes. `cc` gives the context of each trip.
`ResourceScale` is the constant instance (`resourceSumOver_of_scale`). -/
def ResourceSumOver (de : DefEnv) (fuel : Nat) (cc : Nat → Ctx) (c : Ctx) (m : Nat)
    (B1 B : SpecBlock) : Prop :=
  ∀ k v, (k, v) ∈ B.resource →
    ∃ v1, (k, v1) ∈ B1.resource ∧
      toI (SExpr.evalF de fuel c v)
        = ∑ i ∈ Finset.range m, toI (SExpr.evalF de fuel (cc i) v1)

/-- `ResourceScale` is `ResourceSumOver` at a constant context, because `∑_{i<m} z = m · z`. So
`SpecCost.unrollAsc` is an instance of `SpecCost.unrollAscSum`. -/
theorem resourceSumOver_of_scale {de : DefEnv} {fuel : Nat} {c : Ctx} {m : Nat}
    {B1 B : SpecBlock} (h : ResourceScale de fuel c m B1 B) :
    ResourceSumOver de fuel (fun _ => c) c m B1 B := by
  intro k v hmem
  obtain ⟨v1, hm1, he⟩ := h k v hmem
  refine ⟨v1, hm1, ?_⟩
  rw [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### §2b The `Σ`-fold rule — a `Σ` that sits behind a `define`

Σ-shaped `resource` lines such as `Gidney2025.prog`'s `toffL2`, `cliffL2`, `toffU2`, `cliffU2`,
`cliffL1`, `cliffL3`, `cliffL4`, `cliffU3`, `cxTable` and `czVent` are framed by `ResourceSumOver`
/ `resourceSumOver_of_scale` / `SpecCost.unrollAscSum`, but the syntactic side-condition producer
`resourceSumOver_of_sum_line` (`Basis/Rail.lean`) cannot reach them, for two reasons:

1. The composite's line is an `.app`, not a `.sum`.  `resourceSumOver_of_sum_line`'s `hmem`
   demands `e = SExpr.sum v bd bo` syntactically.  `gLoop2`'s line is `toffoli: toffL2(D, cl)` —
   a `SExpr.app "toffL2" [.var "D", .var "cl"]`.  The `Σ` is in the `define`'s body, one `.app`
   unfold away, and the grammar gives no way to inline it.  And `t: 7*toffL2(D, cl)` is not
   even an `.app` at the head.
2. The cell's line is a different expression from the `Σ`'s body.  `hmem` also demands
   `(k, bo) ∈ B1.resource` — the cell's parsed line must be the summand.  `gLoop2Step`'s line is
   `toffoli: 2*n - 1` read at `n = D-1-u`; the summand is `2*(DW-1-u) - 1` read at `DW = D`.
   Same number, different syntax, different context.  A syntactic rule cannot join them.

So the rule below is value-level.  `ResourceSumOver` is already a statement about what two lines
read to, so the rule asks the two halves to meet at the natural number `g i` and at nothing else.
It is stated per key (`resourceSumOver_of_sum_line` is not), which lets a ragged block price
`toffoli: toffL2(D,cl)`, `t: 7*toffL2(D,cl)`, `rot: 0` and `clifford: cliffL2(D,cl,modulus)` with
four different value functions in one application. -/

/-- **The context an `.app` evaluates its callee's body in.**

A `Ctx` prepend, not a syntactic substitution: the callee's parameters shadow the caller's
bindings of the same name and the caller's other bindings stay visible underneath
(`SExpr.evalF` in `FormalRV/QParamSpec/QParam/QParamExpr.lean`).  Named here because a proof must be
able to state its `hbd`/`hbo` hypotheses in it. -/
noncomputable def calleeCtx (de : DefEnv) (f : Nat) (c : Ctx) (d : Defn) (args : List SExpr) :
    Ctx :=
  { c with vars := (d.params.zip (args.map (fun a => SExpr.evalF de f c a))) ++ c.vars }

/-- The sum of a mapped `List.range`, which is what `evalF_sum_nat` returns, is a `Finset.range`
sum. The fold form of the same fact is `foldl_range_add_eq_sum` in
`FormalRV/QParamSpec/Basis/Rail/SumAndProduct.lean`, downstream of this file. -/
theorem sum_map_range_eq_finset_sum (g : Nat → Nat) : ∀ n : Nat,
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

/-- **A `Σ` behind a `define` reads as the ℕ sum of its body.**

This is the arithmetic half of the Σ-fold rule: the `.app` is unfolded once (the only fuel-consuming
arm), the body is required to be the `Σ`, and the `Σ` arm is discharged by `evalF_sum_nat`.

The fuel is `F+1` on the outside and `F` inside: a proof that states its column at `specCostOK`'s
fuel `64` must supply `hbd`/`hbo` at `63`.  `hbo` is bounded by `i < m` for the reason `valN_sum`'s
docstring gives — an unbounded cell equation is unmeetable by a fuel-bounded body. -/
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

/-- The Σ-fold rule: `ResourceSumOver` from values, per key and per trip.

For each key of the composite's block, give `e1`, the cell's parsed line for that key, and `g`, the
natural number that trip `i` costs. Two value facts are to be proved: `e1` reads as `g i` in the
context of trip `i < m`, and the composite's line reads as `∑ i < m, g i`. Nothing is asked of the
syntax of either line.

The keys may use different functions `g`, as `toffoli: toffL2(D,cl)`, `t: 7*toffL2(D,cl)` and
`rot: 0` do. `evalF_app_sum_nat` proves the composite's fact for a `define` whose body is a `Σ`, and
`evalF_mul_nat` and `evalF_add_nat` extend it to a scaled or offset line. The result is the `hB`
argument of `SpecCost.unrollAscSum`. -/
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

/-! ## §3 The rules -/

/-- The five `Cost` keys are the only ones `specCostOK` constrains; the other five are `True`.
    Naming the split once is what keeps every rule below to a single `cases`. -/
private theorem costKey_cases (k : ResKey) (x : Cost) (z : ℤ) :
    (match k with
     | .toffoli => (x.toff : ℤ) = z | .t => (x.t : ℤ) = z | .clifford => (x.cliff : ℤ) = z
     | .rot => (x.rot : ℤ) = z | .meas => (x.meas : ℤ) = z | _ => True)
    ↔ (match k with
       | .toffoli => (x.toff : ℤ) = z | .t => (x.t : ℤ) = z | .clifford => (x.cliff : ℤ) = z
       | .rot => (x.rot : ℤ) = z | .meas => (x.meas : ℤ) = z | _ => True) := Iff.rfl

/-- **The sequence rule.**  The resource analogue of Hoare's
    `{A} p {B} → {B} q {C} → {A} p;q {C}`: costs add along `⨾`.

Everything is arbitrary except `ResourceSum`, an arithmetic fact about the three parsed blocks. -/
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
    (push_cast; omega)

/-- The ℕ→ℤ cast commutes with a `Finset.range` sum — spent once per key by the loop rule below. -/
private theorem cast_sum_congr {m : Nat} {f : Nat → Nat} {z : Nat → ℤ}
    (h : ∀ i, (f i : ℤ) = z i) :
    ((∑ i ∈ Finset.range m, f i : ℕ) : ℤ) = ∑ i ∈ Finset.range m, z i := by
  rw [Nat.cast_sum]; exact Finset.sum_congr rfl (fun i _ => h i)

/-- The loop rule, for a cell whose cost varies with the trip.

`hcell` says that trip `k` costs `x k`. `h1` says that the cell's parsed block holds of `x k` in
that trip's context `cc k`. `hB` says that the loop's parsed line reads as the sum over `k < m` of
the cell's line. `SpecCost.unrollAsc` below is the constant case. -/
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
  -- The cell equation is taken before `cases k`, so that the `simp only []` that reduces the
  -- `match` of the goal reduces the one in its statement too.
  have e1 := fun i => h1 i k v1 hm1
  cases k <;> simp only [] at e1 ⊢ <;>
    (rw [hsum]; exact cast_sum_congr e1)

/-- The loop rule at a constant cell: `m` copies of a cell of cost `x` cost `m · x`.

It is stated over `FormalRV.QParam.unrollAsc`, because that is what `elabAt` turns a `for` into, and
it is the constant instance of `SpecCost.unrollAscSum`. -/
theorem SpecCost.unrollAsc {env : VarEnv} {aenv : ArrEnv} {g : Nat → Circ} {B1 B : SpecBlock}
    {de : DefEnv} {fuel : Nat} {ctx : Ctx} {x : Cost} (m : Nat)
    (hcell : ∀ k, Circ.cost? env aenv (g k) = some x)
    (h1 : specCostOK B1 de fuel ctx x)
    (hB : ResourceScale de fuel ctx m B1 B) :
    SpecCost env aenv (FormalRV.QParam.unrollAsc g m) B de fuel ctx :=
  SpecCost.unrollAscSum (cc := fun _ => ctx) (x := fun _ => x) m hcell (fun _ => h1)
    (resourceSumOver_of_scale hB)

/-- **The rule of consequence.**  A block may be replaced by one that reads the same. -/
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
  cases k <;> simp only [] at e1 ⊢ <;> omega

/-! ## §3b Composing three or more parts

`SpecCost.seq` is binary, and only units have parsed blocks. A body of three parts
(`gidneyAddMeasured` is `forward ⨾ cascade ⨾ measReverse`) needs a block for its first two.
`SpecBlock.addRes` builds the summed block, so that `ResourceSum B1 B2 (SpecBlock.addRes B1 B2)`
holds by construction and `seq` chains to any length. One use of `conseq` then compares the result
with the parsed block of the whole.

This needs an integrality side condition, because `toI` is `⌊·.re⌋` and `⌊x + y⌋ ≠ ⌊x⌋ + ⌊y⌋` in
general. -/

/-- Every key of a block reads to an integer.  True of every shipped `resource` line; false in
    general, because `SExpr` reaches ℂ. -/
def ResourceIntegral (de : DefEnv) (fuel : Nat) (c : Ctx) (b : SpecBlock) : Prop :=
  ∀ k v, (k, v) ∈ b.resource → ∃ z : ℤ, SExpr.evalF de fuel c v = (z : ℂ)

/-- The floor is additive only on integers.  This is the lemma the block-former rests on. -/
theorem toI_add_of_int {x y : ℂ} {a b : ℤ} (hx : x = (a : ℂ)) (hy : y = (b : ℂ)) :
    toI (x + y) = toI x + toI y := by
  subst hx; subst hy
  have h : ((a : ℂ) + (b : ℂ)) = ((a + b : ℤ) : ℂ) := by push_cast; ring
  rw [h]
  simp only [toI, Complex.intCast_re, Int.floor_intCast]

/-- Every variable a ctx binds reads as an integer.  Unbound names need no clause: `lookupVar`
    returns `0` for them (`lookupVar` in `FormalRV/QParamSpec/QParam/QParamExpr.lean`), which is
    integral. -/
def CtxIntegral (c : Ctx) : Prop := ∀ p ∈ c.vars, ∃ z : ℤ, p.2 = (z : ℂ)

theorem lookupVar_integral {c : Ctx} (hc : CtxIntegral c) (s : String) :
    ∃ z : ℤ, c.lookupVar s = (z : ℂ) := by
  unfold Ctx.lookupVar
  cases h : (c.vars.find? (fun p => p.1 == s)) with
  | none => exact ⟨0, by simp⟩
  | some p => obtain ⟨z, hz⟩ := hc p (List.mem_of_find?_eq_some h); exact ⟨z, by simpa using hz⟩

/-- **The syntactic discharger for integrality.**

A decision procedure on the syntax, so that a row discharges integrality with `rfl` instead of key
by key. The three groups:
* `.lit` / `.var` are leaves that are already integral (a `var` because of `CtxIntegral`);
* `.neg` `.add` `.sub` `.mul` `.max` `.min` propagate integrality from their operands;
* `.fdiv` `.mod` `.shr` `.xor` `.isqrt` `.ilog2` `.floorE` are integral outright — each returns an
  `ℤ`- or `ℕ`-cast whatever its operands are, unlike `sqrt` and `log2`.

`.div` and `.pow` are not here, because `1/2` and `2^(-1)` are not integers.
`.sqrt`/`.log2`/`.exp`/`.sin`/`.cos`/`.omega`/`.iota` likewise. -/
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

/-- Soundness of `SExpr.intArith`: an expression that passes it has an integer value. -/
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

/-- The block-level discharger.  It is proved by `rfl`. -/
def SpecBlock.resIntArith (b : SpecBlock) : Bool := b.resource.all (fun p => SExpr.intArith p.2)

theorem resourceIntegral_of_syntax {de : DefEnv} {f : Nat} {c : Ctx} {b : SpecBlock}
    (hc : CtxIntegral c) (h : SpecBlock.resIntArith b = true) : ResourceIntegral de f c b := by
  intro k v hmem
  refine integral_of_intArith hc v ?_
  have := (List.all_eq_true.mp h) (k, v) hmem
  simpa using this

/-- **The summed block.**  Keys of `B1`, each paired with `B1`'s expression plus `B2`'s for the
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

/-- For integer-valued blocks, `SpecBlock.addRes B1 B2` reads as the sum of `B1` and `B2`. -/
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

/-- The sequence rule with the built block `SpecBlock.addRes B1 B2`. It chains to any number of
parts, and one `conseq` at the end compares the result with a parsed block. -/
theorem SpecCost.seqAdd {env : VarEnv} {aenv : ArrEnv} {p q : Circ} {B1 B2 : SpecBlock}
    {de : DefEnv} {fuel : Nat} {c : Ctx}
    (h1 : SpecCost env aenv p B1 de fuel c) (h2 : SpecCost env aenv q B2 de fuel c)
    (i1 : ResourceIntegral de fuel c B1) (i2 : ResourceIntegral de fuel c B2) :
    SpecCost env aenv (p ⨾ q) (SpecBlock.addRes B1 B2) de fuel c :=
  SpecCost.seq h1 h2 (resourceSum_addRes i1 i2)

/-! ## §4 Why the side conditions are enough — a complete block pins its `Cost` -/

/-- A block that writes all five `Cost` keys. -/
def ResourceComplete (b : SpecBlock) : Prop :=
  (∃ v, (ResKey.toffoli,  v) ∈ b.resource) ∧ (∃ v, (ResKey.t,     v) ∈ b.resource)
  ∧ (∃ v, (ResKey.clifford, v) ∈ b.resource) ∧ (∃ v, (ResKey.rot, v) ∈ b.resource)
  ∧ (∃ v, (ResKey.meas,   v) ∈ b.resource)

/-- A complete block determines its `Cost`: two costs that meet the same complete block in the same
context are equal. -/
theorem SpecCost.det {b : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx} {x y : Cost}
    (hc : ResourceComplete b) (hx : specCostOK b de fuel c x) (hy : specCostOK b de fuel c y) :
    x = y := by
  obtain ⟨⟨v1, h1⟩, ⟨v2, h2⟩, ⟨v3, h3⟩, ⟨v4, h4⟩, ⟨v5, h5⟩⟩ := hc
  have a1 := (hx _ _ h1).trans (hy _ _ h1).symm
  have a2 := (hx _ _ h2).trans (hy _ _ h2).symm
  have a3 := (hx _ _ h3).trans (hy _ _ h3).symm
  have a4 := (hx _ _ h4).trans (hy _ _ h4).symm
  have a5 := (hx _ _ h5).trans (hy _ _ h5).symm
  cases x; cases y
  -- Field order: `Cost` is ⟨t, toff, cliff, rot, meas⟩; the hypotheses arrive in key order
  --   (toffoli, t, clifford, rot, meas), so `a2` and `a1` swap.
  simp only [Cost.mk.injEq]
  exact ⟨by exact_mod_cast a2, by exact_mod_cast a1, by exact_mod_cast a3,
         by exact_mod_cast a4, by exact_mod_cast a5⟩

/-! ## §V Anti-vacuity — the rules can fail

A calculus whose rules hold of everything proves nothing.  `ResourceSum` is a real constraint:
these exhibit a triple it rejects, and one it accepts, so the rejection is attributable to the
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

/-- The loop rule at a cell whose cost varies. Cell `k` is `k` Toffolis, the loop's parsed line
reads `6`, the cell's line reads `j`, and the four trips bind `j = 0, 1, 2, 3`. Since `0+1+2+3 = 6`
is not a multiple of `4`, `ResourceScale` does not hold here with any cell line. -/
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
    -- `toI_natCast` must fire before `simp` normalises `((6 : ℕ) : ℂ)` to the ℂ literal `6`,
    --   after which `toI 6` is stuck.
    rw [evalF_lit', toI_natCast]
    simp [evalF_var', Ctx.lookupVar, Finset.sum_range_succ]

/-! ## §Vb The Σ-fold rule (§2b): sanity at three widths, and three negative controls

Neither half can be `#eval`'d: `SExpr.evalF` lands in ℂ and `toN` is `noncomputable`
(`QParamExpr.lean`), so a Σ-valued `resource` line has no decision procedure.  Everything below is
therefore symbolic on the ℂ side; the `decide`s are on the ℕ side only, where they cross-check the
closed form.

`toffL2Defn` below is, constructor for constructor, what the parser produces from
`qparmspec_defs … "FormalRV/Audit/Gidney2025/Gidney2025.prog"` for

    define toffL2(DW, clW) = Σ u < DW - clW . (2*(DW - 1 - u) - 1)

It is duplicated here rather than imported because the Gidney 2025 resource proofs are downstream
of this file; `toffL2_matches_paper_closed_form` checks the Σ against the closed form
`(D-cl)*(D+cl-2)` that `Gidney2025.prog` declares for `gLoop2`. -/

/-- The measured parse of `Gidney2025.prog`; see §Vb's header. -/
def toffL2Defn : Defn :=
  { params := ["DW", "clW"]
  , body := .sum "u" (.sub (.var "DW") (.var "clW"))
              (.sub (.mul (.lit 2) (.sub (.sub (.var "DW") (.lit 1)) (.var "u"))) (.lit 1)) }

def toffL2Defs : DefEnv := [("toffL2", toffL2Defn)]

/-- The table carries `toffL2`. This matters for the theorems below, because the `.app` arm of
`SExpr.evalF` returns `0` for a missing name. -/
theorem toffL2_lookup :
    toffL2Defs.find? (fun p => p.1 == "toffL2") = some ("toffL2", toffL2Defn) := rfl

/-- **The Σ behind the `define`, in closed ℕ form, at every width.**

`1 ≤ cl` is real and is not a convenience: at `cl = 0` the last trip has `u = D-1`, the summand is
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
    -- the summand is positive on every trip, and that is what `1 ≤ cl` buys.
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

/-- the odd-number sum the reflected summand is, with no ℕ monus anywhere — which is why `ring`
    can take the step and `omega` (nonlinear) could not. -/
private theorem sum_odd_shifted (q : Nat) : ∀ m : Nat,
    (∑ j ∈ Finset.range m, (2*q + 2*j + 1)) = m * (2*q + m) := by
  intro m
  induction m with
  | zero => simp
  | succ p ih => rw [Finset.sum_range_succ, ih]; ring

/-- **The positive faithfulness test — A matching closed form at every width.**
    `Gidney2025.prog` declares `gLoop2`'s total as `(D-cl)*(D+cl-2)`; that is the Σ.
    The attribution ladder's positive test: not a ratio at one width but an equality at all. -/
theorem toffL2_matches_paper_closed_form (D cl : Nat) (hcl : 1 ≤ cl) (hD : cl ≤ D) :
    (∑ i ∈ Finset.range (D - cl), (2*(D - 1 - i) - 1)) = (D - cl) * (D + cl - 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, cl = q + 1 := ⟨cl - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, D = (q + 1) + m := ⟨D - (q+1), by omega⟩
  have hm : q + 1 + m - (q + 1) = m := by omega
  rw [hm]
  -- Reflect first.  The summand moves with the bound, so induction on the bound cannot step;
  --   `Finset.sum_range_reflect` turns `D-1-i` into an ascending index and then it can.
  have hre : (∑ i ∈ Finset.range m, (2*(q + 1 + m - 1 - i) - 1))
      = ∑ i ∈ Finset.range m, (2*q + 2*(m - 1 - i) + 1) :=
    Finset.sum_congr rfl (fun i hi => by rw [Finset.mem_range] at hi; omega)
  rw [hre, Finset.sum_range_reflect (fun j => 2*q + 2*j + 1) m, sum_odd_shifted q m]
  -- `m * (2q+m) = m * (q+1+m+(q+1)-2)` is nonlinear; `omega` cannot, `congr 1` peels the factor.
  congr 1
  omega

/-- …and at three concrete widths, `decide`d on the ℕ side.  `(5,2) ↦ 15`, `(7,3) ↦ 32`,
    `(9,4) ↦ 55` — three different totals, so no degenerate reading closes all three. -/
theorem toffL2_at_three_widths :
    (∑ i ∈ Finset.range (5-2), (2*(5-1-i)-1)) = 15
  ∧ (∑ i ∈ Finset.range (7-3), (2*(7-1-i)-1)) = 32
  ∧ (∑ i ∈ Finset.range (9-4), (2*(9-1-i)-1)) = 55 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- …and the ℂ side lands on those same three numbers, through the rule. -/
theorem toffL2_value_at_three_widths (F : Nat) (c : Ctx) :
    SExpr.evalF toffL2Defs (F+1) c (.app "toffL2" [.lit 5, .lit 2]) = ((15 : Nat) : ℂ)
  ∧ SExpr.evalF toffL2Defs (F+1) c (.app "toffL2" [.lit 7, .lit 3]) = ((32 : Nat) : ℂ)
  ∧ SExpr.evalF toffL2Defs (F+1) c (.app "toffL2" [.lit 9, .lit 4]) = ((55 : Nat) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [toffL2_value F c 5 2 (by norm_num) (by norm_num)]; norm_num [Finset.sum_range_succ]
  · rw [toffL2_value F c 7 3 (by norm_num) (by norm_num)]; norm_num [Finset.sum_range_succ]
  · rw [toffL2_value F c 9 4 (by norm_num) (by norm_num)]; norm_num [Finset.sum_range_succ]

/-! ### §Vb′ The negative controls — three, each asserting which detector fires

`a-control-can-be-refused-for-the-wrong-reason-and-look-perfect`: two controls written on this
campaign were refused for a syntax error and never reached the clause they tested.  Each refusal
below is therefore paired with an acceptance of the same shape differing only in the one thing under
test, so the refusal is attributable to that thing and to nothing else. -/

/-- the per-trip contexts of a moving cell: trip `i` binds `j = i`. -/
private def ccIdx (i : Nat) : Ctx := { (default : Ctx) with vars := [("j", ((i : ℕ) : ℂ))] }

/-- The accepted twin.  Cell `j` at trips `0,1,2`; the composite's line is `3 = 0+1+2`. -/
theorem resourceSumOver_of_values_accepts (de : DefEnv) :
    ResourceSumOver de 64 ccIdx (default : Ctx) 3
      (blk [(ResKey.toffoli, .var "j")]) (blk [(ResKey.toffoli, .lit 3)]) := by
  refine resourceSumOver_of_values (fun k e hmem => ?_)
  simp only [blk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl⟩ := hmem
  refine ⟨.var "j", fun i => i, List.Mem.head _, fun i _ => ?_, ?_⟩
  · rw [evalF_var']; simp [ccIdx, Ctx.lookupVar]
  · rw [evalF_lit']; norm_num [Finset.sum_range_succ]

/-- Negative control 1: a wrong total is rejected. The cell, the three contexts and the trip count
are those of `resourceSumOver_of_values_accepts`, and the composite's line is `4` instead of `3`. -/
theorem resourceSumOver_rejects_a_wrong_total (de : DefEnv) :
    ¬ ResourceSumOver de 64 ccIdx (default : Ctx) 3
        (blk [(ResKey.toffoli, .var "j")]) (blk [(ResKey.toffoli, .lit 4)]) := by
  intro h
  obtain ⟨e1, hm1, heq⟩ := h ResKey.toffoli (.lit 4) (List.Mem.head _)
  simp only [blk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm1
  obtain ⟨-, rfl⟩ := hm1
  rw [evalF_lit', toI_natCast] at heq
  simp only [evalF_var', ccIdx, Ctx.lookupVar, List.find?] at heq
  -- Name the detector: the clause really reached is `(4 : ℤ) = 0 + 1 + 2`, i.e. the sum of the
  --   three trips' values — not a membership failure, not a shape mismatch.
  have hfired : ((4 : Nat) : ℤ) = ∑ i ∈ Finset.range 3, ((i : Nat) : ℤ) := by
    simpa [toI_natCast] using heq
  rw [show ∑ i ∈ Finset.range 3, ((i : Nat) : ℤ) = 3 from by decide] at hfired
  omega

/-- Negative control 2: `ResourceScale`, the rule for a constant cell, does not cover a cell whose
cost depends on the trip. It reads the line of the cell in the context `c` of the composite, where
`j` is unbound and reads `0`, so here it would need `3 = 3 · 0`. Hence the Σ-fold rule of §2b. -/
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
  -- Name the detector: `j` is unbound in the composite's context, so the cell reads `0` and the
  --   clause reached is `(3 : ℤ) = 3 * 0`.  That is the exact reason a constant rule cannot see a
  --   moving cell — nothing about the block's shape.
  have hfired : ((3 : Nat) : ℤ) = (3 : ℤ) * toI (0 : ℂ) := heq
  rw [show toI (0 : ℂ) = 0 from by simp [toI]] at hfired
  omega

/-- Negative control 3: a call that is not elaborated has no cost. `Circ.cost?` is `none` on a
`.call` (`Circ.costSymN` in `FormalRV/Shor/Program/CostSym.lean`). `SpecCost` asserts that a cost
exists, so such a circuit satisfies no block (`unelaborated_call_satisfies_no_block`), and a
resource row must be stated on the elaborated circuit. -/
theorem unelaborated_call_refuses_to_price (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.call "gLoop2Step" [.lit 5] MapExpr.idM) = none := rfl

theorem unelaborated_call_satisfies_no_block (env : VarEnv) (aenv : ArrEnv)
    (de : DefEnv) (c : Ctx) (B : SpecBlock) :
    ¬ SpecCost env aenv (Circ.call "gLoop2Step" [.lit 5] MapExpr.idM) B de 64 c := by
  rintro ⟨cost, hprice, -⟩
  rw [unelaborated_call_refuses_to_price] at hprice
  simp at hprice

/-! ## §S The semantic sequence rules

The rules above are about the resource judgment. The rules of this section compose `specTriple`.
They rest on one definitional fact: `c_eval (Com.useq C₁ C₂) ρ` is `c_eval C₂ (c_eval C₁ ρ)`
(`FormalRV/Core/DensitySem.lean`). -/

-- Declared here, after every rule above, so the added scopes cannot change name resolution in
--   any earlier declaration in this file.  These are the same three `QParamMeaning.lean` opens.
open Matrix
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

/-- The one-hypothesis form — used by the writer-branch rule, which carries a single triple. -/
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

/-- **Two facts under the same binder prefix combine under it.**

`specTriple` applies the block's `∀` prefix (`underBinders`), so the hypotheses of a composition
rule sit under their binders. This says that ∀ distributes over implication pointwise, which the
sequence rules below use on blocks that open with a binder.

The three blocks must share the binder list; a rule that silently re-bound `u` from one block to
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

/-- The sequence rule for the semantic column: `{A} p {M}` and `{M} q {P}` give `{A} p;q {P}`, over
the density semantics.

`hket` asks the middle assertion to be a general ket. A bare writer constrains only its band, so it
does not determine the input state that `h2` speaks about. A general ket determines the middle state
up to the wires it does not name (`satisfiesKetStab`), and `hblind` asks that `C2` cannot see those
wires. Without `hblind` the rule fails for a `C2` that reads a forgotten wire. `SpecTriple.seqFull`
discharges `hblind` when the middle assertion names every wire. -/
theorem SpecTriple.seqBlind {B1 B2 B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C1 C2 : BaseCom dim}
    (hbnd1 : B.binders = B1.binders)
    (hbnd2 : B2.binders = B1.binders)
    (hA   : B.assumes = B1.assumes)
    (hE   : B.ensures = B2.ensures)
    (hmid : B1.ensures = B2.assumes)
    (hket : ∀ m, B1.ensures = some m → Assertion.asWriter m = none)
    -- `C₂` re-prepares (or simply ignores) every wire the middle assertion does not name.
    (hblind : ∀ m, B1.ensures = some m → ∀ (c' : Ctx) (σ : DensityMat dim),
        c_eval C2 σ
          = c_eval C2 (forgetRest dim (restWires dim (Ket.wires de fuel c' m.ket)) σ))
    (h1 : specTriple B1 de fuel c dim C1)
    (h2 : specTriple B2 de fuel c dim C2) :
    specTriple B de fuel c dim (Com.useq C1 C2) := by
  unfold specTriple at h1 h2 ⊢
  -- the block's `∀` prefix is part of the claim; combine the two hypotheses under it.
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
      -- the middle assertion is a ket, so `h1` is a `forgetRest` equation
      have hw : Assertion.asWriter mid = none := hket mid hb1e
      simp only [hb1a, hb1e, hw] at h1
      have hb2a : B2.assumes = some mid := by rw [← hmid]; exact hb1e
      cases hb2e : B2.ensures with
      | none => simp only [hb2a, hb2e] at h2
      | some post =>
        simp only [hb2a, hb2e] at h2
        simp only
        -- `h1` equates the two states only after `forgetRest`. `hblind` says that `C₂` cannot tell
        -- them apart, which turns `h1` into an equation between the states `C₂` is applied to.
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
        -- `c_eval (useq C1 C2) ρ` is `c_eval C2 (c_eval C1 ρ)` — definitional, so `hkey` retypes.
        have hseq : c_eval (Com.useq C1 C2)
              (Assertion.toVec de fuel c dim pre * (Assertion.toVec de fuel c dim pre)ᴴ)
            = c_eval C2 (Assertion.toVec de fuel c dim mid
                * (Assertion.toVec de fuel c dim mid)ᴴ) := hkey
        cases hpw : Assertion.asWriter post with
        | none   => simp only [hpw] at h2 ⊢; rw [hseq]; exact h2
        | some w => simp only [hpw] at h2 ⊢; rw [hseq]; exact h2

/-- The sequence rule when the middle assertion names every wire (`hfull`). Nothing is forgotten, so
`hblind` is not needed. -/
theorem SpecTriple.seqFull {B1 B2 B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C1 C2 : BaseCom dim}
    (hbnd1 : B.binders = B1.binders)
    (hbnd2 : B2.binders = B1.binders)
    (hA   : B.assumes = B1.assumes)
    (hE   : B.ensures = B2.ensures)
    (hmid : B1.ensures = B2.assumes)
    (hket : ∀ m, B1.ensures = some m → Assertion.asWriter m = none)
    -- the middle assertion names every wire.
    (hfull : ∀ m, B1.ensures = some m →
        ∀ c' : Ctx, restWires dim (Ket.wires de fuel c' m.ket) = [])
    (h1 : specTriple B1 de fuel c dim C1)
    (h2 : specTriple B2 de fuel c dim C2) :
    specTriple B de fuel c dim (Com.useq C1 C2) :=
  SpecTriple.seqBlind hbnd1 hbnd2 hA hE hmid hket
    (fun m hm c' σ => by rw [hfull m hm c']; rfl) h1 h2

/-- `hblind` is satisfiable: the empty circuit meets it when the middle assertion names every
wire. -/
theorem seqBlind_hblind_is_satisfiable (de : DefEnv) (fuel : Nat) (dim : Nat) (m : Assertion)
    (hfull : ∀ c' : Ctx, restWires dim (Ket.wires de fuel c' m.ket) = []) :
    ∀ (c' : Ctx) (σ : DensityMat dim),
      c_eval (Com.cskip : BaseCom dim) σ
        = c_eval (Com.cskip : BaseCom dim)
            (forgetRest dim (restWires dim (Ket.wires de fuel c' m.ket)) σ) := by
  intro c' σ
  rw [hfull c']
  rfl

--
/-- The sequence rule for a writer postcondition.

A bare-writer `ensures` is `P * ρ * Pᴴ = ρ` (`satisfiesWriter`), a statement about support that many
states meet, so `SpecTriple.seqBlind` cannot chain through it. This rule asks instead that the
second circuit preserve the band (`hpres`), and the conclusion keeps `B1`'s own `ensures`. Grover's
`ensures` is of this kind: it returns the qubit band `[0, rec+n)` to `|0…0⟩` and says nothing about
the record band above it.

`hpres` is quantified over every state that the band stabilises, so it is a property of `C2`
alone. -/
theorem SpecTriple.seqWriter {B1 B : SpecBlock} {de : DefEnv} {fuel : Nat} {c : Ctx}
    {dim : Nat} {C1 C2 : BaseCom dim} {w : Writer}
    (hbnd : B.binders = B1.binders)
    (hA : B.assumes = B1.assumes)
    (hE : B.ensures = B1.ensures)
    (hw : ∀ post, B1.ensures = some post → Assertion.asWriter post = some w)
    (h1 : specTriple B1 de fuel c dim C1)
    -- Quantified over the context too. The conclusion lives under the block's `∀` prefix and is
    -- evaluated in an extended `Ctx`, so an `hpres` fixed at the outer `c` would be about a
    -- different context.
    (hpres : ∀ (c' : Ctx) (σ : DensityMat dim),
      satisfiesWriter de fuel c' dim w σ → satisfiesWriter de fuel c' dim w (c_eval C2 σ)) :
    specTriple B de fuel c dim (Com.useq C1 C2) := by
  unfold specTriple at h1 ⊢
  -- as in `SpecTriple.seqBlind`, the claim lives under the `∀` prefix.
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
      -- `c_eval (Com.useq C1 C2) ρ` is `c_eval C2 (c_eval C1 ρ)` by definition, so `exact` closes
      -- this. Rewriting with that equation makes `isDefEq` very slow.
      exact hpres _ _ h1

/-- `hpres` is satisfiable: the empty circuit preserves every band. `seqWriter_hpres_has_teeth` in
`FormalRV/Audit/Semantic/Shared/Composition/CompositionRuleHasTeeth.lean` gives a circuit that does
not meet it. -/
theorem seqWriter_hpres_is_satisfiable {de : DefEnv} {fuel : Nat} {c : Ctx} {dim : Nat}
    {w : Writer} :
    ∀ (c' : Ctx) (σ : DensityMat dim),
      satisfiesWriter de fuel c' dim w σ → satisfiesWriter de fuel c' dim w (c_eval Com.cskip σ) :=
  fun _ _ h => h

/-! ## §F The frame lemma

`SpecTriple.seqWriter` asks that every state stabilised by the band stay stabilised through the
second gadget. For a unitary gate this follows from an operator identity of the form

    U · P = V · P        with V commuting with P

that is, on the image of `P` the gate acts as another operator, which commutes with `P`.

The phase kickback of Deutsch-Jozsa is an example. `cnot_minusProj`
(`FormalRV/Examples/DJ/GadgetSpec/KickbackAndReadOff.lean`) is
`CNOT b c · minusProj c = Z b · minusProj c`, and `pad_comm_minusProj` commutes that `Z`
past the projector because `b ≠ c`. So the oracle preserves `|−⟩` on its target wire.

The lemmas below are matrix algebra and mention no `Circ`, `SpecBlock` or band. -/

/-- **The frame lemma.**  If `ρ` is stabilised by the projector `P`, and on `P`'s eigenspace
    `U` acts as some `V` that commutes with `P`, then `U` preserves the stabilisation.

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

/-- If every cell of a list preserves the states that `P` stabilises, so does the left fold of
`Com.useq` over the list, from any start `acc` whose output `P` stabilises.

`elabAt` turns a `for` into such a fold. `acc` and `ρ` are universally quantified, because after one
step the fold continues from `Com.useq acc (g k)`. With `frame_of_commuting_replacement`, one
operator identity per cell gives the `hpres` of `SpecTriple.seqWriter` for a loop. -/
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
