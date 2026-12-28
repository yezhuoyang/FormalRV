import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Examples.Grover.GadgetSpec
import FormalRV.Examples.Grover.Depth
import FormalRV.QParamSpec.QParam.QParamLayering
-- the per-wire release facts for the whole `ensures` band `[0, rec+n)`, which discharge the
-- `A` column here.
import FormalRV.Examples.Grover.Readout

/-!
# Grover obligations parsed from `GroverLegacy.spec`

This module states Grover's resource, ancilla and outcome columns as the obligations parsed from
`FormalRV/Examples/Grover/GroverLegacy.spec` (`groverReq`, read in the context `groverCtx`) and
proves the resource and ancilla columns from the Lean results. `rfl` pins such as
`grover_resource_is_the_parse` fix the parsed `resource` line, `grover_R_count_parsed_holds` proves
`grover_R_count_parsed` (`specCostOK` at `groverCost`) from `grover_R_count_holds`, the one
arithmetic step being the inlined `zeroBits` (`zeroBits_eq_sub`), and
`grover_resource_refutes_a_wrong_clifford` shows that `specCostOK` can fail.
`grover_R_depth_parsed_holds` discharges the `toffdepth` key through `specLayeringOK`, and
`grover_A_parsed_holds` proves the parsed zero-band `assumes`/`ensures` triple from
`Readout.grover_zeroAt_below_records`. The outcome column `grover_S_parsed` is stated at a
quantified fuel and not proved here: it needs the identity between the file's signed binomial sum
`grvAmp` and Lean's `sin((2k+1)θ)`.

Every obligation here is the parse of the shipped file, not a Lean `def`: `groverRcount` and
`grover_R_count` in `GadgetSpec` read nothing from the file and could drift from it, whereas
deleting the `resource` line breaks `grover_resource_is_the_parse`. `specCostOK` is
`∀ (k, v) ∈ b.resource, …`, so an empty `resource` list would hold of every cost;
`grover_resource_is_not_empty` rules that out.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Parsed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
  FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Grover.Spec

/-! ## §1 The context — Grover's five `params`, in the spec language's ℂ-valued form

**The record base comes from the file.**  `ctxOf` reads `groverReq.qWidth`, i.e. the `q:`
expression of `GroverLegacy.prog`'s own `program[q: rec + n, c: n]` line, so `c[j]` is wire
`rec + n + j` — which is exactly the band `groverS` reads
(`FormalRV/Examples/Grover/GadgetSpec/SpecFields.lean`, `readsProb dim (rec + n) n s`). `preAt` must
not be used for anything touching `c[…]`: it never sets `rbase`, so the record band would name
`[0, n)`, the data band. -/

/-- Grover's environment, as a spec-language `Ctx`. -/
noncomputable def groverCtx (dim n k s anc rec : Nat) : Ctx :=
  ctxOf groverReq dim [("n", n), ("k", k), ("s", s), ("anc", anc), ("rec", rec)]

/-- The `params` reach `Ctx.vars` in file order, under `Nat.cast` — so `toI_natCast` applies and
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

/-! ### §1b The evaluator arms and the popcount live in the core

DJ's `resource` line needs the same set, so they are in `FormalRV/QParamSpec/QParam/QParamEval.lean`
— `evalF_add'` … `evalF_sum'`, `foldl_cast_list`, `toI_intCast`, `toI_of_natCast_eq`, `popCount`,
`evalF_bit` and `evalF_popcount`, generalised over the `DefEnv` and over the variable names.  What
is below is Grover's own: `zeroBits`. -/

/-! ## §2 The one real arithmetic step — the inlined `zeroBits`

`FormalRV/Examples/Grover/GroverLegacy.prog` writes `n - (Σ i < n . (s >> i) % 2)` where the design
corpus writes `zeroBits(n, s)`, because `FormalRV/QParamSpec/Parser.lean` refuses a recursive
`define` twice over. The two are the same function, and this section is the proof of that rather
than the assertion of it.  `Σ` is `SExpr.sum`, whose body is evaluated under `Ctx.withVar`, so the
summand's `s` must still resolve past the freshly bound `i`. -/

/-- **`zeroBits` and `popCount` partition the band.**
    `FormalRV/Examples/Grover/GadgetSpec/SpecFields.lean`'s `zeroBits` counts the complement of this
    file's `popCount` over the same `List.range n`. -/
theorem zeroBits_succ (s m : Nat) :
    zeroBits s (m + 1) = zeroBits s m + (if s.testBit m then 0 else 1) := by
  simp only [zeroBits, List.range_succ, List.filter_append, List.length_append]
  cases h : s.testBit m <;> simp [h]

theorem zeroBits_add_popCount (s n : Nat) : zeroBits s n + popCount s n = n := by
  induction n with
  | zero => simp [zeroBits, popCount]
  | succ m ih =>
      rw [zeroBits_succ, popCount_succ]
      cases h : s.testBit m <;> simp <;> omega

theorem zeroBits_eq_sub (s n : Nat) : zeroBits s n = n - popCount s n := by
  have := zeroBits_add_popCount s n; omega

/-- At most `n` of the low `n` bits of `s` are set. `popCount` is defined in
`FormalRV/QParamSpec/QParam/QParamEval.lean`. -/
theorem popCount_le (s n : Nat) : popCount s n ≤ n := by
  have := zeroBits_add_popCount s n; omega

/-! ## §3 The `resource` line is the parse

The theorems below are `rfl`, so a change of the `resource` line in
`FormalRV/Examples/Grover/GroverLegacy.spec` breaks them. The proofs also rewrite with them:
`groverReq` is an opaque `qparmspec_def` constant without equation lemmas, and the rewrite lets the
membership test of `specCostOK` reduce. -/

/-- **The five keys, as the file writes them.** -/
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

/-- **The `resource` list is not empty.** `specCostOK` is `∀ (k,v) ∈ resource, …`, which would hold
of every cost at an empty list. -/
theorem grover_resource_is_not_empty : groverReq.resource ≠ [] := by
  rw [grover_resource_is_the_parse]; simp

/-- …and the record base is `GroverLegacy.prog`'s own declared qubit width, `rec + n`. -/
theorem grover_qWidth_is_the_declaration :
    groverReq.qWidth = some (SExpr.add (.var "rec") (.var "n")) := rfl

/-- `c[j]` is wire `rec + n + j` — the band `groverS` reads, not `[rec, rec+n)`. -/
theorem grover_rbase_is_the_declared_width (dim n k s anc rec : Nat) :
    (groverCtx dim n k s anc rec).rbase = rec + n := by
  simp only [groverCtx, ctxOf, grover_qWidth_is_the_declaration]
  simp [natEnv, toN, toI, Ctx.lookupVar, SExpr.evalF]
  omega

/-! ## §4 The obligation, from the parse

The statement mentions neither `groverCost` nor `groverRcount`: its content is the `resource` line
of the program's spec.

It has the form `∃ cost, … = some cost ∧ …` because `Circ.cost?` returns `none` on any un-inlined
`call` or `prim`. A statement about every cost would then hold vacuously, as it does inside
`Meaning.specSat`. -/
noncomputable def grover_R_count_parsed (dim n k s anc rec : Nat) : Prop :=
  ∃ cost : Cost,
    Circ.cost? (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = some cost
      ∧ specCostOK groverReq groverDefs 64 (groverCtx dim n k s anc rec) cost

/-- **The parsed `clifford` expression evaluates to the `cliff` field of `groverCost`.** The
negative control in §4b uses it too. -/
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
  -- The `simp` set descends through `+ - *` and stops at the `Σ` (§1b), so `evalF_popcount`
  --   still has something to fire on.  `SExpr.evalF` itself is deliberately not in it.
  have hpop := evalF_popcount groverDefs (groverCtx dim n k s anc rec) "s" "n" n s
    (lookup_n dim n k s anc rec) (lookup_s dim n k s anc rec) (by decide)
  have hzsub : ((n : ℕ) : ℂ) - ((popCount s n : ℕ) : ℂ) = ((zeroBits s n : ℕ) : ℂ) := by
    rw [zeroBits_eq_sub, Nat.cast_sub (popCount_le s n)]
  simp only [evalF_add', evalF_mul', evalF_sub', evalF_var', evalF_lit',
    lookup_n, lookup_k, hpop, hzsub, groverCost]
  push_cast; ring

/-- **`groverCost` satisfies the parsed `resource` line.** `grover_R_count_parsed_holds` below
combines it with `grover_R_count_holds`.

`2 ≤ n` is the only hypothesis, exactly as in `grover_R_count_holds`: the resource rail mentions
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
  · -- `toffdepth` is not `specCostOK`'s key — it dispatches to `True` here and is the business
    --   of `specLayeringOK` (§4c).  This arm is where the two meaning functions hand over.
    trivial

/-- **Grover's `R_count` column, as the parsed obligation, holds** — the witness carried,
    so the column is a claim about this program and not about the walk's willingness to price. -/
theorem grover_R_count_parsed_holds (dim n k s anc rec : Nat) (hn : 2 ≤ n) :
    grover_R_count_parsed dim n k s anc rec :=
  ⟨groverCost n k s, grover_R_count_holds n k s anc rec hn,
   grover_specCostOK_at_groverCost dim n k s anc rec hn⟩

/-! ## §4b Negative controls: costs that the parsed column refuses -/

/-- **A wrong `clifford` is rejected.**  Stated at an arbitrary `Cost` whose `cliff` differs,
    so it is a statement about the column rather than about one unlucky number. -/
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

/-- **A closed form that prices each `CZ` at one Clifford is refused.** It would read
`clifford: 2*n + k*(4*n + 2*zeroBits(n,s) + 2)`. At `n = 4, k = 1, s = 9` that is
`8 + (16 + 2*2 + 2) = 30`, while `groverCost 4 1 9` has `cliff = 34` — a gap of `4*k`, because
`crzCost` prices a `CZ` at three Cliffords. So the `resource` line reads `+ 6`. -/
theorem grover_corpus_clifford_is_refuted :
    ¬ specCostOK groverReq groverDefs 64 (groverCtx 20 4 1 9 4 8)
        { groverCost 4 1 9 with cliff := 30 } := by
  refine grover_resource_refutes_a_wrong_clifford 20 4 1 9 4 8 _ ?_
  show (30 : ℕ) ≠ 2 * 4 + 1 * (4 * 4 + 2 * zeroBits 9 4 + 6)
  have hzb : zeroBits 9 4 = 2 := rfl
  rw [hzb]; norm_num

/-! ## §4c The `R_depth` column, as the parse

The `resource` line of `FormalRV/Examples/Grover/GroverLegacy.spec` also carries

    toffdepth: 4*k*(n - 2)

Its meaning is `specLayeringOK` (`FormalRV/QParamSpec/QParam/QParamLayering.lean`), which checks the
depth keys that `specCostOK` accepts without a check. The two functions give a meaning to disjoint
sets of keys (`resKeyHasMeaning` lists the covered ones). -/

/-- Every key of the `resource` line has a checking function. `width`, `ops` and `qubits` have none
(see the header of `QParamLayering`), and the line does not use them.
`resourceIsFullyMeant_rejects_qubits` shows it can fail. -/
theorem grover_resource_is_fully_meant : resourceIsFullyMeant groverReq := by
  intro k v hk
  rw [grover_resource_is_the_parse] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
  rcases hk with ⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl

/-- **Grover's `R_depth` column, as the parsed obligation, holds** — from
`grover_R_depth_holds` (`FormalRV/Examples/Grover/Depth/DepthAssembly.lean`).

`2 ≤ n` is again the only hypothesis, matching `groverRdepth`. -/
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
  · -- toffdepth : 4*k*(n-2), against `Layering.toffoliDepth`
    refine toI_of_natCast_eq (m := 4 * k * (n - 2)) ?_ |>.symm ▸ ?_
    · simp only [evalF_mul', evalF_sub', evalF_var', evalF_lit', lookup_n, lookup_k, hnsub]
      push_cast; ring
    · rw [(FormalRV.Examples.Grover.Spec.grover_R_depth_holds n k s anc rec hn).1]

/-! ## §5 The `A` column, as the parse

`FormalRV/Examples/Grover/GroverLegacy.prog` has the lines

    assumes   {{ |0⟩_q[0, rec + n) }}
    ensures   {{ |0⟩_q[0, rec + n) }}

Without these two lines `specTriple groverReq …` would be `False` by construction
(`triple_fails_without_assumes`). -/

/-- The `assumes` line exists and is the whole-qubit-band zero writer.  `rfl`, so it is the
    parse. -/
theorem grover_assumes_is_the_zero_band :
    groverReq.assumes = some { ket := .w (.ketConst false
      (.range .q (.lit 0) (.add (.var "rec") (.var "n")))) } := rfl

/-- …and the `ensures` line is the same writer — Grover returns its whole qubit band to `|0⟩`. -/
theorem grover_ensures_is_the_zero_band :
    groverReq.ensures = some { ket := .w (.ketConst false
      (.range .q (.lit 0) (.add (.var "rec") (.var "n")))) } := rfl

/-- **Grover's `A` column, as the parsed obligation.** On the lowering of the program, the `assumes`
line (all of `q[0, rec+n)` at `|0⟩`) leads to the `ensures` line (the same band at `|0⟩` again).
`grover_A_parsed_holds` below proves it under `GroverW`.

This is weaker than `groverA` (`FormalRV/Examples/Grover/GadgetSpec/SpecFields.lean`) in one
respect: `groverA` quantifies over every number `t ≤ k` of iterations, while a `specTriple` speaks
about the whole program, that is, `t = k`. -/
noncomputable def grover_A_parsed (dim n k s anc rec : Nat) : Prop :=
  ∀ C : BaseCom dim, groverLower dim n k s anc rec = some C →
    specTriple groverReq groverDefs 64 (groverCtx dim n k s anc rec) dim C

/-- **The `assumes`/`ensures` band is `[0, rec+n)`** — membership gives the bound the per-wire
    release facts are stated at.  `Band.wires` builds its indices as `o + a + j` with `o = a = 0`,
    and `0 + 0 + j` is not defeq to `j` (`Nat.add` recurses on its second argument), so this is a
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
  -- the band's offset is `if sp == .c then c.recBase else 0`; at `sp = .q` that is `0`, but the
  --   `if` only discharges under a full `simp` (constructor disequality), not `simp only`.
  -- the full `simp` discharges the offset `if` and collapses the `∃ j, j < rec+n ∧ 0+0+j = q`
  --   membership straight to the bound, so there is nothing left to `obtain`.
  simp [FormalRV.QParamSpec.QParamSpec.Band.wires, ha, hb] at hq
  omega

/-- **`grover_A_parsed` holds under `GroverW`.** The hypothesis is needed: `grover_A_parsed` ranges
over all parameter points, and outside `GroverW` the band need not clear.

The steps are:
  * `toVec_ketConst_false`: the parsed `assumes` is the all-zeros pure state;
  * `grover_zeroAt_below_records`: `ZeroAt dim q` for every `q < rec + n`, the band the `ensures`
    names;
  * `Meaning.satisfiesWriter_ketConst_of_support`: these facts per wire give `satisfiesWriter`;
  * `Meaning.outer_conjTranspose`: `ρᴴ = ρ` for the input. -/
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

/-! ## §6 The `S` column, as the parse, and its fuel

`FormalRV/Examples/Grover/GroverLegacy.spec` carries

    outcomes  Pr[ c[0, n) = s ]  =  groverProb(n, k)

together with the five `define`s it is written in. The `.spec` file opens with
`use GroverLegacy.prog`, which imports that file's `params`, `define` table and `program[q: …]`
line; the last fixes `Ctx.recBase`.

The fuel is part of the meaning. In `SExpr.evalF` a call of a `define` consumes fuel, and `binom` is
recursive in its first argument, which `grvAmp` calls at `2*k + 1`. So `groverProb(n, k)` has the
intended value only above a fuel threshold linear in `k`; below it the recursion returns `0`, and
the line reads `Pr[…] = 0`, which is false. The threshold is not proved here, so the obligation
below takes the fuel as a parameter instead of fixing it at `64`. -/

/-- The `outcomes` line exists and is the record-band read.  `rfl`, so it is the parse. -/
theorem grover_outcomes_is_the_band_read :
    groverReq.outcomes = Outcomes.prCmp (.range .c (.lit 0) (.var "n")) (.var "s") .eq
      (.app "groverProb" [.var "n", .var "k"]) := rfl

/-- **Grover's `S` column, as the parsed obligation.**

This is stated and not proved. One identity is missing.

  * The left-hand side: `Grover.Spec.grover_readsProb_eq` says
    `FormalRV.Examples.Grover.Spec.readsProb dim rec n s ρ = bandReadsProb dim (recWires rec n) s
    ρ`, and `bandReadsProb` at the `c`-band wires is exactly what `outcomesHolds`'s `.prCmp` arm
    evaluates.  With `grover_rbase_is_the_declared_width` the two name the same wires
    `[rec+n, rec+2n)`.
  * The value: `FormalRV.Examples.Grover.SClose.grover_S_holds` gives
    `readsProb … = groverProb n k` with
    `FormalRV.Examples.Grover.Spec.groverProb n k = sin((2k+1)·arcsin(2^(-n/2)))²`.
  * The missing identity: the file and Lean write this number differently. The file's
    `grvAmp(n,k)` is the signed binomial sum
    `Σ j<k+1 . (-1)^j C(2k+1,2j+1) cos^(2(k-j)) sin^(2j+1)`; Lean's is `sin((2k+1)θ)`.  They are
    equal by de Moivre's expansion (the imaginary part of `(cos θ + i sin θ)^(2k+1)`), which this
    library does not prove for `grvAmp`. -/
noncomputable def grover_S_parsed (fuel dim n k s anc rec : Nat) : Prop :=
  ∀ C : BaseCom dim,
    (FormalRV.Examples.Grover.Spec.groverElab n k s anc rec).toBaseCom []
        dim (FormalRV.Examples.Grover.Spec.groverEnv n k s anc rec) 0 = some C →
      specOutcomes groverReq groverDefs fuel (groverCtx dim n k s anc rec) dim
        (FormalRV.Framework.BaseCom.c_eval C
          (FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.pureOf dim (fun _ => false)))

/-! ## §V What this file does not claim

The Lean `def`s remain.  `groverRcount` (`Grover/GadgetSpec.lean`) is the type of
`GadgetSpec.R_count`, consumed by `groverSpec` and `groverSpecFull` (`Grover/SClose.lean`);
removing it means changing the `GadgetSpec` record itself, not a Grover edit.

`outcomes` is stated, not proved (§6).  What remains is one identity — de Moivre's expansion
binding the file's signed binomial sum to Lean's `sin((2k+1)θ)` — plus the fuel bound §6 makes
explicit.  `grover_S_holds` (`Grover/SClose.lean`) proves the value.

`specCostOK` checks only the five `Cost` keys; its catch-all arm is `True`.  The `toffdepth` key
is checked by `specLayeringOK` (`grover_R_depth_parsed_holds`), and the shipped line carries the
five `Cost` keys and `toffdepth`. -/

end FormalRV.Examples.Grover.Parsed

-- the `A` column.

#verify_clean FormalRV.Examples.Grover.Parsed.grover_A_parsed_holds
