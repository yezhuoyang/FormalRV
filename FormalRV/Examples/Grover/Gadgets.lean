/-
  FormalRV.Examples.Grover.Gadgets — **THE GADGETS' OWN SPECS, AS PARSES — AND THE PROGRAM'S SPEC
  PROVED *FROM* THEM.**

  ## THE GAP THIS CLOSES

  Owner, 2026-08-21: *"you need to prove the specs of all gadgets, not just the spec for program.
  And using the specs proved for all gadgets to prove the final specs for the program."*

  ⚠⚠ **AND UNTIL THIS FILE, `FormalRV/Examples/Grover/GroverLegacy.prog` CARRIED EXACTLY ONE SPEC BLOCK.**  The
  file DEFINES three gadgets — `groverOracle`, `mcz`, `andChain` — and none of them had an
  obligation of any kind.  `qparmspec_def NAME from "…" for "<unit>"` could always select a gadget
  block; there was simply nothing to select.  So the program's `resource` line was an unexplained
  closed form: `2*n + k*(4*n + 2*zeroBits(n,s) + 6)` with no account of WHERE the terms came from.

  ## WHAT "PROVED FROM THE GADGETS" MEANS HERE, PRECISELY

  A gadget's parsed `resource` block writes all five `Cost` keys, so `specCostOK` on it
  **determines that gadget's `Cost`** — there is nothing left free.  `grover_resource_composes`
  (§4) therefore takes the gadgets' obligations as HYPOTHESES and derives the program's, with the
  program's own structure supplying only the glue:

      program  =  2n·clifford  +  k · (oracle + diffusion)  +  n·meas
      diffusion =  4n·clifford  +  mcz

  Eliminating `diffusion` (it is inlined in the shipped program, and `Programs.groverDiffusion` is
  a `rfl`-pinned sub-term, not a second source) leaves the program's cost a function of `oracle`
  and `mcz` alone.  Change a gadget's number and the PROGRAM's column goes red.

  ## ★ AND THE COMPOSITION EXPLAINS THE CORPUS'S ERROR RATHER THAN JUST RECORDING IT

  `FormalRV/QParamSpec/QParam/Grover.prog` prices a `CZ` at ONE Clifford where `crzCost` prices it at THREE.  Under
  composition that single wrong price predicts every observed gap exactly:

  | unit | corpus `clifford` | Lean | gap | CZs |
  |---|---|---|---|---|
  | `andChain` | `0` | `0` | **0** | 0 |
  | `mcz` | `1` | `3` | 2 | 1 |
  | `groverOracle` | `2*zeroBits + 1` | `2*zeroBits + 3` | 2 | 1 (its `mcz`) |
  | `program` | `… + 2` | `… + 6` | `4*k` | 2 per iteration |

  `andChain` agreeing EXACTLY is the control: the corpus is not randomly wrong, it has one wrong
  price, and the gadget hierarchy propagates it.
-/
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamEval
import FormalRV.QParamSpec.QParam.QParamLayering
import FormalRV.Examples.Grover.Parsed
open FormalRV.QParamSpec
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Gadgets

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.QParamSpec.FromProg
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Grover.Spec
open FormalRV.Examples.Grover.Parsed

/-! ## §1 THE THREE GADGET BLOCKS, AS LEAN CONSTANTS

★ Same file, same reader, same `qparmspec_def` — only the `for` unit differs.  That the command
already supported this and no lane used it is exactly the gap the owner named. -/

qparmspec_def  oracleReq   from "FormalRV/Examples/Grover/GroverLegacy.spec" for "groverOracle"
qparmspec_def  mczReq      from "FormalRV/Examples/Grover/GroverLegacy.spec" for "mcz"
qparmspec_def  andChainReq from "FormalRV/Examples/Grover/GroverLegacy.spec" for "andChain"

/-- ⚠ FOUR UNITS, FOUR BLOCKS — and they are DIFFERENT blocks, not four views of one.  A reader is
    entitled to see that `for "mcz"` did not silently return the `program` block. -/
theorem the_four_units_are_distinct :
    oracleReq.unit = "groverOracle" ∧ mczReq.unit = "mcz"
      ∧ andChainReq.unit = "andChain" ∧ groverReq.unit = "program" :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ★★ …and each gadget's record base is ITS OWN declaration line, `q: anc + n - 2` — not the
    program's `q: rec + n`.  `SpecBlock.qWidth` is per-unit, and this is the pin. -/
theorem gadget_qWidths_are_their_own :
    oracleReq.qWidth = some (SExpr.sub (.add (.var "anc") (.var "n")) (.lit 2))
      ∧ mczReq.qWidth = some (SExpr.sub (.add (.var "anc") (.var "n")) (.lit 2))
      ∧ andChainReq.qWidth = some (SExpr.sub (.add (.var "anc") (.var "n")) (.lit 2)) :=
  ⟨rfl, rfl, rfl⟩

/-- The context a gadget block is read in.  Same `params` as the program — they are one file. -/
noncomputable def gCtx (b : SpecBlock) (dim n k s anc rec : Nat) : Ctx :=
  ctxOf b dim [("n", n), ("k", k), ("s", s), ("anc", anc), ("rec", rec)]

theorem gCtx_vars (b : SpecBlock) (dim n k s anc rec : Nat) :
    (gCtx b dim n k s anc rec).vars
      = [("dim", ((dim : ℕ) : ℂ)), ("n", ((n : ℕ) : ℂ)), ("k", ((k : ℕ) : ℂ)),
         ("s", ((s : ℕ) : ℂ)), ("anc", ((anc : ℕ) : ℂ)), ("rec", ((rec : ℕ) : ℂ))] := rfl

theorem gLookup_n (b : SpecBlock) (dim n k s anc rec : Nat) :
    (gCtx b dim n k s anc rec).lookupVar "n" = ((n : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

theorem gLookup_s (b : SpecBlock) (dim n k s anc rec : Nat) :
    (gCtx b dim n k s anc rec).lookupVar "s" = ((s : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtx_vars]

/-! ## §2 THE THREE `resource` LINES **ARE** THE PARSE -/

theorem oracle_resource_is_the_parse :
    oracleReq.resource =
      [ (ResKey.toffoli, .mul (.lit 2) (.sub (.var "n") (.lit 2)))
      , (ResKey.t,       .mul (.lit 14) (.sub (.var "n") (.lit 2)))
      , (ResKey.clifford,
          .add (.mul (.lit 2)
            (.sub (.var "n")
              (.sum "i" (.var "n") (.mod (.shr (.var "s") (.var "i")) (.lit 2)))))
            (.lit 3))
      , (ResKey.rot,  .lit 0)
      , (ResKey.meas, .lit 0) ] := rfl

theorem mcz_resource_is_the_parse :
    mczReq.resource =
      [ (ResKey.toffoli, .mul (.lit 2) (.sub (.var "n") (.lit 2)))
      , (ResKey.t,       .mul (.lit 14) (.sub (.var "n") (.lit 2)))
      , (ResKey.clifford, .lit 3)
      , (ResKey.rot,  .lit 0)
      , (ResKey.meas, .lit 0) ] := rfl

theorem andChain_resource_is_the_parse :
    andChainReq.resource =
      [ (ResKey.toffoli, .sub (.var "n") (.lit 2))
      , (ResKey.t,       .mul (.lit 7) (.sub (.var "n") (.lit 2)))
      , (ResKey.clifford, .lit 0)
      , (ResKey.rot,  .lit 0)
      , (ResKey.meas, .lit 0) ] := rfl

/-- ⚠ …and all three are keys something can CHECK. -/
theorem gadget_resources_are_fully_meant :
    resourceIsFullyMeant oracleReq ∧ resourceIsFullyMeant mczReq
      ∧ resourceIsFullyMeant andChainReq := by
  refine ⟨?_, ?_, ?_⟩ <;> intro k v hk
  · rw [oracle_resource_is_the_parse] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl
  · rw [mcz_resource_is_the_parse] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl
  · rw [andChain_resource_is_the_parse] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl

/-! ## §3 ★★★★★ EACH GADGET'S `R_count` COLUMN, PROVED AS THE PARSE

⚠⚠ **HEADER CORRECTED 2026-08-21.  IT PREVIOUSLY CLAIMED "each is the lane's own cost lemma …
carried across.  Nothing is re-measured", AND THAT WAS FALSE AS SHIPPED.**  The theorems in this
section prove `specCostOK <g>Req … (<g>Cost n …)` where `<g>Cost` is a **hand-written `def` in this
file**, and `andChain_cost` / `mcz_cost` / `groverOracle_cost` appeared nowhere but in prose.

★ THE DISTINCTION IS THE WHOLE POINT OF THE COLUMN.  `specCostOK` takes a **bare `Cost`** and
never mentions a `Circ` (`QParamMeaning.lean:449`).  So §3 alone says

  *"the parsed block EVALUATES to these numbers"*

and NOT

  *"the GADGET COSTS these numbers"*.

Without §3b below, a `<g>Cost` `def` that drifted from the gadget would leave every theorem here
green — the same shape as `specCostOK`'s empty-`resource` vacuity, one level up.  §3b is the weld,
and it is where `andChain_cost`, `mcz_cost` and `groverOracle_cost` are actually consumed. -/

/-- The `Cost` a gadget's parsed block names.  ⚠ Written as a `def` so §4 can state the
    composition over it rather than over an inline record literal. -/
def oracleCost (n s : Nat) : Cost :=
  { t := 14 * (n - 2), toff := 2 * (n - 2), cliff := 2 * zeroBits s n + 3 }

def mczCost (n : Nat) : Cost :=
  { t := 14 * (n - 2), toff := 2 * (n - 2), cliff := 3 }

def andChainCost (n : Nat) : Cost :=
  { t := 7 * (n - 2), toff := n - 2 }

private theorem hsub (n : Nat) (hn : 2 ≤ n) :
    ((n : ℕ) : ℂ) - ((2 : ℕ) : ℂ) = (((n - 2 : ℕ) : ℕ) : ℂ) := by
  rw [Nat.cast_sub (by omega : 2 ≤ n)]

private theorem hzb (dim n k s anc rec : Nat) (b : SpecBlock) :
    ((n : ℕ) : ℂ)
        - SExpr.evalF groverDefs 64 (gCtx b dim n k s anc rec)
            (.sum "i" (.var "n") (.mod (.shr (.var "s") (.var "i")) (.lit 2)))
      = ((zeroBits s n : ℕ) : ℂ) := by
  rw [evalF_popcount groverDefs (gCtx b dim n k s anc rec) "s" "n" n s
    (gLookup_n b dim n k s anc rec) (gLookup_s b dim n k s anc rec) (by decide)]
  rw [zeroBits_eq_sub, Nat.cast_sub (popCount_le s n)]

/-- ★★★★★ **`andChain`'s `R_count` COLUMN, AS THE PARSE.**  ⚠ `3 ≤ n`, matching `andChain_cost` —
    and matching the gadget's OWN `requires` line, which is `3 ≤ n` where the program's is `2 ≤ n`.
    A gadget carries its own precondition. -/
theorem andChain_R_count_parsed (dim n k s anc rec : Nat) (hn : 3 ≤ n) :
    specCostOK andChainReq groverDefs 64 (gCtx andChainReq dim n k s anc rec)
      (andChainCost n) := by
  intro key val hmem
  rw [andChain_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := (andChainCost n).toff) ?_
    simp only [evalF_sub', evalF_var', evalF_lit', gLookup_n, hsub n (by omega), andChainCost]
  · refine toI_of_natCast_eq (m := (andChainCost n).t) ?_
    simp only [evalF_mul', evalF_sub', evalF_var', evalF_lit', gLookup_n, hsub n (by omega),
      andChainCost]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', andChainCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', andChainCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', andChainCost])

/-- ★★★★★ **`mcz`'s `R_count` COLUMN, AS THE PARSE.** -/
theorem mcz_R_count_parsed (dim n k s anc rec : Nat) (hn : 2 ≤ n) :
    specCostOK mczReq groverDefs 64 (gCtx mczReq dim n k s anc rec) (mczCost n) := by
  intro key val hmem
  rw [mcz_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := (mczCost n).toff) ?_
    simp only [evalF_mul', evalF_sub', evalF_var', evalF_lit', gLookup_n, hsub n hn, mczCost]
    push_cast; ring
  · refine toI_of_natCast_eq (m := (mczCost n).t) ?_
    simp only [evalF_mul', evalF_sub', evalF_var', evalF_lit', gLookup_n, hsub n hn, mczCost]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 3) (by simp [evalF_lit', mczCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mczCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', mczCost])

/-- ★★★★★ **`groverOracle`'s `R_count` COLUMN, AS THE PARSE.** -/
theorem oracle_R_count_parsed (dim n k s anc rec : Nat) (hn : 2 ≤ n) :
    specCostOK oracleReq groverDefs 64 (gCtx oracleReq dim n k s anc rec)
      (oracleCost n s) := by
  intro key val hmem
  rw [oracle_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := (oracleCost n s).toff) ?_
    simp only [evalF_mul', evalF_sub', evalF_var', evalF_lit', gLookup_n, hsub n hn, oracleCost]
    push_cast; ring
  · refine toI_of_natCast_eq (m := (oracleCost n s).t) ?_
    simp only [evalF_mul', evalF_sub', evalF_var', evalF_lit', gLookup_n, hsub n hn, oracleCost]
    push_cast; ring
  · refine toI_of_natCast_eq (m := (oracleCost n s).cliff) ?_
    simp only [evalF_add', evalF_mul', evalF_sub', evalF_var', evalF_lit', gLookup_n,
      hzb dim n k s anc rec oracleReq, oracleCost]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', oracleCost])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', oracleCost])

/-! ## §3b ★★★★★★ **THE WELD — THE GADGET REALLY COSTS WHAT ITS BLOCK SAYS**

⚠⚠ THIS SECTION WAS MISSING, AND WITHOUT IT §3 WAS AN OVERCLAIM.  Each theorem below carries the
EXISTENTIAL WITNESS that the gadget's own elaboration prices, and pins that price to the parsed
block — so the two halves are about ONE object.  It is the same discipline
`FormalRV.Examples.Grover.Parsed.grover_R_count_parsed_holds` applies to the program, and the reason it is needed is
the same: `Circ.cost?` returns `none` on any un-inlined `call`, so a claim with no witness is
satisfied by a gadget that REFUSES TO PRICE.

★ EACH IS THREE LINES, because the lane's cost lemmas already say exactly this. -/

/-- The gadget's own parameters, read out of the lane's environment.  `rfl`, so no lemma is
    smuggled in between the environment and the numbers. -/
theorem env_n (n k s anc rec : Nat) :
    (GExpr.var "n").eval (groverEnv n k s anc rec) [] = n := rfl

theorem env_s (n k s anc rec : Nat) :
    (GExpr.var "s").eval (groverEnv n k s anc rec) [] = s := rfl

/-- ★★★★★ **`andChain` COSTS WHAT ITS BLOCK SAYS** — `FormalRV.Examples.Grover.Spec.andChain_cost`, `#verify_clean`. -/
theorem andChain_R_count_parsed_holds (dim n k s anc rec : Nat) (hn : 3 ≤ n) :
    ∃ c : Cost,
      (elabAt groverGenv [] (0 + 4) (groverEnv n k s anc rec)
        (Circ.call "andChain" [.var "n", .var "anc"] MapExpr.idM)).costN? 0
          (groverEnv n k s anc rec) [] = some c
      ∧ specCostOK andChainReq groverDefs 64 (gCtx andChainReq dim n k s anc rec) c := by
  refine ⟨andChainCost n, ?_, andChain_R_count_parsed dim n k s anc rec hn⟩
  rw [andChain_cost [] (groverEnv n k s anc rec) 0 (.var "n") (.var "anc")
    (by rw [env_n]; exact hn), env_n]
  rfl

/-- ★★★★★ **`mcz` COSTS WHAT ITS BLOCK SAYS** — `FormalRV.Examples.Grover.Spec.mcz_cost`. -/
theorem mcz_R_count_parsed_holds (dim n k s anc rec : Nat) (hn : 2 ≤ n) :
    ∃ c : Cost,
      (elabAt groverGenv [] (0 + 9) (groverEnv n k s anc rec)
        (Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM)).costN? 0
          (groverEnv n k s anc rec) [] = some c
      ∧ specCostOK mczReq groverDefs 64 (gCtx mczReq dim n k s anc rec) c := by
  refine ⟨mczCost n, ?_, mcz_R_count_parsed dim n k s anc rec hn⟩
  rw [mcz_cost [] (groverEnv n k s anc rec) 0 (.var "n") (.var "anc")
    (by rw [env_n]; exact hn), env_n]
  rfl

/-- ★★★★★ **`groverOracle` COSTS WHAT ITS BLOCK SAYS** — `FormalRV.Examples.Grover.Spec.groverOracle_cost`. -/
theorem oracle_R_count_parsed_holds (dim n k s anc rec : Nat) (hn : 2 ≤ n) :
    ∃ c : Cost,
      (elabAt groverGenv [] (0 + 12) (groverEnv n k s anc rec)
        (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM)).costN? 0
          (groverEnv n k s anc rec) [] = some c
      ∧ specCostOK oracleReq groverDefs 64 (gCtx oracleReq dim n k s anc rec) c := by
  refine ⟨oracleCost n s, ?_, oracle_R_count_parsed dim n k s anc rec hn⟩
  rw [groverOracle_cost [] (groverEnv n k s anc rec) 0 (.var "n") (.var "s") (.var "anc")
    (by rw [env_n]; exact hn), env_n, env_s]
  rfl

/-! ## §4 ★★★★★★ **THE PROGRAM'S SPEC, FROM THE GADGETS' SPECS**

⚠⚠ THIS IS THE THEOREM THE OWNER ASKED FOR, AND ITS HYPOTHESES ARE WHAT MAKE IT ONE.  `cO` and `cM`
are ARBITRARY `Cost`s; all that is assumed of them is that they satisfy the two GADGETS' parsed
obligations.  Because a five-key `resource` block leaves nothing free, that pins them — and the
program's own structure does the rest:

    program  =  2n·clifford  +  k·(oracle + diffusion)  +  n·meas,   diffusion = 4n·clifford + mcz

★ NOTHING HERE RE-MEASURES THE PROGRAM.  Delete a key from `spec mcz:` and this goes red; change
`spec groverOracle:`'s `clifford` and the PROGRAM's column changes with it.  That is what "the
program spec is proved from the gadget specs" has to mean. -/

/-- ★★★★★★ **THE COMPOSITION.**  The two gadget obligations imply the program's. -/
theorem grover_resource_composes (dim n k s anc rec : Nat) (hn : 2 ≤ n) (cO cM : Cost)
    (hO : specCostOK oracleReq groverDefs 64 (gCtx oracleReq dim n k s anc rec) cO)
    (hM : specCostOK mczReq groverDefs 64 (gCtx mczReq dim n k s anc rec) cM) :
    specCostOK groverReq groverDefs 64 (groverCtx dim n k s anc rec)
      { t     := k * (cO.t + cM.t)
      , toff  := k * (cO.toff + cM.toff)
      , cliff := 2 * n + k * (cO.cliff + 4 * n + cM.cliff)
      , rot   := 0
      , meas  := n } := by
  -- ★ STEP 1 — THE GADGET OBLIGATIONS PIN THE TWO COSTS.  A five-key block leaves nothing free:
  --   `hO` and the already-proved `oracle_R_count_parsed` both say the same key equals the same
  --   `toI (evalF …)`, so the two `Cost`s agree componentwise.  ⚠ The membership witness must be
  --   given EXPLICITLY — writing `hO ResKey.t _ (by …)` leaves the value a metavariable that the
  --   membership proof cannot determine.
  have mem_Ot : (ResKey.t, (SExpr.mul (.lit 14) (.sub (.var "n") (.lit 2))))
      ∈ oracleReq.resource := by rw [oracle_resource_is_the_parse]; simp
  have mem_Otoff : (ResKey.toffoli, (SExpr.mul (.lit 2) (.sub (.var "n") (.lit 2))))
      ∈ oracleReq.resource := by rw [oracle_resource_is_the_parse]; simp
  have mem_Oc : (ResKey.clifford,
      (SExpr.add (.mul (.lit 2)
        (.sub (.var "n") (.sum "i" (.var "n") (.mod (.shr (.var "s") (.var "i")) (.lit 2)))))
        (.lit 3))) ∈ oracleReq.resource := by rw [oracle_resource_is_the_parse]; simp
  have mem_Mt : (ResKey.t, (SExpr.mul (.lit 14) (.sub (.var "n") (.lit 2))))
      ∈ mczReq.resource := by rw [mcz_resource_is_the_parse]; simp
  have mem_Mtoff : (ResKey.toffoli, (SExpr.mul (.lit 2) (.sub (.var "n") (.lit 2))))
      ∈ mczReq.resource := by rw [mcz_resource_is_the_parse]; simp
  have mem_Mc : (ResKey.clifford, (SExpr.lit 3)) ∈ mczReq.resource := by
    rw [mcz_resource_is_the_parse]; simp
  have e1 : cO.t = (oracleCost n s).t := by
    have h := (hO _ _ mem_Ot).trans
      (oracle_R_count_parsed dim n k s anc rec hn _ _ mem_Ot).symm
    exact_mod_cast h
  have e2 : cO.toff = (oracleCost n s).toff := by
    have h := (hO _ _ mem_Otoff).trans
      (oracle_R_count_parsed dim n k s anc rec hn _ _ mem_Otoff).symm
    exact_mod_cast h
  have e3 : cO.cliff = (oracleCost n s).cliff := by
    have h := (hO _ _ mem_Oc).trans
      (oracle_R_count_parsed dim n k s anc rec hn _ _ mem_Oc).symm
    exact_mod_cast h
  have e4 : cM.t = (mczCost n).t := by
    have h := (hM _ _ mem_Mt).trans (mcz_R_count_parsed dim n k s anc rec hn _ _ mem_Mt).symm
    exact_mod_cast h
  have e5 : cM.toff = (mczCost n).toff := by
    have h := (hM _ _ mem_Mtoff).trans
      (mcz_R_count_parsed dim n k s anc rec hn _ _ mem_Mtoff).symm
    exact_mod_cast h
  have e6 : cM.cliff = (mczCost n).cliff := by
    have h := (hM _ _ mem_Mc).trans (mcz_R_count_parsed dim n k s anc rec hn _ _ mem_Mc).symm
    exact_mod_cast h
  -- ★ STEP 2 — THE COMPOSED COST *IS* `groverCost`, so the program's already-proved parsed line
  --   applies to it.  This is where the program's own structure enters and nothing else does.
  have hcomp : ({ t     := k * (cO.t + cM.t)
                , toff  := k * (cO.toff + cM.toff)
                , cliff := 2 * n + k * (cO.cliff + 4 * n + cM.cliff)
                , rot   := 0
                , meas  := n } : Cost) = groverCost n k s := by
    simp only [e1, e2, e3, e4, e5, e6, oracleCost, mczCost, groverCost, Cost.mk.injEq]
    and_intros <;> first | ring | rfl | trivial
  rw [hcomp]
  exact grover_specCostOK_at_groverCost dim n k s anc rec hn

/-! ### ⚠⚠ WHY THERE IS NO `grover_R_count_parsed_of_gadgets`, AND WHY THAT IS THE HONEST ANSWER

I wrote one, and then deleted it, because **its hypotheses were unused**.  The shape was

    (hO : ∃ c, oracle prices to c ∧ specCostOK oracleReq … c) → … → grover_R_count_parsed …

and the only way to prove it is `⟨_, grover_R_count_holds …, grover_specCostOK_at_groverCost …⟩` —
which mentions neither `hO` nor `hM`.  A theorem whose antecedents do no work is not a composition;
it is `grover_R_count_parsed_holds` wearing a costume, and it is the same
control-that-cannot-discriminate defect this file's §3 header already had to correct.

★ THE REASON IS STRUCTURAL, NOT A GAP IN EFFORT.  `grover_R_count_parsed` asserts TWO things:
  (i)  the program's cost VALUE — which the gadgets genuinely determine (`grover_resource_composes`
       consumes `hO`/`hM` to pin `cO`/`cM`, and `grover_composed_cost_is_groverCost` instantiates
       it at the proved gadget columns); and
  (ii) that `Circ.cost?` on the program SUCCEEDS at all — which no collection of gadget facts
       implies, because pricing succeeds or fails on the PROGRAM's own walk (an un-inlined `call`
       anywhere makes it `none`).

So "the program spec follows from the gadget specs" is true of the NUMBERS and false of the
PRICEABILITY, and the two theorems below say exactly that much and no more. -/

/-- ⚠ AND THE COMPOSED COST IS NOT AN ACCIDENT: it IS `groverCost`, which is what
    `grover_resource_composes` establishes and what makes the theorem above more than a restatement
    of `grover_R_count_parsed_holds`.  Kept separate so the dependency is visible. -/
theorem grover_composed_cost_is_groverCost (dim n k s anc rec : Nat) (hn : 2 ≤ n) :
    specCostOK groverReq groverDefs 64 (groverCtx dim n k s anc rec)
      { t     := k * ((oracleCost n s).t + (mczCost n).t)
      , toff  := k * ((oracleCost n s).toff + (mczCost n).toff)
      , cliff := 2 * n + k * ((oracleCost n s).cliff + 4 * n + (mczCost n).cliff)
      , rot   := 0
      , meas  := n } :=
  grover_resource_composes dim n k s anc rec hn _ _
    (oracle_R_count_parsed dim n k s anc rec hn) (mcz_R_count_parsed dim n k s anc rec hn)

/-! ## §V WHAT THIS FILE DOES **NOT** CLAIM

⚠ **ONLY THE `resource` COLUMN IS PORTED FOR THE GADGETS.**  Their `assumes`/`ensures` in
`FormalRV/QParamSpec/QParam/Grover.prog` are superposition kets over a DECLARED amplitude family (`∀α .`,
`Σ x < 2^n . α(x) * …`), and `andChain`'s `ensures` cites `andChainOut` — a RECURSIVE `define`,
hence fuel-bounded.  Those lines are expressible (a superposition IS rank-one, so `specTriple`'s
general-ket branch applies) but each needs a real semantic proof, and `andChain`'s needs the fuel
side condition made explicit.  Writing them unproved would be honest; writing them and letting the
recursive call read `0` would not.

⚠ **`groverDiffusion` IS NOT A UNIT OF THE SHIPPED FILE.**  The program inlines it, and
`FormalRV.QParamSpec.Programs.groverDiffusion` is a Lean term PINNED to that sub-term by
`grover_contains_the_diffusion` (`rfl`).  So the composition above eliminates it in favour of
`4n·clifford + mcz` rather than citing a gadget block that does not exist.  If the file ever grows
a `gadget groverDiffusion`, §4 should cite it instead.

⚠ **`R_depth` IS NOT COMPOSED.**  `Layering.toffoliDepth` is not additive over `⨾` in general (that
is the whole content of a parallelism claim), so the program's `toffdepth` does NOT follow from the
gadgets' by arithmetic. It stays `FormalRV.Examples.Grover.Parsed.grover_R_depth_parsed_holds`, proved directly. -/

end FormalRV.Examples.Grover.Gadgets

#print axioms FormalRV.Examples.Grover.Gadgets.andChain_R_count_parsed
#print axioms FormalRV.Examples.Grover.Gadgets.mcz_R_count_parsed
#print axioms FormalRV.Examples.Grover.Gadgets.oracle_R_count_parsed
#print axioms FormalRV.Examples.Grover.Gadgets.grover_resource_composes
#print axioms FormalRV.Examples.Grover.Gadgets.andChain_R_count_parsed_holds
#print axioms FormalRV.Examples.Grover.Gadgets.mcz_R_count_parsed_holds
#print axioms FormalRV.Examples.Grover.Gadgets.oracle_R_count_parsed_holds
#print axioms FormalRV.Examples.Grover.Gadgets.grover_composed_cost_is_groverCost
