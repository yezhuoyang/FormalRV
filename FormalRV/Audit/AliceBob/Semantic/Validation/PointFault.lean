import FormalRV.Audit.AliceBob.Semantic.Compilation.PrintedSuccess
import FormalRV.Audit.AliceBob.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.AliceBob.Semantic.Compilation.LdpcStage
import FormalRV.Audit.AliceBob.Semantic.Validation.PointSuccess
import FormalRV.Audit.Gidney2025.Semantic.Validation.PaperPointEndToEnd
import FormalRV.Descent.Passes.Budget.RecycledReadoutBudget

/-!
# `AliceBob.qppm` under independent stochastic faults at the paper's RSA-2048 point

`Compilation/PrintedSuccess` proves the printed `success` and `shots` lines of `AliceBob.qppm` at
every parameter point meeting the row's `requires`. This module instantiates them at the point of
`PointTables` (`gradBits = 25`, `recTop = 1076859459`, `dim = recTop + 2·2^64 + 1`) and evaluates
the bound with the budget arithmetic of `Compilation/StochasticSuccess` (`ab_value`, `ab_runs`).
It follows Gidney2025Fixed's `Validation/PointSuccess.point_success_fault` and
`Compilation/StochasticSuccess.success_at_point`, and, for the synthesis tables of the printed
row, Gidney2025's `Validation/PaperPointEndToEnd`.

* `layout_satisfiable_at_point`: the layout premises of the theorems below hold together, with a
  pool of `2^64` ancilla sites and `2^64` record slots above the record register.
* `point_success_fault`: every realisation of the compiled artifact with stochastic faults of
  budget `Σ q/(1 − q) ≤ Λ` gives the Ekerå–Håstad good pair with probability at least
  `exp(−Λ)·(1/8 − 2·10⁻⁹·25)`, from every admitted input, under the paper's Assumption 2
  (`PrintedSuccess.success_probability_requests`: the 25 synthesis requests of the phase gradient,
  each within `2·10⁻⁹`). The event is read in the point's context `pctx`.
* `success_at_point`: when the budget is at most `0.1851` (`ab_budget`: the locations of a run at
  the paper's rates), that probability is at least `0.1038` a run.
* `expected_runs_at_point`: runs that each miss the good pair with probability at most
  `1 − 0.1038` take at most `9.64` expected runs up to the first good pair.

The printed `success` line reads three tables the point's context does not carry, `synthEps`,
`synthBits` and `tSynth`. `pctxS` is `pctx` with the three tables at the certified per-depth
values of the Clifford+T policy (`ctDepthEps`, `ctDepthL`, `ctDepthT`), as Gidney2025's
`PaperPointEndToEnd.pctxS` is; the parsed `requires` reads none of them, so it holds at `pctxS`
(`requires_transport`, `point_printed_requires`).

* `point_printed_budget`: at `pctxS` the printed synthesis budget
  `E = Σ rv_i < gradBits . synthEps[gradBits − (rv_i + 1) + 1]` is at most `25·10⁻⁹`
  (`ctDepthEps_le_word`: a certified word of depth at most 32 costs at most `10⁻⁹`).
* `point_success_printed`: the printed `success` line at the point
  (`PrintedSuccess.success_probability_fault`), with its synthesis hypotheses discharged by
  `pctxS`: the same event, read in the printed row's zero-rate context at any fuel covering the
  footprint's instantiation fuel, has probability at least `exp(−Λ)·(1/8 − 25·10⁻⁹)`.
* `printed_success_at_point`: at least `0.1038` when the budget is at most `0.1851`.

The LDPC-cat chip's stage `AliceBobLdpc.qppm` holds the gadgets, the program body, the printed row
and the noise specification of `AliceBob.qppm` (`Compilation/LdpcStage`), so the same statements
hold of it, with the budget of that chip's locations (`Compilation/StochasticSuccess`):

* `ldpc_point_success_fault`, `ldpc_point_success_printed`: `point_success_fault` and
  `point_success_printed` for the artifact, the row and the `define` table read from
  `AliceBobLdpc.qppm`.
* `ldpc_success_at_point`, `ldpc_printed_success_at_point`: when the budget is at most `1.7049`
  (`ldpc_budget`: the locations of a run of the chip's listing, a cycle of every block in each
  microsecond), the probability is at least `0.0227` a run; `ldpc_expected_runs_at_point`: at
  most `44.06` expected runs.
* `ldpc_success_at_point_rounds`, `ldpc_expected_runs_at_point_rounds`: when the budget is at
  most `1.0795` (`ldpc_budget_rounds`: the rounds the listing runs), at least `0.0424` a run and
  at most `23.59` expected runs.

The hypotheses left are the paper's Assumption 2 on the instance's ideal masked state
(`Assumption2 uS`) and what every point of these audits leaves to the machine: the layout, that
the artifact's computed footprint fits its pool, the realisation with its fault rates, and the
admitted input.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.Semantic.Validation

open FormalRV.Audit.Gidney2025
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation (gradBound)
open FormalRV.Audit.Gidney2025.PaperPointEndToEnd (ArrAg holdsA_congr arK spArK synthArrs
  synthNames defs_fresh_K)
open FormalRV.Audit.AliceBob.Compilation
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow)

/-! ## §1  The layout -/

/-- the record register of the point ends at `1076859459` -/
theorem uS_recTop : uS "recTop" = 1076859459 := rfl

/-- the device of the point has `recTop + 2·2^64 + 1` wires -/
theorem uS_dim : uS "dim" = 36893488148495962692 := rfl

/-- the phase gradient of the point has 25 bits -/
theorem uS_gradBits : uS "gradBits" = 25 := rfl

/-- **The layout premises of the point's theorems are jointly satisfiable**: the data region is
`[0, recTop)`, and above it a pool of `2^64` ancilla sites and then `2^64` record slots fit below
`dim`. -/
theorem layout_satisfiable_at_point :
    ∃ D Bmax Rmax ab mb ma : Nat, uS "recTop" ≤ D ∧ D ≤ ab ∧ ab + Bmax ≤ mb ∧ mb + Rmax ≤ ma ∧
      ma < uS "dim" ∧ Bmax = 2 ^ 64 ∧ Rmax = 2 ^ 64 :=
  ⟨uS "recTop", 2 ^ 64, 2 ^ 64, uS "recTop", uS "recTop" + 2 ^ 64, uS "recTop" + 2 ^ 64 + 2 ^ 64,
    le_rfl, le_rfl, le_rfl, le_rfl, by rw [uS_recTop, uS_dim]; norm_num, rfl, rfl⟩

/-! ## §2  A run at the point, with the synthesis error counted by its requests -/

/-- **A run of `AliceBob.qppm` at the point, under independent stochastic faults.**  Every
realisation `N` of the artifact with stochastic faults at rates `qs` below one and budget
`Σ q/(1 − q) ≤ Λ` gives the Ekerå–Håstad good pair with probability at least
`exp(−Λ)·(1/8 − 2·10⁻⁹·25)`, from every admitted input, under the paper's Assumption 2. -/
theorem point_success_fault (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) abArtifact.gadgets f F' aenvS ab mb ma params
      abArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) abArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      abArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (1 / 8 - 2 / 10 ^ 9 * 25) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re := by
  have h := success_probability_requests 0 pctx TR uS aenvS params tbarR pctx_values pctx_recBase
    pctx_Tanf pctx_Tbar pctx_tables pctx_Pmod pctx_Pm1 aenvS_Tbar params_values
    (point_requires_at_top_fuel 0) hA2 point_margin D Bmax Rmax ab mb ma hdata hD hA' hR hM
    f F' sites r hfit hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl
  rwa [uS_gradBits] at h

/-- **The success probability at the paper's point.**  Under the paper's Assumption 2, every
realisation of the compiled artifact whose locations' fault budget is at most `0.1851`
(`ab_budget`: the locations of a run at the paper's rates) gives the Ekerå–Håstad good pair with
probability at least `0.1038` per run, from every admitted input. -/
theorem success_at_point (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) abArtifact.gadgets f F' aenvS ab mb ma params
      abArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) abArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      abArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 1851 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (1038 / 10 ^ 4 : ℝ) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re :=
  (ab_value _ (by norm_num)).trans (point_success_fault hA2 D Bmax Rmax ab mb ma hdata hD hA' hR
    hM f F' sites r hfit hsites hrec N qs hN hlt _ hΛ ρ hvρ ha hcl)

/-- **The expected number of runs at the paper's point.**  If every run, whatever happened in
the runs before it, misses the good pair with probability at most `1 − 0.1038` (as
`success_at_point` gives every run of the artifact under faults of budget `0.1851`), the expected
number of runs up to the first good pair is at most `9.64`. -/
theorem expected_runs_at_point (fail : ℕ → ℝ) (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤ 1 - 1038 / 10 ^ 4) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤ 964 / 100 := by
  obtain ⟨hs, hle⟩ := FormalRV.Shor.RepeatedRuns.expected_shots_le
    (p := 1038 / 10 ^ 4) (by norm_num) (by norm_num) fail h0 hfail
  exact ⟨hs, hle.trans ab_runs⟩

/-! ## §3  The point's context with the synthesis tables -/

/-- the point's context with the three synthesis tables the printed row reads, at the certified
per-depth values -/
noncomputable def pctxS : Ctx := { pctx with arrs := pctx.arrs ++ synthArrs }

/-- `pctxS` is `pctx` everywhere but at the three synthesis tables -/
theorem pctxS_agrees : ArrAg synthNames pctx pctxS := by
  refine ⟨rfl, fun nm hnm ↦ ?_, rfl, rfl, rfl⟩
  simp only [synthNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
  obtain ⟨h1, h2, h3⟩ := hnm
  have hnone : synthArrs.find? (fun p => p.1 == nm) = none := by
    simp only [synthArrs, List.find?_cons, List.find?_nil]
    have e1 : ("synthEps" == nm) = false := by simpa [beq_iff_eq] using! Ne.symm h1
    have e2 : ("synthBits" == nm) = false := by simpa [beq_iff_eq] using! Ne.symm h2
    have e3 : ("tSynth" == nm) = false := by simpa [beq_iff_eq] using! Ne.symm h3
    simp only [e1, e2, e3]
  show ((pctx.arrs.find? (fun p => p.1 == nm)).map (·.2)).getD (fun _ => 0) =
    (((pctx.arrs ++ synthArrs).find? (fun p => p.1 == nm)).map (·.2)).getD (fun _ => 0)
  rw [List.find?_append, hnone]
  cases pctx.arrs.find? (fun p => p.1 == nm) <;> rfl

/-- the parsed `requires` of `alicebob` reads no synthesis table -/
theorem requires_fresh_K : freshB synthNames (spArK abtrow.requires) = true := by
  qppm_kernel_rfl

/-- the parsed `requires` reads no synthesis table, so it transports from `pctx` to `pctxS` -/
theorem requires_transport (fuel : Nat) :
    SProp'.holds gDefs fuel pctx abtrow.requires ↔ SProp'.holds gDefs fuel pctxS abtrow.requires :=
  holdsA_congr gDefs synthNames
    (fun p hp ↦ freshOff_of (List.all_eq_true.mp defs_fresh_K p hp)) fuel abtrow.requires
    (freshOff_of requires_fresh_K) pctx pctxS pctxS_agrees

/-- the `synthEps` table of `pctxS` is the certified error of a request of each depth -/
theorem pctxS_synthEps (k : Nat) : pctxS.lookupArr "synthEps" k = ((ctDepthEps k : ℝ) : ℂ) := by
  simp [Ctx.lookupArr, pctxS, pctx, PointContext.pointCtx, synthArrs]

/-- the `synthBits` table of `pctxS` is the Clifford+T policy's logical steps of each depth -/
theorem pctxS_synthBits (d : Nat) : pctxS.lookupArr "synthBits" d = ((ctDepthL d : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, pctxS, pctx, PointContext.pointCtx, synthArrs]

/-- the `tSynth` table of `pctxS` is the Clifford+T policy's `|T>` states of each depth -/
theorem pctxS_tSynth (d : Nat) : pctxS.lookupArr "tSynth" d = ((ctDepthT d : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, pctxS, pctx, PointContext.pointCtx, synthArrs]

/-- the variables of `pctxS` are the point's program values -/
theorem pctxS_values : ∀ s, pctxS.lookupVar s = (uS s : ℂ) := pctx_values

/-- the record base of `pctxS` is the program's `top` -/
theorem pctxS_recBase : pctxS.recBase = uS "top" := rfl

/-- every other table of `pctxS` is the table of `pctx` -/
theorem pctxS_arr (nm : String) (h : nm ∉ synthNames) :
    pctxS.lookupArr nm = pctx.lookupArr nm :=
  (pctxS_agrees.arr nm h).symm

/-- `pctxS` carries the point's certified residue-system tables -/
theorem pctxS_tables : TR.At pctxS := by
  obtain ⟨h1, h2, h3⟩ := pctx_tables
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [pctxS_arr "Pmod" (by decide)]; exact h1 n
  · rw [pctxS_arr "Gpr" (by decide)]; exact h2 n
  · rw [pctxS_arr "DLW" (by decide)]; exact h3 n

/-- **The printed `requires` holds at the point**, in the artifact's `define` table and the
context with the synthesis tables, at the top row's fuel. -/
theorem point_printed_requires (F : Nat) :
    SProp'.holds abRow_defs (topFuel F uS) pctxS abRow.requires :=
  (requires_printed (topFuel F uS) pctxS).mpr
    ((requires_transport (topFuel F uS)).mp (point_requires_at_top_fuel F))

/-! ## §4  The printed synthesis budget at the point -/

/-- The printed `E` is at most the per-depth values, when they dominate the context's `synthEps`
table: the converse of Gidney2025's `Compilation/PrintedSpec.gradBound_ge`. -/
theorem gradBound_le (de : DefEnv) (fuel : Nat) (c : Ctx) (g : Nat)
    (hg : c.lookupVar "gradBits" = (g : ℂ))
    (w : Nat → ℝ) (hsyn : ∀ k, (c.lookupArr "synthEps" k).re ≤ w k) :
    (SExpr.evalF de fuel c gradBound).re ≤
      ((List.range g).map (fun i ↦ w (g - (i + 1) + 1))).sum := by
  have hn : toN (SExpr.evalF de fuel c (.var "gradBits")) = g := by
    rw [evalF_var_any, hg]; exact toN_natCast g
  unfold gradBound
  rw [evalF_sum_re, hn]
  refine List.sum_le_sum (fun i hi ↦ ?_)
  have hig : i < g := List.mem_range.mp hi
  set ci := c.withVar "rv_i" ((i : ℕ) : ℂ)
  have hi0 : ci.lookupVar "rv_i" = ((i : ℕ) : ℂ) := by simp [ci, lookupVar_withVar]
  have hgi : ci.lookupVar "gradBits" = (g : ℂ) := by
    simp only [ci, lookupVar_withVar]
    rw [ite_eq_right (by decide), hg]
  have hi1 : SExpr.evalF de fuel ci (.add (.var "rv_i") (.lit 1)) = ((i + 1 : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (by rw [evalF_var_any, hi0]) (by rw [evalF_lit_any])
  have hidx : SExpr.evalF de fuel ci
      (.add (.sub (.var "gradBits") (.add (.var "rv_i") (.lit 1))) (.lit 1)) =
        ((g - (i + 1) + 1 : ℕ) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _
      (evalF_sub_nat _ _ _ _ _ _ _ (by omega) (by rw [evalF_var_any, hgi]) hi1)
      (by rw [evalF_lit_any])
  rw [evalF_idx_any, hidx, toN_natCast, lookupArr_withVar]
  exact hsyn _

/-- The certified errors of one request of each depth `g − i`, `i < g ≤ 32`, sum to at most
`g·10⁻⁹`. -/
theorem depth_sum_le (g : Nat) (hg : g ≤ 32) :
    ((List.range g).map (fun i ↦ ctDepthEps (g - (i + 1) + 1))).sum ≤ g / 10 ^ 9 := by
  have h : ((List.range g).map (fun i ↦ ctDepthEps (g - (i + 1) + 1))).sum ≤
      ((List.range g).map (fun _ ↦ (1 / 10 ^ 9 : ℝ))).sum :=
    List.sum_le_sum (fun i hi ↦ ctDepthEps_le_word _ (by
      have := List.mem_range.mp hi
      omega))
  refine h.trans (le_of_eq ?_)
  simp [List.map_const', List.sum_replicate]
  ring

/-- **The printed synthesis budget at the point** is at most `25·10⁻⁹`, read in the printed
row's zero-rate context over `pctxS`, in any definition table and at any fuel. -/
theorem point_printed_budget (de : DefEnv) (fuel F : Nat) :
    (SExpr.evalF de fuel (zeroCtx F uS pctxS) gradBound).re ≤ 25 / 10 ^ 9 := by
  have hagree := withLoc_agree pctxS 0 0 0
    (SExpr.evalF abNoise.defs (topFuel F uS) pctxS abNoise.nL)
    (SExpr.evalF abNoise.defs (topFuel F uS) pctxS abNoise.nT) ((0 : Nat) : ℂ)
  have hg : (zeroCtx F uS pctxS).lookupVar "gradBits" = ((25 : ℕ) : ℂ) := by
    rw [show (zeroCtx F uS pctxS).lookupVar "gradBits" = pctxS.lookupVar "gradBits" from
      hagree.vars "gradBits" (by decide), pctxS_values, uS_gradBits]
  have hsyn : ∀ k, ((zeroCtx F uS pctxS).lookupArr "synthEps" k).re ≤ ctDepthEps k := by
    intro k
    rw [show (zeroCtx F uS pctxS).lookupArr "synthEps" k = pctxS.lookupArr "synthEps" k from rfl,
      pctxS_synthEps, Complex.ofReal_re]
  have h := (gradBound_le de fuel (zeroCtx F uS pctxS) 25 hg ctDepthEps hsyn).trans
    (depth_sum_le 25 (by norm_num))
  exact h.trans (le_of_eq (by norm_num))

/-! ## §5  The printed `success` line at the point -/

/-- **The printed `success` line of `AliceBob.qppm` at the point.**  For a fitted footprint
instantiated at fuel `f`, read at any row fuel covering it (`f ≤ topFuel F uS`; `F = f` does,
`topFuel_ge`), every realisation `N` of the artifact with stochastic faults at rates `qs` below
one and budget `Σ q/(1 − q) ≤ Λ` meets the event of the printed line with probability at least
`exp(−Λ)·(1/8 − 25·10⁻⁹)`, from every admitted input, under the paper's Assumption 2.  The
printed synthesis tables are `pctxS`'s, the certified per-depth values. -/
theorem point_success_printed (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) abArtifact.gadgets f F' aenvS ab mb ma params
      abArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (F : Nat) (hF : f ≤ topFuel F uS)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) abArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      abArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds abRow_defs (topFuel F uS) (zeroCtx F uS pctxS) (uS "dim")
      abRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (1 / 8 - 25 / 10 ^ 9) ≤
      (eventProb abRow_defs (topFuel F uS) (zeroCtx F uS pctxS) (uS "dim") (N ρ) tPred).re := by
  obtain ⟨Gp, -, -, -, -, -, -, -, hi, -⟩ := groundFit_some hfit
  have h := success_probability_fault F pctxS TR uS aenvS params tbarR pctxS_values pctxS_recBase
    (fun n ↦ by rw [pctxS_arr "Tanf" (by decide)]; exact pctx_Tanf n)
    (fun n ↦ by rw [pctxS_arr "Tbar" (by decide)]; exact pctx_Tbar n) pctxS_tables
    (fun n ↦ by rw [pctxS_arr "Pmod" (by decide)]; exact pctx_Pmod n)
    (fun n ↦ by rw [pctxS_arr "Pm1" (by decide)]; exact pctx_Pm1 n) aenvS_Tbar params_values
    (point_printed_requires F) hA2 point_margin
    (fun k ↦ by rw [pctxS_synthEps, Complex.ofReal_re])
    (fun d ↦ by rw [pctxS_synthBits, Complex.natCast_re])
    (fun d ↦ by rw [pctxS_tSynth, Complex.natCast_re])
    ⟨f, Gp, hi, hF⟩ D Bmax Rmax ab mb ma hdata hD hA' hR hM f F' sites r hfit hsites hrec N qs hN
    hlt Λ hΛ ρ hvρ ha hcl
  have hE := point_printed_budget abRow_defs (topFuel F uS) F
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) h
  linarith

/-- **The printed `success` line at the point, in numbers.**  When the budget is at most
`0.1851` (`ab_budget`), the event of the printed line has probability at least `0.1038` per
run. -/
theorem printed_success_at_point (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) abArtifact.gadgets f F' aenvS ab mb ma params
      abArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (F : Nat) (hF : f ≤ topFuel F uS)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) abArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      abArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 1851 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds abRow_defs (topFuel F uS) (zeroCtx F uS pctxS) (uS "dim")
      abRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (1038 / 10 ^ 4 : ℝ) ≤
      (eventProb abRow_defs (topFuel F uS) (zeroCtx F uS pctxS) (uS "dim") (N ρ) tPred).re :=
  (ab_value _ (by norm_num)).trans (point_success_printed hA2 D Bmax Rmax ab mb ma hdata hD hA'
    hR hM f F' sites r hfit hsites hrec F hF N qs hN hlt _ hΛ ρ hvρ ha hcl)

/-! ## §6  The LDPC-cat chip -/

/-- **A run of `AliceBobLdpc.qppm` at the point, under independent stochastic faults.**  Every
realisation `N` of the LDPC-cat chip's artifact with stochastic faults at rates `qs` below one
and budget `Σ q/(1 − q) ≤ Λ` gives the Ekerå–Håstad good pair with probability at least
`exp(−Λ)·(1/8 − 2·10⁻⁹·25)`, from every admitted input, under the paper's Assumption 2. -/
theorem ldpc_point_success_fault (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) ldpcArtifact.gadgets f F' aenvS ab mb ma params
      ldpcArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) ldpcArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      ldpcArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (1 / 8 - 2 / 10 ^ 9 * 25) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re := by
  rw [ldpc_artifact_gadgets, ldpc_artifact_program] at hfit hN
  exact point_success_fault hA2 D Bmax Rmax ab mb ma hdata hD hA' hR hM f F' sites r hfit hsites
    hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl

/-- **The success probability of the LDPC-cat chip at the paper's point.**  Under the paper's
Assumption 2, every realisation of the chip's artifact whose locations' fault budget is at most
`1.7049` (`ldpc_budget`: the locations of a run of the chip's listing at the paper's rates) gives
the Ekerå–Håstad good pair with probability at least `0.0227` per run, from every admitted
input. -/
theorem ldpc_success_at_point (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) ldpcArtifact.gadgets f F' aenvS ab mb ma params
      ldpcArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) ldpcArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      ldpcArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 17049 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (227 / 10 ^ 4 : ℝ) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re :=
  (ldpc_value _ (by norm_num)).trans (ldpc_point_success_fault hA2 D Bmax Rmax ab mb ma hdata hD
    hA' hR hM f F' sites r hfit hsites hrec N qs hN hlt _ hΛ ρ hvρ ha hcl)

/-- **The success probability of the LDPC-cat chip by the rounds its listing runs.**  When the
budget is at most `1.0795` (`ldpc_budget_rounds`: the block's rounds of `3,300 ns` and a
repetition block's of `1,400 ns`), the good pair has probability at least `0.0424` per run. -/
theorem ldpc_success_at_point_rounds (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) ldpcArtifact.gadgets f F' aenvS ab mb ma params
      ldpcArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) ldpcArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      ldpcArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 10795 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds gDefs (topFuel 0 uS) pctx (uS "dim") abtrow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (424 / 10 ^ 4 : ℝ) ≤
      (eventProb gDefs (topFuel 0 uS) pctx (uS "dim") (N ρ) tPred).re :=
  (ldpc_value_rounds _ (by norm_num)).trans (ldpc_point_success_fault hA2 D Bmax Rmax ab mb ma
    hdata hD hA' hR hM f F' sites r hfit hsites hrec N qs hN hlt _ hΛ ρ hvρ ha hcl)

/-- **The expected number of runs of the LDPC-cat chip at the paper's point.**  If every run,
whatever happened in the runs before it, misses the good pair with probability at most
`1 − 0.0227` (as `ldpc_success_at_point` gives every run of the chip's artifact under faults of
budget `1.7049`), the expected number of runs up to the first good pair is at most `44.06`. -/
theorem ldpc_expected_runs_at_point (fail : ℕ → ℝ) (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤ 1 - 227 / 10 ^ 4) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤ 4406 / 100 := by
  obtain ⟨hs, hle⟩ := FormalRV.Shor.RepeatedRuns.expected_shots_le
    (p := 227 / 10 ^ 4) (by norm_num) (by norm_num) fail h0 hfail
  exact ⟨hs, hle.trans ldpc_runs⟩

/-- **The expected number of runs by the listing's rounds.**  Runs that each miss the good pair
with probability at most `1 − 0.0424` (`ldpc_success_at_point_rounds`) take at most `23.59`
expected runs up to the first good pair. -/
theorem ldpc_expected_runs_at_point_rounds (fail : ℕ → ℝ) (h0 : ∀ i, 0 ≤ fail i)
    (hfail : ∀ i, fail i ≤ 1 - 424 / 10 ^ 4) :
    Summable (fun k ↦ ∏ i ∈ Finset.range k, fail i) ∧
      ∑' k, ∏ i ∈ Finset.range k, fail i ≤ 2359 / 100 := by
  obtain ⟨hs, hle⟩ := FormalRV.Shor.RepeatedRuns.expected_shots_le
    (p := 424 / 10 ^ 4) (by norm_num) (by norm_num) fail h0 hfail
  exact ⟨hs, hle.trans ldpc_runs_rounds⟩

/-- **The printed `success` line of `AliceBobLdpc.qppm` at the point**: `point_success_printed`
for the artifact, the row and the `define` table read from the LDPC-cat chip's stage. -/
theorem ldpc_point_success_printed (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) ldpcArtifact.gadgets f F' aenvS ab mb ma params
      ldpcArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (F : Nat) (hF : f ≤ topFuel F uS)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) ldpcArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      ldpcArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (Λ : ℝ) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds ldpcRow_defs (topFuel F uS) (zeroCtx F uS pctxS) (uS "dim")
      ldpcRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    Real.exp (-Λ) * (1 / 8 - 25 / 10 ^ 9) ≤
      (eventProb ldpcRow_defs (topFuel F uS) (zeroCtx F uS pctxS) (uS "dim") (N ρ) tPred).re := by
  rw [ldpc_artifact_gadgets, ldpc_artifact_program] at hfit hN
  rw [ldpc_row_defs, ldpc_row] at ha
  rw [ldpc_row_defs]
  exact point_success_printed hA2 D Bmax Rmax ab mb ma hdata hD hA' hR hM f F' sites r hfit hsites
    hrec F hF N qs hN hlt Λ hΛ ρ hvρ ha hcl

/-- **The printed `success` line of the LDPC-cat chip at the point, in numbers.**  When the
budget is at most `1.7049` (`ldpc_budget`), the event of the printed line has probability at
least `0.0227` per run. -/
theorem ldpc_printed_success_at_point (hA2 : Assumption2 uS)
    (D Bmax Rmax ab mb ma : Nat) (hdata : uS "recTop" ≤ D)
    (hD : D ≤ ab) (hA' : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < uS "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenvS) ldpcArtifact.gadgets f F' aenvS ab mb ma params
      ldpcArtifact.prog = some (sites, r))
    (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax)
    (F : Nat) (hF : f ≤ topFuel F uS)
    (N : Square (uS "dim") → Square (uS "dim")) (qs : List ℝ)
    (hN : FaultGround (ctPolicy aenvS) ldpcArtifact.gadgets f F' aenvS (uS "dim") ab mb ma params
      ldpcArtifact.prog N qs)
    (hlt : ∀ q ∈ qs, q < 1) (hΛ : (qs.map (fun q ↦ q / (1 - q))).sum ≤ 17049 / 10000)
    (ρ : DensityMat (uS "dim")) (hvρ : ValidState ρ)
    (ha : StateAssertionHolds ldpcRow_defs (topFuel F uS) (zeroCtx F uS pctxS) (uS "dim")
      ldpcRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn (uS "dim") (pool ma mb (mb + r)) ρ) :
    (227 / 10 ^ 4 : ℝ) ≤
      (eventProb ldpcRow_defs (topFuel F uS) (zeroCtx F uS pctxS) (uS "dim") (N ρ) tPred).re :=
  (ldpc_value _ (by norm_num)).trans (ldpc_point_success_printed hA2 D Bmax Rmax ab mb ma hdata
    hD hA' hR hM f F' sites r hfit hsites hrec F hF N qs hN hlt _ hΛ ρ hvρ ha hcl)

#verify_clean layout_satisfiable_at_point
#verify_clean point_success_fault
#verify_clean success_at_point
#verify_clean expected_runs_at_point
#verify_clean pctxS_agrees
#verify_clean requires_transport
#verify_clean pctxS_tables
#verify_clean point_printed_requires
#verify_clean gradBound_le
#verify_clean depth_sum_le
#verify_clean point_printed_budget
#verify_clean point_success_printed
#verify_clean printed_success_at_point
#verify_clean ldpc_point_success_fault
#verify_clean ldpc_success_at_point
#verify_clean ldpc_success_at_point_rounds
#verify_clean ldpc_expected_runs_at_point
#verify_clean ldpc_expected_runs_at_point_rounds
#verify_clean ldpc_point_success_printed
#verify_clean ldpc_printed_success_at_point
#print axioms success_at_point
#print axioms printed_success_at_point
#print axioms ldpc_success_at_point

end FormalRV.Audit.AliceBob.Semantic.Validation
