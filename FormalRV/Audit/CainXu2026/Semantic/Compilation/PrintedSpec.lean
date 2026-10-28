import FormalRV.Audit.CainXu2026.Semantic.Compilation.EndToEnd
import FormalRV.Audit.CainXu2026.Semantic.Readout.Outcomes.HoareReadoutEvent
import FormalRV.Audit.CainXu2026.Semantic.Readout.Outcomes.HoareSuccessConditions
import FormalRV.QParamSpecPPM.Surface.TraceNormSurface
import FormalRV.Descent.Passes.Budget.BitReadoutBudget
import FormalRV.Descent.Passes.CliffordT.CliffordTDepth
import FormalRV.QParamSpecPPM.Surface.NoiseSurface
import FormalRV.Descent.Passes.Noise.LocatedAdmit

/-!
# `CainXu2026.qppm` meets its own printed specification, on a machine with located logical errors

The artifact's global `noise` specification (`qppm_noise_def`) and its `spec program:` row
(`qppm_tracenorm_def`), read from the file, are

    noise   measure, prepare |Y+>      : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pL·tr(ρ)
            prepare |T>, prepare |CCZ> : Φ~ = N∘Φ, ||(N - id)(ρ)||_1 <= 2·pT·tr(ρ)
            idle                       : ||(N - id)(ρ)||_1 <= 2·pI·tr(ρ)
            frame                      : Φ~ = Φ
            N_L = …        N_T = …        N_I = V        NL_g(…) = …        NT_g(…) = …

    requires  …                                  (the source row's, verbatim)
    assumes   {{ |0⟩_q[0, dim) }}
    ensures   {{ … }}  within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)
    outcomes  Pr[ ehRecoverable(…) ]  ≥  (1 - ehTail(…) - 1/2^ehB) - E
                                           - (pL * N_L + pT * N_T + pI * N_I)

with `E = Σ p < ehL+nA . Σ i < 1 . Σ u < i+p-nA·(p//nA) . 3·synthEps[…]` the synthesis error of
the bit-serial inverse QFT and `pL * N_L + pT * N_T + pI * N_I` the located logical error, two
separate terms.
`artifact_meets_printed_spec` proves the row, as parsed, for every located realisation of the
artifact (`LocatedGround`, `LocatedNoise.lean`) with at most `V` idle locations, under the
certified Clifford+T synthesis policy (`NoisyRow`):

* from every admitted input `ρ`, the machine's output `ρ'` has a state `σ` meeting `ensures` with
  `‖Tr_anc (ρ' − σ)‖₁ ≤ E + 2·L` (trace norm, after tracing out the ancillas and records);
* `ρ'` itself meets `Pr[ ehRecoverable(…) ] ≥ 1 − ehTail − 2^{−ehB} − E − L`: the outcome is
  recoverable by Ekerå's lattice step (`Recover.Recoverable`) except with probability at most the
  proved tail `ehTail`, the arithmetic error `2^{−ehB}`, and `E + L`.

It holds at every parameter point meeting the parsed `requires`, whenever the context's
`synthEps` table is at least the certified error of a request of each depth (`ctDepthEps`), its
`synthBits` and `tSynth` tables at least the policy's logical steps and magic states of each depth
(`ctDepthL`, `ctDepthT`), and the row is read at a fuel at which the program instantiates.  The
names `pL`, `pT`, `pI`, `N_L`, `N_T`, `N_I` are bound as the noise specification defines them
(`withLoc`): the rates, the program's two count expressions, and the idle bound `V`.

There is no trace-preservation hypothesis and no per-point check: the machine's run preserves
trace because the artifact passes the located checker `groundOKB` at every admitted, fitted point
(`artifact_checked`, from `groundOKB_of_admitted_with`).

The proof composes:
* `artifact_meets_spec_e2e`: the approximate contract of the source row for the ideal program;
* `program_budget`, `bitBound_ge_weight`: the synthesis error is at most the printed `E`;
* `located_lsum_printed`: a located realisation is within `2 · (pL * N_L + pT * N_T + pI * N_I)`
  of the ideal program on every observable, the counts at most the printed ones — the printed
  count functions checked against the gadgets by the kernel (`noise_tables`, `noise_program`);
* `artifact_checked`, `locatedGround_trace_eq`: every located realisation preserves trace;
* `locatedRow_ext`: the row, the other clauses unchanged by the added names (`noise_fresh`); an
  outcome probability moves by half the trace-norm bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctEps_le_depth ctDepthL ctDepthT)
open FormalRV.Audit.CainXu2026.ProgramProof (cxDefs cxTopReq)

qppm_tracenorm_def cxRow from "FormalRV/Audit/CainXu2026/CainXu2026.qppm" for "program"
qppm_noise_def cxNoise from "FormalRV/Audit/CainXu2026/CainXu2026.qppm"

/-! ## The printed row -/

/-- The printed synthesis budget: the bit-serial readout's over the `ehL + nA` exponent bits. -/
abbrev readBound : SExpr := bitBound (.add (.var "ehL") (.var "nA"))

/-- The artifact's row states the source row's clauses, text for text, and its outcome bound
relaxed by the synthesis budget, then by the located logical-error term. -/
theorem row_clauses :
    cxRow.requires = FormalRV.Audit.CainXu2026.CxTop.sTop.requires ∧ cxRow.assumes = FormalRV.Audit.CainXu2026.CxTop.sTop.assumes ∧
      cxRow.ensures = FormalRV.Audit.CainXu2026.CxTop.sTop.ensures ∧ cxRow.qWidth = FormalRV.Audit.CainXu2026.CxTop.sTop.qWidth ∧
      cxRow.outcomes = widen SpecText.programLterm (widen readBound FormalRV.Audit.CainXu2026.CxTop.sTop.outcomes) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- …against the source's `define` table. -/
theorem row_defs : cxRow_defs = FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs := rfl

/-- The printed trace-norm bound is the bit-serial readout's synthesis budget plus twice the
located logical-error term, and the row carries no other error suffix. -/
theorem row_bounds :
    cxRow_traceNormError = some (.add readBound (.mul (.lit 2) SpecText.programLterm)) ∧
      cxRow_outcomeError = none :=
  ⟨rfl, rfl⟩

/-- The source outcome: `Pr[ ehRecoverable(…) ] ≥ 1 - ehTail(…) - 1/2^ehB`. -/
theorem source_outcomes :
    FormalRV.Audit.CainXu2026.CxTop.sTop.outcomes = .prPred GidneyEkera2021.HoareReadoutEvent.eventRec .ge
      GidneyEkera2021.HoareReadoutEvent.recBound := rfl

/-! ## The synthesis requests of the artifact -/

/-- The library outside the readout requests no synthesis. -/
def quietGadgets : List String :=
  (cxArtifact.gadgets.map (·.name)).filter (fun n ↦ n != "cxIQFT" && n != "cxIQFTRead")

theorem quiet_lib : LibRotFree cxArtifact.gadgets quietGadgets = true := by
  qppm_kernel_rfl

/-- The program's symbolic request count: the readout's, under the call of `cxIQFT` over the
`ehL + nA` exponent bits. -/
theorem program_countE :
    (countOf cxArtifact.gadgets quietGadgets 64 cxArtifact.prog).map CountE.norm =
      some (.call
        ["wExp", "expWire", "nE", "nA", "bits", "gSep", "pieceLen", "wMul", "numWinMul",
          "anzBase", "addrZone"]
        [.var "wExp", .var "expWire", .add (.var "ehL") (.var "nA"), .var "nA", .var "bits",
          .var "gSep", .var "pieceLen", .var "wMul", .var "numWinMul", .var "ancZone",
          .var "addrZone"]
        bitLoopE) := by
  qppm_kernel_rfl

/-- **The instantiated artifact has `windowCount` synthesis requests**, at every parameter point
and fuel at which it instantiates. -/
theorem program_requests (aenv : ArrEnv) (f : Nat) (env : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    {Gp : List QParamPPMAST} (hinst : inst cxArtifact.gadgets aenv f env cxArtifact.prog = some Gp) :
    countAll Gp = windowCount (v "nA" + v "ehL") 1 (v "nA") := by
  rw [countAll_of_countOf quiet_lib hinst program_countE, CountE.eval]
  have e : ∀ s, s ≠ "dim" →
      (Option.map (fun x ↦ x.2) (List.find? (fun p ↦ p.1 == s) env)).getD 0 = v s :=
    fun s hs ↦ by simpa [nexpr_eval] using hargs s hs
  apply bitLoopE_eval
  all_goals simp [nexpr_eval, e "ehL" (by decide), e "nA" (by decide)]
  omega

/-- The program's symbolic budget, depth by depth: the readout's, under the call of `cxIQFT`
over the `ehL + nA` exponent bits. -/
theorem program_budgetR :
    (reqOf cxArtifact.gadgets quietGadgets 64 cxArtifact.prog).map ReqE.norm =
      some (.call
        ["wExp", "expWire", "nE", "nA", "bits", "gSep", "pieceLen", "wMul", "numWinMul",
          "anzBase", "addrZone"]
        [.var "wExp", .var "expWire", .add (.var "ehL") (.var "nA"), .var "nA", .var "bits",
          .var "gSep", .var "pieceLen", .var "wMul", .var "numWinMul", .var "ancZone",
          .var "addrZone"]
        bitLoopR) := by
  qppm_kernel_rfl

/-- **The instantiated artifact's certified synthesis budget, depth by depth**: at most
`windowWeight ctDepthEps` at one bit per window, at every parameter point and fuel at which it
instantiates. -/
theorem program_budget (aenv : ArrEnv) (f : Nat) (env : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    {Gp : List QParamPPMAST} (hinst : inst cxArtifact.gadgets aenv f env cxArtifact.prog = some Gp) :
    budget (ctEps aenv) Gp ≤ windowWeight ctDepthEps (v "nA" + v "ehL") 1 (v "nA") := by
  refine (budget_of_reqOf (ctEps aenv) quiet_lib ctDepthEps
    (fun q e he ↦ ctEps_le_depth aenv q e he) hinst program_budgetR).trans (le_of_eq ?_)
  rw [ReqE.eval]
  have e : ∀ s, s ≠ "dim" →
      (Option.map (fun x ↦ x.2) (List.find? (fun p ↦ p.1 == s) env)).getD 0 = v s :=
    fun s hs ↦ by simpa [nexpr_eval] using hargs s hs
  apply bitLoopR_eval
  all_goals simp [nexpr_eval, e "ehL" (by decide), e "nA" (by decide)]
  omega

/-! ## The outcome records are data -/

theorem event_width_new (F : Nat) (c : Ctx) :
    eventWidth FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c GidneyEkera2021.HoareReadoutEvent.eventRec =
      eventWidth GidneyEkera2021.ResourceProof.geDefs (F + 6) c
        GidneyEkera2021.HoareReadoutEvent.eventRec :=
  HoareReadoutEvent.event_width_same F c

/-- The success event reads records below the data bound. -/
theorem outcomes_on_data (F : Nat) (c : Ctx) (v : String → Nat) (D : Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hbase : c.recBase = v "ctrlWire" + 1)
    (htop : SProp'.holds cxDefs (F + 6) c cxTopReq.requires)
    (hdata : v "ctrlWire" + 1 + v "recSlots" ≤ D) :
    OutcomesOnData cxRow_defs (F + 6) c D FormalRV.Audit.CainXu2026.CxTop.sTop.outcomes := by
  have hg := HoareModExpInputLayout.topGeometry_of_top (F + 1) c v hv htop
  have hw := GidneyEkera2021.HoareReadoutEvent.eventWidth_valueRec (F + 1) c (v "wExp")
    (v "wMul") (v "W") (v "numMults") (v "numWinMul") (v "nA") (v "ehL") (hv "wExp")
    (hv "wMul") (hv "W") (hv "numMults") (hv "numWinMul") (hv "nA") (hv "ehL")
  have hw' : eventWidth GidneyEkera2021.ResourceProof.geDefs (F + 6) c
      GidneyEkera2021.HoareReadoutEvent.eventRec = _ := hw
  rw [source_outcomes]
  show c.recBase + eventWidth cxRow_defs (F + 6) c GidneyEkera2021.HoareReadoutEvent.eventRec ≤ D
  rw [row_defs, event_width_new, hw', hbase]
  have := hg.record_slots
  rw [HoareTerminalAdmission.chain_records_eq] at this
  omega

/-! ## The printed specification -/

/-- The context names the program's count expressions agree on: every name but `dim`. -/
def countS : List String := ["dim"]

/-- The tables the count expressions read. -/
def countA : List String := ["T", "Tbar"]

/-- **The printed rate declarations** are the ones the theorem assumes. -/
theorem noise_rates : cxNoise.rates = NoiseSurface.paperRates := by decide

/-- **The printed count functions are the gadgets'**: the kernel renders every gadget's counts
and compares them with the noise block's definitions. -/
theorem noise_tables :
    tableOKB .L cxArtifact.gadgets cxNoise.defs countS countA = true ∧
      tableOKB .T cxArtifact.gadgets cxNoise.defs countS countA = true := by
  constructor <;> qppm_kernel_rfl

/-- **The printed `N_L`, `N_T` are the program's counts.** -/
theorem noise_program :
    (renderLin .L cxArtifact.prog).map Lin.toExpr = .ok cxNoise.nL ∧
      (renderLin .T cxArtifact.prog).map Lin.toExpr = .ok cxNoise.nT ∧
      pOK countS countA cxArtifact.prog = true := by
  refine ⟨?_, ?_, ?_⟩ <;> qppm_kernel_rfl

/-- **The printed `N_I` is the idle bound `V`**, a free name of the noise specification. -/
theorem noise_idle : cxNoise.nI = .var "V" := rfl

open FormalRV.QParamSpec.QParamSpec.CtxCongr in
/-- The row's clauses and definitions read no name of the noise specification. -/
theorem noise_fresh :
    DefEnvFresh cxRow_defs locNames ∧
      FreshOff locNames (stateVarsOf FormalRV.Audit.CainXu2026.CxTop.sTop.assumes) ∧
      FreshOff locNames (stateVarsOf FormalRV.Audit.CainXu2026.CxTop.sTop.ensures) ∧
      FreshOff locNames (outcomesVarsOf FormalRV.Audit.CainXu2026.CxTop.sTop.outcomes) := by
  refine ⟨defEnvFresh_ofK ?_, stateFresh_ofK ?_, stateFresh_ofK ?_, outcomesFresh_ofK ?_⟩ <;>
    qppm_kernel_rfl

/-- The context the program's counts are read in agrees with the program's environment. -/
theorem count_agree (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ)) :
    AgreeOff countS countA env aenv c := by
  refine ⟨fun s hs ↦ ?_, fun nm hn j ↦ ?_⟩
  · have : s ≠ "dim" := by simpa [countS] using hs
    rw [hv s, hargs s this]
  · simp only [countA, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hn
    rcases hn with rfl | rfl
    · rw [hT, ← hTT]; rfl
    · rw [hB]; simp [nexpr_eval, hTB]

/-- **The artifact passes the located checker at every admitted, fitted point.**  From the
pins, the admission of the source program at every parameter point meeting the row's `requires`
(`Admission.main_admitted`) and the layout, with no per-point computation: the hypotheses are among
those of `artifact_meets_spec_e2e`.  With `locatedGround_trace_eq` it makes every located
realisation of the artifact trace preserving. -/
theorem artifact_checked
    (F : Nat) (env : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hreq : SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) c FormalRV.Audit.CainXu2026.CxTop.sTop.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrlWire" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim")
    (f F' sites r : Nat)
    (hfit : groundFit (ctPolicy aenv) cxArtifact.gadgets f F' aenv ab mb ma env
      cxArtifact.prog = some (sites, r)) (hsites : sites ≤ Bmax) (hrec : r ≤ Rmax) :
    groundOKB (ctPolicy aenv) cxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
      cxArtifact.prog = true := by
  -- the row's layout, by the audit's own decoders
  have htop : SProp'.holds cxDefs (F + 6) c cxTopReq.requires :=
    (FormalRV.Audit.CainXu2026.CxTop.top_req_iff (F + 6) c).mp hreq
  have htop5 : SProp'.holds cxDefs ((F + 1) + 5) c cxTopReq.requires := htop
  have htop3 : SProp'.holds cxDefs ((F + 3) + 3) c cxTopReq.requires := htop
  have hg := HoareModExpInputLayout.topGeometry_of_top (F + 1) c v hv htop5
  have hx := HoareIQFTAdmission.extra_conditions_of_top (F + 3) c v hv htop3
  have hwin := HoareArithmeticAdmission.windows_of_top (F + 1) c v hv htop5
  have hfitD := HoareArithmeticAdmission.fit_of_top (F + 1) c v hv htop5
  have hrun := run_of_top (F + 1) c v hv htop5
  have hq := HoareIQFTRequires.conditions_of_top (F + 5) c v hv htop
  -- admission, from the contracts
  have hQD : v "ctrlWire" + 1 ≤ D := by omega
  have hadm : ∀ R, dict cxSourceProgram = some R →
      AdmitL (AdmitCall cxSourceGadgets (SynthOK D aenv) D aenv (v "wExp" + v "wMul" + 12))
        (SynthOK D aenv) D aenv env 0 R := fun R hR ↦
    admit_of_contracts (Admission.libK (v "ctrlWire" + 1) D aenv hQD) _ env 0 R
      (Admission.main_admitted (v "ctrlWire" + 1) D aenv v env hargs hg hx.2.2.2.1 hwin.2 hfitD
        hrun hq.cover rfl hdata R hR)
  -- the pins and the checker
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp program_is_the_compilation
  have hgs := gadgets_are_the_compilation
  rw [compileGadgetsW_raw false .plainOpen] at hgs
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hgs
  have hlib : LibCompiledW false .plainOpen cxSourceGadgets L :=
    libCompiledW_raw false .plainOpen cxSourceGadgets L hL (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hfit' : groundFit (ctPolicy aenv) (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  have h := groundOKB_of_admitted_with false .plainOpen cxSourceGadgets L aenv (v "dim") D Bmax Rmax ab mb ma env
    cxSourceProgram T0 hlib hT0 hD hA hR hM _ hadm f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at h
  exact h

/-- The value of the printed `2 * L`. -/
theorem twice_value (de : DefEnv) (F : Nat) (c : Ctx) (x : SExpr) :
    (SExpr.evalF de F c (.mul (.lit 2) x)).re = 2 * (SExpr.evalF de F c x).re := by
  simp [SExpr.evalF]

/-- **`CainXu2026.qppm` meets its own printed `spec program:` row on a machine with
located logical errors**, as parsed from the file.

At every parameter point meeting the row's parsed `requires`, with the context's `synthEps` table
at least the certified error of a request of each depth (`ctDepthEps`), its `synthBits` and
`tSynth` tables at least the Clifford+T policy's steps of each depth (`ctDepthL`, `ctDepthT`), and
the row read at a fuel at which the program instantiates, whenever the artifact's footprint fits
the machine:

* the ideal program denotes a channel;
* for all rates `pL, pT, pI ≥ 0`, every idle bound `V` and every located realisation `N` of the
  program with at most `V` idle locations on a machine meeting the file's `noise` specification
  (`LocatedGround`), the row holds of `N` in the row's context with `pL`, `pT`, `pI`, the
  program's step counts `N_L`, `N_T` and `N_I = V` bound as the noise specification defines them:
  `ensures … within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)` and
  `outcomes Pr[ ehRecoverable(…) ] ≥ (1 - ehTail(…) - 1/2^ehB) - E - (pL * N_L + pT * N_T +
  pI * N_I)`, with `E` the synthesis budget.

No trace preservation is assumed of `N`: it follows from the model (`artifact_checked`). -/
theorem artifact_meets_printed_spec
    (F : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx) (v : String → Nat)
    (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hrecord : ∃ width, cxRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF cxRow_defs (F + 6) c width))
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds cxRow_defs (F + 6) c cxRow.requires)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst cxArtifact.gadgets aenv f₀ env cxArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : v "ctrlWire" + 1 + v "recSlots" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) cxArtifact.gadgets f F' aenv ab mb ma env
      cxArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) cxArtifact.gadgets f F' aenv ab mb ma env
      cxArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom (v "dim"),
      groundDenote (ctPolicy aenv) cxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        cxArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N : Square (v "dim") → Square (v "dim")),
      LocatedGround rs (ctPolicy aenv) cxArtifact.gadgets f F' aenv (v "dim") ab mb ma env
        cxArtifact.prog N V →
      NoisyRow cxRow cxRow_defs (F + 6)
        (withLoc c rs.pL rs.pT rs.pI (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nL)
          (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nT) (V : ℂ))
        (v "dim") D (pool ma mb (mb + r)) cxRow_traceNormError N := by
  obtain ⟨hreqs, hassm, hens, hwidth, hout⟩ := row_clauses
  rw [hreqs, row_defs] at hreq
  rw [hwidth, row_defs] at hrecord
  have hE := artifact_meets_spec_e2e F env venv aenv c v T tb hv hargs hrecord hTT hTB hT hB
    hreq
    D Bmax Rmax ab mb ma hdata hD hA hR hM
  refine ⟨hE.1, fun f F' sites r hfit hsites hrec ↦ ?_⟩
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ := hE.2 f F' sites r hfit hsites hrec
  have hok := artifact_checked F env aenv c v hv hargs hreq D Bmax Rmax ab mb ma hdata
    hD hA hR hM f F' sites r hfit hsites hrec
  refine ⟨⟨actual, hden⟩, fun rs hrs V N hN ↦ ?_⟩
  set cN := withLoc c rs.pL rs.pT rs.pI (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nL)
    (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nT) (V : ℂ) with hcN
  have hagree := withLoc_agree c rs.pL rs.pT rs.pI (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nL)
    (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nT) (V : ℂ)
  obtain ⟨lpL, lpT, lpI, lxL, lxT, lxI⟩ := withLoc_lookups c rs.pL rs.pT rs.pI
    (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nL) (SExpr.evalF cxNoise.defs (F + 6) c cxNoise.nT)
    (V : ℂ)
  obtain ⟨hde, hfa, hfe, hfo⟩ := noise_fresh
  -- the synthesis error is at most the printed `E`, read in the noisy context
  have hvN : ∀ s, s ∉ locNames → cN.lookupVar s = (v s : ℂ) := fun s hs ↦
    (hagree.vars s hs).trans (hv s)
  have hbudget := program_budget aenv f env v hargs hinst
  have hnE : toN (SExpr.evalF cxRow_defs (F + 6) cN (.add (.var "ehL") (.var "nA"))) =
      v "nA" + v "ehL" := by
    rw [evalF_add_nat _ _ _ _ _ (v "ehL") (v "nA") (by rw [evalF_var_any, hvN "ehL" (by decide)])
      (by rw [evalF_var_any, hvN "nA" (by decide)]), FormalRV.QParamSpec.BasisRail.toN_cast,
      Nat.add_comm]
  have hbound := bitBound_ge_weight cxRow_defs (F + 6) cN _ (v "nA" + v "ehL") (v "nA")
    ctDepthEps hnE (hvN "nA" (by decide)) hsyn
  have hle : ε ≤ (SExpr.evalF cxRow_defs (F + 6) cN readBound).re :=
    hε.trans (hbudget.trans hbound)
  -- the located error is at most twice the printed term
  obtain ⟨f₀, G₀, hf₀, hfe₀⟩ := hfuel
  obtain ⟨tL, tT⟩ := noise_tables
  obtain ⟨pL', pT', hpOK⟩ := noise_program
  cases hrL : renderLin .L cxArtifact.prog with
  | error e => rw [hrL] at pL'; cases pL'
  | ok lL =>
  cases hrT : renderLin .T cxArtifact.prog with
  | error e => rw [hrT] at pT'; cases pT'
  | ok lT =>
  rw [hrL] at pL'; rw [hrT] at pT'
  simp only [Except.map, Except.ok.injEq] at pL' pT'
  have hc := count_agree env aenv c v T tb hv hargs hTT hTB hT hB
  obtain ⟨cNch, -, hclose⟩ := located_lsum_printed hrs hden hN (tableOK_of tL) (tableOK_of tT)
    hrL hrT hpOK hc hwL hwT (F + 6) f₀ G₀ hf₀ hfe₀ cxRow_defs (F + 6) cN _ _ _ lpL lpT lpI lxL lxT
    lxI (by rw [pL']) (by rw [pT']) (by simp)
  -- the record base, the outcome window, and the row
  have hbase : c.recBase = v "ctrlWire" + 1 := by
    obtain ⟨width, hw, hc⟩ := hrecord
    rw [show FormalRV.Audit.CainXu2026.CxTop.sTop.qWidth = some (.add (.var "ctrlWire") (.lit 1)) from rfl,
      Option.some.injEq] at hw
    subst hw
    rw [hc, evalF_add_nat _ _ _ _ _ (v "ctrlWire") 1 (by rw [evalF_var_any, hv])
      (by rw [evalF_lit_any]), FormalRV.QParamSpec.BasisRail.toN_cast]
  have htop := (FormalRV.Audit.CainXu2026.CxTop.top_req_iff (F + 6) c).mp hreq
  have hd := outcomes_on_data F c v D hv hbase htop hdata
  have hdN := (outcomesOnData_congr cxRow_defs locNames hde (F + 6) cN c hagree D _ hfo).mpr hd
  have hne : NoNe FormalRV.Audit.CainXu2026.CxTop.sTop.outcomes := by rw [source_outcomes]; exact fun h ↦ nomatch h
  have hEt : ε + 2 * (SExpr.evalF cxRow_defs (F + 6) cN SpecText.programLterm).re ≤
      boundValue cxRow_defs (F + 6) cN cxRow_traceNormError := by
    rw [row_bounds.1]
    have h2 := twice_value cxRow_defs (F + 6) cN SpecText.programLterm
    simp only [boundValue, SExpr.evalF, Complex.add_re] at h2 ⊢
    linarith
  exact locatedRow_ext locNames hde hagree hfa hfe hfo happ cNch hclose
    (fun ρ _ _ _ ↦ locatedGround_trace_eq hrs hN hok ρ) (by omega) hassm hens hout hne hdN hEt
    hle le_rfl

/-- What the printed row says of the success probability: on every admitted input, the outcome is
recoverable (`ehRecoverable(…)`) with probability at least the printed bound minus `E` and `L`,
`E` the synthesis budget and `L` the located logical-error term `pL * N_L + pT * N_T + pI * N_I`. -/
theorem success_probability {dim D : Nat} {pool' : List Nat} {c : Ctx} {F : Nat}
    {N : Square dim → Square dim}
    (h : NoisyRow cxRow cxRow_defs (F + 6) c dim D pool' cxRow_traceNormError N)
    (ρ : DensityMat dim) (hv : ValidState ρ)
    (ha : StateAssertionHolds cxRow_defs (F + 6) c dim cxRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn dim pool' ρ) :
    (SExpr.evalF cxRow_defs (F + 6) c GidneyEkera2021.HoareReadoutEvent.recBound).re -
        (SExpr.evalF cxRow_defs (F + 6) c readBound).re -
        (SExpr.evalF cxRow_defs (F + 6) c SpecText.programLterm).re ≤
      (eventProb cxRow_defs (F + 6) c dim (N ρ) GidneyEkera2021.HoareReadoutEvent.eventRec).re :=
    by
  have h2 := (h.2.2 ρ hv ha hcl).2
  rw [row_clauses.2.2.2.2, source_outcomes] at h2
  simpa [widen, widenCmp, outcomesHolds, CmpOp.relR, SExpr.evalF] using h2

#verify_clean row_clauses
#verify_clean row_bounds
#verify_clean noise_rates
#verify_clean noise_idle
#verify_clean noise_fresh
#verify_clean artifact_checked
#verify_clean quiet_lib
#verify_clean program_countE
#verify_clean program_requests
#verify_clean program_budget
#verify_clean outcomes_on_data
#verify_clean noise_tables
#verify_clean noise_program
#verify_clean artifact_meets_printed_spec
/-- **The printed success bound, evaluated**: the outcome is recoverable by Ekerå's lattice step
with probability at least `1 − ehTail(ℓ, m, A, r₀) − 2^{−B} − E − L`, the names `ehM, ehL, ehA,
ehR0, ehB` read in the row's context. -/
theorem success_probability_value {dim D : Nat} {pool' : List Nat} {c : Ctx} {F : Nat}
    {N : Square dim → Square dim}
    (h : NoisyRow cxRow cxRow_defs (F + 6) c dim D pool' cxRow_traceNormError N)
    (ρ : DensityMat dim) (hv : ValidState ρ)
    (ha : StateAssertionHolds cxRow_defs (F + 6) c dim cxRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn dim pool' ρ) (m ℓ A r B : Nat) (h5 : 5 ≤ ℓ + m)
    (hM : c.lookupVar "ehM" = (m : ℂ)) (hL : c.lookupVar "ehL" = (ℓ : ℂ))
    (hA : c.lookupVar "ehA" = (A : ℂ)) (hR : c.lookupVar "ehR0" = (r : ℂ))
    (hB : c.lookupVar "ehB" = (B : ℂ)) :
    1 - FormalRV.Shor.EkeraHastad.Recover.ehTail ℓ m A r - 1 / 2 ^ B -
        (SExpr.evalF cxRow_defs (F + 6) c readBound).re -
        (SExpr.evalF cxRow_defs (F + 6) c SpecText.programLterm).re ≤
      (eventProb cxRow_defs (F + 6) c dim (N ρ) GidneyEkera2021.HoareReadoutEvent.eventRec).re := by
  have h1 := success_probability h ρ hv ha hcl
  have hdefs : cxRow_defs = cxDefs := rfl
  rw [hdefs] at h1 ⊢
  rw [HoareReadoutEvent.recBound_value (F + 5) c m ℓ A r B h5 hM hL hA hR hB] at h1
  exact h1

#verify_clean success_probability
#verify_clean success_probability_value

end FormalRV.Audit.CainXu2026.Compilation
