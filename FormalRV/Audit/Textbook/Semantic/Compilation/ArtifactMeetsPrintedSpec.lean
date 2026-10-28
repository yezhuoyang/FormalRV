import FormalRV.QParamSpecPPM.Surface.TraceNormSurface
import FormalRV.QParamSpecPPM.Surface.NoiseSurface
import FormalRV.Descent.Passes.CliffordT.CliffordTDepth
import FormalRV.Descent.Passes.Noise.LocatedAdmit
import FormalRV.Descent.Passes.Ground.GroundSpec
import FormalRV.Audit.Textbook.Semantic.Compilation.SourceRow
import FormalRV.Audit.Textbook.Semantic.Compilation.SynthesisBudget

/-!
# `Textbook.qppm` meets its own printed `spec program:` row on a machine with located logical errors

`artifact_meets_spec_e2e` and, on it, `artifact_meets_printed_spec` compose, for textbook Shor:

* the pins: the artifact is the pass chain's compilation of the control-eliminated unit
  (`vanilla_compiled`, from `ArtifactIsTheCompilation`);
* the pass chain's endpoint under the certified Clifford+T policy (`ground_endpoint_ct`), with
  admission at every parameter point from the gadget contracts (`Admission.elaborated_admitted`);
* the source row as a contract of the control-eliminated program (`elaborated_semantic`), which
  goes back to `Shor.prog` as written through control elimination's soundness;
* the synthesis budget against the printed `E` (`program_budget`, `qftBound_ge_weight`);
* the located logical error against the printed `L = pL·N_L + pT·N_T + pI·N_I`
  (`located_lsum_printed`), with the count functions pinned to the artifact (`PrintedRow`).

The row is stated at an `r = j` where the row's own guard `BasicSetting(a, r, N, m, bits)` holds
(`j` is the order of `a`), as its `outcomes` column is; when no `r < N` meets the guard nothing is
claimed.  The remaining hypotheses are the row's `requires` there, the context (it binds the
program's parameters and `dim`, its record base is the row's own `q:` width `rec + m`, its
synthesis tables bound the certified values, its fuel covers `rev(bits, 1)`, the order-finding
post-processing and the program's instantiation) and the machine's layout (the data
`rec + 2·m`, then the ancilla sites and records of the stage's footprint, below `dim`).  No
hypothesis on `N` is added to the row's.

What the theorem does not cover: the row's `resource` line, the gadget rows (their text is the
source's transported, `SpecText.lean`), and the stages below this one.  The hypotheses shared
with the run without logical error are met at the unit's witness point
(`ideal_run_at_witness`, `IdealRun.lean`); the located theorem itself is not instantiated.
-/

open FormalRV.QParamSpec.CorpusShorRow.ReqDecode (sh_outcomes_pin)

open FormalRV.Audit.ShorSucceedsWithBoundedProbability (vanillaShorBound)

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps ctDepthL ctDepthT
  ground_endpoint_ct)
open FormalRV.Descent.Passes.P2b
open FormalRV.QParamSpec.CorpusShor FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes (shPred_width)
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.Audit.Vanilla.CtrlDescend (shSlots shAnc)
open FormalRV.Examples.Shor.Compilation (sourceGadgets sourceProgram elaborated ctrlElim_accepts
  gadgets_ok shift_free)
open FormalRV.Audit.Vanilla.Compilation.Admission (elaborated_admitted four_le_exponent)

/-- **The artifact's compiled library and body**: printed forms of a library compiled from
the control-eliminated gadgets and of the compilation of the control-eliminated program. -/
theorem vanilla_compiled :
    ∃ (L : PPMGadgetEnv) (T : QParamPPMAST),
      vaArtifact.gadgets = printedLib L ∧ vaArtifact.prog = printed T ∧
        LibCompiled elaborated.1 L ∧ compileK elaborated.2 = some T := by
  have hc : compileWithCtrl shSlots shAnc (sourceGadgets, sourceProgram) =
      some (vaArtifact.gadgets, vaArtifact.prog) := by
    have h := artifact_is_the_compilation
    rwa [source_is_shor.1, source_is_shor.2] at h
  obtain ⟨u', hu, hG, hT⟩ := compileWithCtrl_spec hc
  have hu' : u' = elaborated := by
    have h1 := (ctrlElim_iff shSlots shAnc _ _).2 hu
    rw [ctrlElim_accepts] at h1
    exact (Option.some.inj h1).symm
  subst hu'
  rw [compileGadgets_raw] at hG
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hG
  obtain ⟨T, hT', hTp⟩ := Option.map_eq_some_iff.mp hT
  exact ⟨L, T, hLp.symm, hTp.symm,
    libCompiled_raw _ L hL (fun d hd ↦ List.all_eq_true.mp shift_free.2 d hd), hT'⟩

/-- The artifact's row declares the quantum width `m + rec` (the source's `rec + m`, as the stage
prints it): the record base. -/
theorem row_width : vaRow.qWidth = some (.add (.var "m") (.var "rec")) := rfl

/-- The row's reading of the program's parameters, from a context that binds them. -/
theorem grounding_of_lookups (de : DefEnv) (F : Nat) (c : Ctx) (dim m bits N aa ainv rec : Nat)
    (hv : ∀ name, name ≠ "dim" →
      c.lookupVar name = (((GExpr.var name).eval (shorEnv m bits N aa ainv rec) [] : Nat) : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) :
    ShorGrounding de F c m bits N aa ainv rec dim := by
  have hm : c.lookupVar "m" = (m : ℂ) := hv "m" (by decide)
  have hb : c.lookupVar "bits" = (bits : ℂ) := hv "bits" (by decide)
  have hN : c.lookupVar "N" = (N : ℂ) := hv "N" (by decide)
  have ha : c.lookupVar "a" = (aa : ℂ) := hv "a" (by decide)
  have hai : c.lookupVar "ainv" = (ainv : ℂ) := hv "ainv" (by decide)
  have hr : c.lookupVar "rec" = (rec : ℂ) := hv "rec" (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intros <;>
    simp [evalF_var_any, lookupVar_withVar, hm, hb, hN, ha, hai, hr, hd]

/-- The context the program's counts are read in agrees with the program's environment. -/
theorem count_agree (c : Ctx) (m bits N aa ainv rec : Nat)
    (hv : ∀ name, name ≠ "dim" →
      c.lookupVar name = (((GExpr.var name).eval (shorEnv m bits N aa ainv rec) [] : Nat) : ℂ)) :
    AgreeOff countS countA (shorEnv m bits N aa ainv rec) [] c := by
  refine ⟨fun s hs ↦ ?_, fun nm hn j ↦ ?_⟩
  · have : s ≠ "dim" := by simpa [countS] using hs
    exact hv s this
  · simp [countA] at hn

/-- The success event reads the `m` records, below the data bound. -/
theorem outcomes_on_data (Fs : Nat) (c : Ctx) (m rec D : Nat)
    (hm : SExpr.evalF shDefs Fs c (SExpr.var "m") = (m : ℂ)) (hrb : c.recBase = rec + m)
    (hD : rec + m + m ≤ D) : OutcomesOnData vaRow_defs Fs c D shShorReq.outcomes := by
  rw [sh_outcomes_pin]
  show c.recBase + eventWidth vaRow_defs Fs c shPred ≤ D
  rw [row_defs, shPred_width shDefs Fs c m hm, hrb]
  exact hD

/-- **What the row gives at the order**: the reading of the parameters, the record base, the
source row's `requires` and guard, the guard's bounds on `a` and on `2^m`, four exponent qubits,
and the two layout bounds of the consequent. -/
theorem row_facts (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (hv : ∀ name, name ≠ "dim" →
      c.lookupVar name = (((GExpr.var name).eval (shorEnv m bits N aa ainv rec) [] : Nat) : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hrecord : ∃ width, vaRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF vaRow_defs Fs c width))
    (j : Nat) (hj : j < N)
    (hreq : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires)
    (hg : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires.guard) :
    ShorGrounding shDefs Fs c m bits N aa ainv rec dim ∧ c.recBase = rec + m ∧
      SProp'.holds shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) shShorReq.requires ∧
      SProp'.holds shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) shAnt ∧
      (0 < aa ∧ aa < N) ∧ (N ^ 2 < 2 ^ m ∧ 2 ^ m ≤ 2 * N ^ 2) ∧
      4 ≤ m ∧ m + 4 * bits + 3 ≤ rec ∧ rec + m + m ≤ dim := by
  obtain ⟨-, hreqs, -, -, -⟩ := row_clauses
  have hrb : c.recBase = rec + m := by
    obtain ⟨width, hw, hcb⟩ := hrecord
    rw [row_width, Option.some.injEq] at hw
    subst hw
    rw [hcb, evalF_add_nat _ _ _ _ _ m rec (by rw [evalF_var_any]; exact hv "m" (by decide))
      (by rw [evalF_var_any]; exact hv "rec" (by decide)), FormalRV.QParamSpec.BasisRail.toN_cast,
      Nat.add_comm]
  rw [hreqs, row_defs] at hreq
  rw [hreqs, shor_guard_is_shAnt, row_defs] at hg
  have G := grounding_of_lookups shDefs Fs c dim m bits N aa ainv rec hv hd
  have hN0 : 0 < N := by omega
  have hbasic := shAnt_decode shDefs Fs c m bits N aa ainv rec dim j G hN0 hg
  have hcons : SProp'.holds shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) shCons := by
    have h := hreq
    rw [shor_requires_split] at h
    exact h hg
  obtain ⟨-, -, -, -, hrec, hdim, hane⟩ :=
    shCons_decode shDefs Fs c m bits N aa ainv rec dim G hN0 _ hcons
  exact ⟨G, hrb, hreq, hg, hbasic.1, hbasic.2.2.1,
    four_le_exponent hbasic.1.1 hbasic.1.2 hane hbasic.2.2.1.1, hrec, hdim⟩

/-- **`Textbook.qppm` meets the source row, end to end**, on a machine without logical
errors: at every parameter point where `j` is the order and the row's `requires` holds, whenever
the artifact's footprint fits, its ideal channel is trace preserving, passes the located checker,
and meets the row's contract within its certified synthesis budget. -/
theorem artifact_meets_spec_e2e
    (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (hv : ∀ name, name ≠ "dim" →
      c.lookupVar name = (((GExpr.var name).eval (shorEnv m bits N aa ainv rec) [] : Nat) : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hrecord : ∃ width, vaRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF vaRow_defs Fs c width))
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (j : Nat) (hj : j < N)
    (hreq : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires)
    (hg : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires.guard)
    (Bmax Rmax ab mb ma : Nat)
    (hD : rec + m + m ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) :
    (∃ f F' sites r, groundFit (ctPolicy []) vaArtifact.gadgets f F' [] ab mb ma
      (shorEnv m bits N aa ainv rec) vaArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy []) vaArtifact.gadgets f F' [] ab mb ma
      (shorEnv m bits N aa ainv rec) vaArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom dim) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy []) vaArtifact.gadgets f F' [] dim ab mb ma
        (shorEnv m bits N aa ainv rec) vaArtifact.prog = some actual ∧
      inst vaArtifact.gadgets [] f (shorEnv m bits N aa ainv rec) vaArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps []) Gp ∧
      (∀ ρ : Square dim, (c_eval actual ρ).trace = ρ.trace) ∧
      groundOKB (ctPolicy []) vaArtifact.gadgets f F' [] dim ab mb ma
        (shorEnv m bits N aa ainv rec) vaArtifact.prog = true ∧
      ApproxSemanticAt shShorReq shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (rec + m + m)
        (pool ma mb (mb + r)) ε actual := by
  obtain ⟨G, hrb, hreq', hg', -, -, h4, hrec, -⟩ :=
    row_facts Fs dim m bits N aa ainv rec c hv hd hrecord j hj hreq hg
  -- the compiled artifact, admission and the endpoint
  obtain ⟨L, T, hG, hP, hlib, hT⟩ := vanilla_compiled
  have hadm := elaborated_admitted (rec + m + m) [] (shorEnv m bits N aa ainv rec) m bits rec
    rfl rfl rfl (by omega) le_rfl
  have hE := ground_endpoint_ct elaborated.1 L [] dim (rec + m + m) Bmax Rmax ab mb ma
    (shorEnv m bits N aa ainv rec) elaborated.2 T (gadgetsOK_of_b gadgets_ok) hlib hT shift_free.1
    hD hA hR hM 9 hadm
  have hsrc : ∀ Cs : BaseCom dim,
      GAt elaborated.1 [] dim (shorEnv m bits N aa ainv rec) 0 elaborated.2 Cs →
      SemanticAt shShorReq shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim Cs := fun Cs hCs ↦
    elaborated_semantic Fs dim m bits N aa ainv rec c G hrb hFb hFm j hj hreq' hg' Cs hCs
  refine ⟨?_, fun f F' sites r hfit hsites hrec' ↦ ?_⟩
  · obtain ⟨f, F', sites, r, h⟩ := hE.1
    rw [← hG, ← hP] at h
    exact ⟨f, F', sites, r, h⟩
  have hfit' : groundFit (ctPolicy []) (printedLib L) f F' [] ab mb ma
      (shorEnv m bits N aa ainv rec) (printed T) = some (sites, r) := by
    rw [← hG, ← hP]; exact hfit
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    endpoint_spec hE hsrc f F' sites r hfit' hsites hrec'
  obtain ⟨hok, actual', hden', -, htr⟩ := located_ideal_of_admitted (rs := ⟨0, 0, 0⟩)
    ⟨le_rfl, le_rfl, le_rfl⟩ elaborated.1 L [] dim (rec + m + m) Bmax Rmax ab mb ma
    (shorEnv m bits N aa ainv rec) elaborated.2 T (gadgetsOK_of_b gadgets_ok) hlib hT shift_free.1
    hD hA hR hM 9 hadm f F' sites r hfit' hsites hrec'
  have hEq : actual' = actual := Option.some.inj (hden'.symm.trans hden)
  subst hEq
  rw [← hG, ← hP] at hden hinst hok
  exact ⟨actual', ε, Gp, hden, hinst, hε, htr, hok, happ⟩

/-- **`Textbook.qppm` meets its own printed `spec program:` row on a machine with located
logical errors**, as parsed from the file.

At every parameter point where `j` is the order of `a` (the row's guard) and the row's parsed
`requires` holds, with the context's `synthEps` table at least the certified error of a request of
each depth (`ctDepthEps`), its `synthBits` and `tSynth` tables at least the Clifford+T policy's
steps of each depth, and the row read at a fuel at which the program instantiates, whenever the
artifact's footprint fits the machine:

* the ideal program denotes a channel;
* for all rates `pL, pT, pI ≥ 0`, every idle bound `V` and every located realisation `N'` of the
  program with at most `V` idle locations (`LocatedGround`), the row holds of `N'` in the row's
  context with `pL`, `pT`, `pI`, the program's step counts `N_L`, `N_T` and `N_I = V` bound as
  the noise specification defines them:
  `ensures … within ||Tr_anc(.)||_1 <= E + 2 * (pL * N_L + pT * N_T + pI * N_I)` and
  `outcomes Pr[ rFound(…) ] ≥ 4 / (pi^2 * K(N)) - E - (pL * N_L + pT * N_T + pI * N_I)`, with
  `E = Σ i < m . Σ s < i . 3·synthEps[i - s + 2]`.

No trace preservation is assumed of `N'`: it follows from the model. -/
theorem artifact_meets_printed_spec
    (Fs dim m bits N aa ainv rec : Nat) (c : Ctx)
    (hv : ∀ name, name ≠ "dim" →
      c.lookupVar name = (((GExpr.var name).eval (shorEnv m bits N aa ainv rec) [] : Nat) : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hrecord : ∃ width, vaRow.qWidth = some width ∧
      c.recBase = toN (SExpr.evalF vaRow_defs Fs c width))
    (hFb : bits + 2 ≤ Fs) (hFm : 2 * m + 7 ≤ Fs)
    (j : Nat) (hj : j < N)
    (hreq : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires)
    (hg : SProp'.holds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) vaRow.requires.guard)
    (hsyn : ∀ k, ctDepthEps k ≤ (c.lookupArr "synthEps" k).re)
    (hwL : ∀ d, (ctDepthL d : ℝ) ≤ (c.lookupArr "synthBits" d).re)
    (hwT : ∀ d, (ctDepthT d : ℝ) ≤ (c.lookupArr "tSynth" d).re)
    (hfuel : ∃ f₀ G₀, inst vaArtifact.gadgets [] f₀ (shorEnv m bits N aa ainv rec)
      vaArtifact.prog = some G₀ ∧ f₀ ≤ Fs)
    (Bmax Rmax ab mb ma : Nat)
    (hD : rec + m + m ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) :
    (∃ f F' sites r, groundFit (ctPolicy []) vaArtifact.gadgets f F' [] ab mb ma
      (shorEnv m bits N aa ainv rec) vaArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy []) vaArtifact.gadgets f F' [] ab mb ma
      (shorEnv m bits N aa ainv rec) vaArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    (∃ actual : BaseCom dim,
      groundDenote (ctPolicy []) vaArtifact.gadgets f F' [] dim ab mb ma
        (shorEnv m bits N aa ainv rec) vaArtifact.prog = some actual) ∧
    ∀ (rs : LocRates), rs.Nonneg → ∀ (V : Nat) (N' : Square dim → Square dim),
      LocatedGround rs (ctPolicy []) vaArtifact.gadgets f F' [] dim ab mb ma
        (shorEnv m bits N aa ainv rec) vaArtifact.prog N' V →
      NoisyRow vaRow vaRow_defs Fs
        (withLoc (c.withVar "r" ((j : Nat) : ℂ)) rs.pL rs.pT rs.pI
          (SExpr.evalF vaNoise.defs Fs c vaNoise.nL) (SExpr.evalF vaNoise.defs Fs c vaNoise.nT)
          (V : ℂ))
        dim (rec + m + m) (pool ma mb (mb + r)) vaRow_traceNormError N' := by
  obtain ⟨-, -, hassm, hens, hout⟩ := row_clauses
  obtain ⟨G, hrb, -, -, -, -, -, -, -⟩ :=
    row_facts Fs dim m bits N aa ainv rec c hv hd hrecord j hj hreq hg
  have hE := artifact_meets_spec_e2e Fs dim m bits N aa ainv rec c hv hd hrecord hFb hFm j hj
    hreq hg Bmax Rmax ab mb ma hD hA hR hM
  refine ⟨hE.1, fun f F' sites r hfit hsites hrec' ↦ ?_⟩
  obtain ⟨actual, ε, Gp, hden, hinst, hε, -, hok, happ⟩ := hE.2 f F' sites r hfit hsites hrec'
  refine ⟨⟨actual, hden⟩, fun rs hrs V N' hN ↦ ?_⟩
  have happ' : ApproxSemanticAt shShorReq vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim
      (rec + m + m) (pool ma mb (mb + r)) ε actual := happ
  set c1 := c.withVar "r" ((j : Nat) : ℂ) with hc1
  set cN := withLoc c1 rs.pL rs.pT rs.pI (SExpr.evalF vaNoise.defs Fs c vaNoise.nL)
    (SExpr.evalF vaNoise.defs Fs c vaNoise.nT) (V : ℂ) with hcN
  have hagree := withLoc_agree c1 rs.pL rs.pT rs.pI (SExpr.evalF vaNoise.defs Fs c vaNoise.nL)
    (SExpr.evalF vaNoise.defs Fs c vaNoise.nT) (V : ℂ)
  obtain ⟨lpL, lpT, lpI, lxL, lxT, lxI⟩ := withLoc_lookups c1 rs.pL rs.pT rs.pI
    (SExpr.evalF vaNoise.defs Fs c vaNoise.nL) (SExpr.evalF vaNoise.defs Fs c vaNoise.nT) (V : ℂ)
  obtain ⟨hde, hfa, hfe, hfo⟩ := noise_fresh
  -- the synthesis error is at most the printed `E`, read in the noisy context
  have hmN : cN.lookupVar "m" = (m : ℂ) := by
    rw [hagree.vars "m" (by decide), hc1, lookupVar_withVar, if_neg (by decide)]
    exact hv "m" (by decide)
  have hbudget := program_budget [] f (shorEnv m bits N aa ainv rec) m rfl hinst
  have hbound := qftBound_ge_weight vaRow_defs Fs cN m ctDepthEps hmN hsyn
  have hle : ε ≤ (SExpr.evalF vaRow_defs Fs cN qftBound).re := hε.trans (hbudget.trans hbound)
  -- the located error is at most twice the printed term
  obtain ⟨f₀, G₀, hf₀, hfe₀⟩ := hfuel
  obtain ⟨tL, tT⟩ := noise_tables
  obtain ⟨pL', pT', hpOK⟩ := noise_program
  cases hrL : renderLin .L vaArtifact.prog with
  | error e => rw [hrL] at pL'; cases pL'
  | ok lL =>
  cases hrT : renderLin .T vaArtifact.prog with
  | error e => rw [hrT] at pT'; cases pT'
  | ok lT =>
  rw [hrL] at pL'; rw [hrT] at pT'
  simp only [Except.map, Except.ok.injEq] at pL' pT'
  have hc := count_agree c m bits N aa ainv rec hv
  obtain ⟨cNch, -, hclose⟩ := located_lsum_printed hrs hden hN (tableOK_of tL) (tableOK_of tT)
    hrL hrT hpOK hc hwL hwT Fs f₀ G₀ hf₀ hfe₀ vaRow_defs Fs cN _ _ _ lpL lpT lpI lxL lxT
    lxI (by rw [pL']) (by rw [pT']) (by simp)
  -- the outcome window, and the row
  have hd' := outcomes_on_data Fs c1 m rec (rec + m + m) (G.gm _)
    (by rw [hc1, withVar_recBase, hrb]) le_rfl
  have hdN := (outcomesOnData_congr vaRow_defs locNames hde Fs cN c1 hagree (rec + m + m) _
    hfo).mpr hd'
  have hne : NoNe shShorReq.outcomes := by rw [sh_outcomes_pin]; exact fun h ↦ nomatch h
  have hEt : ε + 2 * (SExpr.evalF vaRow_defs Fs cN SpecText.programLterm).re ≤
      boundValue vaRow_defs Fs cN vaRow_traceNormError := by
    rw [row_bounds.1]
    have h2 : (SExpr.evalF vaRow_defs Fs cN (.mul (.lit 2) SpecText.programLterm)).re =
        2 * (SExpr.evalF vaRow_defs Fs cN SpecText.programLterm).re := by simp [SExpr.evalF]
    simp only [boundValue, SExpr.evalF, Complex.add_re] at h2 ⊢
    linarith
  exact locatedRow_ext locNames hde hagree hfa hfe hfo happ' cNch hclose
    (fun ρ _ _ _ ↦ locatedGround_trace_eq hrs hN hok ρ) (by omega) hassm hens hout hne hdN hEt
    hle le_rfl

/-- What the printed row says of the success probability: on every valid input meeting the
`assumes`, a located run finds the order with probability at least the printed bound minus `E` and
`L`, `E` the printed synthesis budget and `L` the located logical-error term
`pL * N_L + pT * N_T + pI * N_I`. -/
theorem success_probability {dim D : Nat} {pool' : List Nat} {c : Ctx} {F : Nat}
    {N' : Square dim → Square dim}
    (h : NoisyRow vaRow vaRow_defs F c dim D pool' vaRow_traceNormError N')
    (ρ : DensityMat dim) (hv : ValidState ρ)
    (ha : StateAssertionHolds vaRow_defs F c dim vaRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn dim pool' ρ) :
    (SExpr.evalF vaRow_defs F c vanillaShorBound).re - (SExpr.evalF vaRow_defs F c qftBound).re -
        (SExpr.evalF vaRow_defs F c SpecText.programLterm).re ≤
      (eventProb vaRow_defs F c dim (N' ρ) shPred).re := by
  have h2 := (h.2.2 ρ hv ha hcl).2
  rw [row_clauses.2.2.2.2, sh_outcomes_pin] at h2
  simpa [widen, widenCmp, outcomesHolds, CmpOp.relR, SExpr.evalF] using h2

/-- **The printed success bound, evaluated**: a located run finds the order with probability
at least `4 / (π² · K(N)) − E − L`, `K(N)` the largest `k` with `k! ≤ N`.  This is the
hypothesis `hrow` of the shot count (`Resource/Logical/ErrorBudget/Shots.lean`). -/
theorem success_probability_value {dim D : Nat} {pool' : List Nat} {c : Ctx} {F : Nat}
    {N' : Square dim → Square dim} (N : Nat)
    (hN : SExpr.evalF vaRow_defs F c (SExpr.var "N") = (N : ℂ))
    (h : NoisyRow vaRow vaRow_defs F c dim D pool' vaRow_traceNormError N')
    (ρ : DensityMat dim) (hv : ValidState ρ)
    (ha : StateAssertionHolds vaRow_defs F c dim vaRow.assumes ρ)
    (hcl : FormalRV.QParamSpecPPM.Junk.CleanOn dim pool' ρ) :
    4 / (Real.pi ^ 2 * (FormalRV.SQIRPort.invFact N : ℝ)) -
        (SExpr.evalF vaRow_defs F c qftBound).re - (SExpr.evalF vaRow_defs F c SpecText.programLterm).re ≤
      (eventProb vaRow_defs F c dim (N' ρ) shPred).re := by
  have h1 := success_probability h ρ hv ha hcl
  rwa [FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.shBound_re vaRow_defs F c N hN] at h1

#verify_clean vanilla_compiled
#verify_clean row_facts
#verify_clean artifact_meets_spec_e2e
#verify_clean success_probability
#verify_clean success_probability_value
#verify_clean artifact_meets_printed_spec

end FormalRV.Audit.Vanilla.Compilation
