import FormalRV.Audit.Textbook.Semantic.Compilation.ArtifactMeetsPrintedSpec

/-!
# One run of `Textbook.qppm` on a machine without logical errors

`ideal_run_success`: at every parameter point where `j` is the order of `a` and the row's
`requires` holds, whenever the stage's footprint fits the machine, the stage's own channel (its
denotation under the certified Clifford+T policy) finds the order, on every valid input meeting
the `assumes`, with probability at least

    4 / (π² · K(N)) − rowApproxError m,

and at most `1`.  The second term is the row's approximation error
(`Resource/Logical/ErrorBudget/ApproxError.lean`), a number: it is the certified budget of the
synthesised rotations, so no `synthEps` table enters, unlike the printed `E` of
`artifact_meets_printed_spec`.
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
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthEps)
open FormalRV.QParamSpec.CorpusShor FormalRV.QParamSpec.CorpusShorRow
open FormalRV.QParamSpec.CorpusShorRow.ReqDecode
open FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes (shPred_width shBound_re)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (c_eval_psd_preserving)
open FormalRV.Audit.Vanilla.ErrorBudget (rowApproxError)
open FormalRV.SQIRPort (invFact)
open scoped ComplexOrder

/-- **One run without logical error.**  The stage's ideal channel finds the order with
probability at least `4 / (π²·K(N)) − rowApproxError m`, and at most `1`. -/
theorem ideal_run_success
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
    ∀ f F' sites r, groundFit (ctPolicy []) vaArtifact.gadgets f F' [] ab mb ma
      (shorEnv m bits N aa ainv rec) vaArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ actual : BaseCom dim,
      groundDenote (ctPolicy []) vaArtifact.gadgets f F' [] dim ab mb ma
        (shorEnv m bits N aa ainv rec) vaArtifact.prog = some actual ∧
      ∀ ρ : DensityMat dim, ValidState ρ →
        StateAssertionHolds vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim vaRow.assumes ρ →
        FormalRV.QParamSpecPPM.Junk.CleanOn dim (pool ma mb (mb + r)) ρ →
        4 / (Real.pi ^ 2 * (invFact N : ℝ)) - rowApproxError m ≤
            (eventProb vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (c_eval actual ρ)
              shPred).re ∧
          (eventProb vaRow_defs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (c_eval actual ρ)
            shPred).re ≤ 1 := by
  intro f F' sites r hfit hsites hrec'
  obtain ⟨G, hrb, -, -, -, -, -, -, -⟩ :=
    row_facts Fs dim m bits N aa ainv rec c hv hd hrecord j hj hreq hg
  obtain ⟨actual, ε, Gp, hden, hinst, hε, htr, -, happ⟩ :=
    (artifact_meets_spec_e2e Fs dim m bits N aa ainv rec c hv hd hrecord hFb hFm j hj hreq hg
      Bmax Rmax ab mb ma hD hA hR hM).2 f F' sites r hfit hsites hrec'
  refine ⟨actual, hden, fun ρ hvρ ha hcl ↦ ⟨?_, ?_⟩⟩
  · -- the source bound, moved by the certified synthesis error
    have hd' := outcomes_on_data Fs (c.withVar "r" ((j : Nat) : ℂ)) m rec (rec + m + m) (G.gm _)
      (by rw [withVar_recBase, hrb]) le_rfl
    have hw := happ.outcomes (by omega) hd' ρ hvρ ha hcl
    rw [sh_outcomes_pin] at hw
    obtain ⟨p, hp, hclose⟩ := hw
    have hp' : (SExpr.evalF shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) vanillaShorBound).re ≤ p := hp
    rw [shBound_re shDefs Fs _ N (G.gN _)] at hp'
    have hεE : ε ≤ rowApproxError m :=
      hε.trans ((program_budget [] f (shorEnv m bits N aa ainv rec) m rfl hinst).trans
        (le_of_eq (qftWeight_eq m)))
    have h1 := (abs_le.mp hclose).1
    show _ ≤ (eventProb shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (c_eval actual ρ) shPred).re
    linarith
  · -- an event probability of a valid state is at most its trace
    have hσ : (c_eval actual ρ).PosSemidef := c_eval_psd_preserving actual ρ hvρ.1
    have hw : (c.withVar "r" ((j : Nat) : ℂ)).recBase +
        eventWidth shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) shPred ≤ dim := by
      rw [shPred_width shDefs Fs _ m (G.gm _), withVar_recBase, hrb]
      omega
    have h1 := obs_trace_le (obs_eventProj shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) shPred _ hw)
      hσ
    rw [← eventProbAtWidth_eq_trace, htr, hvρ.2] at h1
    have h2 := Complex.re_le_norm
      (eventProb shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (c_eval actual ρ) shPred)
    have h3 : ‖eventProb shDefs Fs (c.withVar "r" ((j : Nat) : ℂ)) dim (c_eval actual ρ) shPred‖
        ≤ 1 := by simpa [eventProb] using h1
    exact h2.trans h3

/-- **Anti-vacuity: the hypotheses hold at the unit's witness point.**  `m = 4`, `bits = 3`,
`N = 3`, `a = ainv = 2`, `rec = 19`, the order `j = 2`, in the block's own context
(`blockCtx`): the reading of the parameters, the record base, the row's `requires` and its guard
are theorems there, so `ideal_run_success` applies at every layout the footprint fits. -/
theorem ideal_run_at_witness (dim Bmax Rmax ab mb ma : Nat)
    (hD : 19 + 4 + 4 ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) :
    ∀ f F' sites r, groundFit (ctPolicy []) vaArtifact.gadgets f F' [] ab mb ma
      (shorEnv 4 3 3 2 2 19) vaArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ actual : BaseCom dim,
      groundDenote (ctPolicy []) vaArtifact.gadgets f F' [] dim ab mb ma
        (shorEnv 4 3 3 2 2 19) vaArtifact.prog = some actual ∧
      ∀ ρ : DensityMat dim, ValidState ρ →
        StateAssertionHolds vaRow_defs 20
          ((blockCtx shShorReq shDefs 20 dim (shorEnv 4 3 3 2 2 19)).withVar "r" ((2 : Nat) : ℂ))
          dim vaRow.assumes ρ →
        FormalRV.QParamSpecPPM.Junk.CleanOn dim (pool ma mb (mb + r)) ρ →
        4 / (Real.pi ^ 2 * (invFact 3 : ℝ)) - rowApproxError 4 ≤
            (eventProb vaRow_defs 20
              ((blockCtx shShorReq shDefs 20 dim (shorEnv 4 3 3 2 2 19)).withVar "r"
                ((2 : Nat) : ℂ)) dim (c_eval actual ρ) shPred).re ∧
          (eventProb vaRow_defs 20
            ((blockCtx shShorReq shDefs 20 dim (shorEnv 4 3 3 2 2 19)).withVar "r"
              ((2 : Nat) : ℂ)) dim (c_eval actual ρ) shPred).re ≤ 1 := by
  have G := shorGrounding_at_blockCtx shDefs 20 dim 4 3 3 2 2 19
  have hv : ∀ name, name ≠ "dim" →
      (blockCtx shShorReq shDefs 20 dim (shorEnv 4 3 3 2 2 19)).lookupVar name =
        (((GExpr.var name).eval (shorEnv 4 3 3 2 2 19) [] : Nat) : ℂ) :=
    fun name h ↦ blockCtx_lookup shShorReq shDefs 20 dim _ name h
  refine ideal_run_success 20 dim 4 3 3 2 2 19 _ hv ?hd ?hrecord (by norm_num) (by norm_num) 2
    (by norm_num) ?hreq ?hg Bmax Rmax ab mb ma hD hA hR hM
  case hd => simp [blockCtx, Ctx.lookupVar]
  case hrecord =>
    refine ⟨_, row_width, ?_⟩
    rw [shor_blockCtx_recBase, evalF_add_nat _ _ _ _ _ 4 19
      (by rw [evalF_var_any]; exact hv "m" (by decide))
      (by rw [evalF_var_any]; exact hv "rec" (by decide)), FormalRV.QParamSpec.BasisRail.toN_cast]
  case hreq =>
    show SProp'.holds shDefs 20 _ shShorReq.requires
    rw [shor_requires_split]
    exact fun _ ↦ shCons_holds shDefs 20 _ 4 3 3 2 2 19 dim G (by norm_num) _ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
  case hg =>
    show SProp'.holds shDefs 20 _ shAnt
    exact shAnt_holds shDefs 20 _ 4 3 3 2 2 19 dim 2 G (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun s h0 h2 ↦ by interval_cases s; norm_num) (by norm_num) (by norm_num)
      (by norm_num)

#verify_clean ideal_run_success
#verify_clean ideal_run_at_witness

end FormalRV.Audit.Vanilla.Compilation
