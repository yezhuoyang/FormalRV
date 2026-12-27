import FormalRV.Audit.IonQ.Semantic.Compilation.StochasticSuccess
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.Addition
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.ModelAdd
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.Curve
import FormalRV.Audit.IonQ.Semantic.Compilation.Exact.IntEvent
import FormalRV.Audit.IonQ.Semantic.Failure.Secp

/-!
# The mean success of `IonQ.qppm` over the masks

One theorem from the source to the artifact under faults, for the family of runs.  A run is a
choice `ω` of the masks (the arrays `aenv ω`), with weight `w ω`.  Each run has its own row
context: the point's values `v0` and its own bound numerator `num ω` (`withNum`).

`ionq_mean_success`: if

* under each choice of the masks the two callees meet the named contracts for an integer model
  (`Exact/Contracts.IqContracts`: the model reads the words of the first lookup and the runs of
  the point additions on words by the reference interpreter of the source), the data after the
  windows determines the group element on the pairs with every window exact (`hcurve`), and
  every pair has an inexact window with probability at most `p` over the masks (`hp`);
* each run's row carries as its bound `num ω / pGoodDen`, the run's probability of a good pair
  before errors rounded down to a multiple of `1/pGoodDen` (`hnum`);
* each run's footprint fits the machine (the data width covering the records, `hdata`), and its
  realisation `N ω` has independent stochastic faults of budget at most `Λ`;

then the mean over the masks of the probability that the artifact's records hold a good pair is
at least

    exp(−Λ) · ( (max 0 (√(((r − 1)/r)·(8/π²)²) − 2p))²  −  1/pGoodDen  −  E ),

with `r = ordR` and `E = (w0 + nWin·wWin)·(29·10⁻⁹ + 2⁻²⁸)` the certified synthesis budget of the
readout.  The first term is the source bound (`Top.iq_windows_success`), the second the rounding
of the rows' bounds, the third the approximation error, and `exp(−Λ)` the logical error
(`StochasticSuccess.success_probability_fault`, `mean_success`).

That the callees lower, to windows that preserve trace, avoid the readout's records and read the
exponent wires as controls, is not asked: it follows from the row's `requires`
(`Callees.iq_windows_ok`).  Nor is the exactness of the windows, a statement about the Kraus
operators of the commands the callees lower to: the first lookup computes on words what the
model is asked to read (`Exact/FirstWindow.first_exact`), and the Kraus operators of a point
addition's command are the interpreter's runs (`Exact/Addition.add_exact`,
`GroundExec.exec_kraus`).

At the paper's point (`StochasticSuccess.mean_at_point`, `runs_at_point`): `0.4066` and at most
`2.46` runs.

`ionq_mean_success_runs`: the same for the model the runs define (`Exact/Model.iqMdl`), the
callees' premise discharged (`Exact/ModelAdd.iq_contracts`) and the curve discharged
(`Exact/Curve.iq_curve`) for tables holding the masked multiples of a generator of order `ordR` on
a curve over the prime field; left are `hp` for that model, `Λ` and four facts of the point
(`2 ≤ kappa`, `2 ≤ delta`, `2 ≤ gTr`, `tcD0 ≤ hwid`).
`ionq_mean_at_point`: at the paper's windows and order, a failure rate `p_f` and a budget `Λ`, at
least any `val` with `val·e ≤ s₀ ≤ (0.810569 − 2·p_f)² − …` for `e ≥ exp Λ`; at the paper's
`p_f = 0.03346` and budget `0.30731`, `0.4066`.

`hp_of_int`: `hp` for that model follows from the same bound on the windows' integer event
(`Exact/IntEvent.IqIntEx`: on the integer trajectory each point addition's point reduced with `x`
not the entry's, the tables and masks as promised, and the integer run exact and leaving no
sign), with the facts of the point the arithmetic uses (`Exact/AddValue.IqPoint`).
`ionq_mean_at_point_int`: that bound over integers in place of `hp`, on secp256k1's field
(`Exact/AddValue.IqField`) at a point whose facts hold (`IqPoint`; at the paper's point decided,
`iqPoint_secp`).
`ionq_mean_at_point_masks`: over the paper's masks (`Failure/Sample.Omega`, uniformly weighted),
the arrays the paper's (`Failure/Masks.MaskedArrays`), `hp` proved (`Failure/Sample.hp_masks`,
`Failure/Secp.pf_secp`); left are the recorded GCD's division and multiplication failing on at most
the paper's fraction `0.000149304` of their input pairs (`Failure/WindowCount.QD`, `QM`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.IonQ.Compilation

open scoped BigOperators
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctDepthEps ctDepthL ctDepthT)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqDefs iqTop)
open FormalRV.Audit.IonQ.Driver
open FormalRV.Audit.IonQ.Success (Pair expWord)

/-- The point's values with the row's bound numerator `pGoodNum` set to `n`. -/
def withNum (v0 : String → Nat) (n : Nat) : String → Nat :=
  fun s ↦ if s = "pGoodNum" then n else v0 s

open scoped Classical in
/-- **The mean over the masks of the artifact's success under stochastic faults**, from the
callees' contracts, the masks' failure bound and the fault budget. -/
theorem ionq_mean_success {Ω : Type*} [Fintype Ω] {δ : Type} [DecidableEq δ]
    (F : Nat) (v0 : String → Nat) (num : Ω → Nat)
    (aenv : Ω → ArrEnv) (env : Ω → VarEnv) (c : Ω → Ctx)
    (hv : ∀ ω name, (c ω).lookupVar name = (withNum v0 (num ω) name : ℂ))
    (hargs : ∀ ω name, name ≠ "dim" →
      (GExpr.var name).eval (env ω) (aenv ω) = withNum v0 (num ω) name)
    (hrecord : ∀ ω, ∃ width, iqRow.qWidth = some width ∧
      (c ω).recBase = toN (SExpr.evalF iqRow_defs (F + 6) (c ω) width))
    (harr : ∀ ω nm, countA.contains nm = true → ∀ r,
      (c ω).lookupArr nm r = (FormalRV.Symbolic.tableOf (aenv ω) nm r : ℂ))
    (hreq : ∀ ω, SProp'.holds iqRow_defs (F + 6) (c ω) iqRow.requires)
    (hsynEq : ∀ ω k, ((c ω).lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ ω d, (ctDepthL d : ℝ) ≤ ((c ω).lookupArr "synthBits" d).re)
    (hwT : ∀ ω d, (ctDepthT d : ℝ) ≤ ((c ω).lookupArr "tSynth" d).re)
    (hfuel : ∀ ω, ∃ f₀ G₀,
      inst iqArtifact.gadgets (aenv ω) f₀ (env ω) iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    -- the callees' contracts and the model under each choice of the masks
    (mdl : Ω → IqModel δ)
    (hcon : ∀ ω, Exact.IqContracts (v0 "dim") (aenv ω) (env ω) (withNum v0 (num ω)) (mdl ω))
    (hcurve : ∀ ω, ∀ e e' : Pair (iqNA v0) (iqNE v0 - iqNA v0),
      iqExact v0 (mdl ω) e → iqExact v0 (mdl ω) e' →
      (iqData v0 (mdl ω) e = iqData v0 (mdl ω) e' ↔
        (e.1.val + v0 "dlog" * e.2.val) % v0 "ordR" =
          (e'.1.val + v0 "dlog" * e'.2.val) % v0 "ordR"))
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (p : ℝ)
    (hp : ∀ e : Pair (iqNA v0) (iqNE v0 - iqNA v0),
      ∑ ω, w ω * (if iqExact v0 (mdl ω) e then 0 else 1) ≤ p)
    -- the command each run's source eventually lowers to, and the run's bound
    (Cs : Ω → BaseCom (v0 "dim"))
    (hCs : ∀ ω, GAt iqInlinedGadgets (aenv ω) (v0 "dim") (env ω) 0 iqInlinedProgram (Cs ω))
    (hnum : ∀ ω, (num ω : ℝ) ≤ (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) ∧
      (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) < num ω + 1)
    -- the machine, each run's footprint and realisation
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v0 + iqNE v0 ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v0 "dim")
    (f F' sites r : Ω → Nat)
    (hfit : ∀ ω, groundFit (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω) ab mb ma
      (env ω) iqArtifact.prog = some (sites ω, r ω))
    (hsites : ∀ ω, sites ω ≤ Bmax) (hrec : ∀ ω, r ω ≤ Rmax)
    (N : Ω → Square (v0 "dim") → Square (v0 "dim")) (qs : Ω → List ℝ)
    (hN : ∀ ω, FaultGround (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω)
      (v0 "dim") ab mb ma (env ω) iqArtifact.prog (N ω) (qs ω))
    (hlt : ∀ ω, ∀ q ∈ qs ω, q < 1) (Λ : ℝ)
    (hΛ : ∀ ω, ((qs ω).map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : Ω → DensityMat (v0 "dim")) (hvρ : ∀ ω, ValidState (ρ ω))
    (ha : ∀ ω, StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim")
      iqRow.assumes (ρ ω))
    (hcl : ∀ ω, FormalRV.QParamSpecPPM.Junk.CleanOn (v0 "dim") (pool ma mb (mb + r ω)) (ρ ω)) :
    Real.exp (-Λ) *
        ((max 0 (Real.sqrt (((v0 "ordR" : ℝ) - 1) / v0 "ordR" * (8 / Real.pi ^ 2) ^ 2) -
            2 * p)) ^ 2 - 1 / (v0 "pGoodDen" : ℝ) -
          ((v0 "w0" + v0 "nWin" * v0 "wWin" : ℕ) : ℝ) * (29 / 10 ^ 9 + 1 / 2 ^ 28)) ≤
      ∑ ω, w ω *
        (eventProb iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim") (N ω (ρ ω)) iqEvent).re := by
  -- there is a run: the weights sum to one
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hw1
    exact zero_ne_one hw1
  obtain ⟨ω0⟩ := hne
  -- the point's clauses
  have hreq0 : SProp'.holds iqDefs (F + 6) (c ω0) iqTop.requires := by
    have h := hreq ω0
    rwa [row_clauses.1, row_defs] at h
  have R0 := iq_req_of_requires (F + 6) (c ω0) (withNum v0 (num ω0)) (hv ω0) hreq0
  have R : IqReq v0 := ⟨R0.ww, R0.fit, R0.n2, R0.n1, R0.ord, R0.den⟩
  obtain ⟨hdim, hn2, hn⟩ := R.layout
  have hr : 0 < v0 "ordR" := R.ord
  have hD0 : 0 < v0 "pGoodDen" := R.den
  -- the callees lower, to windows that preserve trace, avoid the readout's records and read the
  -- exponent wires as controls
  have hwf : ∀ ω, IqWindows (v0 "dim") (aenv ω) (env ω) (withNum v0 (num ω))
      (fun _ M ↦ WinOK v0 M) := by
    intro ω
    have hreqω : SProp'.holds iqDefs (F + 6) (c ω) iqTop.requires := by
      have h := hreq ω
      rwa [row_clauses.1, row_defs] at h
    have hR0 : iqR0 v0 ≤ v0 "dim" := by omega
    exact (Admission.iq_windows_ok (v0 "dim") (aenv ω) (env ω) (withNum v0 (num ω)) (hargs ω)
      (Admission.iq_adm_of_requires (F + 6) (c ω) _ (hv ω) hreqω) hR0).mono
      fun _ _ h ↦ ⟨⟨h.tr, h.recs⟩, h.ctrl⟩
  -- the first window is exact: the first lookup computes the words the model reads
  have hex : ∀ ω, IqExact (v0 "dim") (aenv ω) (env ω) (withNum v0 (num ω)) (mdl ω) := by
    intro ω
    have hreqω : SProp'.holds iqDefs (F + 6) (c ω) iqTop.requires := by
      have h := hreq ω
      rwa [row_clauses.1, row_defs] at h
    exact Exact.iqContracts_exact (v0 "dim") (aenv ω) (env ω) (withNum v0 (num ω)) (hargs ω)
      (Admission.iq_adm_of_requires (F + 6) (c ω) _ (hv ω) hreqω) hdim (mdl ω) (hcon ω)
  -- each run's command is the lowered program on windows meeting their contracts
  have hwin : ∀ ω, ∃ M : Nat → BaseCom (v0 "dim"),
      (∀ k < v0 "nWin" + 1, WinOK v0 (M k) ∧ IqWin v0 (mdl ω) k (M k)) ∧
        Cs ω = iqProgCom (v0 "dim") v0 M := by
    intro ω
    obtain ⟨M, hP, hlow⟩ := prog_lower (v0 "dim") (aenv ω) (env ω) (withNum v0 (num ω))
      (fun k M ↦ WinOK v0 M ∧ IqWin v0 (mdl ω) k M) (hargs ω)
      ((hwf ω).and (hex ω).toIqWindows)
    exact ⟨M, hP, GAt.unique (inlined_gAt (aenv ω) (v0 "dim") (env ω) 0 (Cs ω) (hCs ω)) hlow⟩
  choose M hP hCsM using hwin
  -- the mean before errors
  have hB : (max 0 (Real.sqrt (((v0 "ordR" : ℝ) - 1) / v0 "ordR" * (8 / Real.pi ^ 2) ^ 2) -
      2 * p)) ^ 2 ≤ ∑ ω, w ω * iqGoodProb v0 (Cs ω) := by
    refine (iq_windows_success (v0 "ordR") (v0 "dlog") hr v0 R.ww hn2 hn hdim mdl M
      (fun ω k hk ↦ (hP ω k hk).1) (fun ω k hk ↦ (hP ω k hk).2) (fun ω ↦ (hcon ω).init)
      (fun ω ↦ (hcon ω).inj) hcurve w hw0 hw1 p hp).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [hCsM ω]
    rfl
  -- each run under faults
  have hrun : ∀ ω, Real.exp (-Λ) * ((num ω : ℝ) / (v0 "pGoodDen" : ℕ) -
      ((v0 "w0" + v0 "nWin" * v0 "wWin" : ℕ) : ℝ) * (29 / 10 ^ 9 + 1 / 2 ^ 28)) ≤
      (eventProb iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim") (N ω (ρ ω)) iqEvent).re := by
    intro ω
    have hDr : (0 : ℝ) < (v0 "pGoodDen" : ℝ) := by exact_mod_cast hD0
    have hgood : ∀ Cs' : BaseCom (v0 "dim"),
        GAt iqInlinedGadgets (aenv ω) (v0 "dim") (env ω) 0 iqInlinedProgram Cs' →
        ((num ω : ℕ) : ℝ) / (v0 "pGoodDen" : ℝ) ≤ iqGoodProb v0 Cs' := by
      intro Cs' h'
      rw [GAt.unique h' (hCs ω), div_le_iff₀ hDr]
      linarith [(hnum ω).1]
    have h := success_probability_fault F (env ω) (aenv ω) (c ω) (withNum v0 (num ω))
      (hv ω) (hargs ω) (hrecord ω) (harr ω) (hreq ω)
      hgood (fun k ↦ (hsynEq ω k).ge) (hwL ω)
      (hwT ω) (hfuel ω) D Bmax Rmax ab mb ma hdata hD hA hR hM (f ω) (F' ω)
      (sites ω) (r ω) (hfit ω) (hsites ω) (hrec ω) (N ω) (qs ω) (hN ω) (hlt ω) Λ (hΛ ω) (ρ ω)
      (hvρ ω) (ha ω) (hcl ω)
    have hagree := withLoc_agree (c ω) 0 0 0
      (SExpr.evalF iqNoise.defs (F + 6) (c ω) iqNoise.nL)
      (SExpr.evalF iqNoise.defs (F + 6) (c ω) iqNoise.nT) ((0 : Nat) : ℂ)
    have hlook : ∀ s, s ∉ locNames →
        (zeroCtx F (c ω)).lookupVar s = (withNum v0 (num ω) s : ℂ) := fun s hs ↦
      (hagree.vars s hs).trans (hv ω s)
    have hE := printed_budget_le (F + 6) (zeroCtx F (c ω)) (withNum v0 (num ω)) hlook
      (fun k ↦ by
        have e : (zeroCtx F (c ω)).lookupArr "synthEps" k = (c ω).lookupArr "synthEps" k := by
          simp only [Ctx.lookupArr, zeroCtx, hagree.arrs]
        rw [e]
        exact hsynEq ω k)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) h
    exact sub_le_sub_left hE _
  exact mean_success w hw0 hw1 Λ _ _ (v0 "pGoodDen") hD0 (fun ω ↦ iqGoodProb v0 (Cs ω)) _ num
    (fun ω ↦ (hnum ω).2) hrun hB

open scoped Classical in
/-- **The mean success for the model the runs define**: `ionq_mean_success` with the callees'
named premise discharged (`Exact/ModelAdd.iq_contracts` for `Exact/Model.iqMdl`) and the curve
discharged (`Exact/Curve.iq_curve`): a window is exact when its chain of steps meets its
conditions and computes the reduced affine sum of the table's entry, and the tables hold the
masked multiples of a generator of order `ordR` on a curve over the prime field.  Left: the masks'
failure bound `hp` for that model, the fault budget `Λ`, and four facts of the point the runs on
words use. -/
theorem ionq_mean_success_runs {Ω : Type*} [Fintype Ω]
    (F : Nat) (v0 : String → Nat) (num : Ω → Nat)
    (aenv : Ω → ArrEnv) (env : Ω → VarEnv) (c : Ω → Ctx)
    (hv : ∀ ω name, (c ω).lookupVar name = (withNum v0 (num ω) name : ℂ))
    (hargs : ∀ ω name, name ≠ "dim" →
      (GExpr.var name).eval (env ω) (aenv ω) = withNum v0 (num ω) name)
    (hrecord : ∀ ω, ∃ width, iqRow.qWidth = some width ∧
      (c ω).recBase = toN (SExpr.evalF iqRow_defs (F + 6) (c ω) width))
    (harr : ∀ ω nm, countA.contains nm = true → ∀ r,
      (c ω).lookupArr nm r = (FormalRV.Symbolic.tableOf (aenv ω) nm r : ℂ))
    (hreq : ∀ ω, SProp'.holds iqRow_defs (F + 6) (c ω) iqRow.requires)
    (hsynEq : ∀ ω k, ((c ω).lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ ω d, (ctDepthL d : ℝ) ≤ ((c ω).lookupArr "synthBits" d).re)
    (hwT : ∀ ω d, (ctDepthT d : ℝ) ≤ ((c ω).lookupArr "tSynth" d).re)
    (hfuel : ∀ ω, ∃ f₀ G₀,
      inst iqArtifact.gadgets (aenv ω) f₀ (env ω) iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    -- four facts of the paper's point the runs on words use
    (hk2 : 2 ≤ v0 "kappa") (hd2 : 2 ≤ v0 "delta") (ht2 : 2 ≤ v0 "gTr")
    (hth : v0 "tcD0" ≤ v0 "hwid")
    -- the curve: a prime field, a curve with `a₁ = a₂ = a₃ = 0`, a generator of order `ordR`, and
    -- the tables of each choice of the masks holding its masked multiples (masks `off ω`)
    [Fact (Exact.iqP v0).Prime] (W : WeierstrassCurve.Affine (ZMod (Exact.iqP v0)))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (Gpt : W.Point)
    (hord : addOrderOf Gpt = v0 "ordR") (off : Ω → Nat → Nat)
    (htab : ∀ ω, Exact.TablesOk (aenv ω) v0 W Gpt (off ω))
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (p : ℝ)
    (hp : ∀ e : Pair (iqNA v0) (iqNE v0 - iqNA v0),
      ∑ ω, w ω * (if iqExact v0 (Exact.iqMdl (aenv ω) v0 (v0 "dim")) e then 0 else 1) ≤ p)
    -- the command each run's source eventually lowers to, and the run's bound
    (Cs : Ω → BaseCom (v0 "dim"))
    (hCs : ∀ ω, GAt iqInlinedGadgets (aenv ω) (v0 "dim") (env ω) 0 iqInlinedProgram (Cs ω))
    (hnum : ∀ ω, (num ω : ℝ) ≤ (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) ∧
      (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) < num ω + 1)
    -- the machine, each run's footprint and realisation
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v0 + iqNE v0 ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v0 "dim")
    (f F' sites r : Ω → Nat)
    (hfit : ∀ ω, groundFit (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω) ab mb ma
      (env ω) iqArtifact.prog = some (sites ω, r ω))
    (hsites : ∀ ω, sites ω ≤ Bmax) (hrec : ∀ ω, r ω ≤ Rmax)
    (N : Ω → Square (v0 "dim") → Square (v0 "dim")) (qs : Ω → List ℝ)
    (hN : ∀ ω, FaultGround (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω)
      (v0 "dim") ab mb ma (env ω) iqArtifact.prog (N ω) (qs ω))
    (hlt : ∀ ω, ∀ q ∈ qs ω, q < 1) (Λ : ℝ)
    (hΛ : ∀ ω, ((qs ω).map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : Ω → DensityMat (v0 "dim")) (hvρ : ∀ ω, ValidState (ρ ω))
    (ha : ∀ ω, StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim")
      iqRow.assumes (ρ ω))
    (hcl : ∀ ω, FormalRV.QParamSpecPPM.Junk.CleanOn (v0 "dim") (pool ma mb (mb + r ω)) (ρ ω)) :
    Real.exp (-Λ) *
        ((max 0 (Real.sqrt (((v0 "ordR" : ℝ) - 1) / v0 "ordR" * (8 / Real.pi ^ 2) ^ 2) -
            2 * p)) ^ 2 - 1 / (v0 "pGoodDen" : ℝ) -
          ((v0 "w0" + v0 "nWin" * v0 "wWin" : ℕ) : ℝ) * (29 / 10 ^ 9 + 1 / 2 ^ 28)) ≤
      ∑ ω, w ω *
        (eventProb iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim") (N ω (ρ ω)) iqEvent).re :=
  ionq_mean_success F v0 num aenv env c hv hargs hrecord harr hreq hsynEq hwL hwT hfuel
    (fun ω ↦ Exact.iqMdl (aenv ω) v0 (v0 "dim")) (fun ω ↦ by
      have hreqω : SProp'.holds iqDefs (F + 6) (c ω) iqTop.requires := by
        have h := hreq ω
        rwa [row_clauses.1, row_defs] at h
      exact Exact.iq_contracts (aenv ω) (env ω) (withNum v0 (num ω)) (v0 "dim") (hargs ω)
        (Admission.iq_adm_of_requires (F + 6) (c ω) _ (hv ω) hreqω) hk2 hd2 ht2 hth
        (iq_req_of_requires (F + 6) (c ω) _ (hv ω) hreqω).layout.1)
    (fun ω ↦ by
      have hreqω : SProp'.holds iqDefs (F + 6) (c ω) iqTop.requires := by
        have h := hreq ω
        rwa [row_clauses.1, row_defs] at h
      have hn2 : v0 "nb" + 2 ≤ v0 "w0" + v0 "nWin" * v0 "wWin" :=
        (iq_req_of_requires (F + 6) (c ω) _ (hv ω) hreqω).n2
      exact Exact.iq_curve (aenv ω) v0 (v0 "dim") W ha₁ ha₂ ha₃ Gpt hord (off ω) (htab ω)
        (by simp only [iqNA, iqNE]; omega))
    w hw0 hw1 p hp Cs hCs hnum D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit
    hsites hrec N qs hN hlt Λ hΛ ρ hvρ ha hcl

open scoped Classical in
/-- **The paper's windows**: `ionq_mean_success_runs` at `w0 = 18`, `nWin = 28`, `wWin = 16`, the
order of secp256k1, bounds rounded to millionths, a failure rate `p_f` and a fault budget `Λ`: the
mean over the masks of the probability that the artifact's records hold a good pair is at least any
`val` with `val·e ≤ s₀ ≤ (0.810569 − 2·p_f)² − 10⁻⁶ − 466·(29·10⁻⁹ + 2⁻²⁸)`, `exp Λ ≤ e`; with the
paper's budget `0.30731`, `e = 1.35977`.
At the paper's `p_f = 0.03346`, `0.4066` (`ionq_mean_at_point_masks`; so at most `2.46` runs,
`StochasticSuccess.runs_at_point`); at the proved `0.03353`, `0.4065` (`ionq_mean_at_point_rec`).
-/
theorem ionq_mean_at_point {Ω : Type*} [Fintype Ω]
    (F : Nat) (v0 : String → Nat) (num : Ω → Nat)
    (aenv : Ω → ArrEnv) (env : Ω → VarEnv) (c : Ω → Ctx)
    (hv : ∀ ω name, (c ω).lookupVar name = (withNum v0 (num ω) name : ℂ))
    (hargs : ∀ ω name, name ≠ "dim" →
      (GExpr.var name).eval (env ω) (aenv ω) = withNum v0 (num ω) name)
    (hrecord : ∀ ω, ∃ width, iqRow.qWidth = some width ∧
      (c ω).recBase = toN (SExpr.evalF iqRow_defs (F + 6) (c ω) width))
    (harr : ∀ ω nm, countA.contains nm = true → ∀ r,
      (c ω).lookupArr nm r = (FormalRV.Symbolic.tableOf (aenv ω) nm r : ℂ))
    (hreq : ∀ ω, SProp'.holds iqRow_defs (F + 6) (c ω) iqRow.requires)
    (hsynEq : ∀ ω k, ((c ω).lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ ω d, (ctDepthL d : ℝ) ≤ ((c ω).lookupArr "synthBits" d).re)
    (hwT : ∀ ω d, (ctDepthT d : ℝ) ≤ ((c ω).lookupArr "tSynth" d).re)
    (hfuel : ∀ ω, ∃ f₀ G₀,
      inst iqArtifact.gadgets (aenv ω) f₀ (env ω) iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    -- four facts of the paper's point the runs on words use
    (hk2 : 2 ≤ v0 "kappa") (hd2 : 2 ≤ v0 "delta") (ht2 : 2 ≤ v0 "gTr")
    (hth : v0 "tcD0" ≤ v0 "hwid")
    -- the curve: a prime field, a curve with `a₁ = a₂ = a₃ = 0`, a generator of order `ordR`, and
    -- the tables of each choice of the masks holding its masked multiples (masks `off ω`)
    [Fact (Exact.iqP v0).Prime] (W : WeierstrassCurve.Affine (ZMod (Exact.iqP v0)))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (Gpt : W.Point)
    (hord : addOrderOf Gpt = v0 "ordR") (off : Ω → Nat → Nat)
    (htab : ∀ ω, Exact.TablesOk (aenv ω) v0 W Gpt (off ω))
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    -- the failure rate and the value it gives
    (pf val s0 Λ eΛ : ℝ) (hexp : Real.exp Λ ≤ eΛ) (hpf : 2 * pf ≤ 810569 / 10 ^ 6)
    (hval0 : 0 ≤ val) (hval : val * eΛ ≤ s0)
    (hs0 : s0 ≤ (810569 / 10 ^ 6 - 2 * pf) ^ 2 - 1 / 10 ^ 6 - 466 * (29 / 10 ^ 9 + 1 / 2 ^ 28))
    (hp : ∀ e : Pair (iqNA v0) (iqNE v0 - iqNA v0),
      ∑ ω, w ω * (if iqExact v0 (Exact.iqMdl (aenv ω) v0 (v0 "dim")) e then 0 else 1) ≤ pf)
    -- the command each run's source eventually lowers to, and the run's bound
    (Cs : Ω → BaseCom (v0 "dim"))
    (hCs : ∀ ω, GAt iqInlinedGadgets (aenv ω) (v0 "dim") (env ω) 0 iqInlinedProgram (Cs ω))
    (hnum : ∀ ω, (num ω : ℝ) ≤ (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) ∧
      (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) < num ω + 1)
    -- the machine, each run's footprint and realisation
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v0 + iqNE v0 ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v0 "dim")
    (f F' sites r : Ω → Nat)
    (hfit : ∀ ω, groundFit (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω) ab mb ma
      (env ω) iqArtifact.prog = some (sites ω, r ω))
    (hsites : ∀ ω, sites ω ≤ Bmax) (hrec : ∀ ω, r ω ≤ Rmax)
    (N : Ω → Square (v0 "dim") → Square (v0 "dim")) (qs : Ω → List ℝ)
    (hN : ∀ ω, FaultGround (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω)
      (v0 "dim") ab mb ma (env ω) iqArtifact.prog (N ω) (qs ω))
    (hlt : ∀ ω, ∀ q ∈ qs ω, q < 1)
    (hΛ : ∀ ω, ((qs ω).map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : Ω → DensityMat (v0 "dim")) (hvρ : ∀ ω, ValidState (ρ ω))
    (ha : ∀ ω, StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim")
      iqRow.assumes (ρ ω))
    (hcl : ∀ ω, FormalRV.QParamSpecPPM.Junk.CleanOn (v0 "dim") (pool ma mb (mb + r ω)) (ρ ω))
    -- the paper's point
    (hW0 : v0 "w0" = 18) (hnW : v0 "nWin" = 28) (hwW : v0 "wWin" = 16)
    (hordR : v0 "ordR" = Resource.Logical.secpOrder) (hden : v0 "pGoodDen" = 10 ^ 6) :
    val ≤
      ∑ ω, w ω *
        (eventProb iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim") (N ω (ρ ω)) iqEvent).re := by
  have h := ionq_mean_success_runs F v0 num aenv env c hv hargs hrecord harr hreq hsynEq hwL hwT
    hfuel hk2 hd2 ht2 hth W ha₁ ha₂ ha₃ Gpt hord off htab w hw0 hw1 pf hp Cs hCs
    hnum D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites hrec N qs hN hlt
    Λ hΛ ρ hvρ ha hcl
  refine le_trans (le_exp_neg_mul_of_exp_le hexp hval0 hval ?_) h
  rw [hW0, hnW, hwW, hordR, hden]
  have hs := Resource.Logical.sqrt_mosca
  unfold Resource.Logical.moscaBound at hs
  have hpos : 0 ≤ Real.sqrt (((Resource.Logical.secpOrder : ℝ) - 1) /
      Resource.Logical.secpOrder * (8 / Real.pi ^ 2) ^ 2) - 2 * pf := by linarith [hs.1]
  have hsq : (810569 / 10 ^ 6 - 2 * pf) ^ 2 ≤ (Real.sqrt (((Resource.Logical.secpOrder : ℝ) - 1) /
      Resource.Logical.secpOrder * (8 / Real.pi ^ 2) ^ 2) - 2 * pf) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [hs.1]) 2
  rw [max_eq_right hpos]
  push_cast
  linarith

/-- The admission facts of a run's values are the point's: they never read the bound's
numerator. -/
theorem iqAdm_withNum {v0 : String → Nat} {n : Nat} (A : Admission.IqAdm (withNum v0 n)) :
    Admission.IqAdm v0 := by
  cases A; constructor <;> assumption

open scoped Classical in
/-- **The failure bound from integers**: when every pair of scalars has its windows' integer event
fail with probability at most `p` over the masks, every pair has an inexact window of the model
the runs define with probability at most `p` (`hp` of `ionq_mean_success_runs`). -/
theorem hp_of_int {Ω : Type*} [Fintype Ω] (v0 : String → Nat) (aenv : Ω → ArrEnv) (dim : Nat)
    [Fact (Exact.iqP v0).Prime] (A : Admission.IqAdm v0) (P : Exact.IqPoint v0)
    (hNA : iqNA v0 ≤ iqNE v0) (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (p : ℝ)
    (hp : ∀ e : Pair (iqNA v0) (iqNE v0 - iqNA v0),
      ∑ ω, w ω * (if Exact.IqIntEx (aenv ω) v0 (v0 "nWin" + 1)
        (expWord (iqNA v0) (iqNE v0 - iqNA v0) e) then 0 else 1) ≤ p) :
    ∀ e : Pair (iqNA v0) (iqNE v0 - iqNA v0),
      ∑ ω, w ω * (if iqExact v0 (Exact.iqMdl (aenv ω) v0 dim) e then 0 else 1) ≤ p := by
  intro e
  refine le_trans (Finset.sum_le_sum fun ω _ ↦ ?_) (hp e)
  by_cases h : Exact.IqIntEx (aenv ω) v0 (v0 "nWin" + 1)
    (expWord (iqNA v0) (iqNE v0 - iqNA v0) e)
  · rw [ite_eq_left (Exact.iq_exact_of_intEx (aenv ω) v0 dim A P e hNA h), ite_eq_left h]
  · rw [ite_eq_right h, mul_one]
    split_ifs
    · rw [mul_zero]; exact hw0 ω
    · rw [mul_one]

open scoped Classical in
/-- **The paper's windows, the failure bound over integers**: `ionq_mean_at_point` with `hp`
replaced by a statement about integers alone: every pair of scalars has its windows' integer event
(`Exact/IntEvent.IqIntEx`: on the integer trajectory each point addition's point reduced with `x`
not the entry's, the tables and masks as promised, and the integer run exact and leaving no sign)
fail with probability at most `p_f` over the masks.  On secp256k1's field
(`Exact/AddValue.IqField`) at a point whose facts the arithmetic uses hold (`IqPoint`, decided at
the paper's point by `iqPoint_secp`) and whose comparisons are at least two bits wide, with a
budget `Λ`: at least `val` as in `ionq_mean_at_point`. -/
theorem ionq_mean_at_point_int {Ω : Type*} [Fintype Ω]
    (F : Nat) (v0 : String → Nat) (num : Ω → Nat)
    (aenv : Ω → ArrEnv) (env : Ω → VarEnv) (c : Ω → Ctx)
    (hv : ∀ ω name, (c ω).lookupVar name = (withNum v0 (num ω) name : ℂ))
    (hargs : ∀ ω name, name ≠ "dim" →
      (GExpr.var name).eval (env ω) (aenv ω) = withNum v0 (num ω) name)
    (hrecord : ∀ ω, ∃ width, iqRow.qWidth = some width ∧
      (c ω).recBase = toN (SExpr.evalF iqRow_defs (F + 6) (c ω) width))
    (harr : ∀ ω nm, countA.contains nm = true → ∀ r,
      (c ω).lookupArr nm r = (FormalRV.Symbolic.tableOf (aenv ω) nm r : ℂ))
    (hreq : ∀ ω, SProp'.holds iqRow_defs (F + 6) (c ω) iqRow.requires)
    (hsynEq : ∀ ω k, ((c ω).lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ ω d, (ctDepthL d : ℝ) ≤ ((c ω).lookupArr "synthBits" d).re)
    (hwT : ∀ ω d, (ctDepthT d : ℝ) ≤ ((c ω).lookupArr "tSynth" d).re)
    (hfuel : ∀ ω, ∃ f₀ G₀,
      inst iqArtifact.gadgets (aenv ω) f₀ (env ω) iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    -- secp256k1's field, the facts of the point the arithmetic reads
    (hS : Exact.IqField v0) (hP : Exact.IqPoint v0) (ht2 : 2 ≤ v0 "gTr")
    -- the curve: a prime field, a curve with `a₁ = a₂ = a₃ = 0`, a generator of order `ordR`, and
    -- the tables of each choice of the masks holding its masked multiples (masks `off ω`)
    [Fact (Exact.iqP v0).Prime] (W : WeierstrassCurve.Affine (ZMod (Exact.iqP v0)))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (Gpt : W.Point)
    (hord : addOrderOf Gpt = v0 "ordR") (off : Ω → Nat → Nat)
    (htab : ∀ ω, Exact.TablesOk (aenv ω) v0 W Gpt (off ω))
    (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    -- the failure rate and the value it gives
    (pf val s0 Λ eΛ : ℝ) (hexp : Real.exp Λ ≤ eΛ) (hpf : 2 * pf ≤ 810569 / 10 ^ 6)
    (hval0 : 0 ≤ val) (hval : val * eΛ ≤ s0)
    (hs0 : s0 ≤ (810569 / 10 ^ 6 - 2 * pf) ^ 2 - 1 / 10 ^ 6 - 466 * (29 / 10 ^ 9 + 1 / 2 ^ 28))
    -- the failure bound over integers
    (hpInt : ∀ e : Pair (iqNA v0) (iqNE v0 - iqNA v0),
      ∑ ω, w ω * (if Exact.IqIntEx (aenv ω) v0 (v0 "nWin" + 1)
        (expWord (iqNA v0) (iqNE v0 - iqNA v0) e) then 0 else 1) ≤ pf)
    -- the command each run's source eventually lowers to, and the run's bound
    (Cs : Ω → BaseCom (v0 "dim"))
    (hCs : ∀ ω, GAt iqInlinedGadgets (aenv ω) (v0 "dim") (env ω) 0 iqInlinedProgram (Cs ω))
    (hnum : ∀ ω, (num ω : ℝ) ≤ (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) ∧
      (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) < num ω + 1)
    -- the machine, each run's footprint and realisation
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v0 + iqNE v0 ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v0 "dim")
    (f F' sites r : Ω → Nat)
    (hfit : ∀ ω, groundFit (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω) ab mb ma
      (env ω) iqArtifact.prog = some (sites ω, r ω))
    (hsites : ∀ ω, sites ω ≤ Bmax) (hrec : ∀ ω, r ω ≤ Rmax)
    (N : Ω → Square (v0 "dim") → Square (v0 "dim")) (qs : Ω → List ℝ)
    (hN : ∀ ω, FaultGround (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω)
      (v0 "dim") ab mb ma (env ω) iqArtifact.prog (N ω) (qs ω))
    (hlt : ∀ ω, ∀ q ∈ qs ω, q < 1)
    (hΛ : ∀ ω, ((qs ω).map (fun q ↦ q / (1 - q))).sum ≤ Λ)
    (ρ : Ω → DensityMat (v0 "dim")) (hvρ : ∀ ω, ValidState (ρ ω))
    (ha : ∀ ω, StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim")
      iqRow.assumes (ρ ω))
    (hcl : ∀ ω, FormalRV.QParamSpecPPM.Junk.CleanOn (v0 "dim") (pool ma mb (mb + r ω)) (ρ ω))
    -- the paper's point
    (hW0 : v0 "w0" = 18) (hnW : v0 "nWin" = 28) (hwW : v0 "wWin" = 16)
    (hordR : v0 "ordR" = Resource.Logical.secpOrder) (hden : v0 "pGoodDen" = 10 ^ 6) :
    val ≤
      ∑ ω, w ω *
        (eventProb iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim") (N ω (ρ ω)) iqEvent).re := by
  obtain ⟨ω0, -⟩ : (Finset.univ : Finset Ω).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.sum_empty] at hw1
    exact zero_ne_one hw1
  have hreq0 : SProp'.holds iqDefs (F + 6) (c ω0) iqTop.requires := by
    have h := hreq ω0
    rwa [row_clauses.1, row_defs] at h
  have A0 := iqAdm_withNum (Admission.iq_adm_of_requires (F + 6) (c ω0) _ (hv ω0) hreq0)
  have hn2 : v0 "nb" + 2 ≤ v0 "w0" + v0 "nWin" * v0 "wWin" :=
    (iq_req_of_requires (F + 6) (c ω0) _ (hv ω0) hreq0).n2
  exact ionq_mean_at_point F v0 num aenv env c hv hargs hrecord harr hreq hsynEq hwL hwT hfuel
    (by rw [hS.kappa]; norm_num) (by rw [hS.delta]; norm_num) ht2
    (by rw [hS.d0, hS.hwid]; norm_num) W ha₁ ha₂ ha₃ Gpt hord off htab w hw0 hw1
    pf val s0 Λ eΛ hexp hpf hval0 hval hs0
    (hp_of_int v0 aenv (v0 "dim") A0 hP (by simp only [iqNA, iqNE]; omega)
      w hw0 _ hpInt)
    Cs hCs hnum D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites hrec N qs hN hlt
    hΛ ρ hvρ ha hcl hW0 hnW hwW hordR hden

#verify_clean ionq_mean_success
#verify_clean ionq_mean_success_runs
#verify_clean ionq_mean_at_point
#verify_clean hp_of_int
#verify_clean ionq_mean_at_point_int


/-- **The paper's masks at the paper's point**: at least `r − 2^18` first-window masks and
`r − 2^16` per table, so some. -/
theorem omega_counts (v0 : String → Nat) [Fact (Exact.iqP v0).Prime] (hW0 : v0 "w0" = 18)
    (hwW : v0 "wWin" = 16) (hordR : v0 "ordR" = Resource.Logical.secpOrder) :
    0 < v0 "ordR" - 2 ^ 18 ∧ 0 < v0 "ordR" - 2 ^ 16 ∧
      v0 "ordR" - 2 ^ 18 ≤ Fintype.card (Failure.S0 v0 (v0 "ordR")) ∧
      (∀ m : Fin (v0 "nWin"), v0 "ordR" - 2 ^ 16 ≤ Fintype.card (Failure.MT v0 (v0 "ordR") m)) ∧
      0 < Fintype.card (Failure.Omega v0 (v0 "ordR")) := by
  have hr18 : 0 < v0 "ordR" - 2 ^ 18 := by rw [hordR]; unfold Resource.Logical.secpOrder; norm_num
  have hr16 : 0 < v0 "ordR" - 2 ^ 16 := by rw [hordR]; unfold Resource.Logical.secpOrder; norm_num
  have hS0 : v0 "ordR" - 2 ^ 18 ≤ Fintype.card (Failure.S0 v0 (v0 "ordR")) := by
    have := Failure.card_S0_ge (v := v0) (r := v0 "ordR"); rwa [hW0] at this
  have hMT : ∀ m : Fin (v0 "nWin"), v0 "ordR" - 2 ^ 16 ≤
      Fintype.card (Failure.MT v0 (v0 "ordR") m) := fun m ↦ by
    have := Failure.card_MT_ge (v := v0) (r := v0 "ordR") m; rwa [hwW] at this
  refine ⟨hr18, hr16, hS0, hMT, ?_⟩
  rw [Fintype.card_prod, Fintype.card_pi]
  refine Nat.mul_pos (by omega) (Finset.prod_pos fun m _ ↦ ?_)
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_pos (by have := hMT m; omega) (Fact.out : (Exact.iqP v0).Prime).pos

open scoped Classical in
/-- **The failure bound over the paper's masks at the paper's windows**, uniformly weighted
(`Failure/Sample.hp_masks` on secp256k1's field), before the GCD's counts are bounded. -/
theorem hp_masks_point (v0 : String → Nat) [Fact (Exact.iqP v0).Prime] (hS : Exact.IqField v0)
    (W : WeierstrassCurve.Affine (ZMod (Exact.iqP v0)))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (Gpt : W.Point)
    (hord : addOrderOf Gpt = v0 "ordR") (aenv : Failure.Omega v0 (v0 "ordR") → ArrEnv)
    (hmask : ∀ ω, Failure.MaskedArrays (aenv ω) v0 W Gpt (Failure.offOf ω) (Failure.ROf ω))
    (hW0 : v0 "w0" = 18) (hnW : v0 "nWin" = 28) (hwW : v0 "wWin" = 16)
    (hordR : v0 "ordR" = Resource.Logical.secpOrder) (e : Pair (iqNA v0) (iqNE v0 - iqNA v0)) :
    ∑ ω, (1 / (Fintype.card (Failure.Omega v0 (v0 "ordR")) : ℝ)) *
        (if Exact.IqIntEx (aenv ω) v0 (v0 "nWin" + 1)
          (expWord (iqNA v0) (iqNE v0 - iqNA v0) e) then 0 else 1) ≤
      (v0 "nWin" : ℝ) * ((Failure.winA (Failure.winPar v0) : ℝ) / (v0 "ordR" - 2 ^ 18 : ℕ) +
        (Failure.winR (Failure.winPar v0) : ℝ) / Exact.iqP v0 +
        4 * ((Failure.QD (Failure.winPar v0) + Failure.QM (Failure.winPar v0) : ℕ) : ℝ) /
          (((v0 "ordR" - 2 ^ 18 : ℕ) : ℝ) * ((v0 "ordR" - 2 ^ 16 : ℕ) : ℝ))) := by
  obtain ⟨hr18, hr16, hS0, hMT, -⟩ := omega_counts v0 hW0 hwW hordR
  have hE : expWord (iqNA v0) (iqNE v0 - iqNA v0) e <
      2 ^ FormalRV.Audit.Shared.Semiclassical.blkPos (iqWid v0) (v0 "nWin" + 1) := by
    have hNE : iqNA v0 ≤ iqNE v0 := by
      simp only [iqNA, iqNE]; rw [hS.nb, hW0, hnW, hwW]; norm_num
    rw [FormalRV.Audit.IonQ.Driver.iqPos_last v0]
    exact lt_of_lt_of_eq (FormalRV.Audit.IonQ.Success.expWord_lt _ _ e)
      (by congr 1; omega)
  exact Failure.hp_masks (Failure.winFacts_secp hS ha₁ ha₂ ha₃) hord hmask _ _ hS0 hMT hr18 hr16
    _ hE

open scoped Classical in
/-- **The paper's point over the paper's masks**: `ionq_mean_at_point_int` with the samples the
paper's randomized window setup (`Failure/Sample.Omega`: the first window's mask, each point
addition's table mask and mask `R`), uniformly weighted, the arrays the paper's
(`Failure/Masks.MaskedArrays`), and the failure bound proved (`Failure/Sample.hp_masks`,
`Failure/Secp.pf_secp`) from the two premises the paper leaves to a Monte Carlo estimate: the
recorded division and the recorded multiplication each fail on at most a fraction `0.000149304` of
their input pairs `(u, v)`, `u ≠ 0` (`Failure/WindowCount.QD`, `QM`, statements about integers).
At secp256k1's values and with the budget `0.30731`: at least `0.4066`. -/
theorem ionq_mean_at_point_masks
    (F : Nat) (v0 : String → Nat) [Fact (Exact.iqP v0).Prime]
    (num : Failure.Omega v0 (v0 "ordR") → Nat)
    (aenv : Failure.Omega v0 (v0 "ordR") → ArrEnv) (env : Failure.Omega v0 (v0 "ordR") → VarEnv)
    (c : Failure.Omega v0 (v0 "ordR") → Ctx)
    (hv : ∀ ω name, (c ω).lookupVar name = (withNum v0 (num ω) name : ℂ))
    (hargs : ∀ ω name, name ≠ "dim" →
      (GExpr.var name).eval (env ω) (aenv ω) = withNum v0 (num ω) name)
    (hrecord : ∀ ω, ∃ width, iqRow.qWidth = some width ∧
      (c ω).recBase = toN (SExpr.evalF iqRow_defs (F + 6) (c ω) width))
    (harr : ∀ ω nm, countA.contains nm = true → ∀ r,
      (c ω).lookupArr nm r = (FormalRV.Symbolic.tableOf (aenv ω) nm r : ℂ))
    (hreq : ∀ ω, SProp'.holds iqRow_defs (F + 6) (c ω) iqRow.requires)
    (hsynEq : ∀ ω k, ((c ω).lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ ω d, (ctDepthL d : ℝ) ≤ ((c ω).lookupArr "synthBits" d).re)
    (hwT : ∀ ω d, (ctDepthT d : ℝ) ≤ ((c ω).lookupArr "tSynth" d).re)
    (hfuel : ∀ ω, ∃ f₀ G₀,
      inst iqArtifact.gadgets (aenv ω) f₀ (env ω) iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    -- the values of secp256k1's run the arithmetic reads
    (hS : Exact.IqSecp v0)
    -- the curve: a prime field, a curve with `a₁ = a₂ = a₃ = 0`, a generator of order `ordR`
    (W : WeierstrassCurve.Affine (ZMod (Exact.iqP v0)))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (Gpt : W.Point)
    (hord : addOrderOf Gpt = v0 "ordR")
    -- the paper's arrays for each sample of the masks
    (hmask : ∀ ω, Failure.MaskedArrays (aenv ω) v0 W Gpt (Failure.offOf ω) (Failure.ROf ω))
    -- the two premises left: the recorded GCD's division and multiplication fail on at most a
    -- fraction `0.000149304` of their input pairs (the paper's Monte Carlo estimate)
    (hQD : (Failure.QD (Failure.winPar v0) : ℝ) ≤
      149304 / 10 ^ 9 * ((Exact.iqP v0 : ℝ) * (Exact.iqP v0 - 1)))
    (hQM : (Failure.QM (Failure.winPar v0) : ℝ) ≤
      149304 / 10 ^ 9 * ((Exact.iqP v0 : ℝ) * (Exact.iqP v0 - 1)))
    -- the command each run's source eventually lowers to, and the run's bound
    (Cs : Failure.Omega v0 (v0 "ordR") → BaseCom (v0 "dim"))
    (hCs : ∀ ω, GAt iqInlinedGadgets (aenv ω) (v0 "dim") (env ω) 0 iqInlinedProgram (Cs ω))
    (hnum : ∀ ω, (num ω : ℝ) ≤ (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) ∧
      (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) < num ω + 1)
    -- the machine, each run's footprint and realisation
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v0 + iqNE v0 ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v0 "dim")
    (f F' sites r : Failure.Omega v0 (v0 "ordR") → Nat)
    (hfit : ∀ ω, groundFit (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω) ab mb ma
      (env ω) iqArtifact.prog = some (sites ω, r ω))
    (hsites : ∀ ω, sites ω ≤ Bmax) (hrec : ∀ ω, r ω ≤ Rmax)
    (N : Failure.Omega v0 (v0 "ordR") → Square (v0 "dim") → Square (v0 "dim"))
    (qs : Failure.Omega v0 (v0 "ordR") → List ℝ)
    (hN : ∀ ω, FaultGround (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω)
      (v0 "dim") ab mb ma (env ω) iqArtifact.prog (N ω) (qs ω))
    (hlt : ∀ ω, ∀ q ∈ qs ω, q < 1)
    (hΛ : ∀ ω, ((qs ω).map (fun q ↦ q / (1 - q))).sum ≤ 30731 / 100000)
    (ρ : Failure.Omega v0 (v0 "ordR") → DensityMat (v0 "dim")) (hvρ : ∀ ω, ValidState (ρ ω))
    (ha : ∀ ω, StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim")
      iqRow.assumes (ρ ω))
    (hcl : ∀ ω, FormalRV.QParamSpecPPM.Junk.CleanOn (v0 "dim") (pool ma mb (mb + r ω)) (ρ ω))
    -- the paper's point
    (hW0 : v0 "w0" = 18) (hnW : v0 "nWin" = 28) (hwW : v0 "wWin" = 16)
    (hordR : v0 "ordR" = Resource.Logical.secpOrder) (hden : v0 "pGoodDen" = 10 ^ 6) :
    (4066 : ℝ) / 10 ^ 4 ≤
      ∑ ω, (1 / (Fintype.card (Failure.Omega v0 (v0 "ordR")) : ℝ)) *
        (eventProb iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim") (N ω (ρ ω)) iqEvent).re := by
  obtain ⟨-, -, -, -, hcard⟩ := omega_counts v0 hW0 hwW hordR
  have hcardR : (0 : ℝ) < Fintype.card (Failure.Omega v0 (v0 "ordR")) := by exact_mod_cast hcard
  exact ionq_mean_at_point_int F v0 num aenv env c hv hargs hrecord harr hreq hsynEq hwL hwT hfuel
    hS.toIqField (Exact.iqPoint_secp hS) (by rw [hS.gTr]; norm_num)
    W ha₁ ha₂ ha₃ Gpt hord Failure.offOf (fun ω ↦ (hmask ω).tab) _
    (fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
    Resource.Logical.pFail (4066 / 10 ^ 4) (55297 / 100000) (30731 / 100000) (135977 / 100000)
    exp_30731_le (by unfold Resource.Logical.pFail; norm_num) (by norm_num) (by norm_num)
    (by unfold Resource.Logical.pFail; norm_num)
    (fun e ↦ (hp_masks_point v0 hS.toIqField W ha₁ ha₂ ha₃ Gpt hord aenv hmask hW0 hnW hwW hordR
      e).trans (Failure.pf_secp hS hnW hordR hQD hQM))
    Cs hCs hnum D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites hrec N qs hN hlt
    hΛ ρ hvρ ha hcl hW0 hnW hwW hordR hden

open scoped Classical in
/-- **The paper's point over the paper's masks, the replays proved**: as
`ionq_mean_at_point_masks`, with the recorded GCD's division and multiplication bounded by their
records (`Failure/GcdCount.card_QD_le`, `card_QM_le`): the only premise left is that the binary
GCD's record of `u` is inexact or not generic (`Failure/GcdCount.RecGen`) on at most the paper's
fraction `0.000149304` of the inputs `u ≠ 0` (`Failure/GcdCount.RB`, a statement about the GCD of
`p` and `u` alone), and the failure bound is `0.03353` (`Failure/Secp.pf_rec_secp`).  At
secp256k1's values and with the budget `0.30731`: at least `0.4065`. -/
theorem ionq_mean_at_point_rec
    (F : Nat) (v0 : String → Nat) [Fact (Exact.iqP v0).Prime]
    (num : Failure.Omega v0 (v0 "ordR") → Nat)
    (aenv : Failure.Omega v0 (v0 "ordR") → ArrEnv) (env : Failure.Omega v0 (v0 "ordR") → VarEnv)
    (c : Failure.Omega v0 (v0 "ordR") → Ctx)
    (hv : ∀ ω name, (c ω).lookupVar name = (withNum v0 (num ω) name : ℂ))
    (hargs : ∀ ω name, name ≠ "dim" →
      (GExpr.var name).eval (env ω) (aenv ω) = withNum v0 (num ω) name)
    (hrecord : ∀ ω, ∃ width, iqRow.qWidth = some width ∧
      (c ω).recBase = toN (SExpr.evalF iqRow_defs (F + 6) (c ω) width))
    (harr : ∀ ω nm, countA.contains nm = true → ∀ r,
      (c ω).lookupArr nm r = (FormalRV.Symbolic.tableOf (aenv ω) nm r : ℂ))
    (hreq : ∀ ω, SProp'.holds iqRow_defs (F + 6) (c ω) iqRow.requires)
    (hsynEq : ∀ ω k, ((c ω).lookupArr "synthEps" k).re = ctDepthEps k)
    (hwL : ∀ ω d, (ctDepthL d : ℝ) ≤ ((c ω).lookupArr "synthBits" d).re)
    (hwT : ∀ ω d, (ctDepthT d : ℝ) ≤ ((c ω).lookupArr "tSynth" d).re)
    (hfuel : ∀ ω, ∃ f₀ G₀,
      inst iqArtifact.gadgets (aenv ω) f₀ (env ω) iqArtifact.prog = some G₀ ∧ f₀ ≤ F + 6)
    -- the values of secp256k1's run the arithmetic reads
    (hS : Exact.IqSecp v0)
    -- the curve: a prime field, a curve with `a₁ = a₂ = a₃ = 0`, a generator of order `ordR`
    (W : WeierstrassCurve.Affine (ZMod (Exact.iqP v0)))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (Gpt : W.Point)
    (hord : addOrderOf Gpt = v0 "ordR")
    -- the paper's arrays for each sample of the masks
    (hmask : ∀ ω, Failure.MaskedArrays (aenv ω) v0 W Gpt (Failure.offOf ω) (Failure.ROf ω))
    -- the one premise left: the binary GCD's record of `u` is inexact or not generic on at most a
    -- fraction `0.000149304` of the inputs `u ≠ 0` (the paper's Monte Carlo fraction)
    (hRB : (Failure.RB (Failure.winPar v0) : ℝ) ≤ 149304 / 10 ^ 9 * ((Exact.iqP v0 : ℝ) - 1))
    -- the command each run's source eventually lowers to, and the run's bound
    (Cs : Failure.Omega v0 (v0 "ordR") → BaseCom (v0 "dim"))
    (hCs : ∀ ω, GAt iqInlinedGadgets (aenv ω) (v0 "dim") (env ω) 0 iqInlinedProgram (Cs ω))
    (hnum : ∀ ω, (num ω : ℝ) ≤ (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) ∧
      (v0 "pGoodDen" : ℝ) * iqGoodProb v0 (Cs ω) < num ω + 1)
    -- the machine, each run's footprint and realisation
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : iqR0 v0 + iqNE v0 ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < v0 "dim")
    (f F' sites r : Failure.Omega v0 (v0 "ordR") → Nat)
    (hfit : ∀ ω, groundFit (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω) ab mb ma
      (env ω) iqArtifact.prog = some (sites ω, r ω))
    (hsites : ∀ ω, sites ω ≤ Bmax) (hrec : ∀ ω, r ω ≤ Rmax)
    (N : Failure.Omega v0 (v0 "ordR") → Square (v0 "dim") → Square (v0 "dim"))
    (qs : Failure.Omega v0 (v0 "ordR") → List ℝ)
    (hN : ∀ ω, FaultGround (ctPolicy (aenv ω)) iqArtifact.gadgets (f ω) (F' ω) (aenv ω)
      (v0 "dim") ab mb ma (env ω) iqArtifact.prog (N ω) (qs ω))
    (hlt : ∀ ω, ∀ q ∈ qs ω, q < 1)
    (hΛ : ∀ ω, ((qs ω).map (fun q ↦ q / (1 - q))).sum ≤ 30731 / 100000)
    (ρ : Failure.Omega v0 (v0 "ordR") → DensityMat (v0 "dim")) (hvρ : ∀ ω, ValidState (ρ ω))
    (ha : ∀ ω, StateAssertionHolds iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim")
      iqRow.assumes (ρ ω))
    (hcl : ∀ ω, FormalRV.QParamSpecPPM.Junk.CleanOn (v0 "dim") (pool ma mb (mb + r ω)) (ρ ω))
    -- the paper's point
    (hW0 : v0 "w0" = 18) (hnW : v0 "nWin" = 28) (hwW : v0 "wWin" = 16)
    (hordR : v0 "ordR" = Resource.Logical.secpOrder) (hden : v0 "pGoodDen" = 10 ^ 6) :
    (4065 : ℝ) / 10 ^ 4 ≤
      ∑ ω, (1 / (Fintype.card (Failure.Omega v0 (v0 "ordR")) : ℝ)) *
        (eventProb iqRow_defs (F + 6) (zeroCtx F (c ω)) (v0 "dim") (N ω (ρ ω)) iqEvent).re := by
  obtain ⟨-, -, -, -, hcard⟩ := omega_counts v0 hW0 hwW hordR
  have hcardR : (0 : ℝ) < Fintype.card (Failure.Omega v0 (v0 "ordR")) := by exact_mod_cast hcard
  exact ionq_mean_at_point_int F v0 num aenv env c hv hargs hrecord harr hreq hsynEq hwL hwT hfuel
    hS.toIqField (Exact.iqPoint_secp hS) (by rw [hS.gTr]; norm_num)
    W ha₁ ha₂ ha₃ Gpt hord Failure.offOf (fun ω ↦ (hmask ω).tab) _
    (fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
    (3353 / 100000) (4065 / 10 ^ 4) (55275 / 100000) (30731 / 100000) (135977 / 100000)
    exp_30731_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun e ↦ (hp_masks_point v0 hS.toIqField W ha₁ ha₂ ha₃ Gpt hord aenv hmask hW0 hnW hwW hordR
      e).trans (Failure.pf_rec_secp hS hnW hordR hRB))
    Cs hCs hnum D Bmax Rmax ab mb ma hdata hD hA hR hM f F' sites r hfit hsites hrec N qs hN hlt
    hΛ ρ hvρ ha hcl hW0 hnW hwW hordR hden

#verify_clean ionq_mean_at_point_masks
#verify_clean ionq_mean_at_point_rec

end FormalRV.Audit.IonQ.Compilation
