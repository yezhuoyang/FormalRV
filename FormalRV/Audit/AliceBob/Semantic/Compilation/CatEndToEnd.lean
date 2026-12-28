import FormalRV.Audit.AliceBob.Semantic.Compilation.EndToEnd
import FormalRV.Audit.AliceBob.Semantic.Compilation.CatStage
import FormalRV.Audit.AliceBob.Semantic.Clean.Program
import FormalRV.Descent.Passes.CczLeaf.AndEndpoint
import FormalRV.QParamPPM.Quarter.QuarterRotPin

/-!
# `AliceBobCat.qppm` meets `alicebob`, end to end

The cat-form stage (`CatStage`) is the pass chain's compilation of `AliceBob.prog` under the
Toffoli form `.andOpen`: each Toffoli an AND into its target, which is correct only when the target
is `|0⟩`. `cat_artifact_meets_spec_e2e` is `artifact_meets_spec_e2e` (`EndToEnd`) for that stage,
with the same hypotheses, through `endpoint_spec_and` (`CczLeaf/AndElim`), whose clean premise is
proved here rather than assumed:

* `cleanLay`, `cleanLay_ok`, `cleanLay_env`: the register's layout at the values `u`, its facts
  from the numeric layout of the row's `requires` (`ab_top_num`, `ab_top_numX`), and the
  environment reading it;
* `zeroKnow`, `zeroKnow_holds`: the row's `assumes` puts every wire below `dim` at `0`;
* `source_ccx_clean`: on the valid inputs meeting the row's `assumes`, at every parameter point
  meeting its `requires`, every Toffoli of every execution of the source finds its target at `0`:
  the clean contract of the program body (`Clean/Program.abProgram_clean`) through
  `CleanJ.ccxClean`;
* `cat_artifact_meets_row_e2e`: the composition for any row the source's executions meet with clean
  Toffoli targets: the cat stage's pins, `CliffordT.ground_endpoint_ct_and`, the admission
  `source_admitted`, and `endpoint_spec_and`;
* `cat_artifact_meets_spec_e2e`: at `abtrow`, with the source row `source_semantic` and the clean
  premise `source_ccx_clean`;
* `ldpc_cat_artifact_meets_spec_e2e`: the same for `AliceBobLdpcCat.qppm`, whose gadgets and body
  are those of `AliceBobCat.qppm` (`ldpc_cat_artifact_gadgets`, `ldpc_cat_artifact_program`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.AliceBob.Compilation

open FormalRV.Audit.Gidney2025
open HoareDlogTables (Tables)
open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps)
open FormalRV.QParamPPM.MeasureResetCore (SuppAt)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open ResourceProof (gDefs)
open FormalRV.Audit.Gidney2025.TopFramed
open FormalRV.Audit.Gidney2025.Compilation.Admission (TopNumX)
open FormalRV.Audit.AliceBob.Semantic.Top (abtrow abtrow_assumes)
open FormalRV.Audit.AliceBob.Semantic.Success (ab_top_num)
open FormalRV.Audit.AliceBob.Semantic.Admission (ab_top_numX)
open FormalRV.Audit.AliceBob.Semantic.Clean (Lay)

/-- The layout of the register of `AliceBob.prog` at the values `u` of its parameters. -/
def cleanLay (u : String → Nat) : Lay where
  D := u "D"
  cl := u "cl"
  f := u "f"
  ell := u "ell"
  W1 := u "W1"
  w1 := u "w1"
  w3 := u "w3"
  W3b := u "W3b"
  w4 := u "w4"
  W4 := u "W4"
  W3a := u "W3a"
  dlogBase := u "dlogBase"
  accBase := u "accBase"
  resBase := u "resBase"
  helpBase := u "helpBase"
  addrBase := u "addrBase"
  ppBase := u "ppBase"
  top := u "top"
  recBase := u "recBase"

/-- The layout facts the clean contracts read, from the numeric layout of the row's `requires`. -/
theorem cleanLay_ok (u : String → Nat) (N : TopNum u) (X : TopNumX u) : (cleanLay u).Ok where
  hcl := N.cl2
  hclD := N.clD
  hf := N.f1
  hell := X.ell
  hdlog := N.dlogAcc
  hacc := N.accRes
  hres := N.resHelp
  hhelp := N.helpAddr
  haddr := by have := N.addrPP; simp only [cleanLay]; omega
  hpp := le_trans (Nat.le_add_right _ _) N.ppTop
  hrec := by
    have h := N.recs
    simp only [cleanLay]
    generalize (u "mx" - 1) * (u "gradBits" - 1) = p₁ at h
    generalize (u "my" - 1) * (u "gradBits" - 1) = p₂ at h
    omega
  hw1 := N.w1
  hw3 := N.w3
  hw4 := X.w4
  ha1 := N.addrPP
  ha3 := X.addrPP3
  ha4 := X.addrPP4
  hp1 := N.ppTop
  hp3 := X.ppTop3
  hp4 := X.ppTop4
  hres3 := X.resHelp3
  hres4 := X.resAddr4
  hW3a := N.W3a2

/-- The program's environment reads the layout's parameters. -/
theorem cleanLay_env (u : String → Nat) (env : VarEnv) (aenv : ArrEnv)
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s) : (cleanLay u).Env env aenv :=
  ⟨hv _, hv _, hv _, hv _, hv _, hv _, hv _, hv _, hv _, hv _, hv _, hv _, hv _, hv _, hv _, hv _,
    hv _, hv _, hv _⟩

/-- A register at `|0⟩`: every wire below `n` known at `0`, no agreement. -/
def zeroKnow (n : Nat) : Know := ⟨fun w ↦ if w < n then some false else none, fun _ ↦ none⟩

/-- **The row's `assumes` puts the register at `|0⟩`**: every wire below `dim` is supported at
`0`. -/
theorem zeroKnow_holds (F : Nat) (c : Ctx) (u : String → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (ρ : DensityMat (u "dim"))
    (h : AssertionHolds gDefs (topFuel F u) c (u "dim") abtrow.assumes ρ) :
    (zeroKnow (u "dim")).Holds ρ := by
  have hrange : Band.wires gDefs (topFuel F u) c (.range .q (.lit 0) (.var "dim")) =
      List.range (u "dim") := by
    rw [wires_range_q _ _ _ _ _ 0 (u "dim") (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hu "dim")),
      Nat.sub_zero, strideWires_zero_one]
  have hAs : AssertionHolds gDefs (topFuel F u) c (u "dim") trow.assumes ρ := by
    rw [← abtrow_assumes]
    exact h
  have hρ' : bandProj (u "dim") (List.range (u "dim")) (fun _ ↦ false) * ρ *
      (bandProj (u "dim") (List.range (u "dim")) (fun _ ↦ false))ᴴ = ρ := by
    have h := hAs
    unfold AssertionHolds at h
    rw [TopFramed.trow_assumes] at h
    change satisfiesWriter gDefs (topFuel F u) c (u "dim")
      (.ketConst false (.range .q (.lit 0) (.var "dim"))) ρ at h
    unfold satisfiesWriter at h
    simp only [Writer.proj, hrange] at h
    exact h
  have hin := clean_input (u "dim") ρ hρ'
  refine ⟨fun w b hw ↦ ?_, fun t a ht ↦ by simp [zeroKnow] at ht⟩
  simp only [zeroKnow] at hw
  split_ifs at hw with hwd
  cases hw
  rw [hin]
  have h0 := FormalRV.QParamPPM.QuarterRotPin.suppAt_f_to_vec_outer (u "dim") w hwd (fun _ ↦ false)
  show BaseUCom.proj w (u "dim") false * (_ • outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)) *
    BaseUCom.proj w (u "dim") false = _ • outerOf (u "dim") (fun _ ↦ false) (fun _ ↦ false)
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ h0

/-- **Every Toffoli of every execution of the source finds its target at `0`**, on the valid inputs
that meet the row's `assumes`, at every parameter point meeting the row's `requires`: the clean
contract of the program body (`Clean.abProgram_clean`) from the register at `|0⟩`
(`zeroKnow_holds`), through `CleanJ.ccxClean`. -/
theorem source_ccx_clean (F : Nat) (c : Ctx) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires) :
    ∀ Cs : BaseCom (u "dim"), GAt abSourceGadgets aenv (u "dim") env 0 abSourceProgram Cs →
      CcxClean (fun ρ ↦ ValidState ρ ∧
        StateAssertionHolds gDefs (topFuel F u) c (u "dim") abtrow.assumes ρ) Cs := by
  intro Cs hg
  have N := ab_top_num _ c u hu hr
  have X := ab_top_numX _ c u hu hr
  -- every lane and every record below `recBase` is a wire of the register
  have key : ∀ e, e ≤ u "recBase" →
      ZeroOn (zeroKnow (u "dim")) ((cleanLay u).W (u "top") e) := by
    intro e he w hw
    have h2 := N.topDim
    have h3 := N.recTop
    have h4 := N.recDim
    have h5 : u "ppBase" ≤ u "top" := le_trans (Nat.le_add_right _ _) N.ppTop
    have h6 := N.dlogAcc
    have h7 := N.accRes
    have h8 := N.resHelp
    have h9 := N.helpAddr
    have h10 := N.addrPP
    simp only [Lay.W, Lay.Z, Bool.or_eq_true, decide_eq_true_eq] at hw
    simp only [cleanLay] at hw
    have hw' : w < u "dim" := by
      generalize u "P" * ((u "W3a" - 2) * u "W3b" + 2) = p₀ at h3
      omega
    simp [zeroKnow, hw']
  refine (fun hrecs ↦ CleanJ.ccxClean (gadgetsOK_of_b source_gadgets_ok)
    (FormalRV.Audit.AliceBob.Semantic.Clean.abProgram_clean (cleanLay u) (cleanLay_ok u N X) env
      (cleanLay_env u env aenv hv) (u "P") (u "maskBits") (u "m") (u "expBase") (u "mx") (u "my")
      (u "gradBits") (hv _) (hv _) N.mbf (hv _) (hv _) (hv _) (hv _) (hv _) ((hv _).trans N.gb)
      N.expDlog N.mxy N.mx1 N.my1 N.g2 N.gD hrecs (zeroKnow (u "dim")) (key _ hrecs)) hg
    (fun ρ hρ ↦ zeroKnow_holds F c u hu ρ hρ.2.1)) ?_
  have h1 := N.recs
  rw [N.cbv] at h1
  simp only [OnePrimeFramed.pW, OnePrimeFramed.l2W, HoareLoop3Coherent.spanN,
    HoareUnloop3RecordSource.fourthWidth, OnePrimeFramed.u3W, HoareTailRow.tailWidth,
    HoareLoop1LookupContract.recordStride, HoareTailRow.relStride] at h1
  simp only [cleanLay]
  omega

/-- **`AliceBobCat.qppm` meets any row its source's executions meet with clean Toffoli targets**,
at every parameter point meeting the `requires` of `abtrow`, within the certified synthesis budget
`Σ ctEps`: the pins of the cat stage (`CatStage`), the endpoint of the AND form under the
Clifford+T policy (`CliffordT.ground_endpoint_ct_and`), the admission from the contracts
(`source_admitted`), and `endpoint_spec_and` with the source row `hsrc` and the clean premise
`hclean`. -/
theorem cat_artifact_meets_row_e2e (b : SpecBlock) (de : DefEnv) (fuel : Nat) (cr : Ctx)
    (FL : Nat) (c : Ctx) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs FL c abtrow.requires)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim")
    (hsrc : ∀ Cs : BaseCom (u "dim"),
      GAt abSourceGadgets aenv (u "dim") env 0 abSourceProgram Cs →
        SemanticAt b de fuel cr (u "dim") Cs)
    (hclean : ∀ Cs : BaseCom (u "dim"),
      GAt abSourceGadgets aenv (u "dim") env 0 abSourceProgram Cs →
        CcxClean (fun ρ ↦ ValidState ρ ∧ StateAssertionHolds de fuel cr (u "dim") b.assumes ρ)
          Cs) :
    (∃ f F' sites r, groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) catArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        catArtifact.prog = some actual ∧
      inst catArtifact.gadgets aenv f env catArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt b de fuel cr (u "dim") D (pool ma mb (mb + r)) ε actual := by
  -- admission, from the contracts
  have hadm := source_admitted D aenv FL c u hu hr env hv hdata
  -- the pins and the endpoint
  have hT := cat_program_is_the_compilation
  rw [cat_source_program] at hT
  obtain ⟨T0, hT0, hTp⟩ := Option.map_eq_some_iff.mp hT
  have hg := cat_gadgets_are_the_compilation
  rw [cat_source_gadgets, compileGadgetsW_raw false .andOpen] at hg
  obtain ⟨L, hL, hLp⟩ := Option.map_eq_some_iff.mp hg
  have hlib : LibCompiledW false .andOpen abSourceGadgets L :=
    libCompiledW_raw false .andOpen abSourceGadgets L hL
      (fun d hd ↦ List.all_eq_true.mp source_shift_free.2 d hd)
  have hE := CliffordT.ground_endpoint_ct_and false abSourceGadgets L aenv (u "dim") D Bmax Rmax
    ab mb ma env abSourceProgram T0 (gadgetsOK_of_b source_gadgets_ok) hlib hT0
    source_shift_free.1 hD hA hR hM _ hadm
  refine ⟨?_, fun f F' sites r hfit hsites hrec ↦ ?_⟩
  · obtain ⟨f, F', sites, r, h⟩ := hE.1
    rw [hLp, hTp] at h
    exact ⟨f, F', sites, r, h⟩
  have hfit' : groundFit (ctPolicy aenv) (printedLib L) f F' aenv ab mb ma env (printed T0) =
      some (sites, r) := by rw [hLp, hTp]; exact hfit
  obtain ⟨actual, ε, Gp, hden, hinst, hε, happ⟩ :=
    endpoint_spec_and hE hsrc hclean f F' sites r hfit' hsites hrec
  rw [hLp, hTp] at hden hinst
  exact ⟨actual, ε, Gp, hden, hinst, hε, happ⟩

/-- **`AliceBobCat.qppm` meets `alicebob` at every parameter point meeting the row's `requires`**,
within the certified synthesis budget `Σ ctEps`, under the paper's Assumption 2, with no admission,
synthesis, footprint or clean-target hypothesis: the hypotheses of `artifact_meets_spec_e2e`, the
cat artifact, the Toffoli form `.andOpen`, and the clean premise proved (`source_ccx_clean`). -/
theorem cat_artifact_meets_spec_e2e
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) catArtifact.gadgets f F' aenv ab mb ma env
      catArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) catArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        catArtifact.prog = some actual ∧
      inst catArtifact.gadgets aenv f env catArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt abtrow gDefs (topFuel F u) c (u "dim") D (pool ma mb (mb + r)) ε actual :=
  cat_artifact_meets_row_e2e abtrow gDefs (topFuel F u) c (topFuel F u) c u aenv env hu hv hr D
    Bmax Rmax ab mb ma hdata hD hA hR hM
    (source_semantic F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2 hmargin D 12
      (by omega) (source_admitted D aenv (topFuel F u) c u hu hr env hv hdata))
    (source_ccx_clean F c u aenv env hu hv hr)

/-- **`AliceBobLdpcCat.qppm` meets `alicebob`** under the same hypotheses: its gadgets and program
body are those of `AliceBobCat.qppm` (`ldpc_cat_artifact_gadgets`, `ldpc_cat_artifact_program`). -/
theorem ldpc_cat_artifact_meets_spec_e2e
    (F : Nat) (c : Ctx) (T : Tables) (u : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (tb : Nat → Nat)
    (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (hrb : c.recBase = u "top")
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hTab : T.At c)
    (hPmA : ∀ n, c.lookupArr "Pmod" n = (arrAt aenv "Pmod" n : ℂ))
    (hPm1A : ∀ n, c.lookupArr "Pm1" n = (arrAt aenv "Pm1" n : ℂ))
    (hT : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hv : ∀ s, (GExpr.var s).eval env aenv = u s)
    (hr : SProp'.holds gDefs (topFuel F u) c abtrow.requires)
    (hA2 : Assumption2 u) (hmargin : SuccessMargin u)
    (D Bmax Rmax ab mb ma : Nat)
    (hdata : u "recTop" ≤ D)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < u "dim") :
    (∃ f F' sites r, groundFit (ctPolicy aenv) ldpcCatArtifact.gadgets f F' aenv ab mb ma env
      ldpcCatArtifact.prog = some (sites, r)) ∧
    ∀ f F' sites r, groundFit (ctPolicy aenv) ldpcCatArtifact.gadgets f F' aenv ab mb ma env
      ldpcCatArtifact.prog = some (sites, r) → sites ≤ Bmax → r ≤ Rmax →
    ∃ (actual : BaseCom (u "dim")) (ε : ℝ) (Gp : List QParamPPMAST),
      groundDenote (ctPolicy aenv) ldpcCatArtifact.gadgets f F' aenv (u "dim") ab mb ma env
        ldpcCatArtifact.prog = some actual ∧
      inst ldpcCatArtifact.gadgets aenv f env ldpcCatArtifact.prog = some Gp ∧
      ε ≤ budget (ctEps aenv) Gp ∧
      ApproxSemanticAt abtrow gDefs (topFuel F u) c (u "dim") D (pool ma mb (mb + r)) ε actual := by
  rw [ldpc_cat_artifact_gadgets, ldpc_cat_artifact_program]
  exact cat_artifact_meets_spec_e2e F c T u aenv env tb hu hrb ht hb hTab hPmA hPm1A hT hv hr hA2
    hmargin D Bmax Rmax ab mb ma hdata hD hA hR hM

#verify_clean cleanLay_ok
#verify_clean zeroKnow_holds
#verify_clean source_ccx_clean
#verify_clean cat_artifact_meets_row_e2e
#verify_clean cat_artifact_meets_spec_e2e
#verify_clean ldpc_cat_artifact_meets_spec_e2e

end FormalRV.Audit.AliceBob.Compilation
