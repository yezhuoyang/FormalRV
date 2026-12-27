import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.ArtifactIsTheCompilation
import FormalRV.Descent.Passes.Admit.AdmitContract
import FormalRV.Audit.SharedGadgets.Semantic.Compilation.Admission.Contracts

/-!
# GE2021 admission contracts

One `Contract` per gadget of `GE2021.prog`: a precondition on its formals, and a rank that
bounds its call depth.  `Q` is the quantum width (every gate and measured qubit lies below it)
and `D` the data width (every record lies in `[Q, D)`).  Every call is identity-placed, so every
precondition fixes the placement offset to `0`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.Compilation.Admission.Contracts`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

variable (Q D : Nat)

variable (ae : ArrEnv)

/-! ## The obligations -/

/-- **A gadget meets its contract**: its body is admitted under its precondition, every call
in it discharged by the callee's contract below the gadget's rank. -/
def GadgetOK (g : String) : Prop :=
  ∀ d, GadgetEnv.find geSourceGadgets g = some d → ∀ R, dict d.body = some R → ∀ env off,
    (K Q D g).pre env off →
      AdmitL (CallK geSourceGadgets ae (K Q D) ((K Q D g).rank env)) (SynthOK D ae) D ae env off R

/-- **A call site from the callee's formals**: the precondition and rank read at the callee's
environment, where each formal is bound to its evaluated argument. -/
theorem callK_intro {g : String} (ps : List String)
    (hps : ∀ d, GadgetEnv.find geSourceGadgets g = some d → d.params = ps)
    (hex : ∃ d, GadgetEnv.find geSourceGadgets g = some d) (hrev : isRev g = false)
    {as : List GExpr} (hlen : ps.length = as.length) {r : Nat} {env : VarEnv}
    (hpre : (K Q D g).pre (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) 0)
    (hr : (K Q D g).rank (ps.zip (as.map (fun e ↦ e.eval env ae)) ++ env) < r) :
    CallK geSourceGadgets ae (K Q D) r g as (.gen (.var "#i")) env 0 := by
  obtain ⟨d, hd⟩ := hex
  have hp := hps d hd
  refine ⟨d, hd, hrev, by rw [hp, hlen], rfl, ?_, ?_⟩
  · simpa only [calleeEnv, hp] using! hpre
  · simpa only [calleeEnv, hp] using! hr

/-! ## Proof tactics -/

open FormalRV.Audit.GidneyEkera2021.Compilation

theorem params_of {g : String} {ps : List String}
    (h : (GadgetEnv.find geSourceGadgets g).map (·.params) = some ps) :
    ∀ d, GadgetEnv.find geSourceGadgets g = some d → d.params = ps := by
  intro d hd
  rw [hd] at h
  simpa using! h

set_option hygiene false in
/-- Unfold a gadget: find it, compute its IR, and read its precondition. -/
scoped macro "gadget_intro" : tactic => `(tactic| (
  intro d hd R hR env off hpre
  simp only [geSourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp [dict, fuse] at hR
  subst hR
  simp only [K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, preCell, preAdder,
      preMasked, preCascade, preMulAcc, preMulAccLow, preMulFromLow, preCopy, prePP, prePPR,
      preFlips, preParity,
      prePhaseup, preUnlookup, preQROM, Runway, preRunwayAt, preRunwayAdd, preLaRwAt,
      Geo, preMulAdd, preMult, preModExp, preExpMeas, preReadout, Disj, pos, span, zone, pieces,
      regW, preShiftUp, preSubRunway, preInsert, preFoldOne, preFold, preCopyFolded] at hpre ⊢))

set_option hygiene false in
/-- Discharge a call site by the callee's contract, leaving its precondition and rank. -/
scoped macro "call_k" ps:term : tactic => `(tactic| (
  refine callK_intro Q D ae $ps (params_of rfl) ⟨_, rfl⟩ (by decide) rfl ?_ ?_ <;>
    simp only [K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.find?, nexpr_eval, preCell, preAdder,
      preMasked, preCascade, preMulAcc, preMulAccLow, preMulFromLow, preCopy, prePP, prePPR,
      preFlips, preParity,
      prePhaseup, preUnlookup, preQROM, Runway, preRunwayAt, preRunwayAdd, preLaRwAt,
      Geo, preMulAdd, preMult, preModExp, preExpMeas, preReadout, Disj, pos, span, zone, pieces,
      regW, preShiftUp, preSubRunway, preInsert, preFoldOne, preFold, preCopyFolded] <;>
    simp))

set_option hygiene false in
/-- The value of a name in the gadget's environment `env`, as `simp` leaves it. -/
scoped macro "lk " s:str : term =>
  `((Option.map (fun x => x.2) (List.find? (fun p => p.1 == $s) env)).getD 0)

/-- A leaf run passes the run and backend checks: arithmetic, then the backend by evaluation. -/
scoped macro "leaf_ok" : tactic => `(tactic| (
  refine Or.inl ⟨?_, by decide⟩
  repeat' apply And.intro
  all_goals (pow_pos; omega)))

set_option hygiene false in
/-- A call site by the callee's contract, the callee's formals computed by evaluation. -/
scoped macro "callk" : tactic => `(tactic| (
  refine callK_intro Q D ae _ (params_of rfl) ⟨_, rfl⟩ (by decide) rfl ?_ ?_ <;>
    simp only [K, val, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip,
      List.zipWith, List.cons_append, List.nil_append, List.find?, nexpr_eval, preCell, preAdder,
      preMasked, preCascade, preMulAcc, preMulAccLow, preMulFromLow, preCopy, prePP, prePPR,
      preFlips, preParity,
      prePhaseup, preUnlookup, preQROM, Runway, preRunwayAt, preRunwayAdd, preLaRwAt,
      Geo, preMulAdd, preMult, preModExp, preExpMeas, preReadout, Disj, pos, span, zone, pieces,
      regW, preShiftUp, preSubRunway, preInsert, preFoldOne, preFold, preCopyFolded] <;>
    simp))

/-- Split the obligations: conjunctions, binders, leaf runs by the run and backend checks, and
arithmetic by `omega` (with every power of two known positive).  Call sites are left open. -/
scoped macro "obl" : tactic => `(tactic| (
  repeat' (first
    | (refine Or.inl ⟨?_, by decide⟩)
    | apply And.intro
    | intro)
  all_goals (try (pow_pos; omega))))

/-- `obl`, then every remaining call site by its callee's contract. -/
scoped macro "auto_adm" : tactic => `(tactic| (obl; all_goals (try (callk; all_goals obl))))

end FormalRV.Audit.GidneyEkera2021.Compilation.Admission
