import FormalRV.Descent.Passes.Ground.GroundChannel
import FormalRV.QParamSpecPPM.PrimitiveRuns.CheckedRunFreshness

/-!
# An admitted source lowers

The pass chain's endpoint states what every command the source executes to satisfies; a source
proof needs one to exist.  This module derives it from the admission: at every parameter point
where the source's IR is admitted (`AdmitL` with `AdmitCall` and `SynthOK`), the source
eventually executes to a command (`GAt`).

* a run is checked, so each of its leaves has a lowering (`GateDictionary.local_rule`) and the
  run executes to their sequence from its depth on (`Admitted.execution`);
* a measurement, a branch, a record parity with an admitted leaf body, loops, placements and
  sequences lower when their parts do;
* a call is admitted one call level down; its body is the regrouped IR up to association
  (`dict_regroup`), and equivalent sources lower together (`SrcEquiv.sound`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- An admitted run has a lowering. -/
theorem admitted_lowers {env : VarEnv} {off : Nat} {c : Circ}
    (h : FormalRV.QParamSpecPPM.RunCertificateProducer.Admitted dim env ae off c) :
    ∃ Cs : BaseCom dim, c.toBaseCom ae dim env off = some Cs := by
  induction h with
  | leaf h =>
      obtain ⟨_, Cs, _, hs, _⟩ := FormalRV.QParamSpecPPM.GateDictionary.local_rule h
      exact ⟨Cs, hs⟩
  | @seq a b _ _ iha ihb =>
      obtain ⟨A, hA⟩ := iha
      obtain ⟨B, hB⟩ := ihb
      exact ⟨Com.useq A B, by simp only [Circ.toBaseCom, hA, hB]⟩

/-- A checked run executes to a command. -/
theorem lowers_run {D : Nat} (hD : D ≤ dim) {env : VarEnv} {off : Nat} {c : Circ}
    (hc : FormalRV.QParamSpecPPM.RunCertificateProducer.check D env ae off c = true) :
    ∃ C : BaseCom dim, GAt gs ae dim env off c C := by
  have hdim := FormalRV.QParamSpecPPM.CheckedRunFreshness.check_mono hD hc
  have hadmit := FormalRV.QParamSpecPPM.RunCertificateProducer.checked dim env ae off c hdim
  obtain ⟨Cs, hs⟩ := admitted_lowers hadmit
  exact ⟨Cs, FormalRV.QParam.depth c, fun g hg ↦ hadmit.execution gs g hg Cs hs⟩

/-- A measurement executes to its command. -/
theorem lowers_measure (env : VarEnv) (off : Nat) (q k : GExpr) :
    GAt gs ae dim env off (.measure q k)
      (FormalRV.QParamSpecPPM.MeasurementCapsule.command dim (off + q.eval env ae)
        (k.eval env ae)) :=
  ⟨1, fun g hg _ ↦ by
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rfl⟩

/-- A loop's trips, each lowering, give the loop's trips as one function. -/
theorem lowers_trips {n : Nat} {P : Nat → BaseCom dim → Prop}
    (h : ∀ k < n, ∃ C, P k C) : ∃ X : Nat → BaseCom dim, ∀ k < n, P k (X k) := by
  classical
  refine ⟨fun k ↦ if hk : k < n then Classical.choose (h k hk) else Com.cskip, fun k hk ↦ ?_⟩
  simp only [hk, dite_true]
  exact Classical.choose_spec (h k hk)

/-- The call rule, as a hypothesis: every admitted call site executes to a command.  Discharged
by induction on the call depth (`callLowers`). -/
def CallLowers (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) : Prop :=
  ∀ (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat),
    admC g as m env off → ∃ C : BaseCom dim, GAt gs ae dim env off (callSrc g as m) C

variable (D : Nat) (hD : D ≤ dim)

set_option linter.unusedSectionVars false in
include hD in
mutual
/-- **An admitted IR list executes to a command.** -/
theorem level_lowers (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (hcall : CallLowers (gs := gs) (ae := ae) (dim := dim) admC) :
    ∀ (is : List (Item Run)) (env : VarEnv) (off : Nat),
      AdmitL admC (SynthOK D ae) D ae env off is →
      ∃ C : BaseCom dim, GAt gs ae dim env off (srcL is) C
  | [], env, off, _ => ⟨Com.cskip, by simp only [srcL]; exact GAt.skip env off⟩
  | [i], env, off, hadm => by
      simp only [srcL]
      exact item_lowers admC hcall i env off hadm.1
  | i :: j :: is, env, off, hadm => by
      simp only [srcL]
      obtain ⟨A, hA⟩ := item_lowers admC hcall i env off hadm.1
      obtain ⟨B, hB⟩ := level_lowers admC hcall (j :: is) env off hadm.2
      exact ⟨_, hA.seq hB⟩

/-- **An admitted IR item executes to a command.** -/
theorem item_lowers (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (hcall : CallLowers (gs := gs) (ae := ae) (dim := dim) admC) :
    ∀ (it : Item Run) (env : VarEnv) (off : Nat),
      AdmitI admC (SynthOK D ae) D ae env off it →
      ∃ C : BaseCom dim, GAt gs ae dim env off (srcI it) C
  | .leaf r, env, off, hadm => by
      simp only [srcI]
      rcases hadm with hr | hr
      · exact lowers_run hD hr.1
      · exact lowers_run hD hr.1
  | .meas q k, env, off, _ => by
      simp only [srcI]
      exact ⟨_, lowers_measure env off q k⟩
  | .cond s b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨B, hB⟩ := level_lowers admC hcall b env off hadm.2.2
      exact ⟨_, GAt.cif_iff.mpr ⟨B, hB, rfl⟩⟩
  | .embed o b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨B, hB⟩ := level_lowers admC hcall b env (off + o.eval env ae) hadm
      exact ⟨B, GAt.embed_iff.mpr hB⟩
  | .loop .asc v lo hi b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨X, hX⟩ := lowers_trips (fun k hk ↦
        level_lowers admC hcall b ((v, lo.eval env ae + k) :: env) off (hadm k hk))
      exact ⟨_, GAt.forRange_iff.mpr ⟨X, hX, rfl⟩⟩
  | .loop .head v lo hi b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨X, hX⟩ := lowers_trips (fun k hk ↦
        level_lowers admC hcall b ((v, lo.eval env ae + k) :: env) off (hadm k hk))
      exact ⟨_, GAt.forRangeH_iff.mpr ⟨X, hX, rfl⟩⟩
  | .loop .desc v lo hi b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨X, hX⟩ := lowers_trips (fun k hk ↦
        level_lowers admC hcall b ((v, k) :: env) off (hadm k hk))
      exact ⟨_, GAt.forRangeDown_iff.mpr ⟨X, hX, rfl⟩⟩
  | .ite p x y, env, off, hadm => by
      simp only [srcI]
      cases hp : p.eval env ae
      · obtain ⟨C, hC⟩ := level_lowers admC hcall y env off (hadm.2 hp)
        exact ⟨C, GAt.ite_iff.mpr (by rw [hp]; exact hC)⟩
      · obtain ⟨C, hC⟩ := level_lowers admC hcall x env off (hadm.1 hp)
        exact ⟨C, GAt.ite_iff.mpr (by rw [hp]; exact hC)⟩
  | .call g as m, env, off, hadm => by
      simp only [srcI]
      exact hcall g as m env off hadm
  | .condPar v n s q b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨-, -, hpb, -⟩ := hadm
      obtain ⟨hleaf, -, -, -, -⟩ := parBodyOK_spec hpb
      have trip : ∀ j < n.eval env ae - (GExpr.lit 0).eval env ae, ∃ C : BaseCom dim,
          GAt gs ae dim ((v, (GExpr.lit 0).eval env ae + j) :: env) off
            (.ite q (.cif s.idx (srcL b)) .skip) C := by
        intro j _
        cases hq : q.eval ((v, (GExpr.lit 0).eval env ae + j) :: env) ae
        · exact ⟨Com.cskip, GAt.ite_iff.mpr (by rw [hq]; exact GAt.skip _ _)⟩
        · exact ⟨_, GAt.ite_iff.mpr (by
            rw [hq]; exact GAt.cif_iff.mpr ⟨_, GAt_leaf (srcL b) hleaf, rfl⟩)⟩
      obtain ⟨X, hX⟩ := lowers_trips trip
      exact ⟨_, GAt.cifPar_unfold.mpr (GAt.forRange_iff.mpr ⟨X, hX, rfl⟩)⟩
end

include hD in
/-- **The call rule, discharged**: to every call depth, every admitted call site executes to a
command. -/
theorem callLowers (hgs : GadgetsOK gs)
    (hlib : ∀ g d, gs.find g = some d → (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true) :
    ∀ n, CallLowers (gs := gs) (ae := ae) (dim := dim) (AdmitCall gs (SynthOK D ae) D ae n)
  | 0 => fun _ _ _ _ _ h ↦ h.elim
  | n + 1 => by
      intro g as m env off hadm
      obtain ⟨d, hd, hr, har, hcase⟩ := hadm
      obtain ⟨⟨R, hR⟩, hshift⟩ := hlib g d hd
      have ih := callLowers hgs hlib n
      have body : ∀ off', AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae
          (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off' R →
          ∃ C' : BaseCom dim, GAt gs ae dim env off' (.call g as .idM) C' := by
        intro off' hadmR
        obtain ⟨C'', hC''⟩ := level_lowers D hD _ ih R _ off' hadmR
        obtain ⟨C', hC', -⟩ :=
          (SrcEquiv.sound (dict_regroup (Dict_of_dict hR) hshift)).1 _ off' C'' hC''
        exact ⟨C', (GAt.call_iff gs ae dim hgs hd hr env off' C').mpr hC'⟩
      rcases hcase with ⟨rfl, hRa⟩ | ⟨o, ho, hRa⟩
      · have hsrc : callSrc g as MapExpr.idM = .call g as .idM := by
          simp [callSrc, shiftOf, MapExpr.idM]
        rw [hsrc]
        exact body off (hRa R hR)
      · have hsrc : callSrc g as m = .embed o (.call g as .idM) := by simp [callSrc, ho]
        rw [hsrc]
        obtain ⟨C', hC'⟩ := body _ (hRa R hR)
        exact ⟨C', GAt.embed_iff.mpr hC'⟩

include hD in
/-- **An admitted source program executes to a command**, at every parameter point where its
IR is admitted. -/
theorem source_lowers (hgs : GadgetsOK gs)
    (hlib : ∀ g d, gs.find g = some d → (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true)
    (n : Nat) (env : VarEnv) (c : Circ) (hshift : rawShiftFree c = true)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    (hR : ∃ R, dict c = some R) : ∃ C : BaseCom dim, GAt gs ae dim env 0 c C := by
  obtain ⟨R, hR⟩ := hR
  obtain ⟨C', hC'⟩ := level_lowers D hD _ (callLowers D hD hgs hlib n) R env 0 (hadm R hR)
  obtain ⟨C, hC, -⟩ := (SrcEquiv.sound (dict_regroup (Dict_of_dict hR) hshift)).1 env 0 C' hC'
  exact ⟨C, hC⟩

#verify_clean level_lowers
#verify_clean callLowers
#verify_clean source_lowers

end FormalRV.Descent.Passes
