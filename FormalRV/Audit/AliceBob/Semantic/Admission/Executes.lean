import FormalRV.Descent.Passes.Ground.GroundChannel

/-!
# An admitted source executes

`GroundChannel.source_tracePres` shows that a command a source executes to (`GAt`) preserves trace
when the source's IR is admitted. It takes the execution as given: in Gidney2025's
`Compilation/ArtifactMeetsSpec.source_semantic_in` and `Compilation/EndToEnd` the pass chain's
endpoint supplies it together with the compiled artifact. This module derives the execution from
the admission alone, for any gadget library, so that a program's trace preservation needs only its
source:

* a checked run lowers to a command, the same in every reader environment (`run_executes`);
* a measurement, a branch, a placement, a loop, a conditional and a record parity execute when
  their bodies do (`level_executes`, `item_executes`);
* a call admitted to some call depth executes: its body's IR is admitted one level down, the
  regrouped IR is the body up to association (`dict_regroup`), and the body's execution is the
  call's (`call_executes`);
* an admitted program executes to a trace-preserving command (`source_executes`).

The induction is that of `GroundChannel.level_tracePres`, `item_tracePres` and `callTracePres`,
with the execution as the conclusion instead of a hypothesis.
-/

set_option autoImplicit false

namespace FormalRV.Audit.AliceBob.Semantic.Admission

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam FormalRV.QParamPPM FormalRV.QParamSpecPPM FormalRV.Descent.Passes
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- A checked run executes: it lowers to a command, the same at every sufficient fuel and in every
reader environment. -/
theorem run_executes {D : Nat} (hD : D ≤ dim) {env : VarEnv} {off : Nat} {c : Circ}
    (hc : check D env ae off c = true) : ∃ C : BaseCom dim, GAt gs ae dim env off c C := by
  have hdim := CheckedRunFreshness.check_mono hD hc
  obtain ⟨_, _, Cs, -, hsrc, -⟩ := RunCertificateProducer.produce dim env ae off c hdim
  exact ⟨Cs, run_gat gs ae dim env off c Cs hdim
    ((RunCertificateProducer.checked dim env ae off c hdim).execution gs (depth c) le_rfl Cs hsrc)⟩

mutual
/-- **An admitted IR list executes**, when every admitted call site does (`hcall`). -/
theorem level_executes (D : Nat) (hD : D ≤ dim)
    (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (hcall : ∀ (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat),
      admC g as m env off → ∃ C : BaseCom dim, GAt gs ae dim env off (callSrc g as m) C) :
    ∀ (is : List (Item Run)) (env : VarEnv) (off : Nat),
      AdmitL admC (SynthOK D ae) D ae env off is →
      ∃ C : BaseCom dim, GAt gs ae dim env off (srcL is) C
  | [], env, off, _ => by
      simp only [srcL]
      exact ⟨Com.cskip, GAt.skip env off⟩
  | [i], env, off, hadm => by
      simp only [srcL]
      exact item_executes D hD admC hcall i env off hadm.1
  | i :: j :: is, env, off, hadm => by
      simp only [srcL]
      obtain ⟨A, hA⟩ := item_executes D hD admC hcall i env off hadm.1
      obtain ⟨B, hB⟩ := level_executes D hD admC hcall (j :: is) env off hadm.2
      exact ⟨_, hA.seq hB⟩

/-- **An admitted IR item executes**, when every admitted call site does (`hcall`). -/
theorem item_executes (D : Nat) (hD : D ≤ dim)
    (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (hcall : ∀ (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat),
      admC g as m env off → ∃ C : BaseCom dim, GAt gs ae dim env off (callSrc g as m) C) :
    ∀ (it : Item Run) (env : VarEnv) (off : Nat),
      AdmitI admC (SynthOK D ae) D ae env off it →
      ∃ C : BaseCom dim, GAt gs ae dim env off (srcI it) C
  | .leaf r, env, off, hadm => by
      simp only [srcI]
      rcases hadm with hr | hr
      · exact run_executes hD hr.1
      · exact run_executes hD hr.1
  | .meas q k, env, off, _ => by
      simp only [srcI]
      refine ⟨Com.meas (off + q.eval env ae) (Com.embedU (BaseUCom.X (k.eval env ae))) Com.cskip,
        1, fun g hg ↦ ?_⟩
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      intro r
      rfl
  | .cond s b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨B, hB⟩ := level_executes D hD admC hcall b env off hadm.2.2
      exact ⟨_, GAt.cif_iff.mpr ⟨B, hB, rfl⟩⟩
  | .embed o b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨B, hB⟩ := level_executes D hD admC hcall b env (off + o.eval env ae) hadm
      exact ⟨B, GAt.embed_iff.mpr hB⟩
  | .loop .asc v lo hi b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨X, hX⟩ := choose_family (dim := dim)
        (fun k hk ↦ level_executes D hD admC hcall b _ off (hadm k hk))
      exact ⟨_, GAt.forRange_iff.mpr ⟨X, hX, rfl⟩⟩
  | .loop .head v lo hi b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨X, hX⟩ := choose_family (dim := dim)
        (fun k hk ↦ level_executes D hD admC hcall b _ off (hadm k hk))
      exact ⟨_, GAt.forRangeH_iff.mpr ⟨X, hX, rfl⟩⟩
  | .loop .desc v lo hi b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨X, hX⟩ := choose_family (dim := dim)
        (fun k hk ↦ level_executes D hD admC hcall b _ off (hadm k hk))
      exact ⟨_, GAt.forRangeDown_iff.mpr ⟨X, hX, rfl⟩⟩
  | .ite p x y, env, off, hadm => by
      simp only [srcI]
      cases hp : p.eval env ae
      · obtain ⟨C, hC⟩ := level_executes D hD admC hcall y env off (hadm.2 hp)
        exact ⟨C, GAt.ite_iff.mpr (by rw [hp]; exact hC)⟩
      · obtain ⟨C, hC⟩ := level_executes D hD admC hcall x env off (hadm.1 hp)
        exact ⟨C, GAt.ite_iff.mpr (by rw [hp]; exact hC)⟩
  | .call g as m, env, off, hadm => by
      simp only [srcI]
      exact hcall g as m env off hadm
  | .condPar v n s q b, env, off, hadm => by
      simp only [srcI]
      obtain ⟨-, -, hpb, -⟩ := hadm
      obtain ⟨hleaf, -, -, -, -⟩ := parBodyOK_spec hpb
      -- a record parity executes as its per-record loop; each trip is the leaf body under the
      -- record's branch, or `skip`
      have trip : ∀ j < n.eval env ae - (GExpr.lit 0).eval env ae, ∃ Y : BaseCom dim,
          GAt gs ae dim ((v, (GExpr.lit 0).eval env ae + j) :: env) off
            (.ite q (.cif s.idx (srcL b)) .skip) Y := by
        intro j _
        cases hq : q.eval ((v, (GExpr.lit 0).eval env ae + j) :: env) ae
        · exact ⟨_, GAt.ite_iff.mpr (by rw [hq]; exact GAt.skip _ off)⟩
        · exact ⟨_, GAt.ite_iff.mpr (by
            rw [hq]
            exact GAt.cif_iff.mpr ⟨_, GAt_leaf (srcL b) hleaf, rfl⟩)⟩
      obtain ⟨X, hX⟩ := choose_family (dim := dim) trip
      exact ⟨_, GAt.cifPar_unfold.mpr (GAt.forRange_iff.mpr ⟨X, hX, rfl⟩)⟩
end

/-- **The call rule, discharged**: to every call depth, every admitted call site executes. -/
theorem call_executes (D : Nat) (hD : D ≤ dim) (hgs : GadgetsOK gs)
    (hlib : ∀ g d, gs.find g = some d → (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true) :
    ∀ (n : Nat) (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat),
      AdmitCall gs (SynthOK D ae) D ae n g as m env off →
      ∃ C : BaseCom dim, GAt gs ae dim env off (callSrc g as m) C
  | 0 => fun _ _ _ _ _ h ↦ h.elim
  | n + 1 => by
      intro g as m env off hadm
      obtain ⟨d, hd, hr, -, hcase⟩ := hadm
      obtain ⟨⟨R, hR⟩, hshift⟩ := hlib g d hd
      have ih := call_executes D hD hgs hlib n
      have body : ∀ off', AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae
          (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off' R →
          ∃ C' : BaseCom dim, GAt gs ae dim env off' (.call g as .idM) C' := by
        intro off' hadmR
        obtain ⟨C'', hC''⟩ := level_executes D hD _ ih R _ off' hadmR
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
        obtain ⟨C, hC⟩ := body _ (hRa R hR)
        exact ⟨C, GAt.embed_iff.mpr hC⟩

/-- **An admitted source program executes to a trace-preserving command**, at every parameter
point where its IR is admitted: the execution from the admission, trace preservation by
`GroundChannel.source_tracePres`. -/
theorem source_executes (D : Nat) (hD : D ≤ dim) (hgs : GadgetsOK gs)
    (hlib : ∀ g d, gs.find g = some d → (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true)
    (n : Nat) (env : VarEnv) (c : Circ) (hshift : rawShiftFree c = true)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    (hR : ∃ R, dict c = some R) :
    ∃ C : BaseCom dim, GAt gs ae dim env 0 c C ∧ TracePres C := by
  obtain ⟨R, hR'⟩ := hR
  obtain ⟨C', hC'⟩ := level_executes D hD _ (call_executes D hD hgs hlib n) R env 0 (hadm R hR')
  obtain ⟨C, hC, -⟩ := (SrcEquiv.sound (dict_regroup (Dict_of_dict hR') hshift)).1 env 0 C' hC'
  exact ⟨C, hC, source_tracePres D hD hgs hlib n env c hshift hadm ⟨R, hR'⟩ hC⟩

#verify_clean run_executes
#verify_clean level_executes
#verify_clean call_executes
#verify_clean source_executes

end FormalRV.Audit.AliceBob.Semantic.Admission
