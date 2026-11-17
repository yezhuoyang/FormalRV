import FormalRV.Descent.Passes.Ground.GroundChannel
import FormalRV.QParamSpecPPM.PrimitiveRuns.CheckedRunFreshness
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame

/-!
# An admitted source acts below the data width

`GroundChannel` derives from the admission that the source executes to a trace-preserving
command.  This module derives, from the same admission, where the source acts: at every parameter
point where the source's IR is admitted with data width `D` (`AdmitL` with `AdmitCall` and
`SynthOK`), the command the source executes to is fresh on every wire at or above `D`
(`FreshAbove D`: no gate on it, no measurement of it).

* a run is checked, so its gates lie below `D` (`CheckedRunFreshness.source_fresh`);
* a measurement names a data wire and a record below `D`;
* a branch conditions on a record below `D`; a record parity on selected records below `D`, with
  an admitted leaf body on wires below `D`;
* loops, placements and sequences compose;
* a call is admitted one call level down; its body is related to the regrouped IR
  (`dict_regroup`), and related commands are fresh on the same wires.

A source proof uses it for a callee: admitted with a data width that ends before a band of
records, the callee's command avoids that band (`FreshAbove.avoids`, in the frame rules' form
`Hoare.ComAvoids`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)
open FormalRV.QParamSpecPPM.Junk (ComFresh)
open FormalRV.QParamSpec.Hoare (ComAvoids)

/-- A command fresh on a wire avoids it, in the frame rules' form. -/
theorem comAvoids_of_comFresh {dim q : Nat} : ∀ {C : BaseCom dim}, ComFresh q C → ComAvoids q C
  | Com.cskip, _ => ComAvoids.cskip
  | Com.useq _ _, h => ComAvoids.useq (comAvoids_of_comFresh h.1) (comAvoids_of_comFresh h.2)
  | Com.embedU u, h => ComAvoids.embedU u h
  | Com.meas n _ _, h =>
      ComAvoids.meas n (Ne.symm h.1) (comAvoids_of_comFresh h.2.1) (comAvoids_of_comFresh h.2.2)

/-- A command acts on no wire at or above `D`: it is fresh on each of them. -/
def FreshAbove {dim : Nat} (D : Nat) (C : BaseCom dim) : Prop :=
  ∀ w, D ≤ w → ComFresh w C

namespace FreshAbove

variable {dim D : Nat}

theorem skip : FreshAbove D (Com.cskip : BaseCom dim) := fun _ _ ↦ trivial

theorem useq {A B : BaseCom dim} (ha : FreshAbove D A) (hb : FreshAbove D B) :
    FreshAbove D (Com.useq A B) := fun w hw ↦
  show ComFresh w A ∧ ComFresh w B from ⟨ha w hw, hb w hw⟩

theorem meas {n : Nat} {A B : BaseCom dim} (hn : n < D) (ha : FreshAbove D A)
    (hb : FreshAbove D B) : FreshAbove D (Com.meas n A B) := fun w hw ↦
  show w ≠ n ∧ ComFresh w A ∧ ComFresh w B from ⟨by omega, ha w hw, hb w hw⟩

theorem of_related {A B : BaseCom dim} (h : Related A B) (hb : FreshAbove D B) :
    FreshAbove D A := fun w hw ↦ (h.2 w).mpr (hb w hw)

/-- A command acting below `D` avoids every wire at or above `D`. -/
theorem avoids {C : BaseCom dim} (h : FreshAbove D C) {q : Nat} (hq : D ≤ q) : ComAvoids q C :=
  comAvoids_of_comFresh (h q hq)

theorem foldl (X : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (c0 : BaseCom dim), FreshAbove D c0 → (∀ k ∈ ks, FreshAbove D (X k)) →
      FreshAbove D (ks.foldl (fun acc k ↦ Com.useq acc (X k)) c0)
  | [], _, h0, _ => h0
  | k :: ks, c0, h0, h =>
      foldl X ks (Com.useq c0 (X k)) (h0.useq (h k (List.mem_cons_self ..)))
        (fun j hj ↦ h j (List.mem_cons_of_mem k hj))

theorem foldr (X : Nat → BaseCom dim) :
    ∀ (ks : List Nat), (∀ k ∈ ks, FreshAbove D (X k)) →
      FreshAbove D (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
  | [], _ => skip
  | k :: ks, h => (h k (List.mem_cons_self ..)).useq
      (foldr X ks (fun j hj ↦ h j (List.mem_cons_of_mem k hj)))

end FreshAbove

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- A checked run's gates lie below the data width. -/
theorem freshAbove_run {D : Nat} (hD : D ≤ dim) {env : VarEnv} {off : Nat} {c : Circ}
    (hc : FormalRV.QParamSpecPPM.RunCertificateProducer.check D env ae off c = true)
    {C : BaseCom dim} (h : GAt gs ae dim env off c C) : FreshAbove D C := by
  have hdim := FormalRV.QParamSpecPPM.CheckedRunFreshness.check_mono hD hc
  have hadmit := FormalRV.QParamSpecPPM.RunCertificateProducer.checked dim env ae off c hdim
  obtain ⟨f, hf⟩ := h
  have hsrc : c.toBaseCom ae dim env off = some C :=
    (hadmit.source_uniform gs (max f (FormalRV.QParam.depth c)) (le_max_right _ _) env).symm.trans
      (hf _ (le_max_left _ _) env)
  exact FormalRV.QParamSpecPPM.CheckedRunFreshness.source_fresh hc C hsrc

/-- A measurement of a wire below `D` into a record below `D`. -/
theorem freshAbove_measure {D : Nat} {env : VarEnv} {off : Nat} {q k : GExpr} {C : BaseCom dim}
    (hq : off + q.eval env ae < D) (hk : k.eval env ae < D)
    (h : GAt gs ae dim env off (.measure q k) C) : FreshAbove D C := by
  obtain ⟨f, hf⟩ := h
  have e := (hf (f + 1) (by omega) env).symm.trans
    (FormalRV.QParamSpecPPM.MeasurementCapsule.source_pin gs (f + 1) ae dim env off q k)
  cases Option.some.inj e
  intro w hw
  simp only [FormalRV.QParamSpecPPM.MeasurementCapsule.command, ComFresh, BaseUCom.X,
    BaseUCom.is_fresh]
  refine ⟨?_, ?_, trivial⟩ <;> omega

/-- The call rule, as a hypothesis: every admitted call site executes to a command that acts
below `D`.  Discharged by induction on the call depth (`callFreshAbove`). -/
def CallFreshAbove (D : Nat)
    (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) : Prop :=
  ∀ (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat) (C : BaseCom dim),
    admC g as m env off → GAt gs ae dim env off (callSrc g as m) C → FreshAbove D C

variable (D : Nat) (hD : D ≤ dim)

set_option linter.unusedSectionVars false in
include hD in
mutual
/-- **An admitted IR list executes to a command that acts below the data width.** -/
theorem level_freshAbove (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (hcall : CallFreshAbove (gs := gs) (ae := ae) (dim := dim) D admC) :
    ∀ (is : List (Item Run)) (env : VarEnv) (off : Nat) (C : BaseCom dim),
      AdmitL admC (SynthOK D ae) D ae env off is → GAt gs ae dim env off (srcL is) C →
      FreshAbove D C
  | [], env, off, C, _, h => by
      simp only [srcL] at h
      rw [GAt.skip_inv h]; exact FreshAbove.skip
  | [i], env, off, C, hadm, h => by
      simp only [srcL] at h
      exact item_freshAbove admC hcall i env off C hadm.1 h
  | i :: j :: is, env, off, C, hadm, h => by
      simp only [srcL] at h
      obtain ⟨A, B, ha, hb, rfl⟩ := GAt.seq_inv h
      exact (item_freshAbove admC hcall i env off A hadm.1 ha).useq
        (level_freshAbove admC hcall (j :: is) env off B hadm.2 hb)

/-- **An admitted IR item executes to a command that acts below the data width.** -/
theorem item_freshAbove (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (hcall : CallFreshAbove (gs := gs) (ae := ae) (dim := dim) D admC) :
    ∀ (it : Item Run) (env : VarEnv) (off : Nat) (C : BaseCom dim),
      AdmitI admC (SynthOK D ae) D ae env off it → GAt gs ae dim env off (srcI it) C →
      FreshAbove D C
  | .leaf r, env, off, C, hadm, h => by
      simp only [srcI] at h
      rcases hadm with hr | hr
      · exact freshAbove_run hD hr.1 h
      · exact freshAbove_run hD hr.1 h
  | .meas q k, env, off, C, hadm, h => by
      simp only [srcI] at h
      exact freshAbove_measure hadm.1 hadm.2.1 h
  | .cond s b, env, off, C, hadm, h => by
      simp only [srcI] at h
      obtain ⟨B, hB, rfl⟩ := GAt.cif_iff.mp h
      exact FreshAbove.meas hadm.2.1
        (level_freshAbove admC hcall b env off B hadm.2.2 hB) FreshAbove.skip
  | .embed o b, env, off, C, hadm, h => by
      simp only [srcI] at h
      exact level_freshAbove admC hcall b env (off + o.eval env ae) C hadm (GAt.embed_iff.mp h)
  | .loop .asc v lo hi b, env, off, C, hadm, h => by
      simp only [srcI] at h
      obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp h
      exact FreshAbove.foldl X _ _ FreshAbove.skip (fun k hk ↦
        level_freshAbove admC hcall b _ off (X k) (hadm k (List.mem_range.mp hk))
          (hX k (List.mem_range.mp hk)))
  | .loop .head v lo hi b, env, off, C, hadm, h => by
      simp only [srcI] at h
      obtain ⟨X, hX, rfl⟩ := GAt.forRangeH_iff.mp h
      exact FreshAbove.foldr X _ (fun k hk ↦
        level_freshAbove admC hcall b _ off (X k) (hadm k (List.mem_range.mp hk))
          (hX k (List.mem_range.mp hk)))
  | .loop .desc v lo hi b, env, off, C, hadm, h => by
      simp only [srcI] at h
      obtain ⟨X, hX, rfl⟩ := GAt.forRangeDown_iff.mp h
      exact FreshAbove.foldl X _ _ FreshAbove.skip (fun k hk ↦
        level_freshAbove admC hcall b _ off (X k)
          (hadm k (List.mem_range.mp (List.mem_reverse.mp hk)))
          (hX k (List.mem_range.mp (List.mem_reverse.mp hk))))
  | .ite p x y, env, off, C, hadm, h => by
      simp only [srcI] at h
      have h' := GAt.ite_iff.mp h
      cases hp : p.eval env ae
      · rw [hp] at h'
        exact level_freshAbove admC hcall y env off C (hadm.2 hp) h'
      · rw [hp] at h'
        exact level_freshAbove admC hcall x env off C (hadm.1 hp) h'
  | .call g as m, env, off, C, hadm, h => by
      simp only [srcI] at h
      exact hcall g as m env off C hadm h
  | .condPar v n s q b, env, off, C, hadm, h => by
      simp only [srcI] at h
      obtain ⟨hsc, hrs, hpb, -⟩ := hadm
      obtain ⟨hleaf, hfree, hwires, hnd, -⟩ := parBodyOK_spec hpb
      obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp (GAt.cifPar_unfold.mp h)
      refine FreshAbove.foldl X _ _ FreshAbove.skip (fun j hj ↦ ?_)
      have hj' := List.mem_range.mp hj
      have e0 : (GExpr.lit 0).eval env ae + j = j := by simp [nexpr_eval]
      have hXj := hX j hj'
      rw [e0] at hXj
      have hite := GAt.ite_iff.mp hXj
      cases hq : q.eval ((v, j) :: env) ae
      · rw [hq] at hite
        rw [GAt.skip_inv hite]; exact FreshAbove.skip
      · rw [hq] at hite
        obtain ⟨B, hB, hXe⟩ := GAt.cif_iff.mp hite
        rw [hXe]
        have hjn : j < n.eval env ae := by
          simp only [nexpr_eval] at hj'; omega
        have hsel : s.idx.eval ((v, j) :: env) ae ∈ paritySel env ae v n s q := by
          simp only [paritySel, List.mem_map, List.mem_filter, List.mem_range]
          exact ⟨j, ⟨hjn, hq⟩, rfl⟩
        obtain ⟨hcom, hw⟩ := leaf_binder (dim := dim) (ae := ae) (env := env) (off := off) v j
          (srcL b) hfree
        rw [GAt.unique hB (GAt_leaf (srcL b) hleaf)]
        refine FreshAbove.meas (hrs _ hsel) ?_ FreshAbove.skip
        rw [hcom]
        exact fun w hw' ↦ leaf_fresh (srcL b) hleaf w
          (fun hm ↦ by have := hwires w hm; omega)
end

include hD in
/-- **The call rule, discharged**: to every call depth, every admitted call site executes to a
command that acts below the data width. -/
theorem callFreshAbove (hgs : GadgetsOK gs)
    (hlib : ∀ g d, gs.find g = some d → (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true) :
    ∀ n, CallFreshAbove (gs := gs) (ae := ae) (dim := dim) D (AdmitCall gs (SynthOK D ae) D ae n)
  | 0 => fun _ _ _ _ _ _ h ↦ h.elim
  | n + 1 => by
      intro g as m env off C hadm h
      obtain ⟨d, hd, hr, har, hcase⟩ := hadm
      obtain ⟨⟨R, hR⟩, hshift⟩ := hlib g d hd
      have ih := callFreshAbove hgs hlib n
      have body : ∀ off', AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae
          (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off' R →
          ∀ C', GAt gs ae dim env off' (.call g as .idM) C' → FreshAbove D C' := by
        intro off' hadmR C' hC'
        have hb := (GAt.call_iff gs ae dim hgs hd hr env off' C').mp hC'
        obtain ⟨C'', hC'', hrel⟩ :=
          (SrcEquiv.sound (dict_regroup (Dict_of_dict hR) hshift)).2 _ off' C' hb
        exact FreshAbove.of_related hrel (level_freshAbove D hD _ ih R _ off' C'' hadmR hC'')
      rcases hcase with ⟨rfl, hRa⟩ | ⟨o, ho, hRa⟩
      · have hsrc : callSrc g as MapExpr.idM = .call g as .idM := by
          simp [callSrc, shiftOf, MapExpr.idM]
        rw [hsrc] at h
        exact body off (hRa R hR) C h
      · have hsrc : callSrc g as m = .embed o (.call g as .idM) := by simp [callSrc, ho]
        rw [hsrc] at h
        exact body _ (hRa R hR) C (GAt.embed_iff.mp h)

include hD in
/-- **An admitted source program executes to a command that acts below the data width**, at
every parameter point where its IR is admitted. -/
theorem source_freshAbove (hgs : GadgetsOK gs)
    (hlib : ∀ g d, gs.find g = some d → (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true)
    (n : Nat) (env : VarEnv) (c : Circ) (hshift : rawShiftFree c = true)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    (hR : ∃ R, dict c = some R) {C : BaseCom dim} (h : GAt gs ae dim env 0 c C) :
    FreshAbove D C := by
  obtain ⟨R, hR⟩ := hR
  obtain ⟨C', hC', hrel⟩ :=
    (SrcEquiv.sound (dict_regroup (Dict_of_dict hR) hshift)).2 env 0 C h
  exact FreshAbove.of_related hrel
    (level_freshAbove D hD _ (callFreshAbove D hD hgs hlib n) R env 0 C' (hadm R hR) hC')

#verify_clean comAvoids_of_comFresh
#verify_clean level_freshAbove
#verify_clean callFreshAbove
#verify_clean source_freshAbove

end FormalRV.Descent.Passes
