import FormalRV.Descent.Passes.Ground.GroundCall
import FormalRV.Descent.Passes.Observable.ObsLeaves
import FormalRV.Descent.Passes.Ground.GroundSynth

/-!
# An admitted source preserves trace

The pass chain's endpoint (`Endpoint`) relates the artifact to the source channel `c_eval Cs`
and says nothing about `Cs` itself.  A source row read through `SemanticAt` keeps physical
validity, so it needs the source channel to preserve trace.  This module derives that from the
admission the endpoint already asks for: at every parameter point where the source's IR is
admitted (`AdmitL` with `AdmitCall` and `SynthOK`), the source executes to a trace-preserving
command.

* a run is checked, so it lowers to a well-formed command (`comOK_admitted`);
* a measurement names a data wire and a record below `D ≤ dim`;
* a branch conditions on a record below `D`; a record parity on selected records below `D`, with
  an admitted leaf body;
* loops, placements and sequences compose;
* a call is admitted one call level down, at its bound parameter point; its body is related to
  the regrouped IR (`dict_regroup`), and related commands have the same channel.

Nothing about which channel the source computes is claimed.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK c_eval_trace_preserving)
open FormalRV.Framework.BaseUCom (WellTyped_seq_iff WellTyped_app1_iff WellTyped_app2_iff)

/-- A command preserves trace on every input. -/
def TracePres {dim : Nat} (C : BaseCom dim) : Prop :=
  ∀ ρ : DensityMat dim, Matrix.trace (c_eval C ρ) = Matrix.trace ρ

namespace TracePres

variable {dim : Nat}

theorem of_comOK {C : BaseCom dim} (h : ComOK C) : TracePres C :=
  c_eval_trace_preserving h

theorem skip : TracePres (Com.cskip : BaseCom dim) := fun _ ↦ rfl

theorem useq {A B : BaseCom dim} (ha : TracePres A) (hb : TracePres B) :
    TracePres (Com.useq A B) := fun ρ ↦ by
  show Matrix.trace (c_eval B (c_eval A ρ)) = _
  rw [hb, ha]

theorem meas {n : Nat} {A B : BaseCom dim} (hn : n < dim) (ha : TracePres A)
    (hb : TracePres B) : TracePres (Com.meas n A B) := fun ρ ↦ by
  show Matrix.trace (c_eval A (BaseUCom.proj n dim true * ρ
          * (BaseUCom.proj n dim true).conjTranspose)
        + c_eval B (BaseUCom.proj n dim false * ρ
          * (BaseUCom.proj n dim false).conjTranspose)) = Matrix.trace ρ
  rw [Matrix.trace_add, ha, hb]
  have e : ∀ b : Bool, Matrix.trace (BaseUCom.proj n dim b * ρ
        * (BaseUCom.proj n dim b).conjTranspose)
      = Matrix.trace (BaseUCom.proj n dim b * ρ) := by
    intro b
    rw [Matrix.trace_mul_comm (BaseUCom.proj n dim b * ρ)
        (BaseUCom.proj n dim b).conjTranspose,
      ← Matrix.mul_assoc, BaseUCom.proj_conjTranspose n dim b, BaseUCom.proj_mul_proj n dim b]
  rw [e true, e false, ← Matrix.trace_add, ← Matrix.add_mul,
    BaseUCom.proj_true_add_proj_false n dim hn, Matrix.one_mul]

theorem of_related {A B : BaseCom dim} (h : Related A B) (hb : TracePres B) : TracePres A :=
  fun ρ ↦ by rw [h.1 ρ]; exact hb ρ

theorem foldl (X : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (c0 : BaseCom dim), TracePres c0 → (∀ k ∈ ks, TracePres (X k)) →
      TracePres (ks.foldl (fun acc k ↦ Com.useq acc (X k)) c0)
  | [], _, h0, _ => h0
  | k :: ks, c0, h0, h =>
      foldl X ks (Com.useq c0 (X k)) (h0.useq (h k (List.mem_cons_self ..)))
        (fun j hj ↦ h j (List.mem_cons_of_mem k hj))

theorem foldr (X : Nat → BaseCom dim) :
    ∀ (ks : List Nat), (∀ k ∈ ks, TracePres (X k)) →
      TracePres (ks.foldr (fun k acc ↦ Com.useq (X k) acc) Com.cskip)
  | [], _ => skip
  | k :: ks, h => (h k (List.mem_cons_self ..)).useq
      (foldr X ks (fun j hj ↦ h j (List.mem_cons_of_mem k hj)))

end TracePres

variable {gs : GadgetEnv} {ae : ArrEnv} {dim : Nat}

/-- A checked run executes to a trace-preserving command. -/
theorem tracePres_run {D : Nat} (hD : D ≤ dim) {env : VarEnv} {off : Nat} {c : Circ}
    (hc : FormalRV.QParamSpecPPM.RunCertificateProducer.check D env ae off c = true)
    {C : BaseCom dim} (h : GAt gs ae dim env off c C) : TracePres C := by
  have hdim := FormalRV.QParamSpecPPM.CheckedRunFreshness.check_mono hD hc
  have hadmit := FormalRV.QParamSpecPPM.RunCertificateProducer.checked dim env ae off c hdim
  obtain ⟨f, hf⟩ := h
  have hsrc : c.toBaseCom ae dim env off = some C :=
    (hadmit.source_uniform gs (max f (FormalRV.QParam.depth c)) (le_max_right _ _) env).symm.trans
      (hf _ (le_max_left _ _) env)
  exact TracePres.of_comOK (comOK_admitted le_rfl hadmit hsrc)

/-- A measurement of a wire below `dim` into a record below `dim`. -/
theorem tracePres_measure {env : VarEnv} {off : Nat} {q k : GExpr} {C : BaseCom dim}
    (hq : off + q.eval env ae < dim) (hk : k.eval env ae < dim)
    (h : GAt gs ae dim env off (.measure q k) C) : TracePres C := by
  obtain ⟨f, hf⟩ := h
  have e := (hf (f + 1) (by omega) env).symm.trans
    (FormalRV.QParamSpecPPM.MeasurementCapsule.source_pin gs (f + 1) ae dim env off q k)
  cases Option.some.inj e
  exact TracePres.of_comOK (comOK_measurement _ _ hq hk)

/-- A record parity's admitted leaf body is well formed. -/
theorem comOK_leafCom {env : VarEnv} {off : Nat} :
    ∀ (b : Circ), parLeaf b = true → (∀ x ∈ leafWires ae env off b, x < dim) →
      (leafWires ae env off b).Nodup → ComOK (leafCom ae env off b : BaseCom dim)
  | .X q, _, hin, _ => .embedU (UCom.WellTyped.app1 (hin _ (by simp [leafWires])))
  | .CX a t, _, hin, hnd => by
      simp only [leafWires, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      exact .embedU (UCom.WellTyped.app2 (hin _ (by simp [leafWires]))
        (hin _ (by simp [leafWires])) hnd)
  | .ctrl a (.Rz t (.lit 0)), _, hin, hnd => by
      simp only [leafWires, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      have ha : off + a.eval env ae < dim := hin (off + a.eval env ae) (by simp [leafWires])
      have ht : off + t.eval env ae < dim := hin (off + t.eval env ae) (by simp [leafWires])
      refine .embedU ?_
      simp only [BaseUCom.controlled_Rz, BaseUCom.Rz, BaseUCom.CNOT, WellTyped_seq_iff,
        WellTyped_app1_iff, WellTyped_app2_iff]
      omega

section Admitted

variable (D : Nat) (hD : D ≤ dim)

/-- The call rule, as a hypothesis: every admitted call site executes to a trace-preserving
command.  Discharged by induction on the call depth (`callTracePres`). -/
def CallTracePres (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop) : Prop :=
  ∀ (g : String) (as : List GExpr) (m : MapExpr) (env : VarEnv) (off : Nat) (C : BaseCom dim),
    admC g as m env off → GAt gs ae dim env off (callSrc g as m) C → TracePres C

set_option linter.unusedSectionVars false in -- the other half of the pair uses it
include hD in
mutual
/-- **An admitted IR list executes to a trace-preserving command.** -/
theorem level_tracePres (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (hcall : CallTracePres (gs := gs) (ae := ae) (dim := dim) admC) :
    ∀ (is : List (Item Run)) (env : VarEnv) (off : Nat) (C : BaseCom dim),
      AdmitL admC (SynthOK D ae) D ae env off is → GAt gs ae dim env off (srcL is) C →
      TracePres C
  | [], env, off, C, _, h => by
      simp only [srcL] at h
      rw [GAt.skip_inv h]; exact TracePres.skip
  | [i], env, off, C, hadm, h => by
      simp only [srcL] at h
      exact item_tracePres admC hcall i env off C hadm.1 h
  | i :: j :: is, env, off, C, hadm, h => by
      simp only [srcL] at h
      obtain ⟨A, B, ha, hb, rfl⟩ := GAt.seq_inv h
      exact (item_tracePres admC hcall i env off A hadm.1 ha).useq
        (level_tracePres admC hcall (j :: is) env off B hadm.2 hb)

/-- **An admitted IR item executes to a trace-preserving command.** -/
theorem item_tracePres (admC : String → List GExpr → MapExpr → VarEnv → Nat → Prop)
    (hcall : CallTracePres (gs := gs) (ae := ae) (dim := dim) admC) :
    ∀ (it : Item Run) (env : VarEnv) (off : Nat) (C : BaseCom dim),
      AdmitI admC (SynthOK D ae) D ae env off it → GAt gs ae dim env off (srcI it) C →
      TracePres C
  | .leaf r, env, off, C, hadm, h => by
      simp only [srcI] at h
      rcases hadm with hr | hr
      · exact tracePres_run hD hr.1 h
      · exact tracePres_run hD hr.1 h
  | .meas q k, env, off, C, hadm, h => by
      simp only [srcI] at h
      exact tracePres_measure (by have := hadm.1; omega) (by have := hadm.2.1; omega) h
  | .cond s b, env, off, C, hadm, h => by
      simp only [srcI] at h
      obtain ⟨B, hB, rfl⟩ := GAt.cif_iff.mp h
      exact TracePres.meas (by have := hadm.2.1; omega)
        (level_tracePres admC hcall b env off B hadm.2.2 hB) TracePres.skip
  | .embed o b, env, off, C, hadm, h => by
      simp only [srcI] at h
      exact level_tracePres admC hcall b env (off + o.eval env ae) C hadm (GAt.embed_iff.mp h)
  | .loop .asc v lo hi b, env, off, C, hadm, h => by
      simp only [srcI] at h
      obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp h
      exact TracePres.foldl X _ _ TracePres.skip (fun k hk ↦
        level_tracePres admC hcall b _ off (X k) (hadm k (List.mem_range.mp hk))
          (hX k (List.mem_range.mp hk)))
  | .loop .head v lo hi b, env, off, C, hadm, h => by
      simp only [srcI] at h
      obtain ⟨X, hX, rfl⟩ := GAt.forRangeH_iff.mp h
      exact TracePres.foldr X _ (fun k hk ↦
        level_tracePres admC hcall b _ off (X k) (hadm k (List.mem_range.mp hk))
          (hX k (List.mem_range.mp hk)))
  | .loop .desc v lo hi b, env, off, C, hadm, h => by
      simp only [srcI] at h
      obtain ⟨X, hX, rfl⟩ := GAt.forRangeDown_iff.mp h
      exact TracePres.foldl X _ _ TracePres.skip (fun k hk ↦
        level_tracePres admC hcall b _ off (X k)
          (hadm k (List.mem_range.mp (List.mem_reverse.mp hk)))
          (hX k (List.mem_range.mp (List.mem_reverse.mp hk))))
  | .ite p x y, env, off, C, hadm, h => by
      simp only [srcI] at h
      have h' := GAt.ite_iff.mp h
      cases hp : p.eval env ae
      · rw [hp] at h'
        exact level_tracePres admC hcall y env off C (hadm.2 hp) h'
      · rw [hp] at h'
        exact level_tracePres admC hcall x env off C (hadm.1 hp) h'
  | .call g as m, env, off, C, hadm, h => by
      simp only [srcI] at h
      exact hcall g as m env off C hadm h
  | .condPar v n s q b, env, off, C, hadm, h => by
      simp only [srcI] at h
      obtain ⟨hsc, hrs, hpb, -⟩ := hadm
      obtain ⟨hleaf, hfree, hwires, hnd, -⟩ := parBodyOK_spec hpb
      obtain ⟨X, hX, rfl⟩ := GAt.forRange_iff.mp (GAt.cifPar_unfold.mp h)
      refine TracePres.foldl X _ _ TracePres.skip (fun j hj ↦ ?_)
      have hj' := List.mem_range.mp hj
      have e0 : (GExpr.lit 0).eval env ae + j = j := by simp [nexpr_eval]
      have hXj := hX j hj'
      rw [e0] at hXj
      have hite := GAt.ite_iff.mp hXj
      cases hq : q.eval ((v, j) :: env) ae
      · rw [hq] at hite
        rw [GAt.skip_inv hite]; exact TracePres.skip
      · rw [hq] at hite
        obtain ⟨B, hB, hXe⟩ := GAt.cif_iff.mp hite
        rw [hXe]
        have hjn : j < n.eval env ae := by
          simp only [nexpr_eval] at hj'; omega
        have hsel : s.idx.eval ((v, j) :: env) ae ∈ paritySel env ae v n s q := by
          simp only [paritySel, List.mem_map, List.mem_filter, List.mem_range]
          exact ⟨j, ⟨hjn, hq⟩, rfl⟩
        have hlt : s.idx.eval ((v, j) :: env) ae < dim := by have := hrs _ hsel; omega
        obtain ⟨hcom, hw⟩ := leaf_binder (dim := dim) (ae := ae) (env := env) (off := off) v j
          (srcL b) hfree
        rw [GAt.unique hB (GAt_leaf (srcL b) hleaf)]
        refine TracePres.meas hlt ?_ TracePres.skip
        rw [hcom]
        exact TracePres.of_comOK (comOK_leafCom (srcL b) hleaf
          (fun x hx ↦ by have := hwires x hx; omega) hnd)
end

include hD in
/-- **The call rule, discharged**: to every call depth, every admitted call site executes to a
trace-preserving command. -/
theorem callTracePres (hgs : GadgetsOK gs)
    (hlib : ∀ g d, gs.find g = some d → (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true) :
    ∀ n, CallTracePres (gs := gs) (ae := ae) (dim := dim) (AdmitCall gs (SynthOK D ae) D ae n)
  | 0 => fun _ _ _ _ _ _ h ↦ h.elim
  | n + 1 => by
      intro g as m env off C hadm h
      obtain ⟨d, hd, hr, har, hcase⟩ := hadm
      obtain ⟨⟨R, hR⟩, hshift⟩ := hlib g d hd
      have ih := callTracePres hgs hlib n
      have body : ∀ off', AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae
          (d.params.zip (as.map (fun e ↦ e.eval env ae)) ++ env) off' R →
          ∀ C', GAt gs ae dim env off' (.call g as .idM) C' → TracePres C' := by
        intro off' hadmR C' hC'
        have hb := (GAt.call_iff gs ae dim hgs hd hr env off' C').mp hC'
        obtain ⟨C'', hC'', hrel⟩ :=
          (SrcEquiv.sound (dict_regroup (Dict_of_dict hR) hshift)).2 _ off' C' hb
        exact TracePres.of_related hrel (level_tracePres D hD _ ih R _ off' C'' hadmR hC'')
      rcases hcase with ⟨rfl, hRa⟩ | ⟨o, ho, hRa⟩
      · have hsrc : callSrc g as MapExpr.idM = .call g as .idM := by
          simp [callSrc, shiftOf, MapExpr.idM]
        rw [hsrc] at h
        exact body off (hRa R hR) C h
      · have hsrc : callSrc g as m = .embed o (.call g as .idM) := by simp [callSrc, ho]
        rw [hsrc] at h
        exact body _ (hRa R hR) C (GAt.embed_iff.mp h)

include hD in
/-- **An admitted source program executes to a trace-preserving command**, at every
parameter point where its IR is admitted, as the pass chain's endpoint asks. -/
theorem source_tracePres (hgs : GadgetsOK gs)
    (hlib : ∀ g d, gs.find g = some d → (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true)
    (n : Nat) (env : VarEnv) (c : Circ) (hshift : rawShiftFree c = true)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R)
    (hR : ∃ R, dict c = some R) {C : BaseCom dim} (h : GAt gs ae dim env 0 c C) :
    TracePres C := by
  obtain ⟨R, hR⟩ := hR
  obtain ⟨C', hC', hrel⟩ :=
    (SrcEquiv.sound (dict_regroup (Dict_of_dict hR) hshift)).2 env 0 C h
  exact TracePres.of_related hrel
    (level_tracePres D hD _ (callTracePres D hD hgs hlib n) R env 0 C' (hadm R hR) hC')

/-- A compiled body has a dictionary IR. -/
theorem dict_of_compileK {c : Circ} {T : QParamPPM.QParamPPMAST} (hT : compileK c = some T) :
    ∃ R, dict c = some R := by
  simp only [compileK, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hT
  obtain ⟨R, hR, -⟩ := hT
  exact ⟨R, hR⟩

/-- The library condition of `source_tracePres`, from the pass chain's `LibCompiled`. -/
theorem lib_dicts_of_compiled {genvC : QParamPPM.PPMGadgetEnv} (hlib : LibCompiled gs genvC) :
    ∀ g d, gs.find g = some d → (∃ R, dict d.body = some R) ∧ rawShiftFree d.body = true := by
  intro g d hd
  obtain ⟨pg, -, -, hcomp, hshift⟩ := hlib g d hd
  exact ⟨dict_of_compileK hcomp, hshift⟩

end Admitted

#verify_clean TracePres.meas
#verify_clean level_tracePres
#verify_clean callTracePres
#verify_clean source_tracePres
#verify_clean lib_dicts_of_compiled

end FormalRV.Descent.Passes
