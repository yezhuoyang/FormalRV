import FormalRV.QParamSpecPPM.GateDictionary.AxisProductCommute

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CCXCompilerSyntax

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamPPM.PauliAlgebra

def axes (a b t : GExpr) : List (List PFactorS) :=
  [[⟨a,.z,.q⟩], [⟨b,.z,.q⟩], [⟨t,.z,.q⟩],
   [⟨a,.z,.q⟩,⟨b,.z,.q⟩], [⟨a,.z,.q⟩,⟨t,.z,.q⟩],
   [⟨b,.z,.q⟩,⟨t,.z,.q⟩], [⟨a,.z,.q⟩,⟨b,.z,.q⟩,⟨t,.z,.q⟩], [⟨t,.x,.q⟩]]

def Axis (a b t : GExpr) (P : List PFactorS) : Prop := P ∈ axes a b t

theorem good_run (a b t : GExpr) :
    RotMergeSoundness.GoodRun (Axis a b t) (gateRotsSym (.CCX a b t)) := by
  simp [RotMergeSoundness.GoodRun, gateRotsSym, hRotsSym, cczRotsSym, Axis, axes]

theorem known_sameWire_ne (env : VarEnv) (aenv : ArrEnv) (ds : DistinctWires)
    (a b : GExpr) (ka kb : PKind) (hne : a.eval env aenv ≠ b.eval env aenv)
    (hknown : knownDistinct ds a b = true) :
    sameWireD? ds ⟨a,ka,.q⟩ ⟨b,kb,.q⟩ = some false := by
  have hs : a ≠ b := fun h ↦ hne (congrArg (GExpr.eval env aenv) h)
  simp only [sameWireD?, show (PReg.q != PReg.q) = false from rfl, Bool.false_eq_true,
    if_false, beq_iff_eq, hs]
  split
  · next hc =>
      obtain ⟨hca,hcb⟩ : closedE a = true ∧ closedE b = true := by simpa using hc
      have hab : a.eval [] [] ≠ b.eval [] [] := by
        rw [← closedE_eval a hca env aenv, ← closedE_eval b hcb env aenv]
        exact hne
      simp [hab]
  · simp [hknown]

theorem compatible (env : VarEnv) (aenv : ArrEnv) (a b t : GExpr)
    (hat : a.eval env aenv ≠ t.eval env aenv) (hbt : b.eval env aenv ≠ t.eval env aenv)
    (P Q : List PFactorS) (hr : Axis a b t P) (hs : Axis a b t Q)
    (hc : commutesDExact [(a,b),(a,t),(b,t)] P Q = true) :
    ∀ f ∈ P, ∀ g ∈ Q, f.kind = g.kind ∨ f.qubit.eval env aenv ≠ g.qubit.eval env aenv := by
  let ds : DistinctWires := [(a,b),(a,t),(b,t)]
  have hzz (x y : GExpr) : factorAntiD? ds ⟨x,.z,.q⟩ ⟨y,.z,.q⟩ = some false := rfl
  have hxx (x y : GExpr) : factorAntiD? ds ⟨x,.x,.q⟩ ⟨y,.x,.q⟩ = some false := rfl
  have hzxt : factorAntiD? ds ⟨t,.z,.q⟩ ⟨t,.x,.q⟩ = some true := by simp [factorAntiD?, sameWireD?]
  have hxzt : factorAntiD? ds ⟨t,.x,.q⟩ ⟨t,.z,.q⟩ = some true := by simp [factorAntiD?, sameWireD?]
  have hatw (k l : PKind) := known_sameWire_ne env aenv ds a t k l hat (by simp [ds,knownDistinct])
  have hbtw (k l : PKind) := known_sameWire_ne env aenv ds b t k l hbt (by simp [ds,knownDistinct])
  have htaw (k l : PKind) := known_sameWire_ne env aenv ds t a k l (Ne.symm hat) (by simp [ds,knownDistinct])
  have htbw (k l : PKind) := known_sameWire_ne env aenv ds t b k l (Ne.symm hbt) (by simp [ds,knownDistinct])
  have haz : factorAntiD? ds ⟨a,.z,.q⟩ ⟨t,.x,.q⟩ = some false := by simpa only [factorAntiD?, show (PKind.z == PKind.x) = false from rfl, Bool.false_eq_true, if_false] using hatw .z .x
  have hbz : factorAntiD? ds ⟨b,.z,.q⟩ ⟨t,.x,.q⟩ = some false := by simpa only [factorAntiD?, show (PKind.z == PKind.x) = false from rfl, Bool.false_eq_true, if_false] using hbtw .z .x
  have hza : factorAntiD? ds ⟨t,.x,.q⟩ ⟨a,.z,.q⟩ = some false := by simpa only [factorAntiD?, show (PKind.x == PKind.z) = false from rfl, Bool.false_eq_true, if_false] using htaw .x .z
  have hzb : factorAntiD? ds ⟨t,.x,.q⟩ ⟨b,.z,.q⟩ = some false := by simpa only [factorAntiD?, show (PKind.x == PKind.z) = false from rfl, Bool.false_eq_true, if_false] using htbw .x .z
  change commutesDExact ds P Q = true at hc
  intro f hf g hg
  simp only [Axis, axes, List.mem_cons, List.not_mem_nil, or_false] at hr hs
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [commutesDExact, commutesD?, List.foldl_cons, List.foldl_nil,
      hzz,hxx,hzxt,hxzt,haz,hbz,hza,hzb] at hc
  all_goals try contradiction
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hg
    rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl
  all_goals first | exact Or.inl rfl | exact Or.inr hat | exact Or.inr hbt |
    exact Or.inr (Ne.symm hat) | exact Or.inr (Ne.symm hbt) | contradiction

theorem axes_commute (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (a b t : GExpr) (ha : off + a.eval env aenv < dim)
    (hb : off + b.eval env aenv < dim) (ht : off + t.eval env aenv < dim)
    (hab : a.eval env aenv ≠ b.eval env aenv)
    (hat : a.eval env aenv ≠ t.eval env aenv)
    (hbt : b.eval env aenv ≠ t.eval env aenv) :
    RotMergeSoundness.AxesCommute [(a,b),(a,t),(b,t)] (Axis a b t) dim env aenv off := by
  intro r s hr hs hc
  have hv (v : RotSym) (h : Axis a b t v.axis) :
      (v.axis.map (fun f ↦ f.reg.offset off + f.qubit.eval env aenv)).Nodup ∧
      ∀ f ∈ v.axis, f.reg.offset off + f.qubit.eval env aenv < dim := by
    simp only [Axis, axes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;>
      simp [h, PReg.offset, ha, hb, ht, hab, hat, hbt]
  have hq (P : List PFactorS) (h : Axis a b t P) : ∀ f ∈ P, f.reg = .q := by
    simp only [Axis, axes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  apply AxisProductCommute.axes dim env aenv off r s (hv r hr).1 (hv s hs).1 (hv r hr).2 (hv s hs).2
  intro f hf g hg
  rcases compatible env aenv a b t hat hbt _ _ hr hs hc f hf g hg with hk | hn
  · rw [hk]; exact AxisProductCommute.same_kind _ _ _ _
  · exact pad_u_disjoint_comm' _ _ _ _ _ (by simp only [hq _ hr f hf, hq _ hs g hg, PReg.offset]; omega)
#verify_clean FormalRV.QParamSpecPPM.CCXCompilerSyntax.good_run
#verify_clean FormalRV.QParamSpecPPM.CCXCompilerSyntax.axes_commute

end FormalRV.QParamSpecPPM.CCXCompilerSyntax

