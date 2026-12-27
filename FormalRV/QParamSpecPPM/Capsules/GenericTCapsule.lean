import FormalRV.QParamPPM.T.GenericTNegative
import FormalRV.QParamSpecPPM.Capsules.GenericTLayout

/-!
# Checked arbitrary-axis T rotation capsule

The certificate concerns the actual symbolic allocator and its real nested quarter gadgets.
All semantic obligations are discharged by the production channel proofs. Its public premises
are evaluated parameter bounds, distinct data operands, fresh SSA records, and the clean pool.
The local software frames are applied before this boundary, for both signs.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GenericTCapsule

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.Descent FormalRV.Descent.AngleDepth FormalRV.PauliRotation
open FormalRV.QParamPPM.TInjectionPin FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterProduction FormalRV.QParamPPM.GenericTProduction
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamSpecPPM.FrameDictionary FormalRV.QParamSpecPPM.GenericFrameCapsule
open FormalRV.QParamSpecPPM.GenericQuarterCapsule FormalRV.QParamSpecPPM.GenericTAllocation
open FormalRV.QParamSpecPPM.GenericTLayout FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation

theorem ideal_eighth (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab off : GExpr)
    (r : RotSym) (he : r.exp.eval env aenv = 3)
    (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ off.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hv : ∀ f ∈ r.axis, off.eval env aenv + f.qubit.eval env aenv < dim)
    (ρ : DensityMat dim) :
    idealRotations dim env aenv (off.eval env aenv) [r] ρ =
      conjBy (rotOf (if r.neg then -(Real.pi / 8) else Real.pi / 8)
        (paulis dim (groundAxis ab off aenv env r.axis))) ρ := by
  rw [idealRotation_data aenv dim env ab _ r hq hd hv, ← frameMatrix_offset,
    ← paulis_ground]
  simp only [RotN.theta, RotSym.eval, RAngleN.val, he]
  norm_num only [pow_succ, pow_zero, one_mul]

private theorem ground_facts (cfg : Placement) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (r : RotSym) (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hv : ∀ f ∈ r.axis, cfg.dataOff.eval env aenv + f.qubit.eval env aenv < dim) :
    ((groundAxis cfg.ancBase cfg.dataOff aenv env r.axis).map PFactor.qubit).Nodup ∧
    (∀ f ∈ groundAxis cfg.ancBase cfg.dataOff aenv env r.axis, f.qubit < dim) ∧
    (∀ w, w ∉ r.axis.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv) →
      w ∉ (groundAxis cfg.ancBase cfg.dataOff aenv env r.axis).map PFactor.qubit) := by
  have hP := ground_data aenv env cfg.ancBase cfg.dataOff r.axis hq
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hP, List.map_map, Function.comp_def] using! hd
  · intro f hf
    rw [hP] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact hv g hg
  · intro w hw
    simpa only [hP, List.map_map, Function.comp_def] using! hw

section

variable (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
variable (a b c : GExpr)

local notation "A" => GExpr.eval env aenv (GExpr.add cfg.ancBase a)
local notation "B" => GExpr.eval env aenv (GExpr.add cfg.ancBase b)
local notation "C" => GExpr.eval env aenv (GExpr.add cfg.ancBase c)
local notation "M" => cfg.measAnc.eval env aenv
local notation "s₀" => GExpr.eval env aenv (record cfg st.base 0)
local notation "s₁" => GExpr.eval env aenv (record cfg st.base 1)
local notation "s₂" => GExpr.eval env aenv (record cfg st.base 2)
local notation "s₃" => GExpr.eval env aenv (record cfg st.base 3)
local notation "s₄" => GExpr.eval env aenv (record cfg st.base 4)
local notation "s₅" => GExpr.eval env aenv (record cfg st.base 5)
local notation "s₆" => GExpr.eval env aenv (record cfg st.base 6)
local notation "s₇" => GExpr.eval env aenv (record cfg st.base 7)
local notation "s₈" => GExpr.eval env aenv (record cfg st.base 8)

/-- All requirements concern actual evaluated indices; there is no enclosing gate theorem
or approximation hypothesis in the positive capsule. -/
theorem positive (r : RotSym) (hn : r.neg = false) (he : r.exp.eval env aenv = 3)
    (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hv : ∀ f ∈ r.axis, cfg.dataOff.eval env aenv + f.qubit.eval env aenv < dim)
    (ha : Resources dim A M s₀ s₁ s₂) (hb : Resources dim B M s₃ s₄ s₅)
    (hsep : ∀ w ∈ [A, B, M, s₀, s₁, s₂, s₃, s₄, s₅],
      w ∉ r.axis.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv))
    (hfresh : List.Disjoint [M, s₃, s₄, s₅] [A, s₀, s₁, s₂]) :
    FlushCertificate.Certificate dim env aenv (cfg.dataOff.eval env aenv) [r]
      [M, s₀, s₁, s₂, s₃, s₄, s₅] (injectionCommand cfg st aenv dim env a b c r)
      (positiveJ dim A s₀ s₁ s₂ B s₃ s₄ s₅) 0 := by
  obtain ⟨hPd, hPv, hPs⟩ := ground_facts cfg aenv dim env r hq hd hv
  have hF : ∀ ρ, c_eval (frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis) ρ =
      conjBy (paulis dim (groundAxis cfg.ancBase cfg.dataOff aenv env r.axis)) ρ := by
    intro ρ
    simpa only [paulis_ground, conjBy] using!
      frameCom_channel aenv dim env cfg.ancBase cfg.dataOff r.axis ρ
  apply BuiltinRotationCapsules.exact_single
  intro ρ hρ
  rw [ideal_eighth aenv dim env cfg.ancBase cfg.dataOff r he hq hd hv,
    injection_positive_eq cfg st aenv dim env a b c r hn]
  simp only [hn, Bool.false_eq_true, ite_false]
  exact positive_channel dim A B M s₀ s₁ s₂ s₃ s₄ s₅
    (groundAxis cfg.ancBase cfg.dataOff aenv env r.axis) ha hb hPd hPv
    (fun w hw ↦ hPs w (hsep w hw)) hfresh _ hF ρ hρ

/-- The negative capsule includes the final actual negative quarter and its fresh resources. -/
theorem negative (r : RotSym) (hn : r.neg = true) (he : r.exp.eval env aenv = 3)
    (hq : ∀ f ∈ r.axis, f.reg = .q)
    (hd : (r.axis.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv)).Nodup)
    (hv : ∀ f ∈ r.axis, cfg.dataOff.eval env aenv + f.qubit.eval env aenv < dim)
    (ha : Resources dim A M s₀ s₁ s₂) (hb : Resources dim B M s₃ s₄ s₅)
    (hc : Resources dim C M s₆ s₇ s₈)
    (hsep : ∀ w ∈ [A, B, C, M, s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈],
      w ∉ r.axis.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv))
    (hfresh : List.Disjoint [M, s₃, s₄, s₅] [A, s₀, s₁, s₂])
    (hfutureA : List.Disjoint [M, s₆, s₇, s₈] [A, s₀, s₁, s₂])
    (hfutureB : List.Disjoint [M, s₆, s₇, s₈] [B, s₃, s₄, s₅]) :
    FlushCertificate.Certificate dim env aenv (cfg.dataOff.eval env aenv) [r]
      [M, s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈]
      (injectionCommand cfg st aenv dim env a b c r)
      (TFrameClosure.negativeJ dim A s₀ s₁ s₂ B s₃ s₄ s₅ C s₆ s₇ s₈) 0 := by
  obtain ⟨hPd, hPv, hPs⟩ := ground_facts cfg aenv dim env r hq hd hv
  have hF : ∀ ρ, c_eval (frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis) ρ =
      conjBy (paulis dim (groundAxis cfg.ancBase cfg.dataOff aenv env r.axis)) ρ := by
    intro ρ
    simpa only [paulis_ground, conjBy] using!
      frameCom_channel aenv dim env cfg.ancBase cfg.dataOff r.axis ρ
  apply BuiltinRotationCapsules.exact_single
  intro ρ hρ
  rw [ideal_eighth aenv dim env cfg.ancBase cfg.dataOff r he hq hd hv,
    injection_negative_channel cfg st aenv dim env a b c r hn]
  simp only [hn, ite_true]
  exact negative_channel dim A B C M s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈
    (groundAxis cfg.ancBase cfg.dataOff aenv env r.axis) ha hb hc hPd hPv
    (fun w hw ↦ hPs w (hsep w hw)) hfresh hfutureA hfutureB _ hF ρ hρ

/-- The actual rotation compiler selects this injection at closed depth three. Its cursor
accounts for all six positive or nine negative SSA records, starting at the incoming base. -/
theorem t_allocated (site : GExpr) (r : RotSym) (hc : closedE r.exp = true)
    (he : r.exp.eval [] [] = 3) :
    AllocatedAs cfg st (injectionCursor cfg st r.neg) aenv dim env
      (rotToPPM site r)
      (injectionCommand cfg st aenv dim env site (.add site (.lit 1)) (.add site (.lit 2)) r) := by
  rw [show rotToPPM site r = injectTRot site (.add site (.lit 1)) (.add site (.lit 2)) r by
    simp [rotToPPM, hc, he]]
  exact injection_allocated cfg st aenv dim env site (.add site (.lit 1)) (.add site (.lit 2)) r

end

#verify_clean FormalRV.QParamSpecPPM.GenericTCapsule.ideal_eighth
#verify_clean FormalRV.QParamSpecPPM.GenericTCapsule.positive
#verify_clean FormalRV.QParamSpecPPM.GenericTCapsule.negative
#verify_clean FormalRV.QParamSpecPPM.GenericTCapsule.t_allocated

end FormalRV.QParamSpecPPM.GenericTCapsule

