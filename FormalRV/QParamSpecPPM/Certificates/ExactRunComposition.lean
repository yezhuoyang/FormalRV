import FormalRV.QParamSpecPPM.Certificates.FlushCertificate

/-!
# Exact rotation runs from single-rotation capsules

This module assembles exact rotation runs from checked single-rotation capsules. A `Step` is one rotation
with its clean pool, command and junk; `PreservesLater`, `cleanPool`, `commandFrom` and `junkFrom` describe
a run, and `extend` and `compose` are the assembly results. The only cross-leaf obligations are local
resource commutation and preservation of a later clean pool; no equation or approximation bound for the
enclosing run is an input.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ExactRunComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation

structure Step (dim : Nat) where
  rotation : RotSym
  clean : List Nat
  command : BaseCom dim
  junk : DensityMat dim → DensityMat dim

def PreservesLater {dim : Nat} (a b : Step dim) : Prop :=
  ∀ ρ, CleanOn dim a.clean ρ → CleanOn dim b.clean ρ →
    CleanOn dim b.clean (c_eval a.command ρ)

def cleanPool {dim : Nat} (steps : List (Step dim)) : List Nat := steps.flatMap Step.clean

def commandFrom {dim : Nat} (steps : List (Step dim)) (C : BaseCom dim) : BaseCom dim :=
  steps.foldl (fun acc s ↦ Com.useq acc s.command) C

def junkFrom {dim : Nat} (steps : List (Step dim)) (J : DensityMat dim → DensityMat dim) :
    DensityMat dim → DensityMat dim := steps.foldl (fun acc s ↦ s.junk ∘ acc) J

theorem extend (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (Good : RotSym → Prop) (W : List Nat) (steps : List (Step dim))
    (hlocal : ∀ s ∈ steps, FlushCertificate.Certificate dim env aenv off
      [s.rotation] s.clean s.command s.junk 0)
    (hgood : ∀ s ∈ steps, Good s.rotation)
    (hcomm : ∀ s ∈ steps, ∀ r, Good r → ∀ ρ,
      idealRotations dim env aenv off [r] (s.junk ρ) =
        s.junk (idealRotations dim env aenv off [r] ρ))
    (hpairs : steps.Pairwise PreservesLater) :
    ∀ (prior : List RotSym) (Cp : BaseCom dim) (J : DensityMat dim → DensityMat dim),
      FlushCertificate.Certificate dim env aenv off prior W Cp J 0 →
      (∀ r, Good r → ∀ ρ, idealRotations dim env aenv off [r] (J ρ) =
        J (idealRotations dim env aenv off [r] ρ)) →
      (∀ s ∈ steps, ∀ ρ, CleanOn dim W ρ → CleanOn dim s.clean (c_eval Cp ρ)) →
      FlushCertificate.Certificate dim env aenv off (prior ++ steps.map Step.rotation) W
        (commandFrom steps Cp) (junkFrom steps J) 0 := by
  induction steps with
  | nil =>
    intro prior Cp J hp _ _
    simpa [commandFrom, junkFrom] using! hp
  | cons a tail ih =>
    intro prior Cp J hp hc hw
    have hpa := (List.pairwise_cons.mp hpairs).1
    have hpt := (List.pairwise_cons.mp hpairs).2
    have hnew := FlushCertificate.Certificate.snoc_exact a.rotation hp
      (hlocal a (by simp)) (hc a.rotation (hgood a (by simp)))
      (fun _ h ↦ h) (hw a (by simp))
    have hcnew : ∀ r, Good r → ∀ ρ,
        idealRotations dim env aenv off [r] ((a.junk ∘ J) ρ) =
          (a.junk ∘ J) (idealRotations dim env aenv off [r] ρ) := by
      intro r hr ρ
      simp only [Function.comp_apply, hcomm a (by simp) r hr, hc r hr]
    have hwnew : ∀ s ∈ tail, ∀ ρ, CleanOn dim W ρ →
        CleanOn dim s.clean (c_eval (Com.useq Cp a.command) ρ) := by
      intro s hs ρ hρ
      rw [c_eval_useq]
      exact hpa s hs _ (hw a (by simp) ρ hρ) (hw s (by simp [hs]) ρ hρ)
    have hrest := ih (fun s hs ↦ hlocal s (by simp [hs]))
      (fun s hs ↦ hgood s (by simp [hs]))
      (fun s hs ↦ hcomm s (by simp [hs])) hpt
      (prior ++ [a.rotation]) (Com.useq Cp a.command) (a.junk ∘ J) hnew hcnew hwnew
    simpa only [List.map_cons, List.append_assoc, List.singleton_append,
      commandFrom, junkFrom, List.foldl_cons] using! hrest

/-- A run's error is exactly zero because each physical leaf is checked at zero and its
resources stay separate from later leaves. The whole-run channel is a conclusion. -/
theorem compose (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (Good : RotSym → Prop) (steps : List (Step dim))
    (hlocal : ∀ s ∈ steps, FlushCertificate.Certificate dim env aenv off
      [s.rotation] s.clean s.command s.junk 0)
    (hgood : ∀ s ∈ steps, Good s.rotation)
    (hcomm : ∀ s ∈ steps, ∀ r, Good r → ∀ ρ,
      idealRotations dim env aenv off [r] (s.junk ρ) =
        s.junk (idealRotations dim env aenv off [r] ρ))
    (hpairs : steps.Pairwise PreservesLater) :
    FlushCertificate.Certificate dim env aenv off (steps.map Step.rotation) (cleanPool steps)
      (commandFrom steps Com.cskip) (junkFrom steps id) 0 := by
  apply extend dim env aenv off Good (cleanPool steps) steps hlocal hgood hcomm hpairs []
    Com.cskip id (.nil _) (fun _ _ _ ↦ rfl)
  intro s hs ρ hρ
  apply cleanOn_mono ?_ hρ
  intro w hw
  exact List.mem_flatMap.mpr ⟨s, hs, hw⟩

#verify_clean FormalRV.QParamSpecPPM.ExactRunComposition.extend
#verify_clean FormalRV.QParamSpecPPM.ExactRunComposition.compose

end FormalRV.QParamSpecPPM.ExactRunComposition

