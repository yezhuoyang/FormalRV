import FormalRV.QParamSpecPPM.ScopedHCompilation

/-! A parametric client of the reusable compiler packets. One local H theorem plus one loop
constructor proves the actual compiler and scoped interpreter for the Hadamard layer used by
the Primer and DJ examples. No quantum-channel premise is supplied by this client. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace FormalRV.QParamSpecPPM.HLayerPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.ApproximateRegionComposition
open FormalRV.QParamSpecPPM.Junk

def q : GExpr := .add (.var "base") (.var "i")
def source : Circ := .forRange "i" (.lit 0) (.var "n") (.H q)
def raw : QParamPPMAST := (Circ.toQParamPPMAST source).getD .nop
def site : GExpr := .mul (.var "i") (.lit 3)
def body : QParamPPMAST := ScopedHCompilation.block q site
  (.add site (.lit 1)) (.add (.add site (.lit 1)) (.lit 1))
def target : QParamPPMAST := .forRange "i" (.lit 0) (.var "n") body

theorem compilation : Circ.toQParamPPMAST source = some raw := by decide
theorem scoping : ScopedCalls.inlineCallsScoped [] 32 raw =
    some (target, .mul (.sub (.var "n") (.lit 0)) (.lit 3)) := by decide
theorem layout : recordLayoutOK "i" (.var "n") body = true := by decide
theorem pitch (e : VarEnv) (ae : ArrEnv) :
    (recordPitch "i" (.var "n") (mWidth body)).eval e ae = 9 := rfl

def config (base n : Nat) : Placement :=
  ⟨.lit (base + n), .lit (base + 4*n), .lit (base + 13*n), .lit 0⟩
def env (base n : Nat) : VarEnv := [("base", base), ("n", n)]
def start : Cursor := ⟨.lit 0, []⟩
def inside : Cursor := ⟨.add (.lit 0)
  (.mul (.sub (.var "i") (.lit 0)) (recordPitch "i" (.var "n") (mWidth body))), []⟩
def finish : Cursor := ⟨.add (.lit 0)
  (.mul (.sub (.var "n") (.lit 0)) (recordPitch "i" (.var "n") (mWidth body))), []⟩

noncomputable def physical (dim base n k : Nat) : BaseCom dim :=
  HCompilation.command (config base n) inside (("i", k) :: env base n) [] dim site q
noncomputable def ideal (dim base k : Nat) : BaseCom dim :=
  Com.embedU (BaseUCom.H (base+k))
noncomputable def junk (dim base n k : Nat) : DensityMat dim → DensityMat dim :=
  HCompilation.junk (config base n) inside (("i", k) :: env base n) [] dim site
noncomputable def targetAmp (dim base n k : Nat) : ℝ :=
  ExactChannelBounds.factor (physical dim base n k)
noncomputable def junkAmp (dim base n k : Nat) : ℝ :=
  ApproximateHRegion.junkFactor dim (base+n+3*k) (base+4*n+9*k)
noncomputable def idealAmp (dim base n k : Nat) : ℝ :=
  junkAmp dim base n k * ExactChannelBounds.factor (ideal dim base k)

theorem zero_error (L K : Nat → ℝ) (xs : List Nat) (k : ℝ) :
    errorFoldL (fun _ ↦ 0) L K xs 0 k = 0 := by
  induction xs generalizing k with
  | nil => rfl
  | cons j js ih => simpa only [errorFoldL, mul_zero, zero_mul, add_zero] using ih (K j * k)

/-- These scalar inequalities are the entire local proof at every loop ordinal. -/
theorem leaf (gs : GadgetEnv) (dim base n k : Nat)
    (hk : k < n) (hfit : base + 13*n < dim) :
    Packet gs 1 (config base n) inside (HCompilation.after (config base n) inside)
      [] dim (("i", k) :: env base n) 0 (base+n) (base+13*n)
      (base+4*n+9*k) (base+4*n+9*(k+1)) (.H q) body
      (physical dim base n k) (ideal dim base k) (junk dim base n k) 0
      (targetAmp dim base n k) (idealAmp dim base n k) (junkAmp dim base n k) := by
  have h := ScopedHCompilation.packet gs 0 (config base n) inside
    (("i", k) :: env base n) [] dim (base+n) site q
    site (.add site (.lit 1)) (.add (.add site (.lit 1)) (.lit 1))
    rfl (by simp [nexpr_eval]) (by simp [nexpr_eval, Nat.add_assoc])
  simp [config, inside, site, q, env, nexpr_eval, pitch] at h
  have hh := h hk (by omega) (by omega) hfit
  simpa [physical, ideal, junk, targetAmp, idealAmp, junkAmp, config, inside,
      site, q, env, nexpr_eval, pitch, Nat.mul_add, Nat.add_mul, Nat.add_assoc,
      Nat.mul_comm] using hh

noncomputable def compiledCommand (dim base n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun C k ↦ Com.useq C (physical dim base n k)) Com.cskip
noncomputable def sourceCommand (dim base n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun C k ↦ Com.useq C (ideal dim base k)) Com.cskip
noncomputable def resourceMap (dim base n : Nat) : DensityMat dim → DensityMat dim :=
  junkFoldL (junk dim base n) (List.range n) id

theorem packet (gs : GadgetEnv) (dim base n : Nat) (hfit : base + 13*n < dim) :
    Packet gs 2 (config base n) start finish [] dim (env base n) 0
      (base+n) (base+13*n) (base+4*n) (base+4*n+9*n) source target
      (compiledCommand dim base n) (sourceCommand dim base n) (resourceMap dim base n) 0
      (ampFoldL (targetAmp dim base n) (List.range n) 1)
      (ampFoldL (idealAmp dim base n) (List.range n) 1)
      (ampFoldL (junkAmp dim base n) (List.range n) 1) := by
  obtain ⟨bodyCirc, actual, hsyntax, _, _⟩ :=
    ScopedHCompilation.allocated (config base n) inside [] dim (env base n)
      q site site (.add site (.lit 1)) (.add (.add site (.lit 1)) (.lit 1))
      rfl (by simp [nexpr_eval]) (by simp [nexpr_eval, Nat.add_assoc])
  have h := Packet.forRange (gs := gs) (sf := 1) (cfg := config base n)
    (s0 := start) (ae := []) (dim := dim) (env := env base n) (off := 0)
    (D := base+n) (M := base+13*n) (body := .H q) (target := body)
    "i" (.lit 0) (.var "n") (HCompilation.after (config base n) inside) bodyCirc
    (base+4*n) 9 (physical dim base n) (ideal dim base) (junk dim base n)
    (fun _ ↦ 0) (targetAmp dim base n) (idealAmp dim base n) (junkAmp dim base n)
    layout hsyntax (by omega) (by simp [env, nexpr_eval]; omega) hfit
    (by
      intro k hk
      have hk' : k < n := by simpa [env, nexpr_eval] using hk
      simpa [start, inside, env, nexpr_eval] using leaf gs dim base n k hk' hfit)
  simpa [source, target, start, finish, env, nexpr_eval,
    compiledCommand, sourceCommand, resourceMap, zero_error] using h

#verify_clean compilation
#verify_clean scoping
#verify_clean leaf
#verify_clean packet

end FormalRV.QParamSpecPPM.HLayerPacket
