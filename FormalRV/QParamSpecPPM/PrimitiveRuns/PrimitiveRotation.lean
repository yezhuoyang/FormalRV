import FormalRV.QParamSpecPPM.Capsules.HCompilation
import FormalRV.QParamSpecPPM.Capsules.GenericTSupport
import FormalRV.QParamSpecPPM.Certificates.ExactRunComposition

/-!
# One primitive rotation with a concrete resource contract

This module describes one actual primitive rotation with a concrete resource contract: its data wires
(`dataWires`, `DataValid`), its `depth`, ancilla and record slots (`HCompilation.ancilla`, `HCompilation.record`), its `clean` and
`touched` wires, its `command`, `junk` and final cursor `after`, packaged as a `step`, and the resource
side condition `ResourcesReady`. It proves `allocated` and `certificate`. Arbitrary merged runs use the
same definitions rather than duplicating the T and quarter gadget proofs.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRotation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.GenericQuarterProduction FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.TInjectionPin FormalRV.QParamSpecPPM.TFrameClosure
open FormalRV.QParamPPM.GenericTProduction (positiveJ)
open FormalRV.QParamSpecPPM.ExactRunComposition

def dataWires (cfg : Placement) (env : VarEnv) (aenv : ArrEnv) (r : RotSym) : List Nat :=
  r.axis.map (fun f ↦ cfg.dataOff.eval env aenv + f.qubit.eval env aenv)

structure DataValid (cfg : Placement) (env : VarEnv) (aenv : ArrEnv) (dim : Nat)
    (r : RotSym) : Prop where
  quantum : ∀ f ∈ r.axis, f.reg = .q
  distinct : (dataWires cfg env aenv r).Nodup
  bounded : ∀ f ∈ r.axis, cfg.dataOff.eval env aenv + f.qubit.eval env aenv < dim

def depth (r : RotSym) : Nat := r.exp.eval [] []

section
variable (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv) (site : GExpr)
local notation "A" => HCompilation.ancilla cfg env aenv site 0
local notation "B" => HCompilation.ancilla cfg env aenv site 1
local notation "C" => HCompilation.ancilla cfg env aenv site 2
local notation "M" => cfg.measAnc.eval env aenv
local notation "s0" => HCompilation.record cfg st env aenv 0
local notation "s1" => HCompilation.record cfg st env aenv 1
local notation "s2" => HCompilation.record cfg st env aenv 2
local notation "s3" => HCompilation.record cfg st env aenv 3
local notation "s4" => HCompilation.record cfg st env aenv 4
local notation "s5" => HCompilation.record cfg st env aenv 5
local notation "s6" => HCompilation.record cfg st env aenv 6
local notation "s7" => HCompilation.record cfg st env aenv 7
local notation "s8" => HCompilation.record cfg st env aenv 8

def clean (r : RotSym) : List Nat := match depth r with
  | 2 => [M, s0, s1, s2]
  | 3 => if r.neg then [M, s0, s1, s2, s3, s4, s5, s6, s7, s8]
    else [M, s0, s1, s2, s3, s4, s5]
  | _ => []

def touched (r : RotSym) : List Nat := match depth r with
  | 2 => [A, s0, s1, s2]
  | 3 => if r.neg then [A, s0, s1, s2, B, s3, s4, s5, C, s6, s7, s8]
    else [A, s0, s1, s2, B, s3, s4, s5]
  | _ => []

noncomputable def command (dim : Nat) (r : RotSym) : BaseCom dim := match depth r with
  | 1 => FrameDictionary.frameCom aenv dim env cfg.ancBase cfg.dataOff r.axis
  | 2 => GenericQuarterCapsule.signedQuarter cfg st aenv dim env site r
  | 3 => GenericTAllocation.injectionCommand cfg st aenv dim env site
    (.add site (.lit 1)) (.add site (.lit 2)) r
  | _ => Com.cskip

noncomputable def junk (dim : Nat) (r : RotSym) : DensityMat dim → DensityMat dim :=
  match depth r with
  | 2 => qrJunk dim A s0 s1 s2
  | 3 => if r.neg then negativeJ dim A s0 s1 s2 B s3 s4 s5 C s6 s7 s8
    else positiveJ dim A s0 s1 s2 B s3 s4 s5
  | _ => id

def after (r : RotSym) : Cursor := match depth r with
  | 2 => quarterCursor cfg st 0 1
  | 3 => injectionCursor cfg st r.neg
  | _ => st

noncomputable def step (dim : Nat) (r : RotSym) : Step dim :=
  ⟨r, clean cfg st env aenv r, command cfg st env aenv site dim r,
    junk cfg st env aenv site dim r⟩

/-- These are exactly the evaluated local physical obligations of the primitive capsules.
They are bounds, data addresses and resource separation, with no channel equation. -/
def ResourcesReady (dim : Nat) (r : RotSym) : Prop := match depth r with
  | 2 => Resources dim A M s0 s1 s2 ∧
    (∀ w ∈ [A, M, s0, s1, s2], w ∉ dataWires cfg env aenv r)
  | 3 => Resources dim A M s0 s1 s2 ∧ Resources dim B M s3 s4 s5 ∧
    List.Disjoint [M, s3, s4, s5] [A, s0, s1, s2] ∧
    if r.neg then Resources dim C M s6 s7 s8 ∧
      (∀ w ∈ [A, B, C, M, s0, s1, s2, s3, s4, s5, s6, s7, s8],
        w ∉ dataWires cfg env aenv r) ∧
      List.Disjoint [M, s6, s7, s8] [A, s0, s1, s2] ∧
      List.Disjoint [M, s6, s7, s8] [B, s3, s4, s5]
    else (∀ w ∈ [A, B, M, s0, s1, s2, s3, s4, s5], w ∉ dataWires cfg env aenv r)
  | _ => True

theorem allocated (dim : Nat) (r : RotSym) (hc : closedE r.exp = true) (he : depth r ≤ 3) :
    AllocatedAs cfg st (after cfg st r) aenv dim env (rotToPPM site r)
      (command cfg st env aenv site dim r) := by
  have hz : depth r = 0 ∨ depth r = 1 ∨ depth r = 2 ∨ depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · have hp : rotToPPM site r = .nop := by
      simp [rotToPPM, hc, show r.exp.eval [] [] = 0 from hz]
    simpa only [command, after, hz, hp] using! AllocatedAs.nop cfg st aenv dim env
  · simpa only [command, after, hz] using!
      GenericFrameCapsule.depth_one_allocated cfg st aenv dim env site r hc hz
  · simpa only [command, after, hz] using!
      GenericQuarterCapsule.quarter_allocated cfg st aenv dim env site r hc hz
  · simpa only [command, after, hz] using!
      GenericTCapsule.t_allocated cfg st aenv dim env site r hc hz

theorem certificate (dim : Nat) (r : RotSym) (hc : closedE r.exp = true)
    (he : depth r ≤ 3) (hd : DataValid cfg env aenv dim r)
    (hr : ResourcesReady cfg st env aenv site dim r) :
    FlushCertificate.Certificate dim env aenv (cfg.dataOff.eval env aenv) [r]
      (clean cfg st env aenv r) (command cfg st env aenv site dim r)
      (junk cfg st env aenv site dim r) 0 := by
  have hd' : r.exp.eval env aenv = depth r := closedE_eval r.exp hc env aenv
  have hz : depth r = 0 ∨ depth r = 1 ∨ depth r = 2 ∨ depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · simpa only [clean, command, junk, hz] using!
      BuiltinRotationCapsules.depth_zero dim env aenv _ r (hd'.trans hz) []
  · simpa only [clean, command, junk, hz] using!
      GenericFrameCapsule.depth_one aenv dim env cfg.ancBase cfg.dataOff r (hd'.trans hz)
        hd.quantum hd.distinct hd.bounded []
  · simp only [ResourcesReady, hz] at hr
    simpa only [clean, command, junk, hz, HCompilation.ancilla, HCompilation.record, Nat.add_zero, Nat.add_assoc] using!
      GenericQuarterCapsule.quarter cfg st aenv dim env site r (hd'.trans hz)
        hd.quantum hd.distinct hd.bounded hr.1 hr.2
  · cases hn : r.neg with
    | false =>
      simp only [ResourcesReady, hz, hn, Bool.false_eq_true, ite_false] at hr
      obtain ⟨ha, hb, hf, hs⟩ := hr
      simpa only [clean, command, junk, hz, hn, Bool.false_eq_true, ite_false, HCompilation.ancilla, HCompilation.record,
        TInjectionPin.record, advance, nexpr_eval, Nat.add_zero, Nat.add_assoc] using!
        GenericTCapsule.positive cfg st aenv dim env site (.add site (.lit 1))
          (.add site (.lit 2)) r hn (hd'.trans hz) hd.quantum hd.distinct hd.bounded
          ha hb hs hf
    | true =>
      simp only [ResourcesReady, hz, hn, ite_true] at hr
      obtain ⟨ha, hb, hf, hC, hs, hfA, hfB⟩ := hr
      simpa only [clean, command, junk, hz, hn, ite_true, HCompilation.ancilla, HCompilation.record,
        TInjectionPin.record, advance, nexpr_eval, Nat.add_zero, Nat.add_assoc] using!
        GenericTCapsule.negative cfg st aenv dim env site (.add site (.lit 1))
          (.add site (.lit 2)) r hn (hd'.trans hz) hd.quantum hd.distinct hd.bounded
          ha hb hC hs hf hfA hfB

end

#verify_clean FormalRV.QParamSpecPPM.PrimitiveRotation.allocated
#verify_clean FormalRV.QParamSpecPPM.PrimitiveRotation.certificate

end FormalRV.QParamSpecPPM.PrimitiveRotation
