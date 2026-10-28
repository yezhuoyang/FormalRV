import FormalRV.Compile.Passes.Readout.ReadoutPass
import FormalRV.Compile.Passes.Fuse.FusePassSound

/-!
# L3 ∘ L4: from the source program to VQEC, composed

`front_sound` composes the two proved passes: desugar every gadget body and the program, then
select at data base `0` (program) or `rv_database` (gadgets).  The VQEC semantics of the result
equals the source semantics at every call budget.  The side conditions are exactly the two
admission facts the passes rely on: placement offsets avoid the map binder `#i`, and the
source never mentions the reserved `rv_database`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.Symbolic (NExpr)
open FormalRV.Compile.Passes.Desugar
open FormalRV.Compile.AddressedPauliMatrix (Density)

theorem free_add (a b : GExpr) : free (.add a b) = (free a && free b) := by
  simp [free, NExpr.freeVars, Bool.not_or]

theorem free_idxVar : free (.var idxVar) = true := by decide

theorem reservedFree_desugar : ∀ p : QParamPPMAST, reservedFree p = true →
    reservedFree (desugar p) = true
  | .meas q c, h => by
      simpa [desugar, measCore, reservedFree, factorsFree] using h
  | .forRangeH v lo hi b, h => by
      simp only [reservedFree, Bool.and_eq_true] at h
      simp only [desugar, reservedFree, Bool.and_eq_true]
      exact ⟨h.1, reservedFree_desugar b h.2⟩
  | .call nm args m, h => by
      simp only [reservedFree, Bool.and_eq_true] at h
      simp only [desugar]
      cases hs : shiftOffset? m with
      | none => simpa [reservedFree, Bool.and_eq_true] using h
      | some e =>
          rw [shiftOffset?_eq_some.mp hs] at h
          simp only [mapFree, MapExpr.shift, free_add, free_idxVar, Bool.and_true] at h
          simp [reservedFree, h.1, h.2, mapFree, MapExpr.idM, free_idxVar]
  | .app a b, h => by
      simp only [reservedFree, Bool.and_eq_true] at h
      simp only [desugar, reservedFree, Bool.and_eq_true]
      exact ⟨reservedFree_desugar a h.1, reservedFree_desugar b h.2⟩
  | .forRange v lo hi b, h => by
      simp only [reservedFree, Bool.and_eq_true] at h
      simp only [desugar, reservedFree, Bool.and_eq_true]
      exact ⟨h.1, reservedFree_desugar b h.2⟩
  | .forRangeDown v hi b, h => by
      simp only [reservedFree, Bool.and_eq_true] at h
      simp only [desugar, reservedFree, Bool.and_eq_true]
      exact ⟨h.1, reservedFree_desugar b h.2⟩
  | .ite pr a b, h => by
      simp only [reservedFree, Bool.and_eq_true] at h
      simp only [desugar, reservedFree, Bool.and_eq_true]
      exact ⟨⟨h.1.1, reservedFree_desugar a h.1.2⟩, reservedFree_desugar b h.2⟩
  | .cond s b, h => by
      simp only [reservedFree, Bool.and_eq_true] at h
      simp only [desugar, reservedFree, Bool.and_eq_true]
      exact ⟨h.1, reservedFree_desugar b h.2⟩
  | .embed e b, h => by
      simp only [reservedFree, Bool.and_eq_true] at h
      simp only [desugar, reservedFree, Bool.and_eq_true]
      exact ⟨h.1, reservedFree_desugar b h.2⟩
  | .nop, _ => rfl
  | .gate _, _ => rfl
  | .rot _, _ => rfl
  | .measP _ _, h => h
  | .frameP _, h => h
  | .frameC _, _ => rfl
  | .prepMagic _ _, h => h
  | .ppmRot _ _ _ _ _ _ _ _, h => h
  | .parityC _ _ _ _ _, h => h
  | .prepAutoCcz _, h => h
  | .condNot _ _, h => h

/-- A gadget through L3 and L4: its body desugared, then selected at base `rv_database`. -/
def frontGadget₀ (fam : String) (k : Nat) (g : PPMGadget) : Option VGadget :=
  (select fam k (.var rvDatabase) (desugar g.body)).map fun b ↦ ⟨g.name, g.params, b⟩

/-- A gadget through L3, L4, the fusions `el.fuse` (docs §8.11) and the readout pass over the
kinds `el.readout` (docs §8.10), in R1's order. -/
def frontGadget (fam : String) (k : Nat) (el : Layout.FrontOpts) (g : PPMGadget) :
    Option VGadget :=
  (frontGadget₀ fam k g).map fun vg ↦ Readout.readoutGadget el.readout (Fuse.fuseGadget el.fuse vg)

/-- The program body through L3, L4, the fusions and the readout pass. -/
def frontBody (fam : String) (k : Nat) (el : Layout.FrontOpts) (p : QParamPPMAST) :
    Option VProg :=
  (select fam k (.lit 0) (desugar p)).map fun v ↦ Readout.readoutPass el.readout (Fuse.fusePass el.fuse v)

variable {dataCapacity logicalWidth : Nat}

/-- **L3 then L4 is sound.**  For a source program and gadget table that pass the two
admission checks, the VQEC semantics of `select (desugar ·)` equals the source semantics at
every call budget, for the canonical density algebras. -/
theorem front_sound₀ (fam : String) (k : Nat) {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadget₀ fam k g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    (fuel : Nat) (p : QParamPPMAST) (v : VProg)
    (hv : select fam k (.lit 0) (desugar p) = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (env : VarEnv) (aenv : ArrEnv) :
    veval (vLeaf dataCapacity logicalWidth k) vgs fuel { env := env, aenv := aenv, base := 0 } v =
      eval (CanonicalPreparation.sourceLeaf dataCapacity logicalWidth) gs fuel
        { env := env, aenv := aenv } p := by
  let gs' : PPMGadgetEnv := gs.map fun g ↦ { g with body := desugar g.body }
  have hsel : GadgetsSelect fam k gs' vgs := by
    have : ∀ (xs : PPMGadgetEnv) (ys : List VGadget), List.Forall₂ (fun g vg ↦
        frontGadget₀ fam k g = some vg ∧ freshPlacements g.body = true ∧
          reservedFree g.body = true) xs ys →
        GadgetsSelect fam k (xs.map fun g ↦ { g with body := desugar g.body }) ys := by
      intro xs ys h
      induction h with
      | nil => exact .nil
      | @cons g vg xs ys hr _ ih =>
          obtain ⟨hf, _, hr⟩ := hr
          simp only [frontGadget₀] at hf
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hf
          exact .cons ⟨rfl, rfl, reservedFree_desugar _ hr, select_iff.mp hb⟩ ih
    exact this gs vgs hg
  have hdes : GadgetsDesugar gs gs' := by
    have : ∀ (xs : PPMGadgetEnv) (ys : List VGadget), List.Forall₂ (fun g vg ↦
        frontGadget₀ fam k g = some vg ∧ freshPlacements g.body = true ∧
          reservedFree g.body = true) xs ys →
        GadgetsDesugar xs (xs.map fun g ↦ { g with body := desugar g.body }) := by
      intro xs ys h
      induction h with
      | nil => exact .nil
      | @cons g vg xs ys hr _ ih =>
          exact .cons ⟨rfl, rfl, desugars_desugar g.body hr.2.1⟩ ih
    exact this gs vgs hg
  rw [sound (dataCapacity := dataCapacity) (logicalWidth := logicalWidth) fam hsel fuel
      (select_iff.mp hv) (reservedFree_desugar p hfree) _ _ (agree_start env aenv)]
  exact Desugar.eval_sound _ (preparation_measLaw dataCapacity logicalWidth) hdes fuel _
    (desugars_desugar p hfresh)

/-- The front gadgets are the unrewritten ones, rewritten. -/
theorem front_split {fam : String} {k : Nat} {el : Layout.FrontOpts} :
    ∀ {gs : PPMGadgetEnv} {vgs : List VGadget},
      List.Forall₂ (fun g vg ↦ frontGadget fam k el g = some vg ∧
        freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs →
      ∃ vgs₀, List.Forall₂ (fun g vg ↦ frontGadget₀ fam k g = some vg ∧
        freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs₀ ∧
        vgs = (vgs₀.map (Fuse.fuseGadget el.fuse)).map (Readout.readoutGadget el.readout)
  | [], [], .nil => ⟨[], .nil, rfl⟩
  | _ :: _, _ :: _, .cons ⟨hf, hfr, hrf⟩ h => by
      obtain ⟨vgs₀, h₀, rfl⟩ := front_split h
      obtain ⟨vg₀, hvg₀, rfl⟩ := Option.map_eq_some_iff.mp hf
      exact ⟨vg₀ :: vgs₀, .cons ⟨hvg₀, hfr, hrf⟩ h₀, rfl⟩

/-- **L3, L4, the fusions and the readout pass are sound**, on successful runs.  The readout
pass changes no meaning (`Readout.veval_readoutPass`); the fusions keep the successful runs
(`Fuse.veval_fusePass`); the rest is `front_sound₀`. -/
theorem front_sound (fam : String) (k : Nat) (el : Layout.FrontOpts)
    {gs : PPMGadgetEnv} {vgs : List VGadget}
    (hg : List.Forall₂ (fun g vg ↦ frontGadget fam k el g = some vg ∧
      freshPlacements g.body = true ∧ reservedFree g.body = true) gs vgs)
    (fuel : Nat) (p : QParamPPMAST) (v : VProg)
    (hv : frontBody fam k el p = some v)
    (hfresh : freshPlacements p = true) (hfree : reservedFree p = true)
    (env : VarEnv) (aenv : ArrEnv) :
    Fuse.SameOk (veval (vLeaf dataCapacity logicalWidth k) vgs fuel
        { env := env, aenv := aenv, base := 0 } v)
      (eval (CanonicalPreparation.sourceLeaf dataCapacity logicalWidth) gs fuel
        { env := env, aenv := aenv } p) := by
  obtain ⟨vgs₀, hg₀, rfl⟩ := front_split hg
  obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.mp hv
  rw [Readout.veval_readoutPass]
  refine (Fuse.veval_fusePass el.fuse vgs₀ fuel _ v₀).trans (Fuse.SameOk.of_eq ?_)
  exact front_sound₀ fam k hg₀ fuel p v₀ hv₀ hfresh hfree env aenv

end FormalRV.Compile.Passes.Select
