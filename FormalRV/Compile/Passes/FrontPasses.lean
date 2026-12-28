import FormalRV.Compile.Passes.Readout.ReadoutPass
import FormalRV.Compile.Passes.Fuse.FusePassSound

/-!
# L3 ∘ L4: from the source program to VQEC, composed

`frontGadget` and `frontBody` desugar every gadget body and the program, select at data base `0`
(program) or `rv_database` (gadgets), and apply the optional passes `el` names, in R1's order.  The
side conditions are the two admission facts the passes rely on: placement offsets avoid the map
binder `#i`, and the source never mentions the reserved `rv_database` (`reservedFree_desugar`).
The composition is proved sound over a family table (`Select.front_soundPL`).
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
  (select fam k (.lit 0) (desugar p)).map fun v ↦
    Readout.readoutPass el.readout (Fuse.fusePass el.fuse v)

end FormalRV.Compile.Passes.Select
