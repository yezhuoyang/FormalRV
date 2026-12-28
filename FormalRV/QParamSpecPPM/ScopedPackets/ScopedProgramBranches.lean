import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramComposition
import FormalRV.QParamSpecPPM.Allocator.AllocatedBranches
import FormalRV.QParamSpecPPM.Regions.ApproximateRegionBackward

/-!
# Placement and parameter branches of the scoped compiler

This module handles placement and parameter branches of the actual scoped compiler. Placement
changes only data addresses; the resource origins and both components of the record cursor are
unchanged (`AllocatedAs.embed`, `Packet.embed`, `Packet.call_placed`). Both parameter branches are
allocated, with disjoint sequential reservations and no escaping branch-local record bindings, even
though only the selected branch executes (`Capsule.ite`, `Packet.ite`).

## Branch bounds

The branch's approximation and amplification factors are selected by the same parameter guard, and
its clean-input contract is weakened to the entire reserved interval (`Capsule.envelope`). No
channel fact about the enclosing branch is a premise. Preserving the earlier unused arm also uses
the local backward-preservation contract (`Capsule.ite_preserves_unused`); it is not inferred from
an approximation estimate. These rules make no claim about retained-record classical feed-forward.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ContextualAllocation

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM

/-- Only the data placement changes when entering an allocated embedding. -/
theorem AllocatedAs.embed {cfg : Placement} {before after : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {target : QParamPPMAST} {C : BaseCom dim}
    (shift : GExpr)
    (h : AllocatedAs { cfg with dataOff := .add cfg.dataOff shift }
      before after ae dim env target C) :
    AllocatedAs cfg before after ae dim env (.embed shift target) C := h

end FormalRV.QParamSpecPPM.ContextualAllocation

namespace FormalRV.QParamSpecPPM.ApproximateRegionComposition

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool pool_sub)

/-- A larger clean reservation admits the same local capsule and its original error bound. -/
theorem Capsule.envelope {dim D M a b : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (h : Capsule dim D M a b Cp Cs J ε K L B)
    (lo hi : Nat) (hlo : lo ≤ a) (hhi : b ≤ hi) (hD : D ≤ lo) (hM : hi ≤ M) :
    Capsule dim D M lo hi Cp Cs J ε K L B := by
  have narrow : ∀ ρ, CleanOn dim (pool M lo hi) ρ → CleanOn dim (pool M a b) ρ :=
    fun _ hρ ↦ cleanOn_mono (pool_sub M lo hi a b hlo hhi) hρ
  exact {
    ordered := hlo.trans (h.ordered.trans hhi)
    record_after := hD
    record_before := hM
    syndrome_lt := h.syndrome_lt
    lowering := fun ρ hρ ↦ h.lowering ρ (narrow ρ hρ)
    source_fresh := h.source_fresh
    commutes := h.commutes
    preserves_future := fun x y hx hy ρ hρ ↦
      h.preserves_future x y (hhi.trans hx) hy ρ hρ
    command_preserves := fun x y hx hy ρ hρ hV ↦
      h.command_preserves x y (hhi.trans hx) hy ρ (narrow ρ hρ) hV
    frame := fun data hd ρ hρ ↦ h.frame data hd ρ (narrow ρ hρ)
    resource_local := h.resource_local
    error_nonneg := h.error_nonneg
    target_amp_nonneg := h.target_amp_nonneg
    ideal_amp_nonneg := h.ideal_amp_nonneg
    junk_amp_nonneg := h.junk_amp_nonneg
    target_bound := fun ρ hρ ↦ h.target_bound ρ (narrow ρ hρ)
    ideal_lipschitz := h.ideal_lipschitz
    junk_lipschitz := h.junk_lipschitz }

/-- Select one local certificate after reserving both adjacent branch intervals. -/
theorem Capsule.ite {dim D M a b c : Nat} {P1 P2 S1 S2 : BaseCom dim}
    {J1 J2 : DensityMat dim → DensityMat dim} {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}
    (guard : Bool)
    (ha : Capsule dim D M a b P1 S1 J1 e1 K1 L1 B1)
    (hb : Capsule dim D M b c P2 S2 J2 e2 K2 L2 B2) :
    Capsule dim D M a c (if guard then P1 else P2) (if guard then S1 else S2)
      (if guard then J1 else J2) (if guard then e1 else e2)
      (if guard then K1 else K2) (if guard then L1 else L2) (if guard then B1 else B2) := by
  cases guard
  · exact hb.envelope a c ha.ordered (le_refl c) ha.record_after hb.record_before
  · exact ha.envelope a c (le_refl a) hb.ordered ha.record_after hb.record_before

/-- The unused arm stays clean when the later arm carries the existing local past-support
contract. This is stronger than the envelope's future-support guarantee. -/
theorem Capsule.ite_preserves_unused {dim D M a b c : Nat} {P1 P2 S1 S2 : BaseCom dim}
    {J1 J2 : DensityMat dim → DensityMat dim} {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}
    (guard : Bool)
    (ha : Capsule dim D M a b P1 S1 J1 e1 K1 L1 B1)
    (hb : ApproximateRegionBackward.Capsule dim D a M b c P2 S2 J2 e2 K2 L2 B2)
    (ρ : DensityMat dim) (hρ : CleanOn dim (pool M a c) ρ) :
    CleanOn dim (if guard then pool M b c else pool M a b)
      (c_eval (if guard then P1 else P2) ρ) ∧
    CleanOn dim (if guard then pool M b c else pool M a b)
      ((if guard then J1 else J2) ρ) := by
  have hA := cleanOn_mono (pool_sub M a c a b (le_refl a) hb.ordered) hρ
  have hB := cleanOn_mono (pool_sub M a c b c ha.ordered (le_refl c)) hρ
  cases guard
  · exact ⟨hb.command_preserves_past a b (le_refl a) (le_refl b) ρ hB hA,
      hb.preserves_past a b (le_refl a) (le_refl b) ρ hA⟩
  · exact ⟨ha.command_preserves b c (le_refl b) hb.record_before ρ hA hB,
      ha.preserves_future b c (le_refl b) hb.record_before ρ hB⟩

end FormalRV.QParamSpecPPM.ApproximateRegionComposition

namespace FormalRV.QParamSpecPPM.ScopedProgramComposition

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation

variable {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 s1 s2 : Cursor}
variable {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M a b c : Nat}
variable {src1 src2 : Circ} {target1 target2 : QParamPPMAST}
variable {P1 P2 S1 S2 : BaseCom dim} {J1 J2 : DensityMat dim → DensityMat dim}
variable {e1 e2 K1 K2 L1 L2 B1 B2 : ℝ}

/-- Embedding preserves the child's resource placement, allocation cursor, and local frame. -/
theorem Packet.embed (shift : GExpr)
    (h : Packet gs sf { cfg with dataOff := .add cfg.dataOff shift } s0 s1 ae dim env
      (off + shift.eval env ae) D M a b src1 target1 P1 S1 J1 e1 K1 L1 B1) :
    Packet gs (sf + 1) cfg s0 s1 ae dim env off D M a b
      (.embed shift src1) (.embed shift target1) P1 S1 J1 e1 K1 L1 B1 :=
  ⟨h.source.embed shift, h.allocated.embed shift, h.region⟩

/-- A placed call uses the caller-frozen map and parameters, then reuses the resulting body
packet. Its target is the already scoped placed body, with the child's exact output cursor. -/
theorem Packet.call_placed {name : String} {g : GadgetDef}
    (args : List GExpr) (place : MapExpr) (body : Circ)
    (hg : gs.find name = some g) (hf : isRev name = false) (hp : place.isId = false)
    (hplace : Circ.place (place.freeze env ae)
      (g.body.substE (g.params.zip (args.map (fun e ↦ GExpr.lit (e.eval env ae))))) = some body)
    (h : Packet gs sf cfg s0 s1 ae dim env off D M a b
      body target1 P1 S1 J1 e1 K1 L1 B1) :
    Packet gs (sf + 1) cfg s0 s1 ae dim env off D M a b
      (.call name args place) target1 P1 S1 J1 e1 K1 L1 B1 :=
  ⟨SourceExecution.At.call_placed args place body hg hf hp hplace h.source,
    h.allocated, h.region⟩

/-- The allocator consumes both branch reservations and restores the incoming record map.
The actual parameter guard selects the source, target, junk, and all four scalar summaries. -/
theorem Packet.ite (guard : GPred)
    (ha : Packet gs sf cfg s0 s1 ae dim env off D M a b
      src1 target1 P1 S1 J1 e1 K1 L1 B1)
    (hb : Packet gs sf cfg ⟨s1.base, s0.cmap⟩ s2 ae dim env off D M b c
      src2 target2 P2 S2 J2 e2 K2 L2 B2) :
    Packet gs (sf + 1) cfg s0 ⟨s2.base, s0.cmap⟩ ae dim env off D M a c
      (.ite guard src1 src2) (.ite guard target1 target2)
      (if guard.eval env ae then P1 else P2) (if guard.eval env ae then S1 else S2)
      (if guard.eval env ae then J1 else J2) (if guard.eval env ae then e1 else e2)
      (if guard.eval env ae then K1 else K2) (if guard.eval env ae then L1 else L2)
      (if guard.eval env ae then B1 else B2) :=
  ⟨SourceExecution.At.ite guard ha.source hb.source,
    AllocatedAs.ite guard ha.allocated hb.allocated,
    ha.region.ite (guard.eval env ae) hb.region⟩

#verify_clean AllocatedAs.embed
#verify_clean ApproximateRegionComposition.Capsule.envelope
#verify_clean ApproximateRegionComposition.Capsule.ite
#verify_clean ApproximateRegionComposition.Capsule.ite_preserves_unused
#verify_clean Packet.embed
#verify_clean Packet.call_placed
#verify_clean Packet.ite

end FormalRV.QParamSpecPPM.ScopedProgramComposition
