import FormalRV.QParamSpecPPM.ScopedPackets.ScopedRunAllocation
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveItemsCertificate
import FormalRV.QParamSpecPPM.PrimitiveRuns.CheckedRunFreshness
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunAmplification
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramComposition

/-!
# Checked maximal source runs as compilation packets

This module turns a checked maximal source run, through the actual resource scoper, into a composable
compilation packet. It defines the `merged` rotations, the compact `items`, the `target`, `command`,
`junk` and `runFactor`, and the obligation `Ready`, and proves `rotation_property`, `compiled` and
`packet`. Compact preparation sites and actual record cursors are used throughout. Local dictionary,
merger, rotation, applied-frame, future-resource and continuity facts are produced from reusable rule
proofs. Clients provide only input checks and finite layout obligations for the surviving primitive
rotations; no whole-run quantum equation is accepted as a premise.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedCheckedRun

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam FormalRV.Descent FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RunCertificateProducer
open FormalRV.QParamSpecPPM.ExactRunComposition
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation (Item stages)

def merged (c : Circ) : List RotSym := RotMerge.mergeCliffords (distinct c) (rotations c)

def items (cfg : Placement) (st : Cursor) (base : GExpr) (c : Circ) : List Item :=
  ScopedRunAllocation.items cfg base st (merged c)

def target (base : GExpr) (c : Circ) : QParamPPMAST :=
  QParamPPMAST.seqAll (ScopedRunAllocation.blocks base (merged c))

noncomputable def command (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (base : GExpr) (c : Circ) : BaseCom dim :=
  commandFrom (stages cfg env ae dim (items cfg st base c)) Com.cskip

noncomputable def junk (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (base : GExpr) (c : Circ) : DensityMat dim → DensityMat dim :=
  junkFrom (stages cfg env ae dim (items cfg st base c)) id

noncomputable def runFactor (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (base : GExpr) (c : Circ) : ℝ :=
  PrimitiveRunAmplification.itemsFactor cfg env ae dim (items cfg st base c)

abbrev Ready (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim : Nat) (base : GExpr) (c : Circ) (data : List Nat) : Prop :=
  PrimitiveItemsCertificate.Ready cfg env ae dim (items cfg st base c) data

theorem rotation_property (cfg : Placement) (st : Cursor) (base : GExpr) (c : Circ)
    (P : RotSym → Prop) (h : ∀ i ∈ items cfg st base c, P i.rotation) :
    ∀ r ∈ merged c, P r := by
  intro r hr
  rw [← ScopedRunAllocation.rotations_items cfg base st (merged c)] at hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact h i hi

/-- Actual maximal-run compilation and scoped allocation, with the source
interpretation and zero-error lowering constructed by the checker. -/
theorem compiled (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv) (dim : Nat)
    (base rawBase : GExpr) (am : AMap) (c : Circ) (data : List Nat)
    (hsf : depth c ≤ sf) (htf : (merged c).length + 16 ≤ tf)
    (hc : check dim env ae (cfg.dataOff.eval env ae) c = true)
    (hr : Ready cfg st env ae dim base c data) :
    ∃ Cs : BaseCom dim,
      SourceExecution.At gs sf ae dim env (cfg.dataOff.eval env ae) c Cs ∧
      Circ.toPPMPending (PendingRun.emptyAt rawBase) c =
        some (.nop, ⟨rotations c, distinct c, rawBase⟩) ∧
      inlineAt pgs tf base am (PendingRun.flush ⟨rotations c, distinct c, rawBase⟩) =
        some (target base c, ScopedRunAllocation.finalBase base (merged c),
          ScopedRunAllocation.finalMap am (merged c)) ∧
      AllocatedAs cfg st (PrimitiveRunAllocation.after cfg st (merged c)) ae dim env
        (target base c) (command cfg st env ae dim base c) ∧
      ApproxLowersUpToJunkOn (cleanPool (stages cfg env ae dim (items cfg st base c)))
        (command cfg st env ae dim base c) Cs (junk cfg st env ae dim base c) 0 := by
  obtain ⟨Cs, hd, hs, _⟩ := produce_uniform dim env ae (cfg.dataOff.eval env ae) c gs sf hsf hc
  obtain ⟨hg, hx⟩ := CheckedRunCompilation.merge_inputs dim env ae (cfg.dataOff.eval env ae) c hc
  have hp := rotation_property cfg st base c
    (fun r ↦ closedE r.exp = true ∧ PrimitiveRotation.depth r ≤ 3) hr.primitive
  have hq := rotation_property cfg st base c
    (fun r ↦ ∀ f ∈ r.axis, f.reg = .q) (fun i hi ↦ (hr.valid i hi).quantum)
  have hsco := ScopedRunAllocation.inline_emitted pgs tf base rawBase am (merged c) hp hq htf
  have halloc := ScopedRunAllocation.allocated cfg st env ae dim base (merged c) hp
  have hf := PrimitiveItemsCertificate.certificate cfg env ae dim (items cfg st base c) data hr
  have hrot : (items cfg st base c).map Item.rotation = merged c :=
    ScopedRunAllocation.rotations_items cfg base st (merged c)
  rw [hrot] at hf
  refine ⟨Cs, hs, ?_, hsco, halloc, ?_⟩
  · simpa only [PendingRun.emptyAt, List.nil_append] using! hd.compile (PendingRun.emptyAt rawBase)
  · intro ρ hρ
    have he := hf.sound ρ hρ
    rw [merged, FlushCertificate.ideal_merge dim env ae (cfg.dataOff.eval env ae)
      (rotations c) (distinct c) _ hg hx, hd.ideal_eq] at he
    exact he

/-- The compact run is ready for the existing sequence and parametric-loop
packet constructors. Its resource-map continuity is computed from the actual
quarter/T maps, and all parent frame/freshness facts follow from local rules. -/
theorem packet (gs : GadgetEnv) (sf : Nat) (pgs : PPMGadgetEnv) (tf : Nat)
    (cfg : Placement) (st : Cursor) (env : VarEnv) (ae : ArrEnv)
    (dim D M lo hi : Nat) (base rawBase : GExpr) (am : AMap) (c : Circ) (data : List Nat)
    (hsf : depth c ≤ sf) (htf : (merged c).length + 16 ≤ tf)
    (hc : check D env ae (cfg.dataOff.eval env ae) c = true)
    (hr : Ready cfg st env ae dim base c data)
    (hlo : lo ≤ hi) (hD : D ≤ lo) (hhi : hi ≤ M) (hM : M < dim)
    (hpool : ∀ i ∈ items cfg st base c,
      ∀ w ∈ PrimitiveRotation.clean cfg i.before env ae i.rotation, w ∈ pool M lo hi)
    (ht : ∀ i ∈ items cfg st base c,
      ∀ w ∈ PrimitiveRotation.touched cfg i.before env ae i.site i.rotation, D ≤ w ∧ w < hi) :
    ∃ Cs : BaseCom dim,
      Circ.toPPMPending (PendingRun.emptyAt rawBase) c =
        some (.nop, ⟨rotations c, distinct c, rawBase⟩) ∧
      inlineAt pgs tf base am (PendingRun.flush ⟨rotations c, distinct c, rawBase⟩) =
        some (target base c, ScopedRunAllocation.finalBase base (merged c),
          ScopedRunAllocation.finalMap am (merged c)) ∧
      Packet gs sf cfg st (PrimitiveRunAllocation.after cfg st (merged c)) ae dim env
        (cfg.dataOff.eval env ae) D M lo hi c (target base c)
        (command cfg st env ae dim base c) Cs (junk cfg st env ae dim base c) 0
        (ExactChannelBounds.factor (command cfg st env ae dim base c))
        (runFactor cfg st env ae dim base c * ExactChannelBounds.factor Cs)
        (runFactor cfg st env ae dim base c) := by
  have hdim := CheckedRunFreshness.check_mono (show D ≤ dim by omega) hc
  obtain ⟨Cs, hs, hp, hsc, ha, he⟩ := compiled gs sf pgs tf cfg st env ae dim base rawBase am
    c data hsf htf hdim hr
  have hadmit := checked dim env ae (cfg.dataOff.eval env ae) c hdim
  have hsource : c.toBaseCom ae dim env (cfg.dataOff.eval env ae) = some Cs :=
    (hadmit.source_uniform gs sf hsf env).symm.trans (hs env)
  have hl := approxLowersUpToJunkOn_zero_iff.mp he
  have hregion := PrimitiveItemsRegion.capsule cfg env ae dim D M lo hi (items cfg st base c)
    Cs hr.support hlo hD hhi hM hpool ht (CheckedRunFreshness.source_fresh hc Cs hsource) hl
  exact ⟨Cs, hp, hsc, hs, ha, ApproximateRegionComposition.of_exact hregion
    (runFactor cfg st env ae dim base c)
    (PrimitiveRunAmplification.itemsFactor_nonneg cfg env ae dim _)
    (PrimitiveRunAmplification.junk_lipschitz cfg env ae dim _)⟩

#verify_clean compiled
#verify_clean packet

end FormalRV.QParamSpecPPM.ScopedCheckedRun
