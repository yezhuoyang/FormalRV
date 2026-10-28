import FormalRV.Compile.Passes.Select.SelectSound
import FormalRV.Core.Symbolic.Poly

/-!
# The optional pass `dead-port-read` on VQEC

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.10.  OCaml: `compiler/lib/qppm_to_qec/rules1.ml`
(`dead_port_readout`), selected by `--opt dead-port-read`.

The pass rewrites a measurement of one port factor, `measure [port e kind] -> dst`, into the leaf
`readout e kind dst` when the declared code reads that kind out transversally (`eligible`) and
the port was prepared earlier in the same loop trip.  This is R1's policy: a port prepared before
an enclosing loop is measured again by the next trip, so it is not read out.  A later use of a
port read out is not a reason to keep the measurement.  It makes the layout fail, as R1 refuses
it: `Lays.readout` puts a barrier on the port.

The rewrite changes no meaning.  A readout leaf means the measurement of its port factor
(`vLeaf`), so the pass is exact on the VQEC semantics at every call budget
(`veval_readoutPass`).  What differs is the layout: the destructive readout template, whose
soundness is `LayoutSound.simK_readout`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Readout

open FormalRV.Compile.Passes.Select
open FormalRV.QParamPPM.Instrument (Step)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.QEC.Parametric (IdxExpr)

variable (eligible : PKind → Bool)

/-- One leaf, with the slots `L` prepared earlier in the trip: a measurement of a single port
factor of an eligible kind, at one of those slots, becomes a readout. -/
def readoutLeaf (L : List IdxExpr) : VLeaf → VLeaf
  | .measure ops dst =>
      match ops with
      | [.port e kind] =>
          if eligible kind && L.any (fun s ↦ decide (FormalRV.Symbolic.norm s =
              FormalRV.Symbolic.norm e)) then .readout e kind dst
          else .measure ops dst
      | _ => .measure ops dst
  | l => l

/-- The source slots a leaf prepares (`Local_plan.preparation`'s ports). -/
def leafPrepared : VLeaf → List IdxExpr
  | .prepare sp slot => (List.range (FormalRV.Compile.PreparationExecution.arity sp)).map
      fun i ↦ if i = 0 then slot else .add slot (.lit i)
  | _ => []

/-- The pass on a body, from the slots `L` prepared earlier in the trip; with the slots prepared
once it has run.  A loop body starts from none.  A port a branch arm or a guard prepares counts
too: a later use of it fails the layout either way.  Calls are unchanged (the callee's body is
rewritten with its gadget). -/
def readoutIn : List IdxExpr → VProg → VProg × List IdxExpr
  | L, .leaf l => (.leaf (readoutLeaf eligible L l), leafPrepared l ++ L)
  | L, .seq a b =>
      ((VProg.seq (readoutIn L a).1 (readoutIn (readoutIn L a).2 b).1),
        (readoutIn (readoutIn L a).2 b).2)
  | L, .forRange v lo hi b => (.forRange v lo hi (readoutIn [] b).1, L)
  | L, .forDown v hi b => (.forDown v hi (readoutIn [] b).1, L)
  | L, .ite p a b => (.ite p (readoutIn L a).1 (readoutIn L b).1,
      ((readoutIn L a).2.take ((readoutIn L a).2.length - L.length)) ++ (readoutIn L b).2)
  | L, .guard s b => (.guard s (readoutIn L b).1, (readoutIn L b).2)
  | L, p => (p, L)

/-- **The pass** on a body. -/
def readoutPass (p : VProg) : VProg := (readoutIn eligible [] p).1

def readoutGadget (g : VGadget) : VGadget := { g with body := readoutPass eligible g.body }

/-- The pass on a sequence of leaves, from the slots `L` prepared earlier. -/
def readoutLeaves : List IdxExpr → List VLeaf → List VLeaf
  | _, [] => []
  | L, l :: ls => readoutLeaf eligible L l :: readoutLeaves (leafPrepared l ++ L) ls

/-- The program a fused `CCX` is laid out as (`Select.toffV`), with its negative quarters'
ports read out destructively where the code reads their kind out: the pass on its leaves.  R1
and the OCaml chain (`compiler/lib/qppm_to_qec/lower_readout.ml`) read those quarters' ports out as they read
out any other port measured once in its trip. -/
def toffVR (a b t : FormalRV.QParamQEC.Syntax.LFactor) (pre : Option Quart) (x₁ : Quart)
    (us : List TUnit) (ns : List Quart) (x₂ : Quart) (post : Option Quart) : VProg :=
  leavesV (readoutLeaves eligible [] (toffVLeaves a b t pre x₁ us ns x₂ post))

variable (dataCapacity logicalWidth k : Nat)

/-- A rewritten leaf means what the leaf meant. -/
theorem vLeaf_readoutLeaf (L : List IdxExpr) (ctx : VContext) (l : VLeaf) :
    vLeaf dataCapacity logicalWidth k ctx (readoutLeaf eligible L l) =
      vLeaf dataCapacity logicalWidth k ctx l := by
  cases l with
  | measure ops dst =>
      simp only [readoutLeaf]
      split
      · split <;> rfl
      · rfl
  | _ => rfl

/-- **The pass is exact on a body**, from any prepared slots, for any call algebra. -/
theorem vevalBody_readoutIn (call : VCallAlgebra (Density logicalWidth)) :
    ∀ (L : List IdxExpr) (ctx : VContext) (p : VProg),
      vevalBody (vLeaf dataCapacity logicalWidth k) call ctx (readoutIn eligible L p).1 =
        vevalBody (vLeaf dataCapacity logicalWidth k) call ctx p
  | _, ctx, .skip => rfl
  | L, ctx, .leaf l => by
      funext s
      simp only [readoutIn, vevalBody, vLeaf_readoutLeaf]
  | L, ctx, .seq a b => by
      funext s
      simp only [readoutIn, vevalBody, vevalBody_readoutIn call L ctx a,
        vevalBody_readoutIn call _ ctx b]
  | L, ctx, .forRange v lo hi b => by
      funext s
      simp only [readoutIn, vevalBody, vevalBody_readoutIn call [] _ b]
  | L, ctx, .forDown v hi b => by
      funext s
      simp only [readoutIn, vevalBody, vevalBody_readoutIn call [] _ b]
  | L, ctx, .ite p a b => by
      funext s
      simp only [readoutIn, vevalBody, vevalBody_readoutIn call L ctx a,
        vevalBody_readoutIn call L ctx b]
  | L, ctx, .guard site b => by
      funext s
      simp only [readoutIn, vevalBody, vevalBody_readoutIn call L ctx b]
  | _, ctx, .call g args base => rfl

/-- **The pass is exact on a body**, for any call algebra. -/
theorem vevalBody_readoutPass (call : VCallAlgebra (Density logicalWidth)) (ctx : VContext)
    (p : VProg) :
    vevalBody (vLeaf dataCapacity logicalWidth k) call ctx (readoutPass eligible p) =
      vevalBody (vLeaf dataCapacity logicalWidth k) call ctx p :=
  vevalBody_readoutIn eligible dataCapacity logicalWidth k call [] ctx p

/-- The pass on leaves is exact. -/
theorem vevalBody_readoutLeaves (call : VCallAlgebra (Density logicalWidth)) :
    ∀ (L : List IdxExpr) (ctx : VContext) (ls : List VLeaf),
      vevalBody (vLeaf dataCapacity logicalWidth k) call ctx (leavesV (readoutLeaves eligible L ls)) =
        vevalBody (vLeaf dataCapacity logicalWidth k) call ctx (leavesV ls)
  | _, _, [] => rfl
  | L, ctx, l :: ls => by
      funext s
      simp only [readoutLeaves, leavesV, vevalBody, vLeaf_readoutLeaf,
        vevalBody_readoutLeaves call _ ctx ls]

/-- **The fused `CCX` with its quarters read out means what it meant.** -/
theorem vevalBody_toffVR (call : VCallAlgebra (Density logicalWidth)) (ctx : VContext)
    (a b t : FormalRV.QParamQEC.Syntax.LFactor) (pre : Option Quart) (x₁ : Quart)
    (us : List TUnit) (ns : List Quart) (x₂ : Quart) (post : Option Quart) :
    vevalBody (vLeaf dataCapacity logicalWidth k) call ctx (toffVR eligible a b t pre x₁ us ns x₂ post) =
      vevalBody (vLeaf dataCapacity logicalWidth k) call ctx (toffV a b t pre x₁ us ns x₂ post) :=
  vevalBody_readoutLeaves eligible dataCapacity logicalWidth k call [] ctx _

/-- **The pass is exact on programs**: the rewritten program against the rewritten gadgets runs
as the original against the originals, at every call budget. -/
theorem veval_readoutPass (gs : List VGadget) :
    ∀ (fuel : Nat) (ctx : VContext) (p : VProg),
      veval (vLeaf dataCapacity logicalWidth k) (gs.map (readoutGadget eligible)) fuel ctx
          (readoutPass eligible p) =
        veval (vLeaf dataCapacity logicalWidth k) gs fuel ctx p
  | 0, ctx, p => by
      simp only [veval]
      exact vevalBody_readoutPass eligible dataCapacity logicalWidth k _ ctx p
  | fuel + 1, ctx, p => by
      simp only [veval]
      rw [vevalBody_readoutPass eligible dataCapacity logicalWidth k _ ctx p]
      congr 1
      funext caller name args base s
      rw [List.find?_map]
      have hname : ((fun g : VGadget ↦ g.name == name) ∘ readoutGadget eligible) =
          fun g ↦ g.name == name := rfl
      rw [hname]
      cases gs.find? (fun g ↦ g.name == name) with
      | none => rfl
      | some g =>
          simp only [Option.map_some, readoutGadget, veval_readoutPass gs fuel]
          rfl

end FormalRV.Compile.Passes.Readout
