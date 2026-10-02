import FormalRV.QParamSpecPPM.ScopedPacketProducer

/-! Anti-vacuity for the producer's new `embed` rule.

`Checked.embed` was added so the production certificate language can carry a `Circ.embed`, which
is the one constructor standing between the ctrl-eliminated vanilla Shor program and the
production route. A constructor nobody can build would pass every gate silently, so this file
exhibits one and pushes it through `produce` to an actual packet.

✅ Since 2026-09-12 `ProductionFrontend.buildDraft` can also *find* such a certificate: the
draft layer carries its data offset as a `Draft` parameter (`Context.cfgAt`), `ProductionDraft.embed`
lifts a child drafted at `off + shift`, and `buildDraft` has an `.embed` arm. This file stays as the
hand-built witness for the producer rule underneath, which is a separate claim from the frontend
being able to reach it.

⚠ What this still does NOT show: that Shor's generated conditions are dischargeable. Being able
to *build* a draft for a program is not the same as proving the obligations it generates. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.EmbedProducerWitness

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProgramComposition
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.QParamSpecPPM.ScopedPacketProducer

variable (gs : GadgetEnv) (rawGs : PPMGadgetEnv) (cfg : Placement) (ae : ArrEnv)
variable (dim D sf : Nat) (env : VarEnv) (st : Cursor) (off M r : Nat) (shift : GExpr)

/-- The rule is inhabited. Note the child is checked at `off + shift.eval env ae`, so the offset
really moves: this is not the identity dressed up as an embedding. -/
theorem embed_inhabited (hD : D ≤ r) (hr : r ≤ M) (hM : M < dim) :
    Checked gs rawGs cfg ae dim D (sf+1+1) env st st off M r r
      (.embed shift .skip) (.embed shift .nop) Bounds.exact :=
  Checked.embed shift (Checked.skip sf env st (off + shift.eval env ae) M r hD hr hM)

/-- ★ And it produces an actual packet, so the new case of `produce` is reachable. The packet is
built entirely by the pre-existing `Packet.embed`; no new semantics was introduced for it. -/
theorem embed_produces (hD : D ≤ r) (hr : r ≤ M) (hM : M < dim) :
    Produced gs (sf+1+1) cfg st st ae dim env off D M r r
      (.embed shift .skip) (.embed shift .nop) Bounds.exact :=
  -- `Produced` does not mention the raw gadget environment, so any one serves here.
  produce (embed_inhabited gs [] cfg ae dim D sf env st off M r shift hD hr hM)

/-- ⚠ The child really is at the shifted offset, stated separately so the shift cannot be read
as decoration. At `shift = 0` the child offset is the parent's; at any other closed shift it is
strictly larger. -/
theorem child_offset_moves (env' : VarEnv) (ae' : ArrEnv) (o : Nat) (ho : 0 < o) :
    off < off + (GExpr.lit o).eval env' ae' := by
  show off < off + o
  omega

#verify_clean embed_inhabited
#verify_clean embed_produces
#verify_clean child_offset_moves

end FormalRV.Audit.CompilationApproximation_2026_09_05.EmbedProducerWitness
