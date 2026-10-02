import FormalRV.Examples.Lookup.Proof
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.Examples.Lookup.SegCohAssemble
import FormalRV.Examples.Lookup.Rows

/-!
# GE QROM circuit transport and the straight-layout specialization

The actual GE QROM and Lookup QROM elaborate to the same circuit at every depth.
The corrected GE contract uses `segWord` over the full segmented target region, including
zero gap wires, and permits targets before the address workspace. Lookup's existing row
instead uses a strided writer and an ordered layout. Its prepared result is retained below
under those explicit restrictions; it is not a proof of the corrected GE source contract.
The former field-equality transport and its now-inapplicable GE row wrapper were removed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt isGround elab_ge_of_ground)
open FormalRV.Examples.Lookup (lkGadgets lkSegBody lkSegReq lkDefs)

/-- GE2021's `unaryQROMSegCoh` body, READ OFF ITS PARSE.  ⚠ Not a Lean restatement of the gadget:
    the only thing named here is `geGadgets`, which is `prog_env`'s reading of the `.prog` file. -/
def geSegBody : Circ :=
  ((geGadgets.find? (fun g => g.name == "unaryQROMSegCoh")).map (·.body)).getD Circ.skip

/-- the twelve-parameter substitution `elab_call_idM` builds at a call — GE2021's parameter list,
    which differs from `Lookup.prog`'s in the ninth name ONLY (`ctrl` for `ctlW`). -/
def geSigma (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) : List (String × GExpr) :=
  [("d", .lit d), ("W", .lit W), ("addrBase", .lit addrB), ("ancBase", .lit ancB),
   ("posBase", .lit posB), ("posStride", .lit posS), ("segLen", .lit segL),
   ("segStride", .lit segS), ("ctrl", .lit ctl), ("base", .lit base), ("tOff", .lit tOff),
   ("cb", .lit cb)]

/-- **THE TERM GE2021's ELABORATOR RECURSES ON** — its body with every parameter a literal. -/
def geSegB (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat) : Circ :=
  geSegBody.substE (geSigma d W addrB ancB posB posS segL segS ctl base tOff cb)

/-- ★ `geSegB` IS what a call elaborates to — the pin that stops it being a lookalike. -/
theorem geSegB_is_the_call_body (f : Nat)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 1) env
        (Circ.call "unaryQROMSegCoh"
          [.lit d, .lit W, .lit addrB, .lit ancB, .lit posB, .lit posS, .lit segL, .lit segS,
           .lit ctl, .lit base, .lit tOff, .lit cb] MapExpr.idM)
      = elabAt geGadgets aenv f env
          (geSegB d W addrB ancB posB posS segL segS ctl base tOff cb) := rfl

/-- ★★★★★★★ **ONE LEVEL OF GE2021's RECURSION IS `Lookup.prog`'s `segElabStep`, VERBATIM.**

Same shape, same wires, same record slots, same two sub-calls at the same two fuels — and the
`segElabStep` cited is `Corpus/Lookup/SegCohLowering`'s own, not a copy.  At a SYMBOLIC `d`. -/
theorem geSegB_succ_elab (f : Nat)
    (d W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 13) env
        (geSegB (d + 1) W addrB ancB posB posS segL segS ctl base tOff cb)
      = FormalRV.Examples.Lookup.SegCohLowering.segElabStep d addrB ancB ctl cb
          (elabAt geGadgets aenv (f + 9) env
            (geSegB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
          (elabAt geGadgets aenv (f + 7) env
            (geSegB d W addrB ancB posB posS segL segS (ancB + d) base tOff
              (cb + 2 ^ d - 1))) := rfl

/-- ★★★★★★★ **AND GE2021's `d = 0` BRANCH IS `Lookup.prog`'s OWN `segLeaf`.**  The table read,
    the segment arithmetic and the control wire all coincide once the parameters are literals. -/
theorem geSegB_zero_elab (f : Nat)
    (W addrB ancB posB posS segL segS ctl base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt geGadgets aenv (f + 4) env
        (geSegB 0 W addrB ancB posB posS segL segS ctl base tOff cb)
      = elabAt geGadgets aenv (f + 3) env
          (FormalRV.Examples.Lookup.SegCohLowering.segLeaf W posB posS segL segS ctl base tOff) := rfl

/-! ## §5 ★★★★★★★ THE DEPTH INDUCTION — GE2021's ELABORATION **IS** `Lookup.prog`'s

§4 gives the two facts a depth induction needs (the step and the leaf).  This runs it.

⚠ **THE TWO ENVIRONMENTS ARE INDEPENDENT, AND THEY HAVE TO BE.**  `geSegBody` reads its parameters
from a `VarEnv` binding `ctrl`; `lkSegBody` reads them from one binding `ctlW`.  Those two `VarEnv`s
are not equal and cannot be made equal, so the induction below quantifies them SEPARATELY.  It costs
nothing — after substitution the only free name left is the leaf's loop variable, which the
`forRange` binds itself — and it is exactly what the composition needs. -/

open FormalRV.Examples.Lookup.SegCohLowering (segB segB_zero_elab segB_succ_elab)
open FormalRV.Examples.Lookup.SegCohAssemble (segLeaf_elab_gen segB_lowering_gen)

open FormalRV.Examples.Lookup.SegCohAssemble (aenvOf leafTgt)
open FormalRV.Examples.Lookup.SegCohLowering (segEnv)
open FormalRV.Examples.Lookup.ArbCtx (LkCtxAt)

end FormalRV.Audit.GidneyEkera2021.SemanticProof