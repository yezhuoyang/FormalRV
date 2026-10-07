import FormalRV.Audit.CainXu2026.Semantic.Bindings.Bindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.HoareBindings
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.PosDistinct
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.SegCohTransport
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Hoare.CoherentPairs
/-! Bind the actual CainXu QROM source to the maintained coherent lookup channel.
The shared depth induction consumes this source's leaf and recursive-step equations. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.CainXu2026.HoareLookupLowering

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.Examples.Lookup.SegCohAssemble
open FormalRV.Examples.Lookup.SegCohNonConst
open FormalRV.Examples.Lookup.SegCohLowering
open SemanticProof (cxGadgets)

def body : Circ :=
  ((cxGadgets.find? (fun g ↦ g.name == "unaryQROMSegCoh")).map (·.body)).getD .skip

def arguments (d W ab nb pb ps sl ss ct base tOff cb : Nat) : List (String × GExpr) :=
  [("d", .lit d), ("W", .lit W), ("addrBase", .lit ab), ("ancBase", .lit nb),
    ("posBase", .lit pb), ("posStride", .lit ps), ("segLen", .lit sl),
    ("segStride", .lit ss), ("ctrlIdx", .lit ct), ("base", .lit base),
    ("tOff", .lit tOff), ("cb", .lit cb)]

def instantiated (d W ab nb pb ps sl ss ct base tOff cb : Nat) : Circ :=
  body.substE (arguments d W ab nb pb ps sl ss ct base tOff cb)

theorem call_body (f d W ab nb pb ps sl ss ct base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt cxGadgets aenv (f + 1) env
      (.call "unaryQROMSegCoh" [.lit d, .lit W, .lit ab, .lit nb, .lit pb, .lit ps,
        .lit sl, .lit ss, .lit ct, .lit base, .lit tOff, .lit cb] .idM) =
      elabAt cxGadgets aenv f env (instantiated d W ab nb pb ps sl ss ct base tOff cb) := rfl

theorem zero_elab (f W ab nb pb ps sl ss ct base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt cxGadgets aenv (f + 4) env (instantiated 0 W ab nb pb ps sl ss ct base tOff cb) =
      elabAt cxGadgets aenv (f + 3) env (segLeaf W pb ps sl ss ct base tOff) := rfl

theorem succ_elab (f d W ab nb pb ps sl ss ct base tOff cb : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    elabAt cxGadgets aenv (f + 13) env
      (instantiated (d + 1) W ab nb pb ps sl ss ct base tOff cb) =
      segElabStep d ab nb ct cb
        (elabAt cxGadgets aenv (f + 9) env
          (instantiated d W ab nb pb ps sl ss (nb + d) (base + 2 ^ d) tOff cb))
        (elabAt cxGadgets aenv (f + 7) env
          (instantiated d W ab nb pb ps sl ss (nb + d) base tOff (cb + 2 ^ d - 1))) := rfl

#verify_clean call_body
#verify_clean zero_elab
#verify_clean succ_elab

end FormalRV.Audit.CainXu2026.HoareLookupLowering
