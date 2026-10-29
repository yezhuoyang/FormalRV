import FormalRV.Compile.Passes.Toffoli.ToffoliSound

/-!
# L5: the call obligation and the data wiring

`CallsOK`: the call algebras implement every summarised gadget at every call whose rank lies below a
bound. `dataWiring`: the wiring before any preparation, which is the identity when there are no source
ports (`dataWiring_full`). The main theorem over a family table is `LayoutMainM.lays_simK`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Layout

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Symbolic (ScalarEnv)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWord vWords vLeaf vFrame FusedGate Trio
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open scoped Kronecker

variable {width : Nat} {M : Model (Fin (2 ^ width))} {fam : String} {dc lw k : Nat}
  {π : Protocol} {nchecks : Nat} {sums : String → Option GSum}
  {C : IdxExpr} {bound : Nat} {F : List Fact}

variable (E : Encoding M fam dc lw k) (vcall : VCallAlgebra (Density lw))
  (qcall : CallAlgebra (Fin (2 ^ width))) (R : String → List String) (P : VarEnv)
  (callOK : VContext → String → List IdxExpr → IdxExpr → Prop)
  (qcallOK : Env → String → List IdxExpr → Prop)

/-! ## §7. The call obligation and the data wiring -/

/-- The call algebras implement every summarised gadget at every call site whose rank lies
below `bound`: the call simulates from any state into the call rule's final state. -/
def CallsOK (bound : Nat) : Prop :=
  ∀ g sg, sums g = some sg → ∀ (Γ : LState) (args : List IdxExpr) (δ : IdxExpr),
    sg.params.length = args.length → args.all srcFree = true → srcFree δ = true →
    sg.finish.mirror = Γ.mirror →
      Simulates E vcall qcall R P callOK qcallOK (.add (sg.callRank args δ) (.lit 1)) bound []
        Γ (Γ.afterCall sg args δ) (.call g args δ) (.call g (callActuals fam args δ Γ.cur))

/-- The wiring before any preparation: every data wire carries itself, and nothing else is live. -/
def dataWiring (dc lw : Nat) : Wiring lw lw :=
  ⟨fun e ↦ if e.val < dc then some e else none, by
    intro e f w h1 h2
    simp only at h1 h2
    split at h1 <;> split at h2 <;> simp_all⟩

/-- With no source ports, the view before any preparation is the identity. -/
theorem dataWiring_full (R : Density lw) : (dataWiring lw lw).view R = R := by
  have : dataWiring lw lw = Wiring.id lw :=
    Wiring.ext (funext fun e ↦ by simp [dataWiring, Wiring.id])
  rw [this, Wiring.id_view]

end FormalRV.Compile.Passes.Layout
