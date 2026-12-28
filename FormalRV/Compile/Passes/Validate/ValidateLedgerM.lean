import FormalRV.Compile.Passes.Validate.ValidateM
import FormalRV.Compile.Passes.Allocation.AllocationSoundM

/-!
# A validated program allocates soundly, over a family table

The multi-family form of the allocation section of `FormalRV/Compile/Passes/Validate/Validate.lean`.

`totalsB`: the header's declared totals cover the layout's final cursors; `ledger_sound_program`:
a program `validateProgram` accepts allocates soundly within them (`LayoutM.ledger_sound`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Core.Symbolic (ScalarEnv)
open FormalRV.QParam.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Compile.Passes.Select
  (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext vWordL vWordsL vLeafL vFrameL
  PLayout PFam FusedGate Trio phiF phiO phiL toffPorts toffRecords toffV toffVLeaves toffGItems
  vevalBody VCallAlgebra rvDatabase Visible vbinders vcalls visible_bind vbelow)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity conjugation_transport measurement_transport)
open FormalRV.PauliRotation (projHalf rotOf)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits wireOp OffWire reset0)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.Layout
open scoped Kronecker
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.QParamQEC.Syntax (Formal Prog)
open FormalRV.Compile.Passes.Select
open FormalRV.QParamPPM.Instrument (eval)
open FormalRV.Compile.Passes.Desugar (desugar freshPlacements)
open FormalRV.Compile.Passes.Allocation

/-! ## §7. Allocation -/

section allocation

/-- The header's declared totals cover the layout's final cursors at every parameter point:
`anc` physical ancillas and `blocks` logical-ancilla blocks, decided on the normal forms of
canonical forms (`ce`). -/
def totalsB (fams : List String) (π : ProtocolM) (ck : String → Nat) (L : FamLayout) (sel : Chooser)
    (μ : String → Mode) (gs : PPMGadgetEnv) (p : QParamPPMAST) (anc blocks : IdxExpr) : Bool :=
  match certify fams π ck L sel μ gs with
  | none => false
  | some c =>
      match frontBodyPL L sel μ π.base.eligible p with
      | none => false
      | some v =>
          match derive fams π ck (sumsOf c.entries)
            (programCeiling L sel μ π.base.eligible c.entries p) []
              ⟨zeroCursors, [], [], 0, π.base.mirror⟩ 0 v with
          | none => false
          | some (_, Γ2, _) =>
              FormalRV.Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm (ce Γ2.cur.phys))
                  (FormalRV.Core.Symbolic.norm (ce anc)) &&
                FormalRV.Core.Symbolic.Poly.le? (FormalRV.Core.Symbolic.norm (ce Γ2.cur.logical))
                  (FormalRV.Core.Symbolic.norm (ce blocks))

/-- **A validated program allocates soundly, within its header's totals**: at every parameter
point and every call budget covering its rank ceiling, the allocation walk of the printed body
succeeds from the empty ledger (every allocation site fresh, every ancilla and every
logical-ancilla block a statement names allocated before it and in scope, every helper one
qubit, every check and extraction workspace one qubit per measurement), and every band lies
below the header's totals. -/
theorem ledger_sound_program {fams : List String} {π : ProtocolM} {ck : String → Nat}
    {L : FamLayout} {sel : Chooser} {μ : String → Mode}
    (hfams : ∀ F ∈ fams, F ≠ "LogicalAncilla") {gs : PPMGadgetEnv} {p : QParamPPMAST}
    {qgs : List FormalRV.QParamQEC.Syntax.Gadget} {body : Prog}
    (hvalid : validateProgram fams π ck L sel μ gs p qgs body = true)
    {anc blocks : IdxExpr} (htot : totalsB fams π ck L sel μ gs p anc blocks = true)
    (fuel : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hfuel : programFuel fams π ck L sel μ gs p env aenv ≤ fuel) :
    ∃ L, allocRun qgs fuel (qenv { env := env, aenv := aenv, base := 0 }) body {} = .ok L ∧
      withinTotals ((qenv { env := env, aenv := aenv, base := 0 }).eval anc)
        ((qenv { env := env, aenv := aenv, base := 0 }).eval blocks) L = true := by
  obtain ⟨c, hc, _, hlaid, _, hG, hbind, hbody⟩ := validateProgram_spec hvalid
  obtain ⟨v, q, Γ2, n2, hv, hd, _, _, hconv⟩ := validateBodyM_spec hbody
  have hC : (qenv { env := env, aenv := aenv, base := 0 }).eval
      (programCeiling L sel μ π.base.eligible c.entries p) ≤ fuel := by
    simpa only [programFuel, hc] using hfuel
  have hbind2 : ∀ x ∈ vbinders v, x ∉ vbelow c.reads.get v := by
    intro x hx
    simp only [bindersB, hv, List.all_eq_true] at hbind
    simpa using hbind x hx
  obtain ⟨L, hrun, hgood⟩ := ledger_sound hfams hlaid hG fuel
    (derive_sound fams π ck _ _ v [] _ 0 q Γ2 n2 hd) hconv hbind2 env aenv hC
  simp only [totalsB, hc, hv, hd, Bool.and_eq_true] at htot
  set qe := qenv { env := env, aenv := aenv, base := 0 } with hqe
  refine ⟨L, hrun, withinTotals_of_good hgood ?_ ?_⟩
  · have := FormalRV.Core.Symbolic.le_of_norm_le htot.1 (qe.vars ++ qe.globals) qe.arrays
    show 0 + qe.eval Γ2.cur.phys ≤ qe.eval anc
    rw [Nat.zero_add, ← eval_ce qe Γ2.cur.phys, ← eval_ce qe anc]
    exact this
  · have := FormalRV.Core.Symbolic.le_of_norm_le htot.2 (qe.vars ++ qe.globals) qe.arrays
    show 0 + qe.eval Γ2.cur.logical ≤ qe.eval blocks
    rw [Nat.zero_add, ← eval_ce qe Γ2.cur.logical, ← eval_ce qe blocks]
    exact this

end allocation

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean ledger_sound_program
