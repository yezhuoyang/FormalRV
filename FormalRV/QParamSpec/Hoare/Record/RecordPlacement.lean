import FormalRV.QParamSpec.Hoare.Record.RecordPartition

/-!
# Record base placement of parsed classical bands

The projector for a parsed classical band uses the context's record base. Gadget-call contexts with
absolute record slots and whole-block contexts are related only when their bases agree, and these
bridges keep that premise explicit: `range_record_wires`, `range_record_projector`,
`absolute_record_projector`, `block_record_base` and `positive_block_base_not_absolute`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare.RecordPlacement

open scoped Classical
open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (strideWires)
open FormalRV.Shor.Program.GateLang (VarEnv)

theorem range_record_wires (de : DefEnv) (fuel : Nat) (c : Ctx) (lo hi : SExpr)
    (a b : Nat) (ha : toN (SExpr.evalF de fuel c lo) = a)
    (hb : toN (SExpr.evalF de fuel c hi) = b) :
    Band.wires de fuel c (.range .c lo hi) = strideWires (c.recBase + a) 1 (b - a) := by
  simp only [Band.wires, BEq.rfl, ite_true, ha, hb, strideWires, one_mul]

theorem range_record_projector (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (lo hi : SExpr) (a b : Nat) (ha : toN (SExpr.evalF de fuel c lo) = a)
    (hb : toN (SExpr.evalF de fuel c hi) = b) (m : Fin (2 ^ (b - a))) :
    bandProj dim (Band.wires de fuel c (.range .c lo hi)) (Nat.testBit m.val) =
      RecordPartition.projector dim (c.recBase + a) (b - a) m := by
  rw [range_record_wires de fuel c lo hi a b ha hb]
  rfl

/-- Absolute gadget record indices require an explicit zero-base context. -/
theorem absolute_record_projector (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (lo hi : SExpr) (a b : Nat) (ha : toN (SExpr.evalF de fuel c lo) = a)
    (hb : toN (SExpr.evalF de fuel c hi) = b) (hc : c.recBase = 0)
    (m : Fin (2 ^ (b - a))) :
    bandProj dim (Band.wires de fuel c (.range .c lo hi)) (Nat.testBit m.val) =
      RecordPartition.projector dim a (b - a) m := by
  rw [range_record_projector de fuel c dim lo hi a b ha hb, hc, Nat.zero_add]

/-- The whole-block context reads the declaration's width through the same evaluator. -/
theorem block_record_base (b : SpecBlock) (de : DefEnv) (fuel dim : Nat) (env : VarEnv) :
    (blockCtx b de fuel dim env).recBase =
      match b.qWidth with
      | some w => toN (SExpr.evalF de fuel
          { vars := ("dim", (dim : ℂ)) :: env.map (fun p ↦ (p.1, (p.2 : ℂ))) } w)
      | none => 0 := rfl

/-- A positive declaration base cannot be identified with an absolute-slot call context. -/
theorem positive_block_base_not_absolute {b : SpecBlock} {de : DefEnv}
    {fuel dim : Nat} {env : VarEnv} {c : Ctx} (hc : c.recBase = 0)
    (hb : 0 < (blockCtx b de fuel dim env).recBase) : c ≠ blockCtx b de fuel dim env := by
  intro he
  rw [← he, hc] at hb
  exact Nat.not_lt_zero _ hb

#verify_clean range_record_wires
#verify_clean range_record_projector
#verify_clean absolute_record_projector
#verify_clean block_record_base
#verify_clean positive_block_base_not_absolute

end FormalRV.QParamSpec.Hoare.RecordPlacement
