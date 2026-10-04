import FormalRV.Compile.Source.SourceCallBudget

/-! Structural admission for a self-recursive gadget whose first argument decreases by one.
A recognized zero/nonzero parameter branch establishes positivity; runtime guards do not.
Loop binders cannot shadow the rank. Both recursive children are checked, but call depth does
not count siblings or loop trips. Source syntax remains parametric. -/
namespace FormalRV.Compile.RankedCallAdmission

open FormalRV.QParamPPM Instrument
open FormalRV.Shor.Program.GateLang (GExpr GPred MapExpr)

inductive Admitted (name rank : String) (arity : Nat) : Bool → QParamPPMAST → Prop where
  | nop : Admitted name rank arity active .nop
  | leaf (leaf : IsLeaf program) : Admitted name rank arity active program
  | seq (left : Admitted name rank arity active a) (right : Admitted name rank arity active b) :
      Admitted name rank arity active (.app a b)
  | guard (inside : Admitted name rank arity active body) :
      Admitted name rank arity active (.cond site body)
  | embed (inside : Admitted name rank arity active body) :
      Admitted name rank arity active (.embed offset body)
  | choice (left : Admitted name rank arity active a)
      (right : Admitted name rank arity active b) : Admitted name rank arity active (.ite pred a b)
  | nonzero (left : Admitted name rank arity true a) (right : Admitted name rank arity false b) :
      Admitted name rank arity active (.ite (.nonzero (.var rank)) a b)
  | zero (left : Admitted name rank arity false a) (right : Admitted name rank arity true b) :
      Admitted name rank arity active (.ite (.isZero (.var rank)) a b)
  | range (fresh : binder ≠ rank) (inside : Admitted name rank arity active body) :
      Admitted name rank arity active (.forRange binder lo hi body)
  | headFirst (fresh : binder ≠ rank) (inside : Admitted name rank arity active body) :
      Admitted name rank arity active (.forRangeH binder lo hi body)
  | descending (fresh : binder ≠ rank) (inside : Admitted name rank arity active body) :
      Admitted name rank arity active (.forRangeDown binder hi body)
  | call (length : rest.length + 1 = arity) : Admitted name rank arity true
      (.call name (.sub (.var rank) (.lit 1) :: rest) placement)

local instance (program : QParamPPMAST) : Decidable (IsLeaf program) := by
  cases program <;> unfold IsLeaf <;> infer_instance

def generate (name rank : String) (arity : Nat) (active : Bool) (program : QParamPPMAST) :
    Option (PLift (Admitted name rank arity active program)) :=
  match program with
  | .nop => some ⟨.nop⟩
  | .app a b => do
      let left ← generate name rank arity active a
      let right ← generate name rank arity active b
      return ⟨.seq left.down right.down⟩
  | .cond _site body => do
      let inside ← generate name rank arity active body
      return ⟨.guard inside.down⟩
  | .embed _offset body => do
      let inside ← generate name rank arity active body
      return ⟨.embed inside.down⟩
  | .ite pred a b =>
      if hn : pred = .nonzero (.var rank) then do
        let left ← generate name rank arity true a
        let right ← generate name rank arity false b
        return ⟨hn ▸ .nonzero left.down right.down⟩
      else if hz : pred = .isZero (.var rank) then do
        let left ← generate name rank arity false a
        let right ← generate name rank arity true b
        return ⟨hz ▸ .zero left.down right.down⟩
      else do
        let left ← generate name rank arity active a
        let right ← generate name rank arity active b
        return ⟨.choice left.down right.down⟩
  | .forRange binder _lo _hi body =>
      if fresh : binder ≠ rank then do
        let inside ← generate name rank arity active body
        return ⟨.range fresh inside.down⟩
      else none
  | .forRangeH binder _lo _hi body =>
      if fresh : binder ≠ rank then do
        let inside ← generate name rank arity active body
        return ⟨.headFirst fresh inside.down⟩
      else none
  | .forRangeDown binder _hi body =>
      if fresh : binder ≠ rank then do
        let inside ← generate name rank arity active body
        return ⟨.descending fresh inside.down⟩
      else none
  | .call callee args _placement =>
      match args with
      | [] => none
      | arg :: rest =>
          if hn : callee = name then
            if hr : arg = .sub (.var rank) (.lit 1) then
              if ha : active = true then
                if hl : rest.length + 1 = arity then
                  some ⟨hn ▸ hr ▸ ha ▸ .call hl⟩
                else none
              else none
            else none
          else none
  | other => if leaf : IsLeaf other then some ⟨.leaf leaf⟩ else none

#verify_clean generate

end FormalRV.Compile.RankedCallAdmission
