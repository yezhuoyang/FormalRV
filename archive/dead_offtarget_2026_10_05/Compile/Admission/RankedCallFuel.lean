import FormalRV.Compile.Admission.RankedCallAdmission

/-! Checked guarded self-recursion terminates in the rank value, regardless of the number
of siblings or loop trips. A callee consumes one additional call frame. Bounds are uniform in
all other scalar, array and placement parameters. This proves call readiness, not leaf laws. -/
namespace FormalRV.Compile.RankedCallFuel

open FormalRV.QParamPPM Instrument SourceExecution
open FormalRV.Shor.Program.GateLang (GExpr GPred MapExpr)
open RankedCallAdmission (Admitted)

theorem body_ready (admitted : Admitted name rank arity active program)
    (calls : CallExpansion) (limit : Nat)
    (handled : ∀ ctx rest placement, 0 < ctx.index (.var rank) →
      ctx.index (.var rank) ≤ limit → rest.length + 1 = arity →
      SourceFuel.ready (calls ctx name (.sub (.var rank) (.lit 1) :: rest) placement) = true)
    (ctx : Context) (positive : active = true → 0 < ctx.index (.var rank))
    (bounded : ctx.index (.var rank) ≤ limit) :
    SourceFuel.ready (expandBody calls ctx program) = true := by
  induction admitted generalizing ctx with
  | nop => rfl
  | leaf leaf =>
      rename_i body enabled
      cases body <;> simp_all [IsLeaf, expandBody, SourceFuel.ready]
  | seq left right ihLeft ihRight =>
      simp only [expandBody, SourceFuel.ready, ihLeft ctx positive bounded,
        ihRight ctx positive bounded, Bool.and_self]
  | guard inside ih => exact ih ctx positive bounded
  | embed inside ih => exact ih _ positive bounded
  | choice left right ihLeft ihRight =>
      simp only [expandBody]
      split
      · exact ihLeft ctx positive bounded
      · exact ihRight ctx positive bounded
  | nonzero left right ihLeft ihRight =>
      simp only [expandBody]
      split
      · rename_i selected
        have nz : ctx.index (.var rank) ≠ 0 := by
          simpa only [GPred.eval, Context.index, bne_iff_ne] using selected
        exact ihLeft ctx (by intro _; omega) bounded
      · exact ihRight ctx (by simp) bounded
  | zero left right ihLeft ihRight =>
      simp only [expandBody]
      split
      · exact ihLeft ctx (by simp) bounded
      · rename_i selected
        have nz : ctx.index (.var rank) ≠ 0 := by
          simpa only [GPred.eval, Context.index, beq_iff_eq] using selected
        exact ihRight ctx (by intro _; omega) bounded
  | range fresh inside ih | headFirst fresh inside ih | descending fresh inside ih =>
      apply (SourceFuel.ready_sequence _).mpr
      intro action member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      apply ih
      · simpa [Context.index, nexpr_eval, fresh] using positive
      · simpa [Context.index, nexpr_eval, fresh] using bounded
  | call length => exact handled ctx _ _ (positive rfl) bounded length

theorem decreasing (ctx : Context) (gadget : PPMGadget) (rank : String)
    (formals : gadget.params = rank :: parameters) (rest : List GExpr) (placement : MapExpr) :
    (ctx.called gadget (.sub (.var rank) (.lit 1) :: rest) placement).index (.var rank) =
      ctx.index (.var rank) - 1 := by
  simp [Context.called, Context.index, formals, nexpr_eval]

theorem ready_bound (gadgets : PPMGadgetEnv) (gadget : PPMGadget) (rank : String)
    (resolved : gadgets.find? (fun g ↦ g.name == name) = some gadget)
    (formals : gadget.params = rank :: parameters)
    (admitted : Admitted name rank gadget.params.length false gadget.body)
    (fuel : Nat) (ctx : Context) (bounded : ctx.index (.var rank) ≤ fuel) :
    SourceFuel.ready (expand gadgets fuel ctx gadget.body) = true := by
  induction fuel generalizing ctx with
  | zero =>
      apply body_ready admitted _ 0 ?_ ctx (by simp) bounded
      intro caller rest placement positive small length
      omega
  | succ fuel ih =>
      apply body_ready admitted _ (fuel + 1) ?_ ctx (by simp) bounded
      intro caller rest placement positive small length
      have arity : gadget.params.length =
          (.sub (.var rank) (.lit 1) :: rest : List GExpr).length := by simpa using length.symm
      simp only [resolved, arity, ↓reduceIte]
      apply ih
      rw [decreasing caller gadget rank formals]
      omega

#verify_clean body_ready
#verify_clean decreasing
#verify_clean ready_bound

end FormalRV.Compile.RankedCallFuel
