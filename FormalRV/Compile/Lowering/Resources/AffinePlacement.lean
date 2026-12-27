import FormalRV.Compile.Execution.ExecutionMatch

/-!
# Affine source placement on the flat logical wire index

This module states the supported source placement convention, affine on the flat logical wire index
(`AtBase`). Embedding changes its base before quotient and remainder resolution into a high-rate code block
(`embedded`, `factor`, `logical_in_range`, `reconstruct`), and identity gadget calls retain the caller's
placement while rebinding scalar arguments (`called`, `bound`).
-/

namespace FormalRV.Compile.AffinePlacement

open FormalRV.QParamPPM FormalRV.Shor.Program.GateLang
open ExecutionMatch

def AtBase (ctx : Instrument.Context) (base : Nat) : Prop :=
  ∀ i, ctx.place i = some (base + i)

theorem embedded (ctx : Instrument.Context) (base : Nat) (off : GExpr)
    (placed : AtBase ctx base) : AtBase (ctx.embedded off) (base + ctx.index off) := by
  intro i
  simp only [Instrument.Context.embedded, placed i, placed (ctx.index off + i), Nat.add_assoc]

theorem called (ctx : Instrument.Context) (base : Nat) (g : PPMGadget) (args : List GExpr)
    (placed : AtBase ctx base) :
    AtBase (ctx.called g args (.gen (.var idxVar))) base := by
  intro i
  simpa [Instrument.Context.called, Instrument.mapAt, nexpr_eval] using! placed i

theorem bound (ctx : Instrument.Context) (base : Nat) (name : String) (value : Nat)
    (placed : AtBase ctx base) : AtBase { ctx with env := (name, value) :: ctx.env } base := placed

theorem factor (code : FormalRV.QParamQEC.Syntax.CodeBlock) (positive : 0 < code.k)
    (addressing : Addressing) (ctx : Instrument.Context) (base : Nat)
    (placed : AtBase ctx base) (index : GExpr) (kind : FormalRV.PPM.Prog.PKind) :
    groundSourceFactor code addressing ctx ⟨index, kind, .q⟩ =
      some (addressing.dataFamily, (base + ctx.index index) / code.k,
        (base + ctx.index index) % code.k, kind) := by
  simp [groundSourceFactor, Instrument.Context.site, placed (ctx.index index),
    Nat.ne_of_gt positive]
  rfl

theorem logical_in_range (k wire : Nat) (positive : 0 < k) : wire % k < k :=
  Nat.mod_lt wire positive

theorem reconstruct (k wire : Nat) : wire % k + k * (wire / k) = wire :=
  Nat.mod_add_div wire k

#verify_clean embedded
#verify_clean called
#verify_clean bound
#verify_clean factor
#verify_clean logical_in_range
#verify_clean reconstruct

end FormalRV.Compile.AffinePlacement
