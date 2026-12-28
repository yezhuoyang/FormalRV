import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.HoareConstAddCoherent
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareReverseSource

/-!
# Five Gidney2025 rows stated on their own row constants

This module restates five Gidney2025 rows on their own row constants. `HoareConstAddCoherent` proves
`addConstNoCarry` and `conditionalAddPNC` through the wrapper `row masked`: coherent,
spectator-scoped rows at their placement (`∀ base < dim . ∀α .`), so each row is stated one
placement at a time (`PlacedRow`) and bound to the literal parsed call at accumulator `off`
(`const_placed`, `masked_placed`, `const_parsed`, `masked_parsed`). `HoareReverseSource` proves
`gidneyMeasFirstRev`, `gidneyMeasInteriorRev` and `gidneyMeasLastRev` through `row k`
(`first_parsed`, `interior_parsed`, `last_parsed`). Both wrappers reduce definitionally to the bound
row constants, but a statement-level census, and any consumer that names the row constant, cannot
see through them; each theorem here is the existing proof restated on the constant, and nothing is
re-proved.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareWrappedRows

open FormalRV.Framework FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open ResourceProof (gDefs gGadgets)
open HoareConstAddCoherent (constRow maskedRow PlacedRow context context_values commandAt)
open HoareReverseSource (firstRow interiorRow lastRow ReverseCell)

/-! ## §1 `addConstNoCarry` and `conditionalAddPNC` -/

theorem const_placed (F dim off W cb d flag : Nat) (c : Ctx) :
    PlacedRow constRow gDefs F (context c dim off W cb d flag) dim
      (fun off ↦ commandAt false dim off W cb d flag) :=
  HoareConstAddCoherent.placed_row false F _ dim off W cb d flag
    (context_values c dim off W cb d flag)

theorem masked_placed (F dim off W cb d flag : Nat) (c : Ctx) :
    PlacedRow maskedRow gDefs F (context c dim off W cb d flag) dim
      (fun off ↦ commandAt true dim off W cb d flag) :=
  HoareConstAddCoherent.placed_row true F _ dim off W cb d flag
    (context_values c dim off W cb d flag)

/-- the row's body at its placement binder, bound to the literal parsed call at accumulator
`off` (the lowering of the placed call `… @ shift(off)`) -/
theorem const_parsed (F G dim off W cb d flag : Nat) (c : Ctx) (env : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (G + 23) env
        (.call "addConstNoCarry" [.lit W, .lit d, .lit cb] .idM)).toBaseCom [] dim env off
          = some C ∧
      underBinders gDefs F constRow.binders.tail (context c dim off W cb d flag) (fun cc ↦
        SProp'.holds gDefs F cc constRow.requires → BlockAt constRow gDefs F cc dim C) ∧
      constRow.outcomes = Outcomes.none :=
  HoareConstAddCoherent.parsed_const_at F G _ dim off W cb d flag env
    (context_values c dim off W cb d flag)

theorem masked_parsed (F G dim off W cb d flag : Nat) (c : Ctx) (env : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt gGadgets [] (G + 23) env
        (.call "conditionalAddPNC" [.lit W, .lit flag, .lit d, .lit cb] .idM)).toBaseCom
          [] dim env off = some C ∧
      underBinders gDefs F maskedRow.binders.tail (context c dim off W cb d flag) (fun cc ↦
        SProp'.holds gDefs F cc maskedRow.requires → BlockAt maskedRow gDefs F cc dim C) ∧
      maskedRow.outcomes = Outcomes.none :=
  HoareConstAddCoherent.parsed_masked_at F G _ dim off W cb d flag env
    (context_values c dim off W cb d flag)

#verify_clean const_placed
#verify_clean masked_placed
#verify_clean const_parsed
#verify_clean masked_parsed

/-! ## §2 The three reverse cells -/

theorem first_parsed (F G : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (∀ off, (elabAt gGadgets aenv (G + 11) env
        (.call "gidneyMeasFirstRev" [.lit (v "cb")] .idM)).toBaseCom aenv (v "dim") env off
          = some (HoareReverseSource.commandAt .first v off)) ∧
      PlacedRow firstRow gDefs (F + 8) (HoareReverseSource.context c v) (v "dim")
        (HoareReverseSource.commandAt .first v) :=
  HoareReverseSource.parsedP .first (by decide) F G c v aenv env

theorem interior_parsed (F G : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (env : VarEnv) :
    (∀ off, (elabAt gGadgets aenv (G + 12) env
        (.call "gidneyMeasInteriorRev" [.lit (v "i"), .lit (v "cb")] .idM)).toBaseCom
          aenv (v "dim") env off = some (HoareReverseSource.commandAt .interior v off)) ∧
      PlacedRow interiorRow gDefs (F + 8) (HoareReverseSource.context c v) (v "dim")
        (HoareReverseSource.commandAt .interior v) :=
  HoareReverseSource.parsedP .interior (by decide) F G c v aenv env

theorem last_parsed (F G : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv)
    (hr : SProp'.holds gDefs (F + 8) (HoareReverseSource.context c v) lastRow.requires) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 10) env
        (.call "gidneyMeasLastRev" [.lit (v "i"), .lit (v "cb")] .idM)).toBaseCom
          aenv (v "dim") env 0 = some C ∧
      Block lastRow gDefs (F + 8) (HoareReverseSource.context c v) (v "dim") C :=
  HoareReverseSource.parsed .last rfl F G c v aenv env hr

#verify_clean first_parsed
#verify_clean interior_parsed
#verify_clean last_parsed

end FormalRV.Audit.Gidney2025.HoareWrappedRows
