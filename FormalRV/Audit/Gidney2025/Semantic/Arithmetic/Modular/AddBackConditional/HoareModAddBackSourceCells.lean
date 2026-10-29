import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackSourceConditional
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackBasisPlaced

/-!
# Add-back cell callers from the canonical conditional row

This module lets the existing cell callers consume both readings of the canonical conditional add-back
source row: `rows_of_source` gives the two readings, `context` and `parameters` the caller's context
(`context_values`, `context_record_base`), and `cells_from_source`, `cells` and `source_contract` the cell
contracts.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareModAddBackSourceCells

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open ResourceProof (gDefs)
open HoareModAddBackSource (row source_fields)
open HoareModAddBackPlacement (Layout command input output)
open HoareModAddBackDelta (reading values reading_values)

theorem rows_of_source (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (C : BaseCom (v "dim"))
    (rows : underBinders gDefs (F + 1) row.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc row.requires →
        SourceRowAt row gDefs (F + 1) cc (v "dim") C)) :
    HoareModAddBackBasis.Rows F c v C := by
  rw [HoareModAddBackSource.binders_shape] at rows
  intro a m
  have hm : m.val < toN (SExpr.evalF gDefs (F + 1) c (.lit 2)) := by
    rw [FormalRV.QParamSpec.BasisRail.valN_toN
      (evalF_lit_any gDefs (F + 1) c 2)]
    exact m.isLt
  have hv' := reading_values c v a m.val hv
  have req := HoareModAddBackPlacement.requires_of_layout (F + 1)
    (v "dim") (v "base") (v "bits") (v "cb") (v "rOff") (reading c a m.val)
    (hv' "bits") (hv' "cb") (hv' "rOff") (hv' "dim") (hv' "base") h
  have rr := rows m.val hm a req
  rw [sourceRowAt_some _ _ _ _ _ _ _ source_fields.2.2.1,
    source_fields.1, source_fields.2.1] at rr
  exact rr.2

def context (c : Ctx) (dim off bits p cb rOff : Nat) : Ctx :=
  { c with vars := [("dim", (dim : ℂ)), ("base", (off : ℂ)), ("bits", (bits : ℂ)),
      ("p", (p : ℂ)), ("cb", (cb : ℂ)), ("rOff", (rOff : ℂ))], rbase := 3 * (bits + 2) }

def parameters (dim off bits p cb rOff : Nat) (n : String) : Nat :=
  if "dim" == n then dim else if "base" == n then off else if "bits" == n then bits
  else if "p" == n then p else if "cb" == n then cb else if "rOff" == n then rOff else 0

theorem context_values (c : Ctx) (dim off bits p cb rOff : Nat) :
    ∀ n, (context c dim off bits p cb rOff).lookupVar n =
      (parameters dim off bits p cb rOff n : ℂ) := by
  intro n
  simp [context, parameters, Ctx.lookupVar] <;> split_ifs <;> simp_all

theorem context_record_base (F : Nat) (c : Ctx) (dim off bits p cb rOff : Nat) :
    ∃ w, row.qWidth = some w ∧ (context c dim off bits p cb rOff).recBase =
      toN (SExpr.evalF gDefs F (context c dim off bits p cb rOff) w) := by
  refine ⟨_, HoareModAddBackCondition.source_width, ?_⟩
  rw [FormalRV.QParamSpec.BasisRail.valN_toN
    (HoareModAddBackCondition.width_value F (context c dim off bits p cb rOff)
      (parameters dim off bits p cb rOff) (context_values c dim off bits p cb rOff))]
  rfl

theorem cells_from_source (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2)) (b : Nat) (hb : b < 2 ^ (v "bits" + 1))
    (C : BaseCom (v "dim"))
    (rows : underBinders gDefs (F + 1) row.binders.tail c (fun cc ↦
      SProp'.holds gDefs (F + 1) cc row.requires →
        SourceRowAt row gDefs (F + 1) cc (v "dim") C)) :
    CellStep (v "dim") C (input (v "base") (v "bits") (v "cb") (v "rOff") b)
      (output (v "base") (v "bits") (HoareModAddBackChain.result (v "bits") (v "p") b)) :=
  HoareModAddBackBasisPlaced.placed_of_rows F c v hv h hr b hb C
    (rows_of_source F c v hv h C rows)

theorem cells (F dim off bits p cb rOff b : Nat) (c : Ctx)
    (h : Layout dim off bits cb rOff) (hb : b < 2 ^ (bits + 1)) :
    CellStep dim (command dim off bits p cb rOff) (input off bits cb rOff b)
      (output off bits (HoareModAddBackChain.result bits p b)) := by
  let cc := context c dim off bits p cb rOff
  let vv := parameters dim off bits p cb rOff
  have hv := context_values c dim off bits p cb rOff
  exact cells_from_source F cc vv hv h rfl b hb _ (HoareModAddBackSource.placed F cc vv hv rfl)

#verify_clean rows_of_source
#verify_clean context_values
#verify_clean context_record_base
#verify_clean cells_from_source
#verify_clean cells

end FormalRV.Audit.Gidney2025.HoareModAddBackSourceCells

namespace FormalRV.Audit.Gidney2025.HoareModAddBackPlacement

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.SeqBasisWriter
open ResourceProof (gDefs)
open HoareModAddBackChain (result)

/-- The old writer expressions describe cells; the source assertions are coherent families. -/
theorem source_contract (F dim off bits p cb rOff b : Nat) (c : Ctx)
    (hw : c.lookupVar "bits" = (bits : ℂ)) (hp : c.lookupVar "p" = (p : ℂ))
    (hc : c.lookupVar "cb" = (cb : ℂ)) (hr : c.lookupVar "rOff" = (rOff : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hb : c.lookupVar "b" = (b : ℂ))
    (ho : c.lookupVar "base" = (off : ℂ))
    (h : Layout dim off bits cb rOff) (hb' : b < 2 ^ (bits + 1)) :
    HoareModAddBackSource.row.assumes = some { ket := HoareModAddBackEnvelope.family false } ∧
    HoareModAddBackSource.row.ensures = some { ket := HoareModAddBackEnvelope.target } ∧
    SProp'.holds gDefs (F + 1) c HoareModAddBackSource.row.requires ∧
    CellStep dim (command dim off bits p cb rOff)
      ((writerCells gDefs (F + 1) c HoareModAddBackSource.input).map (placement off bits))
      ((writerCells gDefs (F + 1) c HoareModAddBackSource.output).map (placement off bits)) := by
  refine ⟨HoareModAddBackSource.source_fields.1, HoareModAddBackSource.source_fields.2.1,
    requires_of_layout (F + 1) dim off bits cb rOff c hw hc hr hd ho h, ?_⟩
  rw [HoareModAddBackSource.input_cells (F + 1) bits cb rOff b c hw hc hr hb,
    input_placement dim off bits cb rOff b h]
  change CellStep _ _ _
    ((writerCells gDefs (F + 1) c (HoareModAddBackSource.dataWriter _)).map _)
  rw [HoareModAddBackSource.data_cells (F + 1) bits (result bits p b) c _ hw
    (HoareModAddBackSource.result_value F bits p b c hw hp hb), output_placement]
  exact HoareModAddBackSourceCells.cells F dim off bits p cb rOff b c h hb'

#verify_clean source_contract

end FormalRV.Audit.Gidney2025.HoareModAddBackPlacement
