import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackBasis
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackBasisLabels

/-!
# Placed add-back cell contract from the conditional row

This module derives the existing placed add-back cell contract from the conditional row's two
readings (`placed_of_rows`), obtains that row from the actual conditional-adder callee
(`rows_from_child`), and combines them in `placed`. Binding to the canonical source and migrating
the callers are separate obligations.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareModAddBackBasisPlaced

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpec.CallFrame
open HoareModAddBackPlacement (Layout command input output)
open HoareModAddBackDelta (reading values reading_values)
open HoareModAddBackBasis (Rows)
open HoareModAddBackChain (result)

theorem placed_of_rows (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2))
    (b : Nat) (hb : b < 2 ^ (v "bits" + 1))
    (C : BaseCom (v "dim")) (rows : Rows F c v C) :
    CellStep (v "dim") C (input (v "base") (v "bits") (v "cb") (v "rOff") b)
      (output (v "base") (v "bits") (result (v "bits") (v "p") b)) := by
  apply HoareModAddBackBasis.cells_of_rows F c v hv h hr b hb
    (input (v "base") (v "bits") (v "cb") (v "rOff") b)
    (output (v "base") (v "bits") (result (v "bits") (v "p") b))
    (HoareModAddBackPlacement.input_fit _ _ _ _ _ _ h)
    (HoareModAddBackBasisLabels.input_label _ _ _ _ _ _)
    (HoareModAddBackBasisLabels.output_fit _ _ _ _ _ _ h)
    (HoareModAddBackBasisLabels.output_off_records _ _ _ _ _ _ h)
    (fun z _ m ↦ HoareModAddBackBasisLabels.output_facts _ _ _ _ _ z _ m.val h) C rows

theorem rows_from_child (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2)) :
    Rows F c v (command (v "dim") (v "base") (v "bits") (v "p") (v "cb") (v "rOff")) := by
  intro a m
  exact HoareModAddBackConditional.conditional F (reading c a m.val) (values v m.val)
    (reading_values c v a m.val hv) h hr m rfl

theorem placed (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
    (hr : c.recBase = 3 * (v "bits" + 2)) (b : Nat) (hb : b < 2 ^ (v "bits" + 1)) :
    CellStep (v "dim")
      (command (v "dim") (v "base") (v "bits") (v "p") (v "cb") (v "rOff"))
      (input (v "base") (v "bits") (v "cb") (v "rOff") b)
      (output (v "base") (v "bits") (result (v "bits") (v "p") b)) :=
  placed_of_rows F c v hv h hr b hb _ (rows_from_child F c v hv h hr)

#verify_clean placed_of_rows
#verify_clean rows_from_child
#verify_clean placed

end FormalRV.Audit.Gidney2025.HoareModAddBackBasisPlaced
