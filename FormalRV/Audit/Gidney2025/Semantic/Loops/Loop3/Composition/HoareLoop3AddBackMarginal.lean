import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3AddBackFamily
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBack.HoareModAddBackBranches

/-!
# Third-loop add-back marginal hypotheses

This module keeps the source interfaces for the third loop's add-back marginal: its section `Rows`
fixes the add-back placement `Layout`, the record-base and footprint hypotheses and the parsed
add-back row `row` as variables, and it declares no theorem over them. It contains no caller proof
that uses a callee body or callee-body locality, and none of the semantic claims that depended on
such proofs; the composition is to be rebuilt through parsed pre/postconditions.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3AddBackMarginal

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf)
open HoareModAddBackPlacement (Layout input command)
open HoareModAddBackFamily (label)
open HoareModAddBackChain (wrap result)
open HoareModAddBackSource (row)
open ResourceProof (gDefs)


section Rows
variable (F : Nat) (c : Ctx) (v : String → Nat)
  (hv : ∀ n, c.lookupVar n = (v n : ℂ))
  (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff"))
  (hbase : c.recBase = 3 * (v "bits" + 2))
  (before after : List Nat)
  (hsub : ∀ q ∈ before, q ∈ after) (hfit : ∀ q ∈ before, q < v "dim")
  (hd : ∀ q ∈ before, q < v "base" ∨ v "base" + 3 * (v "bits" + 2) ≤ q)
  (hr : ∀ q ∈ before, q < v "cb" ∨ v "cb" + v "bits" ≤ q)
  (hp : ∀ q ∈ before, q ≠ v "cb" + v "rOff")
  (hcover : ∀ q, v "cb" ≤ q → q < v "cb" + v "bits" → q ∈ after)
  (rows : underBinders gDefs (F + 1) row.binders.tail c (fun cc ↦
    SProp'.holds gDefs (F + 1) cc row.requires → SourceRowAt row gDefs (F + 1) cc
      (v "dim") (command (v "dim") (v "base") (v "bits") (v "p") (v "cb") (v "rOff"))))

include hv h hbase hsub hfit hd hr hp hcover rows


end Rows


end FormalRV.Audit.Gidney2025.HoareLoop3AddBackMarginal
