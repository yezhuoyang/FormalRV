import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Composition.HoareLoop3AddBackFamily
import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.HoareModAddBackBranches

/-! Retained source interfaces, lowering, geometry and label algebra.

The reviewed caller proofs that used a callee body or callee-body locality, and
their dependent semantic claims, were removed on 2026-09-25. Reconstruct the
composition through parsed pre/postconditions; see the semantic gap map.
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
