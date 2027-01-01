import FormalRV.Descent.CoherentPPM
import FormalRV.QParamSpec.Parser
import FormalRV.Verifier.ProofGate

/-!
# Materializing reverse gadgets before PPM compilation

This module materializes demanded reverse gadgets in the source language before local PPM compilation:
`markedCalls`, `reverseDecl`, `selected`, `closeNames` and `materialize`, with `materialize_source`,
`compiled_source_reverse` and the example `reverse_leaf_compiles`. The source reversibility checker
rejects unsupported reversals, and all nested marked calls are resolved to separately compiled source
definitions. PPM measurements are never reversed.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ReverseGadgets

open FormalRV.QParam.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpec.ProgParser (GadgetDecl)

/-- Reuse the source call traversal; an empty environment reports every raw call name. -/
def markedCalls (c : Circ) : List String :=
  ((c.badCalls []).map Prod.fst).filter isRev

/-- A reverse definition retains the source parameters and declared register widths. -/
def reverseDecl (d : GadgetDecl) : GadgetDecl :=
  { d with name := revPrefix ++ d.name, body := d.body.reverse }

/-- Select generated definitions from the original source table in its original order. -/
def selected (gs : List GadgetDecl) (names : List String) : List GadgetDecl :=
  (gs.filter (fun d ↦ names.contains (revPrefix ++ d.name))).map reverseDecl

/-- Closure over marked names. At most one definition is added per original source name. -/
def closeNames (gs : List GadgetDecl) (roots : List Circ) :
    Nat → List String → Except String (List String)
  | 0, names =>
      let pending := (roots ++ (selected gs names).map (·.body)).flatMap markedCalls
        |>.filter (fun nm ↦ !names.contains nm)
      if pending.isEmpty then .ok names else .error "reverse gadget closure did not stabilize"
  | fuel + 1, names => do
      let pending := (roots ++ (selected gs names).map (·.body)).flatMap markedCalls
        |>.filter (fun nm ↦ !names.contains nm) |>.eraseDups
      if pending.isEmpty then return names
      for nm in pending do
        let key := dropRev nm
        if (gs.find? (fun g ↦ g.name == key)).isNone then
          throw s!"reversed call {nm} has no source gadget {key}"
        unless FormalRV.QParamSpec.ProgParser.reversible gs key do
          throw s!"source gadget {key} has no supported reversible call closure"
      closeNames gs roots fuel (names ++ pending)

/-- Generate only demanded reversals, including reversed calls introduced by source reversal. -/
def materialize (gs : List GadgetDecl) (prog : Circ) : Except String (List GadgetDecl) :=
  if gs.any (fun d ↦ isRev d.name) then
    .error "source gadget names must not use the reserved reverse marker"
  else (closeNames gs (prog :: gs.map (·.body)) (gs.length + 1) []).map (selected gs)

/-- Every returned body is exactly a reversed source body with the same parameters and widths. -/
theorem materialize_source (gs : List GadgetDecl) (prog : Circ) (extra : List GadgetDecl)
    (h : materialize gs prog = .ok extra) :
    ∀ d ∈ extra, ∃ source ∈ gs,
      d.name = revPrefix ++ source.name ∧ d.params = source.params ∧
      d.width = source.width ∧ d.cwidth = source.cwidth ∧ d.body = source.body.reverse := by
  unfold materialize at h
  by_cases bad : gs.any (fun d ↦ isRev d.name) = true
  · simp [bad] at h
  · simp only [bad, Bool.false_eq_true, ite_false] at h
    cases hc : closeNames gs (prog :: gs.map (·.body)) (gs.length + 1) [] with
    | error e => simp [hc, Except.map] at h
    | ok names =>
        simp [hc, Except.map] at h
        cases h
        intro d hd
        rcases List.mem_map.mp hd with ⟨source, hs, rfl⟩
        exact ⟨source, (List.mem_filter.mp hs).1, rfl, rfl, rfl, rfl, rfl⟩

/-- A materialized target is compiled from the reversed source; no target reversal is assumed. -/
theorem compiled_source_reverse (gs : List GadgetDecl) (prog : Circ)
    (extra : List GadgetDecl) (d : GadgetDecl) (target : QParamPPMAST)
    (h : materialize gs prog = .ok extra) (hd : d ∈ extra)
    (hc : Circ.toQParamPPMAST d.body = some target) :
    ∃ source ∈ gs, d.name = revPrefix ++ source.name ∧ d.params = source.params ∧
      Circ.toQParamPPMAST source.body.reverse = some target := by
  rcases materialize_source gs prog extra h d hd with ⟨source, hs, hn, hp, _, _, hb⟩
  exact ⟨source, hs, hn, hp, hb ▸ hc⟩

private def leaf : GadgetDecl :=
  { name := "leaf", params := [], width := .lit 2, cwidth := .lit 0,
    body := .seq (.X (.lit 0)) (.X (.lit 1)) }

private def outer : GadgetDecl :=
  { name := "outer", params := [], width := .lit 2, cwidth := .lit 0,
    body := .call "leaf" [] MapExpr.idM }

-- A gadget that calls itself has an inverse, which calls itself too.
#guard (materialize [leaf, outer] (.call "!rev!outer" [] MapExpr.idM)).map
  (fun ds ↦ ds.map (·.name)) == .ok ["!rev!leaf", "!rev!outer"]
#guard (materialize [leaf, outer] .skip).map (fun ds ↦ ds.map (·.name)) == .ok []
#guard (materialize [leaf] (.call "!rev!missing" [] MapExpr.idM)).toOption.isNone
#guard (materialize [{ leaf with body := .Rz (.lit 0) (.lit 2) }]
  (.call "!rev!leaf" [] MapExpr.idM)).toOption.isNone
#guard (materialize [{ leaf with body := .call "leaf" [] MapExpr.idM }]
  (.call "!rev!leaf" [] MapExpr.idM)).map (fun ds ↦ ds.map (·.name)) == .ok ["!rev!leaf"]

/-- The leaf's two gates reverse before they are lowered to software-applied Pauli frames. -/
theorem reverse_leaf_compiles :
    Circ.toQParamPPMAST (reverseDecl leaf).body =
      some (.app (.frameP [⟨.lit 1, .x, .q⟩]) (.frameP [⟨.lit 0, .x, .q⟩])) := by rfl

#verify_clean FormalRV.QParamSpecPPM.ReverseGadgets.materialize_source
#verify_clean FormalRV.QParamSpecPPM.ReverseGadgets.compiled_source_reverse
#verify_clean FormalRV.QParamSpecPPM.ReverseGadgets.reverse_leaf_compiles

end FormalRV.QParamSpecPPM.ReverseGadgets
