import FormalRV.QParamPPM.PendingDerivation
import FormalRV.QParam.EmbedIsAMap

/-!
# Nonzero lower-bound resource allocation regression

These checks inspect resource preparations in the actual compiler's output. The historical
index formula allocated sites 3,4,5 for H in [1,2), then allocated the same sites for the
following H. The repaired loop keeps its source bounds and uses the local iteration ordinal.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace FormalRV.Audit.LoopOrdinal

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

/-- Resource-preparation addresses, expanding only the test's explicit loop instances. -/
def preparedSites (env : VarEnv) : QParamPPMAST → List Nat
  | .prepMagic _ a => [a.eval env []]
  | .app a b => preparedSites env a ++ preparedSites env b
  | .cond _ b | .embed _ b => preparedSites env b
  | .ite p a b => if p.eval env [] then preparedSites env a else preparedSites env b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env [] - lo.eval env [])).flatMap fun k =>
        preparedSites ((v, lo.eval env [] + k) :: env) b
  | .forRangeDown v hi b =>
      (List.range (hi.eval env [])).reverse.flatMap fun k => preparedSites ((v, k) :: env) b
  | _ => []

def sites (env : VarEnv) (c : Circ) : Option (List Nat) :=
  (Circ.toQParamPPMAST c).map (preparedSites env)

def ascending (lo hi : GExpr) : Circ :=
  .seq (.forRange "i" lo hi (.H (.lit 0))) (.H (.lit 0))

def ascendingH (lo hi : GExpr) : Circ :=
  .seq (.forRangeH "i" lo hi (.H (.lit 0))) (.H (.lit 0))

/-- The old formula's explicit collision, kept as a legacy arithmetic fixture. -/
def legacySites : List Nat := [3, 4, 5, 3, 4, 5]

theorem legacy_reuses_sites : ¬legacySites.Nodup := by decide

theorem nonzero_lower_bound : sites [] (ascending (.lit 1) (.lit 2)) =
    some [0, 1, 2, 3, 4, 5] := by decide

theorem nonzero_lower_bound_h : sites [] (ascendingH (.lit 1) (.lit 2)) =
    some [0, 1, 2, 3, 4, 5] := by decide

theorem symbolic_lower_bound :
    sites [("lo", 7), ("hi", 9)] (ascending (.var "lo") (.var "hi")) =
      some [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide

theorem empty_range_does_not_advance : sites [] (ascending (.lit 2) (.lit 1)) =
    some [0, 1, 2] := by decide

theorem zero_bound_unchanged : loopOrdinal "i" (.lit 0) = .var "i" := rfl

theorem literal_ordinal (v : String) (lo k : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (loopOrdinal v (.lit lo)).eval ((v, lo + k) :: env) aenv = k := by
  cases lo <;> simp [loopOrdinal, nexpr_eval, List.find?]

theorem repaired_sites_are_fresh :
    (preparedSites [] ((Circ.toQParamPPMAST (ascending (.lit 1) (.lit 2))).getD .nop)).Nodup :=
  by decide

#guard match Circ.toQParamPPMAST (ascending (.lit 1) (.lit 2)) with
  | some (.app (.forRange "i" (.lit 1) (.lit 2) _) _) => true
  | _ => false

/-- Uniform nested symbolic loops retain the runtime width in their outer stride. -/
def nestedSymbolic : Circ :=
  .seq (.forRange "i" (.lit 1) (.lit 3)
    (.forRange "j" (.lit 0) (.var "n") (.H (.lit 0)))) (.H (.lit 0))

/-- The historical empty-environment evaluation erased this symbolic count. The production
compiler now retains the expression through `loopPitch`, rather than using this number. -/
theorem legacy_count_erases_parameter :
    (Circ.toPPMPending .empty
      (.forRange "j" (.lit 0) (.var "n") (.H (.lit 0)))).map
        (fun r => r.2.flushAt.2.eval [] []) = some 0 := by decide

/-- Reproduce the old outer allocator's zero pitch from its actual inner counting pass. -/
def legacyNestedSites : List Nat :=
  let pitch := ((Circ.toPPMPending .empty
    (.forRange "j" (.lit 0) (.var "n") (.H (.lit 0)))).map
      (fun r => r.2.flushAt.2.eval [] [])).getD 0
  ((List.range 2).flatMap fun i =>
    (List.range 2).flatMap fun j => (List.range 3).map fun k => i * pitch + j * 3 + k) ++
    (List.range 3).map (fun k => 2 * pitch + k)

theorem legacy_nested_addresses : legacyNestedSites =
    [0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2] := by decide

theorem legacy_nested_reuses_resources : ¬legacyNestedSites.Nodup := by decide

theorem nested_symbolic_addresses : sites [("n", 2)] nestedSymbolic =
    some [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide

theorem nested_symbolic_resources_fresh :
    (preparedSites [("n", 2)]
      ((Circ.toQParamPPMAST nestedSymbolic).getD .nop)).Nodup := by decide

theorem nested_empty_inner : sites [("n", 0)] nestedSymbolic = some [0, 1, 2] := by decide

/-- A varying body now reserves a binder-independent bound for every outer trip. -/
theorem varying_pitch_bounded : sites []
    (.forRange "i" (.lit 0) (.lit 3)
      (.forRange "j" (.lit 0) (.var "i") (.H (.lit 0)))) =
    some [9, 10, 11, 18, 19, 20, 21, 22, 23] := by decide

theorem varying_pitch_resources_fresh :
    (preparedSites [] ((Circ.toQParamPPMAST
      (.forRange "i" (.lit 0) (.lit 3)
        (.forRange "j" (.lit 0) (.var "i") (.H (.lit 0))))).getD .nop)).Nodup := by decide

theorem captured_lower_bound_refused :
    Circ.toQParamPPMAST (ascending (.var "i") (.lit 3)) = none := by decide

theorem captured_lower_bound_h_refused :
    Circ.toQParamPPMAST (ascendingH (.add (.var "i") (.lit 1)) (.lit 4)) = none := by decide

/-- A later binder must not capture the parameter occurring in its incoming resource base. -/
theorem captured_incoming_base_refused : Circ.toQParamPPMAST
    (.seq (.forRange "j" (.lit 0) (.var "n") (.H (.lit 0)))
      (.forRange "n" (.lit 0) (.lit 2) (.H (.lit 0)))) = none := by decide

theorem closed_pitch_preserves_pin : loopPitch (.add (.lit 0) (.lit 3)) = .lit 3 := rfl

theorem symbolic_pitch_retained : loopPitch (.mul (.var "n") (.lit 3)) =
    .mul (.var "n") (.lit 3) := rfl

/-- The guard proves both expressions retain their caller meaning beneath the binder. -/
theorem accepted_layout_invariant (v : String) (lo base footprint : GExpr)
    (h : loopLayoutOK v lo base footprint = true) (env : VarEnv) (aenv : ArrEnv) (k : Nat) :
    lo.eval ((v, k) :: env) aenv = lo.eval env aenv ∧
      base.eval ((v, k) :: env) aenv = base.eval env aenv ∧
      (loopPitch footprint).eval ((v, k) :: env) aenv =
        (loopPitch footprint).eval env aenv := by
  have hfree : (v ∉ lo.freeVars [] ∧ v ∉ base.freeVars []) ∧
      v ∉ footprint.freeVars [] := by
    simpa [loopLayoutOK, and_assoc] using h
  refine ⟨FormalRV.QParam.EmbedMap.eval_cons_notFree lo v k env aenv hfree.1.1,
    FormalRV.QParam.EmbedMap.eval_cons_notFree base v k env aenv hfree.1.2, ?_⟩
  rw [loopPitch_eval, loopPitch_eval]
  exact FormalRV.QParam.EmbedMap.eval_cons_notFree footprint v k env aenv hfree.2

#print axioms nonzero_lower_bound
#print axioms nonzero_lower_bound_h
#print axioms symbolic_lower_bound
#print axioms literal_ordinal
#print axioms repaired_sites_are_fresh
#print axioms legacy_count_erases_parameter
#print axioms nested_symbolic_addresses
#print axioms nested_symbolic_resources_fresh
#print axioms varying_pitch_bounded
#print axioms varying_pitch_resources_fresh
#print axioms captured_lower_bound_refused
#print axioms captured_incoming_base_refused
#print axioms accepted_layout_invariant

end FormalRV.Audit.LoopOrdinal
