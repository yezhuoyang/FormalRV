import FormalRV.Compile.SyntaxComparison.CanonicalProtocolNormalization
import FormalRV.Compile.SyntaxComparison.TargetReplayEquivalence

/-!
# Finite syntax gate for canonical surgery prefixes

This module defines a finite syntax gate `generate` for actual canonical surgery prefixes. It checks all
repeated raw fields before comparing normalized arithmetic and depth-erased operands. Admission yields
a `Certificate` whose `Certificate.compatible` gives compatibility for every code, environment, history
and call frame.
-/

namespace FormalRV.Compile.ProtocolSyntaxComparison

open TranslationValidation ValidationTraversal
open CanonicalProtocolNormalization

structure Certificate (p q : Protocol) : Type where
  left : shape p = true
  right : shape q = true
  normal : (data p).normal = (data q).normal

def generate (p q : Protocol) : Option (Certificate p q) :=
  if left : shape p = true then
    if right : shape q = true then
      if normal : (data p).normal = (data q).normal then some ⟨left, right, normal⟩
      else none
    else none
  else none

theorem Certificate.compatible (c : Certificate p q) (frame : CallFrame) (family : String)
    (env : Environment) (code : FormalRV.QParamQEC.Syntax.CodeBlock)
    (decls : List (String × String × Nat)) :
    TargetReplayTransport.AtomCompatible code decls
      (.measurement env (frame.protocol family p))
      (.measurement env (frame.protocol family q)) := by
  have a := CanonicalProtocolNormalization.compatible (data p) frame family env code decls
  have b := CanonicalProtocolNormalization.compatible (data q) frame family env code decls
  rw [c.normal] at a
  have same := TargetReplayEquivalence.atom_trans a (TargetReplayEquivalence.atom_symm b)
  have left : p = (data p).protocol := of_decide_eq_true c.left
  have right : q = (data q).protocol := of_decide_eq_true c.right
  simpa only [← left, ← right] using! same

#verify_clean generate
#verify_clean Certificate.compatible

end FormalRV.Compile.ProtocolSyntaxComparison
