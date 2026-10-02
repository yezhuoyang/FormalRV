import FormalRV.Audit.CompilationApproximation_2026_09_05.ClosedQromData
import FormalRV.QParamSpecPPM.ClosedScopeSpine
import FormalRV.QParamSpecPPM.KernelSyntax

/-! Exact cuts of the saved recursive Lookup target at its two retained calls. Local front
receipts are executions of the existing scoper. The kernel checks the cuts against the
independently parsed artifact; no replacement target program is postulated. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetSpine

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ScopedCalls ClosedScopeSpine ClosedQromData

def cut : QParamPPMAST → Option (List QParamPPMAST × QParamPPMAST × QParamPPMAST)
  | .app (.call n args place) tail => some ([], .call n args place, tail)
  | .app a b => (cut b).map fun r ↦ (a::r.1,r.2.1,r.2.2)
  | _ => none

structure Parts where
  guard : GPred
  front : List QParamPPMAST
  first : QParamPPMAST
  middle : List QParamPPMAST
  second : QParamPPMAST
  suffix : QParamPPMAST
  leaf : QParamPPMAST

def split : QParamPPMAST → Option Parts
  | .ite guard recursiveBody leaf => do
      let (front, first, tail) ← cut recursiveBody
      let (middle, second, suffix) ← cut tail
      pure ⟨guard,front,first,middle,second,suffix,leaf⟩
  | _ => none

def parts : Parts := (split lookup_target.body).get (by decide +kernel)
def front (σ : List (String × GExpr)) := parts.front.map (QParamPPMAST.substEWithAvoid [] σ)
def middle (σ : List (String × GExpr)) := parts.middle.map (QParamPPMAST.substEWithAvoid [] σ)
def suffix (σ : List (String × GExpr)) := parts.suffix.substEWithAvoid [] σ

theorem body_pin (σ : List (String × GExpr)) :
    lookup_target.body.substEWithAvoid [] σ = .ite (parts.guard.subst σ)
      (plug (front σ) (.app (parts.first.substEWithAvoid [] σ)
        (plug (middle σ) (.app (parts.second.substEWithAvoid [] σ) (suffix σ)))))
      (parts.leaf.substEWithAvoid [] σ) := by qppm_kernel_rfl

def prefixResult (σ : List (String × GExpr)) (base : GExpr) : Result :=
  (ClosedBranchScoping.inlineAt [] 256 base [] (plug (front σ) .nop)).get
    (by qppm_kernel_rfl)

def middleResult (σ : List (String × GExpr)) (base : GExpr) : Result :=
  (ClosedBranchScoping.inlineAt [] 256 base [] (plug (middle σ) .nop)).get
    (by qppm_kernel_rfl)

def suffixResult (σ : List (String × GExpr)) (base : GExpr) : Result :=
  (ClosedBranchScoping.inlineAt [] 256 base [] (suffix σ)).get (by qppm_kernel_rfl)

theorem prefix_pin (gs : PPMGadgetEnv) (extra : Nat) (σ : List (String × GExpr))
    (base : GExpr) : ClosedBranchScoping.inlineAt gs (extra+256) base [] (plug (front σ) .nop) =
      some (prefixResult σ base) := by qppm_kernel_rfl

theorem middle_pin (gs : PPMGadgetEnv) (extra : Nat) (σ : List (String × GExpr))
    (base : GExpr) : ClosedBranchScoping.inlineAt gs (extra+256) base [] (plug (middle σ) .nop) =
      some (middleResult σ base) := by qppm_kernel_rfl

theorem suffix_pin (gs : PPMGadgetEnv) (extra : Nat) (σ : List (String × GExpr))
    (base : GExpr) : ClosedBranchScoping.inlineAt gs (extra+256) base [] (suffix σ) =
      some (suffixResult σ base) := by qppm_kernel_rfl

theorem front_length (σ : List (String × GExpr)) : (front σ).length = 74 := by qppm_kernel_rfl
theorem middle_length (σ : List (String × GExpr)) : (middle σ).length = 17 := by qppm_kernel_rfl

theorem prefix_cursor (σ : List (String × GExpr)) (base : GExpr) :
    (prefixResult σ base).2 = (advance base 21, []) := by qppm_kernel_rfl

theorem middle_cursor (σ : List (String × GExpr)) (base : GExpr) :
    (middleResult σ base).2 = (advance base 3, []) := by qppm_kernel_rfl

theorem suffix_cursor (σ : List (String × GExpr)) (base : GExpr) :
    (suffixResult σ base).2 = (advance base 15, []) := by qppm_kernel_rfl

def node (σ : List (String × GExpr)) : QParamPPMAST :=
  plug (front σ) (.app (parts.first.substEWithAvoid [] σ)
    (plug (middle σ) (.app (parts.second.substEWithAvoid [] σ) (suffix σ))))

/-- The saved node is reconstructed from actual child receipts, with no assumed parent
scoping result. The two child calls receive their real, distinct incoming ancilla counters. -/
theorem node_scope (gs : PPMGadgetEnv) (f : Nat) (hf : 256 ≤ f)
    (σ : List (String × GExpr)) (base n1 n2 : GExpr) (out1 out2 : QParamPPMAST)
    (h1 : ClosedBranchScoping.inlineAt gs (f+18) (advance base 21) []
      (parts.first.substEWithAvoid [] σ) = some (out1,n1,[]))
    (h2 : ClosedBranchScoping.inlineAt gs f (advance n1 3) []
      (parts.second.substEWithAvoid [] σ) = some (out2,n2,[])) :
    ∃ out, ClosedBranchScoping.inlineAt gs (f+93) base [] (node σ) =
      some (out,advance n2 15,[]) := by
  obtain ⟨extra, rfl⟩ : ∃ extra, f = extra+256 := ⟨f-256, by omega⟩
  have hs := suffix_pin gs extra σ n2
  have hsc := suffix_cursor σ n2
  have hs' : ClosedBranchScoping.inlineAt gs (extra+256) n2 [] (suffix σ) =
      some ((suffixResult σ n2).1,advance n2 15,[]) := by
    have he : suffixResult σ n2 = ((suffixResult σ n2).1,advance n2 15,[]) :=
      Prod.ext rfl hsc
    rw [he] at hs
    exact hs
  have htwo := ClosedBranchScoping.app gs (extra+256) (advance n1 3) n2 (advance n2 15)
    [] [] [] _ _ _ _ h2 hs'
  have hm := middle_pin gs (extra+18) σ n1
  have hmc := middle_cursor σ n1
  have hm' : ClosedBranchScoping.inlineAt gs ((extra+256+1)+(middle σ).length) n1 []
      (plug (middle σ) .nop) = some ((middleResult σ n1).1,advance n1 3,[]) := by
    have he : middleResult σ n1 = ((middleResult σ n1).1,advance n1 3,[]) := Prod.ext rfl hmc
    rw [he] at hm
    simpa only [middle_length, Nat.add_assoc] using hm
  obtain ⟨midOut, hmid⟩ := extend gs (extra+256+1) (middle σ) n1 (advance n1 3)
    (advance n2 15) [] [] [] _ _ _ hm' htwo
  have hmid' : ClosedBranchScoping.inlineAt gs (extra+256+18) n1 []
      (plug (middle σ) (.app (parts.second.substEWithAvoid [] σ) (suffix σ))) =
      some (midOut,advance n2 15,[]) := by
    simpa only [middle_length, Nat.add_assoc] using hmid
  have hone := ClosedBranchScoping.app gs (extra+256+18) (advance base 21) n1
    (advance n2 15) [] [] [] _ _ _ _ h1 hmid'
  have hp := prefix_pin gs (extra+93) σ base
  have hpc := prefix_cursor σ base
  have hp' : ClosedBranchScoping.inlineAt gs ((extra+256+18+1)+(front σ).length) base []
      (plug (front σ) .nop) = some ((prefixResult σ base).1,advance base 21,[]) := by
    have he : prefixResult σ base = ((prefixResult σ base).1,advance base 21,[]) :=
      Prod.ext rfl hpc
    rw [he] at hp
    simpa only [front_length, Nat.add_assoc] using hp
  obtain ⟨out, ho⟩ := extend gs (extra+256+18+1) (front σ) base (advance base 21)
    (advance n2 15) [] [] [] _ _ _ hp' hone
  exact ⟨out, by simpa only [node, front_length, Nat.add_assoc] using ho⟩

#verify_clean body_pin
#verify_clean prefix_pin
#verify_clean middle_pin
#verify_clean suffix_pin
#verify_clean front_length
#verify_clean middle_length
#verify_clean prefix_cursor
#verify_clean middle_cursor
#verify_clean suffix_cursor
#verify_clean node_scope

end FormalRV.Audit.CompilationApproximation_2026_09_05.QromTargetSpine
