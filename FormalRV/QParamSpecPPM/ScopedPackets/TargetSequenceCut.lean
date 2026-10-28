import FormalRV.QParamSpecPPM.AllocatorTransport.AllocatedAssociation

/-!
# Cutting a target sequence at a source-region boundary

This module partitions an enclosing target at a known source-region boundary: `atoms`, `count`, `chain`,
`assemble`, `split` and `cut`. Only outer `app` and `nop` nodes are inspected; loops, calls, conditions
and their operands stay whole atoms. This is a dispatch heuristic: the producer still proves both
children and checks the final actual allocator result, so a successful partition alone never certifies
a target.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.TargetSequenceCut

open FormalRV.QParamPPM

def atomsOnto : QParamPPMAST → List QParamPPMAST → List QParamPPMAST
  | .nop, rest => rest
  | .app a b, rest => atomsOnto a (atomsOnto b rest)
  | p, rest => p :: rest

def atoms (p : QParamPPMAST) : List QParamPPMAST := atomsOnto p []

def count : QParamPPMAST → Nat
  | .nop => 0
  | .app a b => count a + count b
  | _ => 1

def chain (p : QParamPPMAST) : List QParamPPMAST → QParamPPMAST
  | [] => p
  | q :: rest => .app p (chain q rest)

def assemble : List QParamPPMAST → QParamPPMAST
  | [] => .nop
  | p :: rest => chain p rest

/-- Retain existing subtrees while cutting. Rebuilding a list prefix at every recursive
projection caused expensive repeated kernel reduction in measurement-bearing loop calls. -/
def split (p : QParamPPMAST) (n : Nat) : Option (QParamPPMAST × QParamPPMAST) :=
  if n == 0 then some (.nop, p)
  else match p with
  | .nop => none
  | .app a b =>
    let k := count a
    if n < k then do
      let (left, right) ← split a n
      return (left, .app right b)
    else if n == k then some (a, b)
    else do
      let (left, right) ← split b (n-k)
      return (.app a left, right)
  | p => if n == 1 then some (p, .nop) else none

def cut (n : Nat) (p : QParamPPMAST) : Option (QParamPPMAST × QParamPPMAST) := split p n

#verify_clean atomsOnto
#verify_clean atoms
#verify_clean count
#verify_clean chain
#verify_clean assemble
#verify_clean split
#verify_clean cut

end FormalRV.QParamSpecPPM.TargetSequenceCut
