import FormalRV.Compile.Target.TargetComposition

/-!
# Target composition derivations produced from emitted syntax

This module constructs target composition derivations from the emitted syntax. `certify` builds a
`Certificate` (with `Certificate.expands`), recognizing protocols with the existing decoder, including
explicit helper preparation, and primitives with `primitive`; loops are handled by `Iterations` and
`iterations`. Loops and gadget bodies are visited automatically; neither a target tree nor its
derivation is an input.
-/

namespace FormalRV.Compile.TargetDerivationProducer

open FormalRV.QParamQEC.Syntax
open TargetComposition (Derivation Primitive)
open GuardedTargetExecution (Action)

structure Certificate (gadgets : List Gadget) (budget fuel : Nat)
    (ctx : TargetExecution.Context) (input : List Prog) where
  tree : Action
  derivation : Derivation gadgets budget fuel ctx input tree

structure Iterations (gadgets : List Gadget) (budget fuel : Nat)
    (contexts : Nat → TargetExecution.Context) (input : List Prog) (start count : Nat) where
  trees : Nat → Action
  steps : ∀ i < count, Derivation gadgets budget fuel (contexts (start + i)) input (trees i)

def iterations (step : ∀ ctx input, Option (Certificate gadgets budget fuel ctx input))
    (contexts : Nat → TargetExecution.Context) (input : List Prog) (start count : Nat) :
    Option (Iterations gadgets budget fuel contexts input start count) :=
  match count with
  | 0 => some ⟨fun _ ↦ .skip, by intros; omega⟩
  | count + 1 => do
      let head ← step (contexts start) input
      let tail ← iterations step contexts input (start + 1) count
      return ⟨(fun i ↦ match i with | 0 => head.tree | i + 1 => tail.trees i), by
        intro i hi
        cases i with
        | zero => simpa only [Nat.add_zero] using! head.derivation
        | succ i =>
            simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using!
              tail.steps i (by omega)⟩

def primitive (instruction : Stmt) : Option (PLift (Primitive instruction)) :=
  match instruction with
  | .ppmRot spec => some ⟨.rotation spec⟩
  | .frame factors => some ⟨.frame factors⟩
  | .condFrame selectors factors => some ⟨.conditional selectors factors⟩
  | _ => none

def certify (gadgets : List Gadget) : (budget fuel : Nat) → (ctx : TargetExecution.Context) →
    (input : List Prog) → Option (Certificate gadgets budget fuel ctx input)
  | 0, _, _, _ => none
  | budget + 1, fuel, ctx, input =>
      match input with
      | [] => some ⟨.skip, .nil⟩
      | input =>
          match recognized : TranslationValidation.readPrefix input with
          | some (protocol, rest) => do
              let tail ← certify gadgets budget fuel ctx rest
              return ⟨.seq (.atom (.measurement ctx.environment
                (ctx.frame.protocol ctx.logicalFamily protocol))) tail.tree, by
                  rw [TranslationValidation.readPrefix_sound input protocol rest recognized]
                  exact .protocol protocol tail.derivation⟩
          | none =>
              match input with
              | .guard selectors inside :: rest =>
                  match selected : selectors.mapM ctx.selector with
                  | .error _ => none
                  | .ok pairs => do
                      let inner ← certify gadgets budget fuel ctx inside.spine
                      let tail ← certify gadgets budget fuel ctx rest
                      return ⟨.seq (.guard pairs inner.tree) tail.tree,
                        .guard selected inner.derivation tail.derivation⟩
              | .forRange name lo hi inside :: rest => do
                  let result ← iterations (certify gadgets budget fuel)
                    (fun i ↦ { ctx with environment := { ctx.environment with
                      vars := (name, ctx.environment.eval lo + i) :: ctx.environment.vars } })
                    inside.spine 0 (ctx.environment.eval hi - ctx.environment.eval lo)
                  let tail ← certify gadgets budget fuel ctx rest
                  return ⟨.seq (GuardedTargetExecution.sequence
                    ((List.range (ctx.environment.eval hi - ctx.environment.eval lo)).map
                      result.trees)) tail.tree,
                    .range result.trees (fun i hi ↦ by
                      simpa only [Nat.zero_add] using! result.steps i hi) tail.derivation⟩
              | .call name args :: rest =>
                  match fuel with
                  | 0 => none
                  | fuel + 1 =>
                      match resolved : TargetExecution.called gadgets ctx name args with
                      | .error _ => none
                      | .ok (inside, gadget) => do
                          let inner ← certify gadgets budget fuel inside gadget.gbody.spine
                          let tail ← certify gadgets budget (fuel + 1) ctx rest
                          return ⟨.seq inner.tree tail.tree,
                            .call resolved inner.derivation tail.derivation⟩
              | .stmt (.alloc .logical band) :: .stmt delivery :: rest =>
                  match decoded : GuardedTargetExecution.atomic ctx
                      [.stmt (.alloc .logical band), .stmt delivery] with
                  | .error _ => none
                  | .ok head => do
                      let tail ← certify gadgets budget fuel ctx rest
                      return ⟨.seq head tail.tree, .preparation decoded tail.derivation⟩
              | .stmt instruction :: rest => do
                  let kind ← primitive instruction
                  match decoded : GuardedTargetExecution.atomic ctx [.stmt instruction] with
                  | .error _ => none
                  | .ok head => do
                      let tail ← certify gadgets budget fuel ctx rest
                      return ⟨.seq head tail.tree, .primitive kind.down decoded tail.derivation⟩
              | _ => none

theorem Certificate.expands (result : Certificate gadgets budget fuel ctx input) :
    GuardedTargetExecution.expand gadgets budget fuel ctx input = .ok result.tree :=
  result.derivation.expands

#verify_clean iterations
#verify_clean certify
#verify_clean Certificate.expands

end FormalRV.Compile.TargetDerivationProducer
