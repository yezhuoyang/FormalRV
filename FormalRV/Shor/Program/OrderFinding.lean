/-
  FormalRV.Shor.Program.OrderFinding — the frozen vanilla Shor order-finding PROGRAM.

  FROZEN boundary (ARCHITECTURE.md §3): the exact audited algorithm-as-data. Every theorem
  about "vanilla Shor order finding" (correctness, resource) refers to THIS term. It imports
  only the syntax — no semantics, no proofs — so it is a pure, inspectable artifact.

  The pretty-printed rendering (via `ShorProg.pretty`) is the human-auditable view:

      0 │ prepare      H^⊗m
      1 │ cModMul[0]   controlled-U^(2^0)
      … │ …
      m │ cModMul[m-1] controlled-U^(2^(m-1))
    m+1 │ iqft         QFT⁻¹
    m+2 │ measure      M
-/
import FormalRV.ShorLanguage.Syntax

namespace FormalRV.Shor.Program

open FormalRV.ShorLanguage

/-- The vanilla Shor order-finding program with `m` phase qubits: prepare the phase register,
    apply `controlled-U^(2^i)` for `i = 0 … m-1`, inverse-QFT, measure. FROZEN. -/
def orderFindingProgram (m : Nat) : ShorProg :=
  ShorOp.preparePhase ::
    (List.range m).map ShorOp.controlledModMul ++
    [ShorOp.inverseQFT, ShorOp.measurePhase]

/-- Helper: `modMulPowers` reads back the powers of a `controlledModMul`-prefix verbatim. -/
theorem modMulPowers_map_controlledModMul (L : List Nat) (suffix : ShorProg) :
    modMulPowers (L.map ShorOp.controlledModMul ++ suffix)
      = L ++ modMulPowers suffix := by
  induction L with
  | nil => rfl
  | cons k L ih => simp [modMulPowers, ih]

/-- **Structural correctness of the AST** (proven piece 1): the program calls exactly
    `controlled-U^(2^i)` for `i = 0 … m-1` — i.e. its modmul powers are `0 … m-1`. This is
    what makes it *order finding*; a program with different powers denotes a different family. -/
theorem orderFindingProgram_modMulPowers (m : Nat) :
    modMulPowers (orderFindingProgram m) = List.range m := by
  unfold orderFindingProgram
  rw [List.cons_append]
  simp only [modMulPowers, modMulPowers_map_controlledModMul, List.append_nil]

end FormalRV.Shor.Program
