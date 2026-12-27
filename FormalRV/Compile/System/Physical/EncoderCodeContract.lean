import FormalRV.Compile.System.Physical.EncoderBackwards

/-!
# Code-directed encoded-Y preparation contracts

This module defines code-directed encoded-Y preparation contracts. The checks, signed logical Y0 and
spectator logical Z rows are read from the existing code declaration (`requested`, `row`,
`requested_layout`, `requested_nonempty`). A successful local `check` proves them all on a normalized
state (`accepted_rows`, `Conclusion`, `check_sound`); it does not assume the requested state exists.
-/

namespace FormalRV.Compile.EncoderCodeContract

open Matrix FormalRV.Framework.PauliSem FormalRV.QParamQEC.Syntax
open SignedPauliMatrix SignedEncoderTableau CodeInterpretation

def row {n : Nat} (p : PauliString) : Row n := (p.phase, fun i ↦ pauliAt p i.val)

theorem row_matrix {n : Nat} (p : PauliString) :
    observable (row (n := n) p) = signedMatrix (n + 2) p := by
  unfold observable row signedMatrix
  congr 1
  apply SystemSurgeryTensor.opsMat_congr
  intro i hi
  simp [EncoderWirePlacement.extend, hi]

def requested (n : Nat) (code : CodeBlock) : Option (List PauliString) := do
  if code.n ≠ n + 2 || code.k == 0 || !checkCode code then none else do
    let y ← selectedLogical code .y 0
    some (code.stabs.map (denseOper code.n) ++ [y] ++
      (code.logZ.drop 1).map (denseOper code.n))

def check {n : Nat} (code : CodeBlock) (gs : List (Instruction n)) : Bool :=
  match requested n code with
  | none => false
  | some ps => ps.all (fun p ↦ EncoderBackwards.check gs (row p))

theorem requested_layout {n : Nat} (code : CodeBlock) (ps : List PauliString)
    (h : requested n code = some ps) :
    ∃ y, selectedLogical code .y 0 = some y ∧
      ps = code.stabs.map (denseOper code.n) ++ [y] ++
        (code.logZ.drop 1).map (denseOper code.n) := by
  unfold requested at h
  split at h
  · cases h
  · cases hy : selectedLogical code .y 0 with
    | none => simp [hy] at h
    | some y =>
        refine ⟨y, rfl, ?_⟩
        simpa [hy] using! h.symm

theorem requested_nonempty {n : Nat} (code : CodeBlock) (ps : List PauliString)
    (h : requested n code = some ps) : ps ≠ [] := by
  obtain ⟨y, _, rfl⟩ := requested_layout code ps h
  simp

theorem accepted_rows {n : Nat} (code : CodeBlock) (gs : List (Instruction n))
    (ps : List PauliString) (hr : requested n code = some ps) (hc : check code gs = true) :
    ∀ p ∈ ps, signedMatrix (n + 2) p *ᵥ
        (SystemControlled.chronologicalProduct (gs.map matrix) *ᵥ EncoderZeroState.state (n + 2)) =
      SystemControlled.chronologicalProduct (gs.map matrix) *ᵥ EncoderZeroState.state (n + 2) := by
  simp only [check, hr] at hc
  intro p hp
  have h := EncoderBackwards.check_sound gs (row p) (List.all_eq_true.mp hc p hp)
  rwa [row_matrix] at h

theorem normalized {n : Nat} (gs : List (Instruction n)) :
    let v := SystemControlled.chronologicalProduct (gs.map matrix) *ᵥ
      EncoderZeroState.state (n + 2)
    star v ⬝ᵥ v = 1 := EncoderBackwards.normalized gs

def Conclusion {n : Nat} (code : CodeBlock) (gs : List (Instruction n)) : Prop :=
  let v := SystemControlled.chronologicalProduct (gs.map matrix) *ᵥ
    EncoderZeroState.state (n + 2)
  star v ⬝ᵥ v = 1 ∧ ∃ ps : List PauliString, requested n code = some ps ∧
    ∀ p ∈ ps, signedMatrix (n + 2) p *ᵥ v = v

theorem check_sound {n : Nat} (code : CodeBlock) (gs : List (Instruction n))
    (h : check code gs = true) : Conclusion code gs := by
  refine ⟨normalized gs, ?_⟩
  cases hr : requested n code with
  | none => simp [check, hr] at h
  | some ps => exact ⟨ps, rfl, accepted_rows code gs ps hr h⟩

#verify_clean row_matrix
#verify_clean requested_layout
#verify_clean requested_nonempty
#verify_clean accepted_rows
#verify_clean normalized
#verify_clean check_sound

end FormalRV.Compile.EncoderCodeContract
