import FormalRV.Compile.Artifact.ArtifactSurface
import Mathlib.Data.List.SplitOn

/-!
# Line splitting for large artifact certificates

This module proves `splitLines_eq_splitOn`: the artifact surface's line splitter equals the standard list
splitter. The existing reader remains the specification; the standard splitter avoids building a recursive
continuation for every character of the complete input.
-/

namespace FormalRV.Compile.ArtifactSurface

theorem splitLines_eq_splitOn (cs : List Char) : splitLines cs = cs.splitOn '\n' := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      change (if c == '\n' then [] :: splitLines cs else
        match splitLines cs with
        | [] => [[c]]
        | line :: rest => (c :: line) :: rest) = _
      rw [ih]
      simp only [List.splitOn, List.splitOnP_cons]
      by_cases h : (c == '\n') = true
      · simp [h]
      · simp only [h]
        have nonempty := List.splitOnP_ne_nil (fun x : Char ↦ x == '\n') cs
        cases result : cs.splitOnP (fun x : Char ↦ x == '\n') with
        | nil => exact False.elim (nonempty result)
        | cons line rest => rfl

#verify_clean splitLines_eq_splitOn
end FormalRV.Compile.ArtifactSurface
