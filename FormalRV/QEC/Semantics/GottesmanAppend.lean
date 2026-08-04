/-
  FormalRV.QEC.Semantics.GottesmanAppend
  ──────────────────────────────────────
  **THE GOTTESMAN UPDATE IGNORES A SUFFIX OF GENERATORS THAT ALL COMMUTE.**

  `Framework.PPMOp.apply_PPM_pos` is a positional map over `s.zipIdx`: it finds the FIRST
  anticommuting generator, replaces it with the measured operator, and multiplies every other
  anticommuting generator by it.  Everything else is copied.

  An encoded stabilizer state is a logical block followed by the code's own checks, and the
  measured operator always commutes with the checks.  This module proves the consequence:

      apply_PPM_pos (A ++ B) P = apply_PPM_pos A P ++ B          when all of `B` commutes with `P`

  — the code block rides along untouched, at every index, in both the deterministic and the
  disturbing branch.  With it the simulation square never has to reason about the checks again.

  ★ WHY THE SUFFIX AND NOT THE PREFIX.  Putting the commuting block LAST keeps the interesting
  indices at offset 0, so no index arithmetic survives into the square's proof.  With the block
  first, every index in the logical part is shifted by `A.length` and the same argument costs a
  `zipIdx` renormalisation.  The order in `encState` is therefore load-bearing, not cosmetic.

  This module is pure list algebra: no code, no basis, no encoding.  It is reusable by anything
  that composes stabilizer updates.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.PPM.Rules.PPMUpdateInvariants
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.GA

open FormalRV.Framework.PauliSem
open FormalRV.Framework.PPMOp

/-! ## §1. The update is length-preserving and positional. -/

theorem apply_PPM_pos_length (s : StabilizerState) (P : PauliString) :
    (apply_PPM_pos s P).length = s.length := by
  unfold apply_PPM_pos
  split
  · rfl
  · split
    · rfl
    · simp

theorem apply_PPM_neg_length (s : StabilizerState) (P : PauliString) :
    (apply_PPM_neg s P).length = s.length := by
  unfold apply_PPM_neg
  split
  · rfl
  · split
    · rfl
    · simp

/-! ## §2. `find_anticommuting` never looks past a commuting suffix. -/

/-- If every generator of `B` commutes with `P`, the search over `A ++ B` returns exactly the
search over `A` — including `none` when `A` has no anticommuting generator. -/
theorem find_anticommuting_append_right (A B : StabilizerState) (P : PauliString)
    (hB : ∀ g ∈ B, g.commutes P = true) :
    find_anticommuting (A ++ B) P = find_anticommuting A P := by
  unfold find_anticommuting
  induction A with
  | nil =>
      simp only [List.nil_append, List.findIdx?_nil]
      rw [List.findIdx?_eq_none_iff]
      intro g hg
      simp [hB g hg]
  | cons a as ih =>
      simp only [List.cons_append, List.findIdx?_cons, ih]

/-- Membership of the found index in `A`, in the form the map needs. -/
theorem find_anticommuting_lt (s : StabilizerState) (P : PauliString) (i : Nat)
    (h : find_anticommuting s P = some i) : i < s.length := by
  unfold find_anticommuting at h
  exact List.findIdx?_eq_some_iff_findIdx_eq.mp h |>.1

/-! ## §3. ★★ THE SUFFIX LEMMA. -/

/-- **★★ A COMMUTING SUFFIX IS INERT.**  Induction on `A`: the head is either the anticommuting
generator (in which case both sides fix it and every `B`-entry is copied by the commuting branch)
or it is copied identically on both sides. -/
theorem apply_PPM_pos_append_right (A B : StabilizerState) (P : PauliString)
    (hB : ∀ g ∈ B, g.commutes P = true) :
    apply_PPM_pos (A ++ B) P = apply_PPM_pos A P ++ B := by
  unfold apply_PPM_pos
  rw [find_anticommuting_append_right A B P hB]
  split
  · rfl
  · rename_i i hf
    have hi : i < A.length := find_anticommuting_lt A P i hf
    have hgi : A[i]? = some A[i] := List.getElem?_eq_getElem hi
    have hall : ∀ p ∈ B.zipIdx (0 + A.length),
        (match p with
         | (g, j) => if decide (j = i) = true then P
                     else if g.commutes P = true then g else g.mul A[i]) = p.1 := by
      rintro ⟨g, j⟩ hp
      have hmem : g ∈ B := List.fst_mem_of_mem_zipIdx hp
      have hge : 0 + A.length ≤ j := (List.mem_zipIdx hp).1
      have hne : ¬ (j = i) := by omega
      simp [hne, hB g hmem]
    rw [List.getElem?_append_left hi, hgi]
    dsimp only
    rw [List.zipIdx_append, List.map_append, List.map_congr_left hall]
    simp

/-- The `−1` branch, verbatim: only the inserted generator's phase differs, and the suffix
argument never touches it. -/
theorem apply_PPM_neg_append_right (A B : StabilizerState) (P : PauliString)
    (hB : ∀ g ∈ B, g.commutes P = true) :
    apply_PPM_neg (A ++ B) P = apply_PPM_neg A P ++ B := by
  unfold apply_PPM_neg
  rw [find_anticommuting_append_right A B P hB]
  split
  · rfl
  · rename_i i hf
    have hi : i < A.length := find_anticommuting_lt A P i hf
    have hgi : A[i]? = some A[i] := List.getElem?_eq_getElem hi
    have hall : ∀ p ∈ B.zipIdx (0 + A.length),
        (match p with
         | (g, j) => if decide (j = i) = true then P.neg
                     else if g.commutes P = true then g else g.mul A[i]) = p.1 := by
      rintro ⟨g, j⟩ hp
      have hmem : g ∈ B := List.fst_mem_of_mem_zipIdx hp
      have hge : 0 + A.length ≤ j := (List.mem_zipIdx hp).1
      have hne : ¬ (j = i) := by omega
      simp [hne, hB g hmem]
    rw [List.getElem?_append_left hi, hgi]
    dsimp only
    rw [List.zipIdx_append, List.map_append, List.map_congr_left hall]
    simp

/-! ## §4. The disturbance count, likewise. -/

/-- How many generators the measurement disturbs. -/
def antiCount (s : StabilizerState) (P : PauliString) : Nat :=
  s.countP (fun g => ! g.commutes P)

theorem antiCount_append_right (A B : StabilizerState) (P : PauliString)
    (hB : ∀ g ∈ B, g.commutes P = true) :
    antiCount (A ++ B) P = antiCount A P := by
  unfold antiCount
  rw [List.countP_append]
  have : B.countP (fun g => ! g.commutes P) = 0 := by
    rw [List.countP_eq_zero]
    intro g hg
    simp [hB g hg]
  omega


/-! ## §4b. ★★ THE UPDATE READS ONLY THE OPERATOR COLUMN.

`commutes` and `mul`'s letter component are both functions of `.ops` alone, so two states whose
operator columns agree stay in step under any schedule of measurements — whatever their phases.
This is what lets a phase-blind simulation square be composed. -/

theorem commutes_ops (g h P : PauliString) (hgh : g.ops = h.ops) :
    g.commutes P = h.commutes P := by
  unfold PauliString.commutes
  rw [hgh]

theorem find_anticommuting_ops : ∀ (s t : StabilizerState), s.map (·.ops) = t.map (·.ops) →
    ∀ P : PauliString, find_anticommuting s P = find_anticommuting t P
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | g :: s', h' :: t', h, P => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hh, ht⟩ := h
      show List.findIdx? _ (g :: s') = List.findIdx? _ (h' :: t')
      have hrec : List.findIdx? (fun g => !g.commutes P) s'
          = List.findIdx? (fun g => !g.commutes P) t' := find_anticommuting_ops s' t' ht P
      rw [List.findIdx?_cons, List.findIdx?_cons, commutes_ops g h' P hh, hrec]

/-- The positional map of the update depends on the operator column only. -/
theorem zipMap_ops_congr (P ga gb : PauliString) (i : Nat) (hgab : ga.ops = gb.ops) :
    ∀ (s t : StabilizerState) (m : Nat), s.map (·.ops) = t.map (·.ops) →
      ((s.zipIdx m).map (fun x =>
          match x with
          | (g, j) => if decide (j = i) then P else if g.commutes P then g else g.mul ga)).map
            (·.ops)
        = ((t.zipIdx m).map (fun x =>
          match x with
          | (g, j) => if decide (j = i) then P else if g.commutes P then g else g.mul gb)).map
            (·.ops)
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | g :: s', h' :: t', m, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hh, ht⟩ := h
      rw [List.zipIdx_cons, List.zipIdx_cons, List.map_cons, List.map_cons,
          List.map_cons, List.map_cons,
          zipMap_ops_congr P ga gb i hgab s' t' (m + 1) ht]
      refine congrArg (fun z => z :: _) ?_
      show (if decide (m = i) = true then P else if g.commutes P = true then g else g.mul ga).ops
             = (if decide (m = i) = true then P
                else if h'.commutes P = true then h' else h'.mul gb).ops
      by_cases hji : m = i
      · simp [hji]
      · rw [commutes_ops g h' P hh]
        by_cases hcm : h'.commutes P = true
        · simp [hji, hcm, hh]
        · have hcm' : h'.commutes P = false := by
            cases hx : h'.commutes P
            · rfl
            · exact absurd hx hcm
          simp only [hji, decide_false, hcm']
          show (g.mul ga).ops = (h'.mul gb).ops
          rw [FormalRV.Framework.PPMUpdate.mul_ops, FormalRV.Framework.PPMUpdate.mul_ops,
              hh, hgab]

/-- **★★ TWO STATES WITH EQUAL OPERATOR COLUMNS STAY EQUAL UNDER A MEASUREMENT.** -/
theorem apply_PPM_pos_congr_ops (s t : StabilizerState) (P : PauliString)
    (h : s.map (·.ops) = t.map (·.ops)) :
    (apply_PPM_pos s P).map (·.ops) = (apply_PPM_pos t P).map (·.ops) := by
  have hlen : s.length = t.length := by
    have := congrArg List.length h
    simpa using this
  unfold apply_PPM_pos
  rw [find_anticommuting_ops s t h P]
  cases hf : find_anticommuting t P with
  | none => exact h
  | some i =>
      have hit : i < t.length := find_anticommuting_lt t P i hf
      have his : i < s.length := by omega
      have hgs : s[i]? = some s[i] := List.getElem?_eq_getElem his
      have hgt : t[i]? = some t[i] := List.getElem?_eq_getElem hit
      have hops : s[i].ops = t[i].ops := by
        have := congrArg (fun l => l[i]?) h
        simp only [List.getElem?_map, hgs, hgt] at this
        simpa using this
      dsimp only
      rw [hgs, hgt]
      dsimp only
      exact zipMap_ops_congr P s[i] t[i] i hops s t 0 h


/-! ## §4c. ★ THE OUTCOME BRANCH IS INVISIBLE TO THE OPERATOR COLUMN.

`apply_PPM_neg` differs from `apply_PPM_pos` only in the SIGN of the inserted generator, and
`neg` does not touch `.ops`.  So a phase-blind statement proved for one branch holds for both,
and a simulation square need not be proved twice. -/

theorem apply_PPM_neg_ops (s : StabilizerState) (P : PauliString) :
    (apply_PPM_neg s P).map (·.ops) = (apply_PPM_pos s P).map (·.ops) := by
  unfold apply_PPM_neg apply_PPM_pos
  cases hf : find_anticommuting s P with
  | none => rfl
  | some i =>
      dsimp only
      cases hg : s[i]? with
      | none => rfl
      | some g_anti =>
          dsimp only
          rw [List.map_map, List.map_map]
          refine List.map_congr_left ?_
          rintro ⟨g, j⟩ _
          by_cases hji : j = i
          · simp only [Function.comp_apply, hji, decide_true, if_true]
            exact FormalRV.Framework.PPMUpdate.neg_ops P
          · simp [hji]

/-- Widths survive either branch. -/
theorem apply_PPM_ops_mem {s : StabilizerState} {P : PauliString} {g : PauliString}
    (h : g ∈ apply_PPM_neg s P) : ∃ h' ∈ apply_PPM_pos s P, h'.ops = g.ops := by
  have hm : g.ops ∈ (apply_PPM_neg s P).map (·.ops) := List.mem_map_of_mem h
  rw [apply_PPM_neg_ops] at hm
  obtain ⟨h', hh', he⟩ := List.mem_map.mp hm
  exact ⟨h', hh', he⟩

/-! ## §5. ★ NON-VACUITY: the lemma is not the identity.

A suffix lemma proved about a state where nothing ever happens would be worthless.  These two
show the update genuinely moves the prefix while the suffix is copied. -/

private def sX : PauliString := ⟨.plus, [.X, .I]⟩
private def sZ : PauliString := ⟨.plus, [.Z, .I]⟩
private def sZ2 : PauliString := ⟨.plus, [.I, .Z]⟩

/-- Measuring `Z⊗I` on `{X⊗I, I⊗Z}` replaces the first generator and copies the second — so the
suffix really is inert and the prefix really is not. -/
theorem suffix_inert_prefix_moves :
    apply_PPM_pos [sX, sZ2] sZ = [sZ, sZ2]
    ∧ apply_PPM_pos [sX] sZ = [sZ]
    ∧ antiCount [sX, sZ2] sZ = 1 := by
  refine ⟨by decide, by decide, by decide⟩

/-- ...and the hypothesis is doing work: with a suffix that does NOT commute, the conclusion
fails.  `{I⊗Z}` is replaced by `I⊗X`'s measurement, so the suffix is not copied. -/
theorem suffix_hypothesis_is_load_bearing :
    apply_PPM_pos ([sX] ++ [sZ2]) ⟨.plus, [.I, .X]⟩ ≠ apply_PPM_pos [sX] ⟨.plus, [.I, .X]⟩ ++ [sZ2] := by
  decide

/-! ## §6. THE GATE. -/

#verify_clean apply_PPM_pos_length
#verify_clean apply_PPM_neg_length
#verify_clean find_anticommuting_append_right
#verify_clean find_anticommuting_lt
#verify_clean apply_PPM_pos_append_right
#verify_clean apply_PPM_neg_append_right
#verify_clean antiCount_append_right
#verify_clean apply_PPM_neg_ops
#verify_clean apply_PPM_ops_mem
#verify_clean commutes_ops
#verify_clean find_anticommuting_ops
#verify_clean zipMap_ops_congr
#verify_clean apply_PPM_pos_congr_ops
#verify_clean suffix_inert_prefix_moves
#verify_clean suffix_hypothesis_is_load_bearing

end FormalRV.QEC.Semantics.GA
