/-
  FormalRV.Descent.MagicLedger
  ────────────────────────────
  **THE ANGLE-BLIND MAGIC LEDGER, AT THE GENERIC LAYER.**

  `Descent/PPMProgN.lean` §6 gives the PER-ANGLE ledger of the annotated IR (`countMagicN α`,
  `countMagicCCZN`) and `Resource/PPMCount.lean` gives the T-level one (`countMagicT`,
  `countMagicCCZ`, `countMagic`).  Neither has an ANGLE-BLIND total: nothing anywhere counts "how
  many one-qubit magic states does this program consume, at any angle".  The audit found that total
  — and five further generic facts about it — living inside the Shor-specific
  `Descent/FrameProgN.lean` §5.1–§5.2, put there only because the edit freeze on `PPMProgN.lean`
  left no other home:

      magicMarkS, magicMarkCount (+ magicMarkCount_append, countMagicN_le_magicMarkCount,
        magicMarkCount_eraseMarks, magicMarkCount_map, magicMarkCount_magicMarksT,
        magicMarkCount_magicMarks, magicMarkCount_lowerRotNM, magicMarkCount_lowerFlatNM),
      perRotMagic, sum_perRotMagic, countMagicN_map_le, exists_deep_of_four_le_magicDepth

  Every one of them is stated over an arbitrary `PPMProgN` / `List RotN` and mentions no Shor
  object.  This module is their home.

  ## WHAT IS HERE, AND WHAT IS NEW.

  * **§1–§2, §5, §6** are the hoist: the definitions and proofs are `FrameProgN` §5.1–§5.2's, moved
    verbatim, with `exists_deep_of_four_le_magicDepth` GENERALISED from the hard-wired `4` to every
    depth `e ≥ 1` (`exists_of_le_magicDepth`; the `4` version is now its instance).
  * **§3 is new — THE DECOMPOSITION.**  `countMagicN_le_magicMarkCount` was the only link between
    the per-angle ledger and the total, and an inequality is not a ledger.  `markAngles` makes the
    program's marker angles a LIST, and then `magicMarkCount = ∑ over the angles that occur` is an
    EQUALITY (`magicMarkCount_eq_sum_countMagicN`), with a `Finset`-cover form and a `Nodup`-list
    form (`magicMarkCount_eq_sum_list`) that a `#guard` can run.
  * **§4 is new — THE `Resource/` BRIDGE, GENERICALLY.**  `countMagicNe` splits the total at any
    angle (`magicMarkCount_split`), giving the exact criterion
    `countMagicN α p = magicMarkCount p ↔ every marker of `p` is at `α``.  Two consequences that
    were previously available only at Shor: the shared T-count is EXACT on the image of the
    embedding (`countMagicN_three_map_eq_magicMarkCount`), and it STRICTLY under-counts the moment
    one non-`⟨3⟩` marker is present (`countMagicN_three_lt_magicMarkCount_of_non_T`) — for ANY
    annotated program, with no rotation list, no lowering and no Shor in sight.
  * **§6 also adds the missing lowering-level bridge** `countMagicN_three_lowerFlatNM`
    (`PPMProgN.countMagicN_three_lowerRotNM` existed only for ONE rotation) and the fully generic
    closed form `magicMarkCount_lowered_deficit`, of which
    `FrameProgN.magicMarkCount_exactShorPPMFrameN_deficit` is an instantiation.
  * **§7 discharges the "nothing is proved twice" obligation.**  The edit freeze forbids deleting
    `FrameProgN` §5.1, so instead §7 proves the two objects are pointwise equal
    (`frame_magicMarkCount_eq`, `frame_perRotMagic_eq`) and then RE-DERIVES every hoisted
    `FrameProgN` statement — including the two Shor capstones
    `magicMarkCount_exactShorPPMFrameN_deficit` and `countMagicT_strictly_undercounts` — from this
    file's generic lemmas alone.  When the freeze lifts, `FrameProgN` §5.1–§5.2 can be deleted and
    replaced by §7's one-liners; nothing in the final state is proved twice.

  ## HONEST SCOPE.

  1. **These are STATE COUNTS, not a T-count and not a cost.**  `magicMarkCount` counts `useMagic`
     markers at every angle.  At depth `≥ 4` those are provably not T states
     (`ExactSynthesisImpossible.QFTinv_not_exactly_cliffordT`) and nothing here produces, distils or
     prices them.  No T-count and no cost may be read off this file — that is
     `DepthPrice.SynthesisPrice` / `LowerRotN.deepMagicDepths`, undischarged.
  2. **`useZero` and `useCCZ` are deliberately NOT counted.**  `useZero` is the cascade's `|0⟩` skip
     flag (not a magic state); `useCCZ` is a 3-qubit state, a different KIND of resource, and stays
     `PPMProgN.countMagicCCZN`'s business.  §8's guards pin both exclusions.
  3. **One-directional.**  Everything below prices the markers a program CARRIES.  Nothing here says
     a program implementing a given unitary must carry at least this many; that is a magic-monotone
     lower bound and is not attempted.
  4. **The `FrameProgN` import is used by §7 ONLY.**  §1–§6 mention no Shor object: every statement
     there quantifies over an arbitrary `PPMProgN`, `PPMProg` or `List RotN`.  (They do USE
     `lowerFlatN` / `lowerFlatNM` / `deepMagicCount`, which happen to live in the Shor-named
     `ExactShorPPM.lean`; those three are themselves parametric in the rotation list.)  §7 exists
     solely to tie the re-homed API back to the statements it was hoisted out of — deleting §7
     leaves §1–§6 standing and drops the `FrameProgN` import entirely.
-/
import FormalRV.Descent.PPMProgN
import FormalRV.Descent.FrameProgN
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.MagicLedger

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.LowerRotN
open FormalRV.Descent.ExactShorPPM
open FormalRV.Descent.PPMProgN
open FormalRV.Resource (countMagicT)

/-! ## §1. THE ANGLE-BLIND TOTAL.

`countMagicN α` reads ONE column of the ledger.  `magicMarkCount` reads the whole row: the number of
one-qubit magic states the program consumes, at any angle and either chirality. -/

/-- Magic markers of one statement, angle-blind. -/
def magicMarkS : PPMStmtN → Nat
  | .useMagic .. => 1
  | _            => 0

/-- **THE TOTAL ONE-QUBIT MAGIC COUNT** of an annotated program, over all angles.  `useZero` (the
cascade's `|0⟩` skip flag) is NOT magic and is not counted; `useCCZ` is a different KIND of resource
and is `PPMProgN.countMagicCCZN`'s business. -/
def magicMarkCount : PPMProgN → Nat
  | []      => 0
  | st :: p => magicMarkS st + magicMarkCount p

theorem magicMarkCount_append (p q : PPMProgN) :
    magicMarkCount (p ++ q) = magicMarkCount p + magicMarkCount q := by
  induction p with
  | nil => simp [magicMarkCount]
  | cons st t ih =>
      show magicMarkS st + magicMarkCount (t ++ q) = _
      rw [ih]
      show _ = magicMarkS st + magicMarkCount t + magicMarkCount q
      omega

/-- **THE LINK.**  Every per-depth count is part of the total, so `magicMarkCount` is the ledger the
per-depth ones decompose.  (§3 upgrades this inequality to an EQUALITY.) -/
theorem countMagicN_le_magicMarkCount (α : RAngleN) :
    ∀ (p : PPMProgN), countMagicN α p ≤ magicMarkCount p
  | []      => Nat.le_refl 0
  | st :: p => by
      show countMagicS α st + countMagicN α p ≤ magicMarkS st + magicMarkCount p
      have h := countMagicN_le_magicMarkCount α p
      have hs : countMagicS α st ≤ magicMarkS st := by
        cases st with
        | useMagic neg β q =>
            show (if β = α then 1 else 0) ≤ 1
            by_cases hb : β = α
            · rw [if_pos hb]
            · rw [if_neg hb]; omega
        | _ => exact Nat.zero_le _
      omega

/-- Erasure removes every marker, so it zeroes the total. -/
theorem magicMarkCount_eraseMarks (p : PPMProgN) : magicMarkCount (eraseMarks p) = 0 := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      by_cases h : isMark st = true
      · rw [show eraseMarks (st :: t) = eraseMarks t from by simp [eraseMarks, h]]
        exact ih
      · simp only [Bool.not_eq_true] at h
        rw [show eraseMarks (st :: t) = st :: eraseMarks t from by simp [eraseMarks, h]]
        show magicMarkS st + magicMarkCount (eraseMarks t) = 0
        rw [ih, show magicMarkS st = 0 from by cases st <;> first | rfl | simp [isMark] at h]

/-- **THE `Resource/` BRIDGE ON THE EMBEDDING.**  The old IR can only express T markers, so on the
image of `ofPPMStmt` the angle-blind total IS the shared `Resource.countMagicT`. -/
theorem magicMarkCount_map (p : PPMProg) : magicMarkCount (p.map ofPPMStmt) = countMagicT p := by
  induction p with
  | nil => rfl
  | cons s t ih =>
      show magicMarkS (ofPPMStmt s) + magicMarkCount (t.map ofPPMStmt) = _
      rw [ih]
      show _ = Resource.countMagicTS s + countMagicT t
      cases s <;> rfl

/-- **WHAT THE OLD IR CAN CARRY, AT ANY ANGLE.**  `ofPPMStmt` produces a `useMagic` only from a
`useT`, and only at `⟨3⟩`, so no embedded `PPMProg` can report more magic at any angle than its own
`Resource.countMagicT`. -/
theorem countMagicN_map_le (α : RAngleN) :
    ∀ (p : PPMProg), countMagicN α (p.map ofPPMStmt) ≤ countMagicT p
  | []     => Nat.le_refl 0
  | s :: t => by
      show countMagicS α (ofPPMStmt s) + countMagicN α (t.map ofPPMStmt)
          ≤ Resource.countMagicTS s + countMagicT t
      have ht := countMagicN_map_le α t
      have hs : countMagicS α (ofPPMStmt s) ≤ Resource.countMagicTS s := by
        cases s with
        | useT q =>
            show (if (⟨3⟩ : RAngleN) = α then 1 else 0) ≤ 1
            by_cases h : (⟨3⟩ : RAngleN) = α
            · rw [if_pos h]
            · rw [if_neg h]; omega
        | _ => exact Nat.zero_le _
      omega

/-- A magic-free program at EVERY angle: the `countMagicT = 0` instance of `countMagicN_map_le`,
the form every embedded measurement tail needs. -/
theorem countMagicN_map_eq_zero (α : RAngleN) {p : PPMProg} (h : countMagicT p = 0) :
    countMagicN α (p.map ofPPMStmt) = 0 := by
  have := countMagicN_map_le α p
  omega

/-! ## §2. THE PER-ROTATION TOTAL, AND THE ANNOTATED LOWERING'S WALK. -/

/-- **THE PER-ROTATION TOTAL.**  A depth-`e` rotation consumes `1` state at each depth `3 … e` plus,
at `e = 2`, the single `|Y⟩`: `0` at `e ≤ 1`, `1` at `e = 2`, `1` at `e = 3`, `e − 2` at `e ≥ 4`. -/
def perRotMagic (e : Nat) : Nat := (if 3 ≤ e then 1 else 0) + (e - 3) + (if e = 2 then 1 else 0)

theorem magicMarkCount_magicMarksT (neg : Bool) :
    ∀ (j q : Nat), magicMarkCount (magicMarksT neg j q) = j
  | 0,       _ => rfl
  | (j + 1), q => by
      show magicMarkS (PPMStmtN.useMagic neg ⟨j + 3⟩ q) + magicMarkCount (magicMarksT neg j (q + 1))
          = j + 1
      rw [magicMarkCount_magicMarksT neg j (q + 1)]
      show 1 + j = j + 1
      omega

theorem magicMarkCount_magicMarks (neg : Bool) (e a : Nat) :
    magicMarkCount (magicMarks neg e a) = perRotMagic e := by
  match e with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | (k + 4) =>
      show magicMarkS (PPMStmtN.useZero a) + magicMarkCount (magicMarksT neg (k + 2) (a + 1))
          = perRotMagic (k + 4)
      rw [magicMarkCount_magicMarksT neg (k + 2) (a + 1)]
      show 0 + (k + 2) = (if 3 ≤ k + 4 then 1 else 0) + (k + 4 - 3) + (if k + 4 = 2 then 1 else 0)
      rw [if_pos (by omega), if_neg (by omega)]
      omega

theorem magicMarkCount_lowerRotNM (a c : Nat) (r : RotN) :
    magicMarkCount (lowerRotNM a c r) = perRotMagic r.angle.exp := by
  show magicMarkCount (magicMarks r.neg r.angle.exp a ++ eraseMarks _) = _
  rw [magicMarkCount_append, magicMarkCount_magicMarks, magicMarkCount_eraseMarks, Nat.add_zero]

theorem magicMarkCount_lowerFlatNM (a c : Nat) :
    ∀ (rs : List RotN),
      magicMarkCount (lowerFlatNM a c rs) = (rs.map (fun r => perRotMagic r.angle.exp)).sum
  | []      => rfl
  | r :: rs => by
      show magicMarkCount (lowerRotNM a c r
          ++ lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs) = _
      rw [magicMarkCount_append, magicMarkCount_lowerRotNM,
        magicMarkCount_lowerFlatNM (a + rotAncN r) (c + rotSlotsN r) rs]
      rfl

/-- The per-rotation total, split into the three columns: the ONE T state per depth-`≥ 3` rotation
(what `Resource.countMagicT` sees), the `ExactShorPPM.deepMagicCount` states at depths `4 … e` (what
it does NOT see), and the `|Y⟩` of each depth-`2` rotation (which it also does not see). -/
theorem sum_perRotMagic :
    ∀ (rs : List RotN),
      (rs.map (fun r => perRotMagic r.angle.exp)).sum
        = rs.countP (fun r => decide (3 ≤ r.angle.exp))
          + deepMagicCount rs
          + rs.countP (fun r => decide (r.angle.exp = 2))
  | []      => rfl
  | r :: rs => by
      have ih := sum_perRotMagic rs
      simp only [List.map_cons, List.sum_cons, List.countP_cons, deepMagicCount, perRotMagic,
        decide_eq_true_eq] at ih ⊢
      split_ifs <;> omega

/-! ## §3. ★★★ NEW — THE DECOMPOSITION: the total IS the sum of the per-angle columns.

`countMagicN_le_magicMarkCount` says each column fits inside the total.  That is not a ledger: it
does not say the columns EXHAUST the total.  The list of a program's marker angles turns the
inequality into an equality. -/

/-- The angles of the magic markers of ONE statement (a singleton for `useMagic`, empty otherwise).
`useZero` and `useCCZ` name no angle, by §0.2. -/
def markAngleOf : PPMStmtN → List RAngleN
  | .useMagic _ β _ => [β]
  | _               => []

/-- **THE PROGRAM'S MARKER ANGLES**, with multiplicity and in program order. -/
def markAngles : PPMProgN → List RAngleN
  | []      => []
  | st :: p => markAngleOf st ++ markAngles p

theorem markAngles_append (p q : PPMProgN) :
    markAngles (p ++ q) = markAngles p ++ markAngles q := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      show markAngleOf st ++ markAngles (t ++ q) = (markAngleOf st ++ markAngles t) ++ markAngles q
      rw [ih, List.append_assoc]

/-- The total is the LENGTH of the angle list. -/
theorem magicMarkCount_eq_length_markAngles (p : PPMProgN) :
    magicMarkCount p = (markAngles p).length := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      show magicMarkS st + magicMarkCount t = (markAngleOf st ++ markAngles t).length
      rw [List.length_append, ih]
      have : magicMarkS st = (markAngleOf st).length := by cases st <;> rfl
      omega

/-- The per-angle column is the MULTIPLICITY of that angle in the angle list. -/
theorem countMagicN_eq_count_markAngles (α : RAngleN) (p : PPMProgN) :
    countMagicN α p = (markAngles p).count α := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      show countMagicS α st + countMagicN α t = (markAngleOf st ++ markAngles t).count α
      rw [List.count_append, ih]
      have : countMagicS α st = (markAngleOf st).count α := by
        cases st with
        | useMagic neg β q =>
            show (if β = α then 1 else 0) = ([β] : List RAngleN).count α
            by_cases hb : β = α
            · subst hb; simp
            · rw [if_neg hb]
              exact (List.count_eq_zero_of_not_mem
                (by simp only [List.mem_singleton]; exact fun h => hb h.symm)).symm
        | _ => rfl
      omega

/-- An angle that never occurs has an empty column. -/
theorem countMagicN_eq_zero_of_not_mem {α : RAngleN} {p : PPMProgN} (h : α ∉ markAngles p) :
    countMagicN α p = 0 := by
  rw [countMagicN_eq_count_markAngles]
  exact List.count_eq_zero_of_not_mem h

/-- **★★★ THE DECOMPOSITION.**  The angle-blind total is EXACTLY the sum of the per-angle columns,
taken over the angles the program actually uses.  This is what `countMagicN_le_magicMarkCount`
should have been: the per-angle ledger is a partition of the total, not merely bounded by it. -/
theorem magicMarkCount_eq_sum_countMagicN (p : PPMProgN) :
    magicMarkCount p = ∑ α ∈ (markAngles p).toFinset, countMagicN α p := by
  rw [magicMarkCount_eq_length_markAngles, ← List.sum_toFinset_count_eq_length (markAngles p)]
  exact Finset.sum_congr rfl (fun α _ => (countMagicN_eq_count_markAngles α p).symm)

/-- The decomposition over ANY finite set of angles that covers the program's markers — the form a
resource ledger with a fixed depth budget needs. -/
theorem magicMarkCount_eq_sum_over (p : PPMProgN) (s : Finset RAngleN)
    (hcov : ∀ α ∈ markAngles p, α ∈ s) :
    magicMarkCount p = ∑ α ∈ s, countMagicN α p := by
  rw [magicMarkCount_eq_sum_countMagicN]
  refine Finset.sum_subset (fun α hα => hcov α (List.mem_toFinset.mp hα)) ?_
  intro α _ hna
  exact countMagicN_eq_zero_of_not_mem (fun h => hna (List.mem_toFinset.mpr h))

/-- The decomposition as a LIST sum over a duplicate-free depth budget — the computable form, so
§8's `#guard`s run the real statement. -/
theorem magicMarkCount_eq_sum_list (p : PPMProgN) (L : List RAngleN) (hnd : L.Nodup)
    (hcov : ∀ α ∈ markAngles p, α ∈ L) :
    magicMarkCount p = (L.map (fun α => countMagicN α p)).sum := by
  rw [magicMarkCount_eq_sum_over p L.toFinset (fun α hα => List.mem_toFinset.mpr (hcov α hα))]
  exact List.sum_toFinset _ hnd

/-! ## §4. ★★★ NEW — THE SPLIT AT ONE ANGLE, AND THE `Resource/` BRIDGE, GENERICALLY.

The decomposition of §3 sums over the angles that occur.  For the T-count question the useful cut is
binary: the `⟨3⟩` column against everything else. -/

/-- Magic markers of one statement at any angle OTHER than `α`. -/
def countMagicNeS (α : RAngleN) : PPMStmtN → Nat
  | .useMagic _ β _ => if β = α then 0 else 1
  | _               => 0

/-- **THE COMPLEMENTARY COLUMN**: markers at every angle except `α`. -/
def countMagicNe (α : RAngleN) : PPMProgN → Nat
  | []      => 0
  | st :: p => countMagicNeS α st + countMagicNe α p

theorem countMagicNe_append (α : RAngleN) (p q : PPMProgN) :
    countMagicNe α (p ++ q) = countMagicNe α p + countMagicNe α q := by
  induction p with
  | nil => simp [countMagicNe]
  | cons st t ih =>
      show countMagicNeS α st + countMagicNe α (t ++ q) = _
      rw [ih]
      show _ = countMagicNeS α st + countMagicNe α t + countMagicNe α q
      omega

/-- **THE BINARY SPLIT.**  Total = the `α` column + everything else, at every angle, exactly. -/
theorem magicMarkCount_split (α : RAngleN) (p : PPMProgN) :
    magicMarkCount p = countMagicN α p + countMagicNe α p := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      show magicMarkS st + magicMarkCount t
          = (countMagicS α st + countMagicN α t) + (countMagicNeS α st + countMagicNe α t)
      rw [ih]
      have : magicMarkS st = countMagicS α st + countMagicNeS α st := by
        cases st with
        | useMagic neg β q =>
            show (1 : Nat) = (if β = α then 1 else 0) + (if β = α then 0 else 1)
            by_cases hb : β = α
            · rw [if_pos hb, if_pos hb]
            · rw [if_neg hb, if_neg hb]
        | _ => rfl
      omega

/-- A marker at an angle other than `α` makes the complementary column nonempty. -/
theorem countMagicNe_pos_of_mem {α β : RAngleN} :
    ∀ {p : PPMProgN}, β ∈ markAngles p → β ≠ α → 0 < countMagicNe α p
  | [],      h, _ => absurd h (List.not_mem_nil)
  | st :: t, h, hne => by
      show 0 < countMagicNeS α st + countMagicNe α t
      rcases List.mem_append.mp h with hst | ht
      · have hs : 0 < countMagicNeS α st := by
          cases st with
          | useMagic neg γ q =>
              have hγ : β = γ := List.mem_singleton.mp hst
              show 0 < (if γ = α then 0 else 1)
              rw [if_neg (by rw [← hγ]; exact hne)]
              omega
          | _ => simp [markAngleOf] at hst
        omega
      · have := countMagicNe_pos_of_mem ht hne
        omega

/-- If every marker sits at `α`, the complementary column is empty. -/
theorem countMagicNe_eq_zero_of_all {α : RAngleN} :
    ∀ {p : PPMProgN}, (∀ β ∈ markAngles p, β = α) → countMagicNe α p = 0
  | [],      _ => rfl
  | st :: t, h => by
      show countMagicNeS α st + countMagicNe α t = 0
      have ht : countMagicNe α t = 0 :=
        countMagicNe_eq_zero_of_all (fun β hβ => h β (List.mem_append.mpr (Or.inr hβ)))
      have hs : countMagicNeS α st = 0 := by
        cases st with
        | useMagic neg γ q =>
            have hγ : γ = α := h γ (List.mem_append.mpr (Or.inl (by simp [markAngleOf])))
            show (if γ = α then 0 else 1) = 0
            rw [if_pos hγ]
        | _ => rfl
      omega

/-- **★★★ THE EXACTNESS CRITERION.**  A single per-angle column equals the whole total **iff** every
marker the program carries sits at that angle.  Everything about when a one-angle count is an honest
total, and when it is an under-count, follows from this one `iff`. -/
theorem countMagicN_eq_magicMarkCount_iff (α : RAngleN) (p : PPMProgN) :
    countMagicN α p = magicMarkCount p ↔ ∀ β ∈ markAngles p, β = α := by
  constructor
  · intro heq β hβ
    by_contra hne
    have hpos := countMagicNe_pos_of_mem hβ hne
    have hsplit := magicMarkCount_split α p
    omega
  · intro hall
    have := countMagicNe_eq_zero_of_all hall
    have hsplit := magicMarkCount_split α p
    omega

/-- **★★★ THE STRICT UNDER-COUNT, GENERICALLY.**  One marker at an angle other than `α` and the `α`
column is STRICTLY below the program's real consumption.  No rotation list, no lowering, no Shor. -/
theorem countMagicN_lt_magicMarkCount_of_mem_ne {α β : RAngleN} {p : PPMProgN}
    (hβ : β ∈ markAngles p) (hne : β ≠ α) : countMagicN α p < magicMarkCount p := by
  have hpos := countMagicNe_pos_of_mem hβ hne
  have hsplit := magicMarkCount_split α p
  omega

/-! ### §4.1 The two `Resource/` consequences.

`PPMProgN.countMagicN_three_map` says `countMagicN ⟨3⟩` recovers `Resource.countMagicT` on the image
of the embedding.  §4's criterion says WHY that is exact there, and exactly when it stops being. -/

/-- Every marker an embedded `PPMProg` can carry sits at `⟨3⟩`: the old IR's `useT` is the only
marker-producing constructor, and `ofPPMStmt` sends it to the positive `π/8` angle. -/
theorem markAngles_map_eq_three (p : PPMProg) : ∀ β ∈ markAngles (p.map ofPPMStmt), β = ⟨3⟩ := by
  induction p with
  | nil => intro β hβ; exact absurd hβ (List.not_mem_nil)
  | cons s t ih =>
      intro β hβ
      have hβ' : β ∈ markAngleOf (ofPPMStmt s) ++ markAngles (t.map ofPPMStmt) := hβ
      rcases List.mem_append.mp hβ' with hs | ht
      · cases s with
        | useT q => exact List.mem_singleton.mp hs
        | _ => simp [markAngleOf, ofPPMStmt] at hs
      · exact ih β ht

/-- **THE T-COUNT IS EXACT EXACTLY ON THE OLD IR.**  For a program in the image of the embedding the
`⟨3⟩` column IS the angle-blind total — the shared `Resource/` API is not an approximation there. -/
theorem countMagicN_three_map_eq_magicMarkCount (p : PPMProg) :
    countMagicN (⟨3⟩ : RAngleN) (p.map ofPPMStmt) = magicMarkCount (p.map ofPPMStmt) :=
  (countMagicN_eq_magicMarkCount_iff ⟨3⟩ _).mpr (markAngles_map_eq_three p)

/-- The same fact stated against `Resource.countMagicT` itself: on the image of the embedding the
shared T-count IS the total magic consumption.  ⚠ This one is not a §4 consequence — it is §1's
`magicMarkCount_map` transposed, restated here so the exactness statement and its `Resource/` name
sit together. -/
theorem countMagicT_eq_magicMarkCount_map (p : PPMProg) :
    countMagicT p = magicMarkCount (p.map ofPPMStmt) := (magicMarkCount_map p).symm

/-- **★★★★ AND IT STOPS BEING EXACT AT THE FIRST NON-`T` MARKER.**  Any annotated program carrying a
marker at an angle other than `⟨3⟩` is STRICTLY under-counted by its own T column.  This is the
generic content of `FrameProgN.countMagicT_strictly_undercounts`, with the Shor program replaced by
"any program at all".  ⚠ The excess states are at angle `π/2^d`, `d ≠ 3`; nothing here produces or
prices them. -/
theorem countMagicN_three_lt_magicMarkCount_of_non_T {p : PPMProgN} {β : RAngleN}
    (hβ : β ∈ markAngles p) (hne : β ≠ ⟨3⟩) :
    countMagicN (⟨3⟩ : RAngleN) p < magicMarkCount p :=
  countMagicN_lt_magicMarkCount_of_mem_ne hβ hne

/-! ## §5. THE DEPTH WITNESS.

`AngleDepth.le_magicDepth_of_mem` gives one direction of "the depth is attained".  The converse —
a list whose `magicDepth` reaches `e` HAS a rotation of depth `≥ e` — was hard-wired to `e = 4`
inside `FrameProgN`. -/

/-- **THE CONVERSE OF `le_magicDepth_of_mem`**, at every positive depth: if a list's `magicDepth`
reaches `e ≥ 1`, some rotation of the list attains it. -/
theorem exists_of_le_magicDepth {rs : List RotN} {e : Nat} (he : 1 ≤ e) (h : e ≤ magicDepth rs) :
    ∃ r ∈ rs, e ≤ r.angle.exp := by
  by_contra hc
  have hle : magicDepth rs ≤ e - 1 := (magicDepth_le_iff rs (e - 1)).mpr (fun r hr => by
    by_contra hre
    exact hc ⟨r, hr, by omega⟩)
  omega

/-- A list whose `magicDepth` reaches `4` HAS a depth-`≥ 4` rotation — the `e = 4` instance. -/
theorem exists_deep_of_four_le_magicDepth {rs : List RotN} (h : 4 ≤ magicDepth rs) :
    ∃ r ∈ rs, 4 ≤ r.angle.exp :=
  exists_of_le_magicDepth (by omega) h

/-! ## §6. THE ANNOTATED LOWERING, PRICED — the generic closed forms.

`PPMProgN.countMagicN_lowerFlatNM` gives the per-depth column of `lowerFlatNM`; §2 gives its total.
What was missing generically is the reconciliation of the two with `Resource/`, and the closed form
of a lowering followed by an embedded tail — the shape EVERY compiled program in this layer has. -/

/-- The three-column form of the lowering's total (`§2` composed with `sum_perRotMagic`). -/
theorem magicMarkCount_lowerFlatNM_columns (a c : Nat) (rs : List RotN) :
    magicMarkCount (lowerFlatNM a c rs)
      = rs.countP (fun r => decide (3 ≤ r.angle.exp))
        + deepMagicCount rs
        + rs.countP (fun r => decide (r.angle.exp = 2)) := by
  rw [magicMarkCount_lowerFlatNM, sum_perRotMagic]

/-- **THE MISSING LOWERING-LEVEL `Resource/` BRIDGE.**  `PPMProgN.countMagicN_three_lowerRotNM`
reconciled the `⟨3⟩` column with `Resource.countMagicT` for ONE rotation; this is the same fact for
a whole rotation SEQUENCE, which is what every compiled program is. -/
theorem countMagicN_three_lowerFlatNM (a c : Nat) (rs : List RotN) :
    countMagicN (⟨3⟩ : RAngleN) (lowerFlatNM a c rs) = countMagicT (lowerFlatN a c rs) := by
  rw [countMagicN_lowerFlatNM, lowerFlatN_magicT]
  have hp : (fun r : RotN => decide ((r.angle.exp = 2 ∧ (3 : Nat) = 2)
        ∨ (3 ≤ r.angle.exp ∧ 3 ≤ (3 : Nat) ∧ (3 : Nat) ≤ r.angle.exp)))
      = (fun r : RotN => decide (3 ≤ r.angle.exp)) := by
    funext r
    by_cases h : 3 ≤ r.angle.exp
    · rw [decide_eq_true (by omega : (r.angle.exp = 2 ∧ (3 : Nat) = 2)
            ∨ (3 ≤ r.angle.exp ∧ 3 ≤ (3 : Nat) ∧ (3 : Nat) ≤ r.angle.exp)),
        decide_eq_true h]
    · rw [decide_eq_false (by omega : ¬ ((r.angle.exp = 2 ∧ (3 : Nat) = 2)
            ∨ (3 ≤ r.angle.exp ∧ 3 ≤ (3 : Nat) ∧ (3 : Nat) ≤ r.angle.exp))),
        decide_eq_false h]
  rw [hp]

/-- **★★★★ THE GENERIC DEFICIT, IN CLOSED FORM.**  For the universal shape "annotated lowering ++
embedded tail": the total magic consumption is the T-count of the un-annotated lowering PLUS the two
columns the T-count cannot see (`deepMagicCount`, and one `|Y⟩` per depth-`2` rotation) PLUS the
tail's own T-count.  `FrameProgN.magicMarkCount_exactShorPPMFrameN_deficit` is §7's instantiation of
this at the Shor parameters. -/
theorem magicMarkCount_lowered_deficit (a c : Nat) (rs : List RotN) (q : PPMProg) :
    magicMarkCount (lowerFlatNM a c rs ++ q.map ofPPMStmt)
      = countMagicT (lowerFlatN a c rs)
        + deepMagicCount rs
        + rs.countP (fun r => decide (r.angle.exp = 2))
        + countMagicT q := by
  rw [magicMarkCount_append, magicMarkCount_map, magicMarkCount_lowerFlatNM_columns,
    lowerFlatN_magicT]

/-- **★★★★ THE GENERIC STRICT UNDER-COUNT ON THE LOWERING.**  One depth-`≥ 4` rotation anywhere in
the list and the un-annotated program's `Resource.countMagicT` is STRICTLY below the annotated
program's real magic consumption — for every register base, every slot base, every list. -/
theorem countMagicT_lt_magicMarkCount_of_deep (a c : Nat) {rs : List RotN} {r : RotN}
    (hr : r ∈ rs) (hdeep : 4 ≤ r.angle.exp) :
    countMagicT (lowerFlatN a c rs) < magicMarkCount (lowerFlatNM a c rs) := by
  have hpos : 0 < deepMagicCount rs :=
    deepMagicCount_pos_of_mem hr (by
      show FormalRV.Descent.DepthPrice.isDeep r = true
      simp only [FormalRV.Descent.DepthPrice.isDeep, decide_eq_true_eq]
      exact hdeep)
  rw [magicMarkCount_lowerFlatNM_columns, lowerFlatN_magicT]
  omega

/-- The same, driven by the list's `magicDepth` rather than by a named rotation — §5's witness
supplies the rotation. -/
theorem countMagicT_lt_magicMarkCount_of_magicDepth (a c : Nat) {rs : List RotN}
    (h : 4 ≤ magicDepth rs) :
    countMagicT (lowerFlatN a c rs) < magicMarkCount (lowerFlatNM a c rs) := by
  obtain ⟨r, hr, hdeep⟩ := exists_deep_of_four_le_magicDepth h
  exact countMagicT_lt_magicMarkCount_of_deep a c hr hdeep

/-! ## §7. ★★ THE `FrameProgN` STATEMENTS ARE INSTANCES OF THIS API.

The edit freeze forbids deleting `FrameProgN` §5.1–§5.2, so instead: the two objects are proved
pointwise equal, and then every hoisted statement — plus the two Shor capstones that rested on them
— is RE-DERIVED here from §1–§6 alone.  Each theorem below is exactly the `FrameProgN` statement of
the same name, proved without reference to `FrameProgN`'s proof.  When the freeze lifts, deleting
`FrameProgN` §5.1–§5.2 and pasting §7's bodies in their place is a no-op on the repo's content. -/

theorem frame_magicMarkS_eq (st : PPMStmtN) :
    FrameProgN.magicMarkS st = magicMarkS st := by cases st <;> rfl

theorem frame_magicMarkCount_eq (p : PPMProgN) :
    FrameProgN.magicMarkCount p = magicMarkCount p := by
  induction p with
  | nil => rfl
  | cons st t ih =>
      show FrameProgN.magicMarkS st + FrameProgN.magicMarkCount t = magicMarkS st + magicMarkCount t
      rw [ih, frame_magicMarkS_eq]

theorem frame_perRotMagic_eq (e : Nat) : FrameProgN.perRotMagic e = perRotMagic e := rfl

/-- `FrameProgN.magicMarkCount_append`, from §1. -/
theorem frame_magicMarkCount_append (p q : PPMProgN) :
    FrameProgN.magicMarkCount (p ++ q)
      = FrameProgN.magicMarkCount p + FrameProgN.magicMarkCount q := by
  rw [frame_magicMarkCount_eq, frame_magicMarkCount_eq, frame_magicMarkCount_eq]
  exact magicMarkCount_append p q

/-- `FrameProgN.countMagicN_le_magicMarkCount`, from §1. -/
theorem frame_countMagicN_le_magicMarkCount (α : RAngleN) (p : PPMProgN) :
    countMagicN α p ≤ FrameProgN.magicMarkCount p := by
  rw [frame_magicMarkCount_eq]
  exact countMagicN_le_magicMarkCount α p

/-- `FrameProgN.magicMarkCount_eraseMarks`, from §1. -/
theorem frame_magicMarkCount_eraseMarks (p : PPMProgN) :
    FrameProgN.magicMarkCount (eraseMarks p) = 0 := by
  rw [frame_magicMarkCount_eq]; exact magicMarkCount_eraseMarks p

/-- `FrameProgN.magicMarkCount_map`, from §1. -/
theorem frame_magicMarkCount_map (p : PPMProg) :
    FrameProgN.magicMarkCount (p.map ofPPMStmt) = countMagicT p := by
  rw [frame_magicMarkCount_eq]; exact magicMarkCount_map p

/-- `FrameProgN.countMagicN_map_le`, from §1. -/
theorem frame_countMagicN_map_le (α : RAngleN) (p : PPMProg) :
    countMagicN α (p.map ofPPMStmt) ≤ countMagicT p := countMagicN_map_le α p

/-- `FrameProgN.magicMarkCount_lowerFlatNM`, from §2. -/
theorem frame_magicMarkCount_lowerFlatNM (a c : Nat) (rs : List RotN) :
    FrameProgN.magicMarkCount (lowerFlatNM a c rs)
      = (rs.map (fun r => FrameProgN.perRotMagic r.angle.exp)).sum := by
  rw [frame_magicMarkCount_eq]; exact magicMarkCount_lowerFlatNM a c rs

/-- `FrameProgN.sum_perRotMagic`, from §2. -/
theorem frame_sum_perRotMagic (rs : List RotN) :
    (rs.map (fun r => FrameProgN.perRotMagic r.angle.exp)).sum
      = rs.countP (fun r => decide (3 ≤ r.angle.exp))
        + deepMagicCount rs
        + rs.countP (fun r => decide (r.angle.exp = 2)) := sum_perRotMagic rs

/-- `FrameProgN.exists_deep_of_four_le_magicDepth`, from §5. -/
theorem frame_exists_deep_of_four_le_magicDepth {rs : List RotN} (h : 4 ≤ magicDepth rs) :
    ∃ r ∈ rs, 4 ≤ r.angle.exp := exists_deep_of_four_le_magicDepth h

/-! ### §7.1 The two Shor capstones, re-derived from the generic layer.

These are the only two places where a Shor object appears in this file.  Both are now one rewrite
away from a lemma that knows nothing about Shor — which is the point of the hoist. -/

/-- **`FrameProgN.magicMarkCount_exactShorPPMFrameN_deficit` IS AN INSTANTIATION** of the generic
`magicMarkCount_lowered_deficit`: substitute `rs := frameQpeRots …`, `q := Prims.measurePhasePPM …`
and use that a measurement sweep carries no T states. -/
theorem frame_deficit_from_generic (k bits N a ainv anc : Nat) :
    FrameProgN.magicMarkCount (FrameProgN.exactShorPPMFrameN k bits N a ainv anc)
      = countMagicT (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc)
        + deepMagicCount (FrameProgN.frameQpeRots k bits N a ainv)
        + (FrameProgN.frameQpeRots k bits N a ainv).countP
            (fun r => decide (r.angle.exp = 2)) := by
  rw [frame_magicMarkCount_eq, FrameProgN.exactShorPPMFrameN_split,
    magicMarkCount_lowered_deficit, Prims.measurePhasePPM_magicT, Nat.add_zero,
    FrameProgN.countMagicT_exactShorPPMFrame, lowerFlatN_magicT]

/-- **`FrameProgN.countMagicT_strictly_undercounts` IS AN INSTANTIATION** of the generic
`countMagicT_lt_magicMarkCount_of_deep`.  ⚠ The Shor-specific content that survives is exactly one
fact — that the frame program's rotation list is deep (`FrameProgN.four_le_magicDepth_frameQpeRots`,
`k ≥ 2`); the inequality itself is generic. -/
theorem frame_strictly_undercounts_from_generic (k bits N a ainv anc : Nat) (hk : 2 ≤ k) :
    countMagicT (FormalRV.Descent.FixedBridgeProof.exactShorPPMFrame k bits N a ainv anc)
      < FrameProgN.magicMarkCount (FrameProgN.exactShorPPMFrameN k bits N a ainv anc) := by
  have hdeep := FrameProgN.four_le_magicDepth_frameQpeRots k bits N a ainv hk
  have hgen := countMagicT_lt_magicMarkCount_of_magicDepth (FormalRV.Descent.PPMSuccessFam.famWidth
    k bits N a ainv) 0 hdeep
  rw [FrameProgN.countMagicT_exactShorPPMFrame, ← lowerFlatN_magicT]
  rw [frame_magicMarkCount_eq, FrameProgN.exactShorPPMFrameN_split, magicMarkCount_append,
    magicMarkCount_map, Prims.measurePhasePPM_magicT, Nat.add_zero]
  exact hgen

/-! ## §8. `#guard` VALIDATION — the API RUN, with negative controls.

Two synthetic objects: a hand-written `PPMProgN` with markers at four different depths plus the two
NON-magic markers (`useZero`, `useCCZ`), and the annotated lowering of a five-rotation list of mixed
depth.  Every total assertion is paired with a control that MOVES it. -/

/-- A hand-written annotated program: markers at depths `5, 3⁻, 3, 2`, plus a `useZero` flag, a
`useCCZ` and a real measurement — so the guards below also pin the two EXCLUSIONS. -/
private def demoProg : PPMProgN :=
  [PPMStmtN.useZero 0,
   PPMStmtN.useMagic false ⟨5⟩ 1,
   PPMStmtN.measure 0 [⟨0, PKind.z⟩],
   PPMStmtN.useMagic true ⟨3⟩ 2,
   PPMStmtN.useCCZ 3 4 5,
   PPMStmtN.useMagic false ⟨3⟩ 6,
   PPMStmtN.useMagic false ⟨2⟩ 7]

/-- NEGATIVE CONTROL A — the depth-`5` marker DELETED (a magic state fewer). -/
private def demoProgDropped : PPMProgN :=
  [PPMStmtN.useZero 0,
   PPMStmtN.measure 0 [⟨0, PKind.z⟩],
   PPMStmtN.useMagic true ⟨3⟩ 2,
   PPMStmtN.useCCZ 3 4 5,
   PPMStmtN.useMagic false ⟨3⟩ 6,
   PPMStmtN.useMagic false ⟨2⟩ 7]

/-- NEGATIVE CONTROL B — the depth-`5` marker RETUNED to depth `4`: the same NUMBER of magic states
at a different angle, so the total must NOT move and the per-angle columns MUST. -/
private def demoProgRetuned : PPMProgN :=
  [PPMStmtN.useZero 0,
   PPMStmtN.useMagic false ⟨4⟩ 1,
   PPMStmtN.measure 0 [⟨0, PKind.z⟩],
   PPMStmtN.useMagic true ⟨3⟩ 2,
   PPMStmtN.useCCZ 3 4 5,
   PPMStmtN.useMagic false ⟨3⟩ 6,
   PPMStmtN.useMagic false ⟨2⟩ 7]

/-- NEGATIVE CONTROL C — the depth-`5` marker DOWNGRADED to a `useZero` flag: same statement count,
same wire, but a `|0⟩` is not magic, so the total must drop by exactly one. -/
private def demoProgDowngraded : PPMProgN :=
  [PPMStmtN.useZero 0,
   PPMStmtN.useZero 1,
   PPMStmtN.measure 0 [⟨0, PKind.z⟩],
   PPMStmtN.useMagic true ⟨3⟩ 2,
   PPMStmtN.useCCZ 3 4 5,
   PPMStmtN.useMagic false ⟨3⟩ 6,
   PPMStmtN.useMagic false ⟨2⟩ 7]

private def demoBudget : List RAngleN := [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩]

-- §8.1 the total, and the two exclusions.  4 magic markers out of 7 statements.
#guard magicMarkCount demoProg == 4
#guard markAngles demoProg == [(⟨5⟩ : RAngleN), ⟨3⟩, ⟨3⟩, ⟨2⟩]
#guard magicMarkCount demoProg == (markAngles demoProg).length
-- `useZero` and `useCCZ` are NOT magic (control: they ARE present, so this is not vacuous)
#guard demoProg.length == 7
#guard magicMarkCount [PPMStmtN.useZero 0] == 0
#guard magicMarkCount [PPMStmtN.useCCZ 0 1 2] == 0
#guard countMagicCCZN demoProg == 1

-- §8.2 the per-angle columns, WITH adjacent-band controls.  Both chiralities count at ⟨3⟩.
#guard countMagicN (⟨1⟩ : RAngleN) demoProg == 0
#guard countMagicN (⟨2⟩ : RAngleN) demoProg == 1
#guard countMagicN (⟨3⟩ : RAngleN) demoProg == 2
#guard countMagicN (⟨4⟩ : RAngleN) demoProg == 0
#guard countMagicN (⟨5⟩ : RAngleN) demoProg == 1
#guard countMagicN (⟨6⟩ : RAngleN) demoProg == 0

-- §8.3 THE DECOMPOSITION (`magicMarkCount_eq_sum_list`) RUN: the columns EXHAUST the total.
#guard (demoBudget.map (fun α => countMagicN α demoProg)).sum == magicMarkCount demoProg
#guard demoBudget.Nodup
#guard (markAngles demoProg).all (fun α => demoBudget.contains α)
-- control: an INCOMPLETE budget under-reports, so the cover hypothesis is load-bearing
#guard ([(⟨2⟩ : RAngleN), ⟨3⟩].map (fun α => countMagicN α demoProg)).sum < magicMarkCount demoProg

-- §8.4 the binary split at ⟨3⟩ (`magicMarkCount_split`) and the strict under-count.
#guard countMagicNe (⟨3⟩ : RAngleN) demoProg == 2
#guard countMagicN (⟨3⟩ : RAngleN) demoProg + countMagicNe (⟨3⟩ : RAngleN) demoProg
    == magicMarkCount demoProg
#guard countMagicN (⟨3⟩ : RAngleN) demoProg < magicMarkCount demoProg
-- …and exactness on the image of the embedding: there the ⟨3⟩ column IS the total (control: the
-- program is not magic-free, so the equality is not `0 = 0`).
#guard countMagicN (⟨3⟩ : RAngleN) ([PPMStmt.useT 0, PPMStmt.useT 1].map ofPPMStmt)
    == magicMarkCount ([PPMStmt.useT 0, PPMStmt.useT 1].map ofPPMStmt)
#guard magicMarkCount ([PPMStmt.useT 0, PPMStmt.useT 1].map ofPPMStmt) == 2
#guard countMagicNe (⟨3⟩ : RAngleN) ([PPMStmt.useT 0, PPMStmt.useT 1].map ofPPMStmt) == 0

-- §8.5 ★ NEGATIVE CONTROLS — perturbing a marker MOVES the ledger.
-- A: delete a marker ⇒ the total drops.
#guard magicMarkCount demoProgDropped == 3
#guard magicMarkCount demoProgDropped != magicMarkCount demoProg
-- B: RETUNE a marker ⇒ the total is unchanged (it is angle-blind) but the columns move.
#guard magicMarkCount demoProgRetuned == magicMarkCount demoProg
#guard countMagicN (⟨5⟩ : RAngleN) demoProgRetuned != countMagicN (⟨5⟩ : RAngleN) demoProg
#guard countMagicN (⟨4⟩ : RAngleN) demoProgRetuned != countMagicN (⟨4⟩ : RAngleN) demoProg
#guard markAngles demoProgRetuned != markAngles demoProg
-- C: downgrade a magic marker to a `|0⟩` flag ⇒ same statement count, total drops by one.
#guard demoProgDowngraded.length == demoProg.length
#guard magicMarkCount demoProgDowngraded + 1 == magicMarkCount demoProg
-- and the decomposition tracks every perturbation
#guard (demoBudget.map (fun α => countMagicN α demoProgRetuned)).sum
    == magicMarkCount demoProgRetuned
#guard (demoBudget.map (fun α => countMagicN α demoProgDowngraded)).sum
    == magicMarkCount demoProgDowngraded

-- §8.6 the LOWERING closed forms, on a five-rotation list of mixed depth 5/4/3⁻/2/1.
private def demoRotsML : List RotN :=
  [(⟨false, ⟨5⟩, [⟨0, PKind.z⟩]⟩ : RotN),
   (⟨true,  ⟨4⟩, [⟨1, PKind.z⟩]⟩ : RotN),
   (⟨true,  ⟨3⟩, [⟨2, PKind.z⟩]⟩ : RotN),
   (⟨false, ⟨2⟩, [⟨0, PKind.x⟩]⟩ : RotN),
   (⟨false, ⟨1⟩, [⟨1, PKind.x⟩]⟩ : RotN)]

#guard [0, 1, 2, 3, 4, 5, 6].map perRotMagic == [0, 0, 1, 1, 2, 3, 4]
#guard magicMarkCount (lowerFlatNM 8 0 demoRotsML) == 7
#guard (demoRotsML.map (fun r => perRotMagic r.angle.exp)).sum == 7
-- the three columns of `magicMarkCount_lowerFlatNM_columns`: 3 T + 3 deep + 1 |Y⟩
#guard demoRotsML.countP (fun r => decide (3 ≤ r.angle.exp)) == 3
#guard deepMagicCount demoRotsML == 3
#guard demoRotsML.countP (fun r => decide (r.angle.exp = 2)) == 1
#guard magicMarkCount (lowerFlatNM 8 0 demoRotsML)
    == demoRotsML.countP (fun r => decide (3 ≤ r.angle.exp)) + deepMagicCount demoRotsML
        + demoRotsML.countP (fun r => decide (r.angle.exp = 2))
-- the ⟨3⟩ column IS `Resource.countMagicT` of the un-annotated lowering …
#guard countMagicN (⟨3⟩ : RAngleN) (lowerFlatNM 8 0 demoRotsML)
    == countMagicT (lowerFlatN 8 0 demoRotsML)
-- … and it STRICTLY under-counts the annotated program (control: the two are not equal)
#guard countMagicT (lowerFlatN 8 0 demoRotsML) < magicMarkCount (lowerFlatNM 8 0 demoRotsML)
#guard countMagicT (lowerFlatN 8 0 demoRotsML) != magicMarkCount (lowerFlatNM 8 0 demoRotsML)
-- the decomposition on the lowered program, over a budget wide enough to cover depth 5
#guard (demoBudget.map (fun α => countMagicN α (lowerFlatNM 8 0 demoRotsML))).sum
    == magicMarkCount (lowerFlatNM 8 0 demoRotsML)
-- control: a budget that stops at depth 4 misses the deep column
#guard ([(⟨2⟩ : RAngleN), ⟨3⟩, ⟨4⟩].map (fun α => countMagicN α (lowerFlatNM 8 0 demoRotsML))).sum
    < magicMarkCount (lowerFlatNM 8 0 demoRotsML)

/-! ## §9. Axiom-cleanliness gates. -/

#verify_clean magicMarkCount_append
#verify_clean countMagicN_le_magicMarkCount
#verify_clean magicMarkCount_eraseMarks
#verify_clean magicMarkCount_map
#verify_clean countMagicN_map_le
#verify_clean countMagicN_map_eq_zero
#verify_clean magicMarkCount_magicMarksT
#verify_clean magicMarkCount_magicMarks
#verify_clean magicMarkCount_lowerRotNM
#verify_clean magicMarkCount_lowerFlatNM
#verify_clean sum_perRotMagic
#verify_clean markAngles_append
#verify_clean magicMarkCount_eq_length_markAngles
#verify_clean countMagicN_eq_count_markAngles
#verify_clean countMagicN_eq_zero_of_not_mem
#verify_clean magicMarkCount_eq_sum_countMagicN
#verify_clean magicMarkCount_eq_sum_over
#verify_clean magicMarkCount_eq_sum_list
#verify_clean countMagicNe_append
#verify_clean magicMarkCount_split
#verify_clean countMagicNe_pos_of_mem
#verify_clean countMagicNe_eq_zero_of_all
#verify_clean countMagicN_eq_magicMarkCount_iff
#verify_clean countMagicN_lt_magicMarkCount_of_mem_ne
#verify_clean markAngles_map_eq_three
#verify_clean countMagicN_three_map_eq_magicMarkCount
#verify_clean countMagicT_eq_magicMarkCount_map
#verify_clean countMagicN_three_lt_magicMarkCount_of_non_T
#verify_clean exists_of_le_magicDepth
#verify_clean exists_deep_of_four_le_magicDepth
#verify_clean magicMarkCount_lowerFlatNM_columns
#verify_clean countMagicN_three_lowerFlatNM
#verify_clean magicMarkCount_lowered_deficit
#verify_clean countMagicT_lt_magicMarkCount_of_deep
#verify_clean countMagicT_lt_magicMarkCount_of_magicDepth
#verify_clean frame_magicMarkS_eq
#verify_clean frame_magicMarkCount_eq
#verify_clean frame_perRotMagic_eq
#verify_clean frame_magicMarkCount_append
#verify_clean frame_countMagicN_le_magicMarkCount
#verify_clean frame_magicMarkCount_eraseMarks
#verify_clean frame_magicMarkCount_map
#verify_clean frame_countMagicN_map_le
#verify_clean frame_magicMarkCount_lowerFlatNM
#verify_clean frame_sum_perRotMagic
#verify_clean frame_exists_deep_of_four_le_magicDepth
#verify_clean frame_deficit_from_generic
#verify_clean frame_strictly_undercounts_from_generic

/-! ## §10. FALSIFICATION TESTS — RUN, then deleted.  Verbatim outcomes.

Six `#guard`s were appended to §8, elaborated, and removed.  Each is the NEGATION of a guard above;
all six were rejected with `did not evaluate to `true``, which is what makes §8 evidence rather than
decoration (and confirms a failing `#guard` is a build error here, so §8's silence is a pass):

    #guard magicMarkCount demoProg == 5                                        -- ✗ (it is 4)
    #guard magicMarkCount demoProgRetuned != magicMarkCount demoProg           -- ✗ retuning an
      angle really does leave the angle-blind total fixed; §8.5's control B is not a tautology
    #guard magicMarkCount demoProgDropped == magicMarkCount demoProg           -- ✗ deleting a
      marker really does move the total; §8.5's control A bites
    #guard countMagicN ⟨4⟩ demoProg == 1                                       -- ✗ the ⟨4⟩ band is
      genuinely empty before the retune, so §8.5's adjacent-band control is a real observation
    #guard magicMarkCount [PPMStmtN.useZero 0] == 1                            -- ✗ a `|0⟩` flag is
      not magic; §8.1's exclusion is not vacuous
    #guard (demoBudget.map (fun α => countMagicN α demoProg)).sum
        == magicMarkCount demoProg + 1                                         -- ✗ the
      decomposition is tight in BOTH directions, not just `≤`
-/

end FormalRV.Descent.MagicLedger
