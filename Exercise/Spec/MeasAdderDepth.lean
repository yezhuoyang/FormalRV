/-
  Exercise.Spec.MeasAdderDepth — ★★★★★ `measAdder_R_depth` IS DISCHARGED.  MeasAdder is 5 of 10.

  `measAdder_R_depth_holds : measAdder_R_depth` — the SHIPPED obligation, all three conjuncts:
  the non-vacuity guard (§R7), the ASAP depth `12n−5`, and the operation count `14n−6` (§R9).

  ⚠ THE PRIOR RECON SAID A CHAIN INDUCTION "EXISTS NOWHERE" AND THAT WAS HALF WRONG — but the
  correction is not simply "use `stepAll_chain`".  `FormalRV.Lang.ExH.stepAll_chain`
  (`ExH_QFT.lean:1004`) is USABLE and NOT SUFFICIENT, for two measured reasons:
    1. it has NO FRAME CLAUSE — it says nothing about wires outside the op's support, and measAdder
       needs the frame in four places (the final CX cascade must not disturb the carry `3(n−1)+2`;
       the release must not disturb `3(i−1)+2`; the last forward cell must leave every operand
       strictly below the depth; `b_{i+1}` must survive the release at depth−1).  §D1 proves
       `stepAll_exact` and derives `chainStep` (= `stepAll_chain` + frame), `quietStep`,
       `quietStepLe`;
    2. **measAdder is NOT a pure chain.**  PROBED at n = 2,3,4: `14n−6` operations against `12n−5`
       depth, so `2n−1` operations run in an EXISTING layer — the `n` final-cascade CNOTs and the
       `n−1` leading CNOTs of the interior measured-reverse cells.  `quietStep` (depth unchanged,
       exact new ready) is what covers those.

  ⇒ The schedule is "chain with `2n−1` quiet steps", not a chain.  That is why the count column
  (`14n−6`) and the depth column (`12n−5`) differ by exactly `2n−1`, and it is the same `2n−1` the
  2026-08-15 handoff measured when it retracted the "finalCxCascade collapses into one layer"
  explanation.
-/
/-
  Exercise.Spec.MeasAdderDepth — `measAdder_R_depth` CONJUNCT 2:
  `circDepth env [] (elabProg env) = 12 * nOf env - 5`, ∀-parametrically under `measAdder_W`.
-/
import Exercise.Spec.MeasAdderResource
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace Exercise.Spec.MeasAdder

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Lang (elabAt)
open FormalRV.Lang.ExH (Sched stepAll schedAll circDepth opWires)
open FormalRV.Shor.Program.Layering (opSupports)
open Exercise.Programs (measAdder)

/-! ## §D1. THE SCHEDULER STEP, EXACTLY -/

/-- The global scheduler invariant: no wire is busy past the current depth. -/
def SBnd (st : Sched) : Prop := ∀ q, st.ready q ≤ st.depth

private theorem init_le_fold (g : Nat → Nat) :
    ∀ (s : List Nat) (init : Nat), init ≤ s.foldl (fun a r => max a (g r)) init := by
  intro s
  induction s with
  | nil => intro init; exact le_refl _
  | cons a t ih => intro init; exact le_trans (le_max_left init (g a)) (ih (max init (g a)))

private theorem fold_le (g : Nat → Nat) (D : Nat) :
    ∀ (s : List Nat) (init : Nat), init ≤ D → (∀ q ∈ s, g q ≤ D) →
      s.foldl (fun a r => max a (g r)) init ≤ D := by
  intro s
  induction s with
  | nil => intro init h _; exact h
  | cons a t ih =>
      intro init h hall
      exact ih (max init (g a)) (max_le h (hall a (List.mem_cons_self ..)))
        (fun q hq => hall q (List.mem_cons_of_mem _ hq))

private theorem le_fold (g : Nat → Nat) :
    ∀ (s : List Nat) (w : Nat), w ∈ s → ∀ init, g w ≤ s.foldl (fun a r => max a (g r)) init := by
  intro s
  induction s with
  | nil => intro w hw; exact absurd hw (List.not_mem_nil)
  | cons a t ih =>
      intro w hw init
      rcases List.mem_cons.mp hw with rfl | h
      · exact le_trans (le_max_right init (g w)) (init_le_fold g t (max init (g w)))
      · exact ih w h _

/-- **THE EXACT SCHEDULER STEP.**  If `M` is the exact maximum ready-time over the support, the
    operation runs at `M+1`, every wire of the support becomes free at `M+1`, and every wire
    OUTSIDE the support is untouched.  The frame clause is what the rest of this file rests on. -/
theorem stepAll_exact (st : Sched) (s : List Nat) (M : Nat)
    (hub : ∀ q ∈ s, st.ready q ≤ M) (w : Nat) (hw : w ∈ s) (hwr : st.ready w = M) :
    (stepAll st s).depth = max st.depth (M + 1)
      ∧ (∀ q ∈ s, (stepAll st s).ready q = M + 1)
      ∧ (∀ q, q ∉ s → (stepAll st s).ready q = st.ready q) := by
  have hm : s.foldl (fun a r => max a (st.ready r)) 0 = M :=
    le_antisymm (fold_le st.ready M s 0 (Nat.zero_le _) hub)
      (by rw [← hwr]; exact le_fold st.ready s w hw 0)
  refine ⟨?_, ?_, ?_⟩
  · show max st.depth (1 + s.foldl (fun a r => max a (st.ready r)) 0) = max st.depth (M + 1)
    rw [hm]; omega
  · intro q hq
    show (if s.contains q then 1 + s.foldl (fun a r => max a (st.ready r)) 0 else st.ready q)
        = M + 1
    rw [hm, if_pos (by simpa using hq)]; omega
  · intro q hq
    show (if s.contains q then 1 + s.foldl (fun a r => max a (st.ready r)) 0 else st.ready q)
        = st.ready q
    rw [if_neg (by simpa using hq)]

/-- **A CHAIN STEP** — the support holds a wire busy right up to the current depth, so the
    operation cannot share a layer with anything scheduled so far and the depth grows by one. -/
theorem chainStep (st : Sched) (s : List Nat) (w : Nat)
    (hb : SBnd st) (hw : w ∈ s) (hwr : st.ready w = st.depth) :
    (stepAll st s).depth = st.depth + 1
      ∧ SBnd (stepAll st s)
      ∧ (∀ q ∈ s, (stepAll st s).ready q = st.depth + 1)
      ∧ (∀ q, q ∉ s → (stepAll st s).ready q = st.ready q) := by
  obtain ⟨hd, he, hf⟩ := stepAll_exact st s st.depth (fun q _ => hb q) w hw hwr
  refine ⟨by rw [hd]; omega, ?_, he, hf⟩
  intro q
  by_cases h : q ∈ s
  · rw [he q h, hd]; omega
  · rw [hf q h, hd]; have := hb q; omega

/-- **A QUIET STEP** — the support's latest wire is free strictly before the current depth, so the
    operation slots into an EXISTING layer and the depth does not move. -/
theorem quietStep (st : Sched) (s : List Nat) (M : Nat) (w : Nat)
    (hb : SBnd st) (hub : ∀ q ∈ s, st.ready q ≤ M) (hw : w ∈ s) (hwr : st.ready w = M)
    (hle : M + 1 ≤ st.depth) :
    (stepAll st s).depth = st.depth
      ∧ SBnd (stepAll st s)
      ∧ (∀ q ∈ s, (stepAll st s).ready q = M + 1)
      ∧ (∀ q, q ∉ s → (stepAll st s).ready q = st.ready q) := by
  obtain ⟨hd, he, hf⟩ := stepAll_exact st s M hub w hw hwr
  refine ⟨by rw [hd]; omega, ?_, he, hf⟩
  intro q
  by_cases h : q ∈ s
  · rw [he q h, hd]; omega
  · rw [hf q h, hd]; have := hb q; omega

/-- The bound-only quiet step: enough for the final CX cascade, whose new ready-times are never
    read again. -/
theorem quietStepLe (st : Sched) (s : List Nat) (M : Nat)
    (hb : SBnd st) (hub : ∀ q ∈ s, st.ready q ≤ M) (hle : M + 1 ≤ st.depth) :
    (stepAll st s).depth = st.depth
      ∧ SBnd (stepAll st s)
      ∧ (∀ q, q ∉ s → (stepAll st s).ready q = st.ready q) := by
  have hm : s.foldl (fun a r => max a (st.ready r)) 0 ≤ M :=
    fold_le st.ready M s 0 (Nat.zero_le _) hub
  refine ⟨?_, ?_, ?_⟩
  · show max st.depth (1 + s.foldl (fun a r => max a (st.ready r)) 0) = st.depth
    omega
  · intro q
    show (if s.contains q then 1 + s.foldl (fun a r => max a (st.ready r)) 0 else st.ready q)
        ≤ max st.depth (1 + s.foldl (fun a r => max a (st.ready r)) 0)
    split
    · omega
    · have := hb q; omega
  · intro q hq
    show (if s.contains q then 1 + s.foldl (fun a r => max a (st.ready r)) 0 else st.ready q)
        = st.ready q
    rw [if_neg (by simpa using hq)]

theorem schedAll_append (st : Sched) (L1 L2 : List (List Nat)) :
    schedAll st (L1 ++ L2) = schedAll (schedAll st L1) L2 := by
  show (L1 ++ L2).foldl stepAll st = L2.foldl stepAll (L1.foldl stepAll st)
  rw [List.foldl_append]

/-! ### Small membership plumbing -/

private theorem nm1 {a b : Nat} (h1 : a ≠ b) : a ∉ [b] := by simp [h1]
private theorem nm2 {a b c : Nat} (h1 : a ≠ b) (h2 : a ≠ c) : a ∉ [b, c] := by simp [h1, h2]
private theorem nm3 {a b c d : Nat} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) : a ∉ [b, c, d] := by
  simp [h1, h2, h3]
private theorem m1 (a : Nat) (l : List Nat) : a ∈ a :: l := by simp
private theorem m2 (a b : Nat) (l : List Nat) : b ∈ a :: b :: l := by simp
private theorem m3 (a b c : Nat) (l : List Nat) : c ∈ a :: b :: c :: l := by simp

private theorem ub2 {r : Nat → Nat} {a b M : Nat} (h1 : r a ≤ M) (h2 : r b ≤ M) :
    ∀ q ∈ [a, b], r q ≤ M := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h1
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact h2
    · exact absurd hq (by simp)

/-! ## §D2. THE OPERATION SUPPORTS OF THE MEASURED ADDER, IN CLOSED FORM

Cell `i` owns three wires: the addend `3i`, the target `3i+1`, and the carry ancilla `3i+2`. -/

/-- The X-basis measured AND-uncompute release of carry `i`: `H`, `measure`, and the four cells of
    the `cif` body — every one of which carries the measured record `3i+2` as a dependency. -/
def dwRel (i : Nat) : List (List Nat) :=
  [[3*i+2], [3*i+2, 3*i+2], [3*i+1, 3*i+2], [3*i+1, 3*i, 3*i+2], [3*i+1, 3*i+2], [3*i+2, 3*i+2]]

def dwFirst : List (List Nat) := [[0, 1, 2], [2, 3], [2, 4]]

def dwInt (i : Nat) : List (List Nat) :=
  [[3*i, 3*i+1, 3*i+2], [3*(i-1)+2, 3*i+2], [3*i+2, 3*(i+1)], [3*i+2, 3*(i+1)+1]]

def dwLast (i : Nat) : List (List Nat) :=
  [[3*i, 3*i+1, 3*i+2], [3*(i-1)+2, 3*i+2]]

/-- The forward propagation loop at `m+1` trips: `gidneyFirst`, then `gidneyInterior 1 … m`. -/
def dwFwd : Nat → List (List Nat)
  | 0 => dwFirst
  | m+1 => dwFwd m ++ dwInt (m+1)

def dwCas : Nat → List (List Nat)
  | 0 => []
  | m+1 => dwCas m ++ [[3*m, 3*m+1]]

def dwMLast (i : Nat) : List (List Nat) := [[3*(i-1)+2, 3*i+2]] ++ dwRel i

def dwMInt (i : Nat) : List (List Nat) :=
  [[3*i+2, 3*(i+1)+1], [3*i+2, 3*(i+1)], [3*(i-1)+2, 3*i+2]] ++ dwRel i

def dwMFirst : List (List Nat) := [[2, 4], [2, 3]] ++ dwRel 0

/-- The measured reverse sweep's interior loop, DESCENDING: cells `j, j-1, …, j-m+1`. -/
def dwRevSeg (j : Nat) : Nat → List (List Nat)
  | 0 => []
  | m+1 => dwRevSeg j m ++ dwMInt (j - m)

/-- **THE WHOLE PROGRAM'S SUPPORT LIST AT `n = j + 2`.** -/
def dwAll (j : Nat) : List (List Nat) :=
  (dwFwd j ++ dwLast (j+1)) ++ (dwCas (j+2) ++ (dwMLast (j+1) ++ (dwRevSeg j j ++ dwMFirst)))

/-! ## §D3. THE SCHEDULE, BLOCK BY BLOCK -/

/-- **THE RELEASE IS SIX SERIAL LAYERS.**  Every one of its six operations carries the carry wire
    `3i+2` — as a qubit for the `H`/`measure`, as the classical RECORD for the four `cif` cells —
    so nothing in it can be parallelised, and the two operand wires exit one and two ticks early. -/
theorem sched_dwRel (i : Nat) (st : Sched) (hb : SBnd st) (hc : st.ready (3*i+2) = st.depth) :
    (schedAll st (dwRel i)).depth = st.depth + 6
      ∧ SBnd (schedAll st (dwRel i))
      ∧ (schedAll st (dwRel i)).ready (3*i+2) = st.depth + 6
      ∧ (schedAll st (dwRel i)).ready (3*i+1) = st.depth + 5
      ∧ (schedAll st (dwRel i)).ready (3*i) = st.depth + 4
      ∧ (∀ q, q ≠ 3*i → q ≠ 3*i+1 → q ≠ 3*i+2 →
            (schedAll st (dwRel i)).ready q = st.ready q) := by
  have hunf : schedAll st (dwRel i)
      = stepAll (stepAll (stepAll (stepAll (stepAll (stepAll st
          [3*i+2]) [3*i+2, 3*i+2]) [3*i+1, 3*i+2]) [3*i+1, 3*i, 3*i+2]) [3*i+1, 3*i+2])
          [3*i+2, 3*i+2] := rfl
  obtain ⟨d1, b1, e1, f1⟩ := chainStep st [3*i+2] (3*i+2) hb (m1 _ _) hc
  obtain ⟨d2, b2, e2, f2⟩ := chainStep _ [3*i+2, 3*i+2] (3*i+2) b1 (m1 _ _)
    (by rw [e1 (3*i+2) (m1 _ _), d1])
  obtain ⟨d3, b3, e3, f3⟩ := chainStep _ [3*i+1, 3*i+2] (3*i+2) b2 (m2 _ _ _)
    (by rw [e2 (3*i+2) (m1 _ _), d2])
  obtain ⟨d4, b4, e4, f4⟩ := chainStep _ [3*i+1, 3*i, 3*i+2] (3*i+1) b3 (m1 _ _)
    (by rw [e3 (3*i+1) (m1 _ _), d3])
  obtain ⟨d5, b5, e5, f5⟩ := chainStep _ [3*i+1, 3*i+2] (3*i+1) b4 (m1 _ _)
    (by rw [e4 (3*i+1) (m1 _ _), d4])
  obtain ⟨d6, b6, e6, f6⟩ := chainStep _ [3*i+2, 3*i+2] (3*i+2) b5 (m1 _ _)
    (by rw [e5 (3*i+2) (m2 _ _ _), d5])
  rw [hunf]
  refine ⟨by omega, b6, ?_, ?_, ?_, ?_⟩
  · rw [e6 (3*i+2) (m1 _ _)]; omega
  · rw [f6 (3*i+1) (nm2 (by omega) (by omega)), e5 (3*i+1) (m1 _ _)]; omega
  · rw [f6 (3*i) (nm2 (by omega) (by omega)), f5 (3*i) (nm2 (by omega) (by omega)),
      e4 (3*i) (m2 _ _ _)]; omega
  · intro q h0 h1 h2
    rw [f6 q (nm2 h2 h2), f5 q (nm2 h1 h2), f4 q (nm3 h1 h0 h2), f3 q (nm2 h1 h2),
      f2 q (nm2 h2 h2), f1 q (nm1 h2)]

/-- **ONE INTERIOR FORWARD CELL COSTS FOUR LAYERS.** -/
theorem sched_dwInt (i : Nat) (st : Sched) (hb : SBnd st) (hr : st.ready (3*i+1) = st.depth) :
    (schedAll st (dwInt i)).depth = st.depth + 4
      ∧ SBnd (schedAll st (dwInt i))
      ∧ (schedAll st (dwInt i)).ready (3*(i+1)+1) = st.depth + 4 := by
  have hunf : schedAll st (dwInt i)
      = stepAll (stepAll (stepAll (stepAll st
          [3*i, 3*i+1, 3*i+2]) [3*(i-1)+2, 3*i+2]) [3*i+2, 3*(i+1)]) [3*i+2, 3*(i+1)+1] := rfl
  obtain ⟨d1, b1, e1, f1⟩ := chainStep st [3*i, 3*i+1, 3*i+2] (3*i+1) hb (m2 _ _ _) hr
  obtain ⟨d2, b2, e2, f2⟩ := chainStep _ [3*(i-1)+2, 3*i+2] (3*i+2) b1 (m2 _ _ _)
    (by rw [e1 (3*i+2) (m3 _ _ _ _), d1])
  obtain ⟨d3, b3, e3, f3⟩ := chainStep _ [3*i+2, 3*(i+1)] (3*i+2) b2 (m1 _ _)
    (by rw [e2 (3*i+2) (m2 _ _ _), d2])
  obtain ⟨d4, b4, e4, f4⟩ := chainStep _ [3*i+2, 3*(i+1)+1] (3*i+2) b3 (m1 _ _)
    (by rw [e3 (3*i+2) (m1 _ _), d3])
  rw [hunf]
  refine ⟨by omega, b4, ?_⟩
  rw [e4 (3*(i+1)+1) (m2 _ _ _)]; omega

/-- **THE LAST FORWARD CELL COSTS TWO**, and exits with EXACTLY two busy wires: the carries
    `3(i-1)+2` and `3i+2`.  The frame clause is what lets the final CX cascade slot in for free. -/
theorem sched_dwLast (i : Nat) (st : Sched) (hb : SBnd st) (hr : st.ready (3*i+1) = st.depth) :
    (schedAll st (dwLast i)).depth = st.depth + 2
      ∧ SBnd (schedAll st (dwLast i))
      ∧ (schedAll st (dwLast i)).ready (3*i+2) = st.depth + 2
      ∧ (∀ q, q ≠ 3*(i-1)+2 → q ≠ 3*i+2 →
            (schedAll st (dwLast i)).ready q ≤ st.depth + 1) := by
  have hunf : schedAll st (dwLast i)
      = stepAll (stepAll st [3*i, 3*i+1, 3*i+2]) [3*(i-1)+2, 3*i+2] := rfl
  obtain ⟨d1, b1, e1, f1⟩ := chainStep st [3*i, 3*i+1, 3*i+2] (3*i+1) hb (m2 _ _ _) hr
  obtain ⟨d2, b2, e2, f2⟩ := chainStep _ [3*(i-1)+2, 3*i+2] (3*i+2) b1 (m2 _ _ _)
    (by rw [e1 (3*i+2) (m3 _ _ _ _), d1])
  rw [hunf]
  refine ⟨by omega, b2, ?_, ?_⟩
  · rw [e2 (3*i+2) (m2 _ _ _)]; omega
  · intro q h1 h2
    rw [f2 q (nm2 h1 h2)]
    have := b1 q; omega

/-- **THE WHOLE FORWARD PROPAGATION LOOP IS ONE CHAIN**: `3 + 4m` layers at `m+1` trips, and it
    exits with the NEXT cell's target wire busy — which is why the next cell cannot overlap it. -/
theorem sched_dwFwd : ∀ m : Nat,
    (schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwFwd m)).depth = 4*m+3
      ∧ SBnd (schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwFwd m))
      ∧ (schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwFwd m)).ready (3*(m+1)+1) = 4*m+3 := by
  intro m
  induction m with
  | zero =>
      have hI0 : (⟨fun _ => 0, 0⟩ : Sched).depth = 0 := rfl
      have hunf : schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwFwd 0)
          = stepAll (stepAll (stepAll (⟨fun _ => 0, 0⟩ : Sched) [0, 1, 2]) [2, 3]) [2, 4] := rfl
      have hb0 : SBnd (⟨fun _ => 0, 0⟩ : Sched) := fun _ => Nat.le_refl 0
      obtain ⟨d1, b1, e1, f1⟩ := chainStep (⟨fun _ => 0, 0⟩ : Sched) [0, 1, 2] 0 hb0 (m1 _ _) rfl
      obtain ⟨d2, b2, e2, f2⟩ := chainStep _ [2, 3] 2 b1 (m1 _ _)
        (by rw [e1 2 (m3 _ _ _ _), d1])
      obtain ⟨d3, b3, e3, f3⟩ := chainStep _ [2, 4] 2 b2 (m1 _ _)
        (by rw [e2 2 (m1 _ _), d2])
      rw [hunf]
      refine ⟨by omega, b3, ?_⟩
      have h4 : (3*(0+1)+1 : Nat) = 4 := rfl
      rw [h4, e3 4 (m2 _ _ _)]
      omega
  | succ m ih =>
      obtain ⟨hd, hb, hr⟩ := ih
      have hunf : dwFwd (m+1) = dwFwd m ++ dwInt (m+1) := rfl
      rw [hunf, schedAll_append]
      obtain ⟨g1, g2, g3⟩ := sched_dwInt (m+1) _ hb (by rw [hr, hd])
      refine ⟨by omega, g2, ?_⟩
      rw [g3, hd]; omega

/-! ### The final CX cascade — `n` operations, ZERO layers -/

theorem sched_dwCas (st0 : Sched) (hb : SBnd st0) (B : Nat) (hBd : B + 1 ≤ st0.depth) :
    ∀ m : Nat, (∀ k, k < m → st0.ready (3*k) ≤ B ∧ st0.ready (3*k+1) ≤ B) →
      (schedAll st0 (dwCas m)).depth = st0.depth
        ∧ SBnd (schedAll st0 (dwCas m))
        ∧ (∀ q, (∀ k, k < m → q ≠ 3*k ∧ q ≠ 3*k+1) →
              (schedAll st0 (dwCas m)).ready q = st0.ready q) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨rfl, hb, fun _ _ => rfl⟩
  | succ m ih =>
      intro hall
      obtain ⟨hd, hbm, hfr⟩ := ih (fun k hk => hall k (by omega))
      have hunf : dwCas (m+1) = dwCas m ++ [[3*m, 3*m+1]] := rfl
      rw [hunf, schedAll_append]
      have hA : (schedAll st0 (dwCas m)).ready (3*m) ≤ B := by
        rw [hfr (3*m) (fun k hk => ⟨by omega, by omega⟩)]; exact (hall m (by omega)).1
      have hB : (schedAll st0 (dwCas m)).ready (3*m+1) ≤ B := by
        rw [hfr (3*m+1) (fun k hk => ⟨by omega, by omega⟩)]; exact (hall m (by omega)).2
      obtain ⟨q1, q2, q3⟩ := quietStepLe (schedAll st0 (dwCas m)) [3*m, 3*m+1] B hbm
        (ub2 hA hB) (by omega)
      have hunf2 : schedAll (schedAll st0 (dwCas m)) [[3*m, 3*m+1]]
          = stepAll (schedAll st0 (dwCas m)) [3*m, 3*m+1] := rfl
      rw [hunf2]
      refine ⟨by omega, q2, ?_⟩
      intro q hq
      rw [q3 q (nm2 (hq m (by omega)).1 (hq m (by omega)).2),
        hfr q (fun k hk => hq k (by omega))]

/-! ### The measured reverse sweep -/

/-- The entry state of a measured-reverse cell: the depth is `D+1`, the NEXT cell's target wire
    `3(i+1)+1` is busy until exactly `D`, and this cell's carry is free by `D`. -/
def SEnt (i D : Nat) (st : Sched) : Prop :=
  SBnd st ∧ st.depth = D + 1 ∧ st.ready (3*(i+1)+1) = D ∧ st.ready (3*i+2) ≤ D

theorem sched_dwMLast (i : Nat) (hi : 1 ≤ i) (st : Sched) (hb : SBnd st)
    (hr : st.ready (3*i+2) = st.depth) :
    SEnt (i-1) (st.depth + 6) (schedAll st (dwMLast i)) := by
  have hunf : schedAll st (dwMLast i)
      = schedAll (stepAll st [3*(i-1)+2, 3*i+2]) (dwRel i) := rfl
  obtain ⟨d1, b1, e1, f1⟩ := chainStep st [3*(i-1)+2, 3*i+2] (3*i+2) hb (m2 _ _ _) hr
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sched_dwRel i _ b1
    (by rw [e1 (3*i+2) (m2 _ _ _), d1])
  have hi1 : i - 1 + 1 = i := by omega
  rw [hunf]
  refine ⟨r2, by omega, ?_, ?_⟩
  · rw [hi1, r4]; omega
  · rw [r6 (3*(i-1)+2) (by omega) (by omega) (by omega), e1 (3*(i-1)+2) (m1 _ _)]; omega

theorem sched_dwMInt (i : Nat) (hi : 1 ≤ i) (D : Nat) (st : Sched) (h : SEnt i D st) :
    SEnt (i-1) (D+8) (schedAll st (dwMInt i)) := by
  obtain ⟨hb, hd, hr1, hr2⟩ := h
  have hunf : schedAll st (dwMInt i)
      = schedAll (stepAll (stepAll (stepAll st
          [3*i+2, 3*(i+1)+1]) [3*i+2, 3*(i+1)]) [3*(i-1)+2, 3*i+2]) (dwRel i) := rfl
  obtain ⟨d1, b1, e1, f1⟩ := quietStep st [3*i+2, 3*(i+1)+1] D (3*(i+1)+1) hb
    (ub2 hr2 (le_of_eq hr1)) (m2 _ _ _) hr1 (by omega)
  obtain ⟨d2, b2, e2, f2⟩ := chainStep _ [3*i+2, 3*(i+1)] (3*i+2) b1 (m1 _ _)
    (by rw [e1 (3*i+2) (m1 _ _), d1, hd])
  obtain ⟨d3, b3, e3, f3⟩ := chainStep _ [3*(i-1)+2, 3*i+2] (3*i+2) b2 (m2 _ _ _)
    (by rw [e2 (3*i+2) (m1 _ _), d2])
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sched_dwRel i _ b3
    (by rw [e3 (3*i+2) (m2 _ _ _), d3])
  have hi1 : i - 1 + 1 = i := by omega
  rw [hunf]
  refine ⟨r2, by omega, ?_, ?_⟩
  · rw [hi1, r4]; omega
  · rw [r6 (3*(i-1)+2) (by omega) (by omega) (by omega), e3 (3*(i-1)+2) (m1 _ _)]; omega

theorem sched_dwMFirst (D : Nat) (st : Sched) (h : SEnt 0 D st) :
    (schedAll st dwMFirst).depth = D + 8 := by
  obtain ⟨hb, hd, hr1, hr2⟩ := h
  have hr1' : st.ready 4 = D := hr1
  have hr2' : st.ready 2 ≤ D := hr2
  have hunf : schedAll st dwMFirst
      = schedAll (stepAll (stepAll st [2, 4]) [2, 3]) (dwRel 0) := rfl
  obtain ⟨d1, b1, e1, f1⟩ := quietStep st [2, 4] D 4 hb (ub2 hr2' (le_of_eq hr1')) (m2 _ _ _)
    hr1' (by omega)
  obtain ⟨d2, b2, e2, f2⟩ := chainStep _ [2, 3] 2 b1 (m1 _ _)
    (by rw [e1 2 (m1 _ _), d1, hd])
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sched_dwRel 0 _ b2
    (by rw [show (3*0+2 : Nat) = 2 from rfl, e2 2 (m1 _ _), d2])
  rw [hunf]
  omega

/-- **THE DESCENDING INTERIOR REVERSE LOOP** — `8` layers per cell, ∀ `m ≤ j`. -/
theorem sched_dwRevSeg (j : Nat) : ∀ m, m ≤ j → ∀ (D : Nat) (st : Sched), SEnt j D st →
    SEnt (j - m) (D + 8*m) (schedAll st (dwRevSeg j m)) := by
  intro m
  induction m with
  | zero => intro _ D st h; exact h
  | succ m ih =>
      intro hm D st h
      have h1 := ih (by omega) D st h
      have hunf : dwRevSeg j (m+1) = dwRevSeg j m ++ dwMInt (j - m) := rfl
      rw [hunf, schedAll_append]
      have h2 := sched_dwMInt (j - m) (by omega) (D + 8*m) _ h1
      have e1 : j - m - 1 = j - (m+1) := by omega
      have e2 : D + 8*m + 8 = D + 8*(m+1) := by ring
      rw [e1, e2] at h2
      exact h2

/-! ### The whole schedule -/

/-- **★★★★★ THE ASAP DEPTH OF THE MEASURED ADDER'S OPERATION LIST IS `12n − 5`** (`n = j+2`), at
    ABSTRACT width: `4n−3` for the forward sweep, `0` for the final CX cascade, `7` for the last
    carry's measured release, `8` per interior release, `7` for the first. -/
theorem sched_dwAll (j : Nat) :
    (schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwAll j)).depth = 12*j + 19 := by
  have hunf : schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwAll j)
      = schedAll (schedAll (schedAll (schedAll (schedAll (schedAll
          (⟨fun _ => 0, 0⟩ : Sched) (dwFwd j)) (dwLast (j+1))) (dwCas (j+2))) (dwMLast (j+1)))
          (dwRevSeg j j)) dwMFirst := by
    show schedAll (⟨fun _ => 0, 0⟩ : Sched) ((dwFwd j ++ dwLast (j+1))
        ++ (dwCas (j+2) ++ (dwMLast (j+1) ++ (dwRevSeg j j ++ dwMFirst)))) = _
    simp only [schedAll_append]
  obtain ⟨a1, a2, a3⟩ := sched_dwFwd j
  obtain ⟨c1, c2, c3, c4⟩ := sched_dwLast (j+1) _ a2 (by rw [a3, a1])
  have hdA : (schedAll (schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwFwd j)) (dwLast (j+1))).depth
      = 4*j+5 := by rw [c1, a1]
  obtain ⟨e1, e2, e3⟩ := sched_dwCas _ c2 (4*j+4) (by rw [hdA]) (j+2) (by
    intro k hk
    have u1 := c4 (3*k) (by omega) (by omega)
    have u2 := c4 (3*k+1) (by omega) (by omega)
    rw [a1] at u1 u2
    exact ⟨by omega, by omega⟩)
  have hdB : (schedAll (schedAll (schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwFwd j)) (dwLast (j+1)))
      (dwCas (j+2))).depth = 4*j+5 := by rw [e1, hdA]
  have hcarry : (schedAll (schedAll (schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwFwd j))
      (dwLast (j+1))) (dwCas (j+2))).ready (3*(j+1)+2) = 4*j+5 := by
    rw [e3 (3*(j+1)+2) (fun k _ => ⟨by omega, by omega⟩), c3, a1]
  have hC := sched_dwMLast (j+1) (by omega) _ e2 (by rw [hcarry, hdB])
  rw [hdB] at hC
  have hC' : SEnt j (4*j+11) (schedAll (schedAll (schedAll (schedAll
      (⟨fun _ => 0, 0⟩ : Sched) (dwFwd j)) (dwLast (j+1))) (dwCas (j+2))) (dwMLast (j+1))) := by
    have e : 4*j+5+6 = 4*j+11 := by omega
    rw [e] at hC
    exact hC
  have hR := sched_dwRevSeg j j (le_refl j) (4*j+11) _ hC'
  rw [Nat.sub_self] at hR
  have hF := sched_dwMFirst (4*j+11 + 8*j) _ hR
  rw [hunf, hF]
  omega

/-! ## §D4. THE SUPPORT LEDGER — the shipped walk EMITS exactly `dwAll`

The §R7/§R9 skeleton of `MeasAdderResource.lean`, refined from a LENGTH to the wire supports
themselves: one lemma per gadget, at the SAME fuel budgets, composed by the same three loop rules.

⚠ Stated as `some M` with `M.map Prod.snd = L`, never through
`supportsOf = (opSupports …).getD []`: a REFUSED walk reads as `[]` there and every claim below
would be refusal-satisfiable — the `supportsof-getd` defect class.  ⚠ Fixed at offset `0`, no
quantum controls and no classical dependencies, because that is what `circDepth` uses. -/

def SupW (env : VarEnv) (aenv : ArrEnv) (c : Circ) (L : List (List Nat)) : Prop :=
  ∃ M : List (Bool × List Nat),
    opSupports env aenv 0 [] [] c = some M ∧ M.map Prod.snd = L

theorem SupW_seq {env : VarEnv} {aenv : ArrEnv} {a b : Circ} {La Lb : List (List Nat)}
    (ha : SupW env aenv a La) (hb : SupW env aenv b Lb) :
    SupW env aenv (a ⨾ b) (La ++ Lb) := by
  obtain ⟨x, hx, hxl⟩ := ha
  obtain ⟨y, hy, hyl⟩ := hb
  refine ⟨x ++ y, ?_, ?_⟩
  · show (match opSupports env aenv 0 [] [] a, opSupports env aenv 0 [] [] b with
          | some u, some v => some (u ++ v) | _, _ => none) = _
    rw [hx, hy]
  · rw [List.map_append, hxl, hyl]

theorem SupW_skip {env : VarEnv} {aenv : ArrEnv} : SupW env aenv Circ.skip [] := ⟨[], rfl, rfl⟩

/-- ★ **`SupW` IS AN INSTANCE OF THE ONE TRAVERSAL** (`Exercise/Core/Ledger.lean`): the
    list-concatenation ledger, with `SupW_skip`/`SupW_seq` as its two facts.  Everything below
    that walks the elaborate — both loop rules and both `ite` arms — comes from there. -/
def supWLedger (env : VarEnv) (aenv : ArrEnv) : Exercise.Core.Ledger (List (List Nat)) :=
  Exercise.Core.Ledger.ofList (SupW env aenv) SupW_skip (fun ha hb => SupW_seq ha hb)

private theorem sw_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {L : List (List Nat)}
    (ha : SupW lenv aenv (elabAt genv aenv f eenv a) L) :
    SupW lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  Exercise.Core.Ledger.elab_ite_pos (Q := fun c => SupW lenv aenv c L) genv aenv f eenv a b hp ha

private theorem sw_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {L : List (List Nat)}
    (hbb : SupW lenv aenv (elabAt genv aenv f eenv b) L) :
    SupW lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  Exercise.Core.Ledger.elab_ite_neg (Q := fun c => SupW lenv aenv c L) genv aenv f eenv a b hp hbb

/-- An unrolled loop emits the concatenation of its cells' supports, at abstract trip count. -/
theorem SupW_unrollAsc (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F : Nat → List (List Nat)) (hg : ∀ k, SupW env aenv (g k) (F k))
    (G : Nat → List (List Nat)) (h0 : G 0 = []) (hs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, SupW env aenv (FormalRV.Lang.unrollAsc g m) (G m) :=
  fun m => (supWLedger env aenv).unrollAsc F G h0 hs m (fun k _ => hg k)

/-- …and the head/rest variant, for `measAdder`'s forward loop — the one loop in the suite whose
    first cell differs from the rest. -/
theorem SupW_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (L0 : List (List Nat)) (F : Nat → List (List Nat))
    (h0 : SupW env aenv (g 0) L0) (hs : ∀ k, SupW env aenv (g (k+1)) (F k))
    (G : Nat → List (List Nat)) (hG0 : G 0 = L0) (hGs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, SupW env aenv (FormalRV.Lang.unrollAsc g (m+1)) (G m) :=
  fun m => (supWLedger env aenv).unrollAsc_head_rest L0 F G hG0 hGs m h0 (fun k _ => hs k)

/-! ### The per-gadget ledger -/

theorem gidneyFirst_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    SupW lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args mp)) dwFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show SupW lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp)) dwFirst
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  exact ⟨_, rfl, rfl⟩

theorem gidneyInterior_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) :
    SupW lenv aenv (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp))
      (dwInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyInterior_defines
  show SupW lenv aenv (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp))
    (dwInt i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi]
  exact ⟨_, rfl, by simp [dwInt]; and_intros <;> rfl⟩

/-- ⚠ Same `i ≠ 0` truncation guard as `gidneyLast_elab_len` (§R9): where the guard fires the cell
    emits its incoming-carry `CX`, and `3(i-1)+2` is not truncated onto `3i+2`. -/
theorem gidneyLast_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0) :
    SupW lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyLast" [iE] mp))
      (dwLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyLast_defines
  show SupW lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyLast" [iE] mp))
    (dwLast i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi]
  refine SupW_seq (La := [[3*i, 3*i+1, 3*i+2]]) (Lb := [[3*(i-1)+2, 3*i+2]])
    ⟨_, rfl, by simp; and_intros <;> rfl⟩
    (sw_elab_ite_pos eenv lenv (f+1) _ _ _ ?_ ⟨_, rfl, by simp; and_intros <;> rfl⟩)
  show (i != 0) = true
  simp [hi0]

theorem finalCxCascade_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (nv : Nat) (hnE : nE.eval eenv aenv = nv) :
    SupW lenv aenv (elabAt genv aenv (f + 3) eenv (Circ.call "finalCxCascade" [nE] mp))
      (dwCas nv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := finalCxCascade_defines
  show SupW lenv aenv (elabAt genv aenv (f + 2 + 1) eenv (Circ.call "finalCxCascade" [nE] mp))
    (dwCas nv)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show SupW lenv aenv (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (dwCas nv)
  rw [Nat.sub_zero, hnE]
  exact SupW_unrollAsc lenv aenv (fun k => [[3*k, 3*k+1]])
    (fun k => ⟨_, rfl, by simp; and_intros <;> rfl⟩)
    dwCas rfl (fun _ => rfl) nv

/-- **★ THE X-BASIS MEASURED AND-UNCOMPUTE RELEASE EMITS `dwRel i`.**  ⚠ The four `cif` cells all
    carry the measured record `3i+2` as a classical DEPENDENCY (`Layering.opSupports`'s `cif` arm
    pushes it onto `deps`), and the `CZ` fixup is a `ctrl` over an `Rz`, so its support carries the
    accumulated control `3i` as well.  That is what makes the release a serial chain. -/
theorem release_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c : GExpr) (i : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) :
    SupW lenv aenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c c ⨾ Circ.cif c
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))) (dwRel i) := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  refine ⟨_, rfl, ?_⟩
  simp [hr, ht, hc, dwRel]; and_intros <;> rfl

theorem gidneyMeasLastRev_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) (hi0 : i ≠ 0) :
    SupW lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
      (dwMLast i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show SupW lenv aenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) (dwMLast i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 9 = f+8+1 from rfl]
  refine SupW_seq (La := [[3*(i-1)+2, 3*i+2]]) (Lb := dwRel i)
    (sw_elab_ite_pos eenv lenv (f+7) _ _ _ ?_ ⟨_, rfl, by simp; and_intros <;> rfl⟩)
    (release_elab_sw eenv lenv f _ _ _ i rfl rfl rfl)
  show (i != 0) = true
  simp [hi0]

theorem gidneyMeasInteriorRev_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i : Nat)
    (hi : iE.eval eenv aenv = i) :
    SupW lenv aenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
      (dwMInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasInteriorRev_defines
  show SupW lenv aenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
    (dwMInt i)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, show f + 11 = f+8+1+1+1 from rfl]
  exact SupW_seq (La := [[3*i+2, 3*(i+1)+1]]) ⟨_, rfl, by simp; and_intros <;> rfl⟩
    (SupW_seq (La := [[3*i+2, 3*(i+1)]]) ⟨_, rfl, by simp; and_intros <;> rfl⟩
      (SupW_seq (La := [[3*(i-1)+2, 3*i+2]]) ⟨_, rfl, by simp; and_intros <;> rfl⟩
        (release_elab_sw eenv lenv f _ _ _ i rfl rfl rfl)))

theorem gidneyMeasFirstRev_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (args : List GExpr) (mp : MapExpr) (hm : mp.isId = true) :
    SupW lenv aenv (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" args mp))
      dwMFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyMeasFirstRev_defines
  show SupW lenv aenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" args mp)) dwMFirst
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 10) eenv hfind args hm, hbody,
    show f + 10 = f+8+1+1 from rfl]
  exact SupW_seq (La := [[2, 4]]) ⟨_, rfl, rfl⟩
    (SupW_seq (La := [[2, 3]]) ⟨_, rfl, rfl⟩
      (release_elab_sw eenv lenv f _ _ _ 0 rfl rfl rfl))

theorem gidneyForwardProp_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    SupW lenv aenv (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp))
      (dwFwd j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show SupW lenv aenv
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp)) (dwFwd j)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.Lang.elab_forRange]
  show SupW lenv aenv (FormalRV.Lang.unrollAsc
      (fun k => elabAt genv aenv (f+6) (("i", (0:Nat) + k) :: eenv)
        (Circ.ite (GPred.nonzero (.var "i"))
          (Circ.call "gidneyInterior" [.var "i"] MapExpr.idM)
          (Circ.call "gidneyFirst" [] MapExpr.idM)))
      (mE.eval eenv aenv - 0)) (dwFwd j)
  rw [hmE, Nat.sub_zero]
  refine SupW_unrollAsc_head_rest lenv aenv dwFirst (fun k => dwInt (k+1)) ?_ ?_
    dwFwd rfl (fun _ => rfl) j
  · exact sw_elab_ite_neg _ lenv (f+5) _ _ _ rfl
      (gidneyFirst_elab_sw (("i", (0:Nat) + 0) :: eenv) lenv (f+1) _ _ rfl)
  · intro k
    refine sw_elab_ite_pos _ lenv (f+5) _ _ _ rfl
      (gidneyInterior_elab_sw (("i", (0:Nat) + (k+1)) :: eenv) lenv f _ _ rfl (k+1) ?_)
    show (0:Nat) + (k+1) = k+1
    omega

theorem gidneyForward_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (nE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hnE : nE.eval eenv aenv = j + 2) :
    SupW lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyForward" [nE] mp))
      (dwFwd j ++ dwLast (j+1)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForward_defines
  show SupW lenv aenv (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyForward" [nE] mp))
    (dwFwd j ++ dwLast (j+1))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
    show f + 9 = f+8+1 from rfl]
  refine SupW_seq (gidneyForwardProp_elab_sw eenv lenv f _ _ rfl j ?_)
    (gidneyLast_elab_sw eenv lenv (f+4) _ _ rfl (j+1) ?_ (by omega))
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]
    omega
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]
    omega

theorem gidneyMeasReverse_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j : Nat)
    (hnE : nE.eval eenv aenv = j + 2) :
    SupW lenv aenv (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
      (dwMLast (j+1) ++ (dwRevSeg j j ++ dwMFirst)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show SupW lenv aenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
    (dwMLast (j+1) ++ (dwRevSeg j j ++ dwMFirst))
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  have hloop :
      SupW lenv aenv
        (elabAt genv aenv (f + 13) eenv
          (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               .lit (cbE.eval eenv aenv)] MapExpr.idM))) (dwRevSeg j j) := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.Lang.elab_forRange, hnE]
    show SupW lenv aenv (FormalRV.Lang.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             .lit (cbE.eval eenv aenv)] MapExpr.idM))
        (j + 2 - 2 - 0)) (dwRevSeg j j)
    rw [show j + 2 - 2 - 0 = j from by omega]
    refine SupW_unrollAsc lenv aenv (fun k => dwMInt (j - k)) (fun k => ?_)
      (dwRevSeg j) rfl (fun _ => rfl) j
    refine gidneyMeasInteriorRev_elab_sw _ lenv f _ _ _ rfl (j - k) ?_
    show j + 2 - 2 - (0 + k) = j - k
    omega
  refine SupW_seq (gidneyMeasLastRev_elab_sw eenv lenv (f+4) _ _ _ rfl (j+1) ?_ (by omega))
    (SupW_seq hloop (gidneyMeasFirstRev_elab_sw eenv lenv (f+2) _ _ rfl))
  show nE.eval eenv aenv - 1 = j + 1
  rw [hnE]
  omega

/-- **★★★★★ THE SHIPPED SUPPORTS WALK EMITS EXACTLY `dwAll j` ON THE ELABORATE, AT ABSTRACT
    `n = j+2`** — at abstract elaboration and analysis environments. -/
theorem measAdderProg_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2) :
    SupW lenv aenv (elabAt genv aenv (f + 19) eenv measAdder) (dwAll j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  show SupW lenv aenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) (dwAll j)
  rw [FormalRV.Lang.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.var "cb"] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact SupW_seq (gidneyForward_elab_sw eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn)
    (SupW_seq (finalCxCascade_elab_sw eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn)
      (gidneyMeasReverse_elab_sw eenv lenv f (GExpr.var "n") (GExpr.var "cb") MapExpr.idM rfl
        j hn))

/-! ## §D5. `hRdepth` CONJUNCT 2, DISCHARGED — **ON THE CANONICAL DEPTH OBJECT**

⚠⚠ **THE OBJECT CHANGED HERE ON 2026-08-16, THE NUMBER DID NOT.**  Every depth number below used to
be proved directly about `FormalRV.Lang.ExH.circDepth`, which is a SECOND scheduler
(`ExH.schedAll`/`ExH.stepAll`) reading the walk through `Layering.supportsOf = (opSupports …).getD
[]`.  `FormalRV/Lang/DepthOne.lean` proves that scheduler EQUAL to `Layering`'s
(`DepthOne.schedAll_eq`) and `ExH.circDepth` equal to `(Layering.circDepth?).getD 0`
(`DepthOne.exH_circDepth_eq`), and its own docstring records which of the two is canonical:
`circDepth?` REFUSES where the walk refuses, `ExH.circDepth` reports `0`.

⇒ the depth claim is now stated ONCE, on `Layering.circDepth?`, and the `ExH.circDepth` equation the
shipped `measAdder_R_depth` names is DERIVED from it by `DepthOne.exH_circDepth_eq`.  Nothing is
re-proved: `sched_dwAll` (§D3) is transported through `DepthOne.schedAll_eq` and
`Layering.asapDepth_eq_acc`, and `measAdderProg_elab_sw` (§D4) is reused verbatim. -/

/-- The shipped walk's output at the SHIPPED fuel, in `measAdder_W`'s own vocabulary. -/
theorem measAdder_elab_opWires (env : VarEnv) (j : Nat) (hj : nOf env = j + 2) :
    opWires env [] (elabProg env) = dwAll j := by
  have h : SupW env [] (elabProg env) (dwAll j) := measAdderProg_elab_sw env env 5 j hj
  obtain ⟨M, hM, hMl⟩ := h
  show ((opSupports env [] 0 [] [] (elabProg env)).getD []).map Prod.snd = _
  rw [hM]
  exact hMl

/-- **★★ §D3's SCHEDULE, ON THE CANONICAL SCHEDULER.**  `sched_dwAll` is stated with `ExH.schedAll`;
    `Layering.asapDepth` is the canonical fold of the same list.  TRANSPORTED, not re-proved —
    `Layering.asapDepth_eq_acc` moves the recursive presentation onto the accumulator one and
    `DepthOne.schedAll_eq` identifies that accumulator with `ExH`'s. -/
theorem measAdder_asapDepth_dwAll (j : Nat) :
    FormalRV.Shor.Program.Layering.asapDepth (dwAll j) = 12 * j + 19 := by
  rw [FormalRV.Shor.Program.Layering.asapDepth_eq_acc,
    ← FormalRV.Lang.DepthOne.schedAll_eq (dwAll j) (fun _ => 0) 0]
  exact sched_dwAll j

/-- **★★★★★ THE DEPTH CLAIM, ON `Layering.circDepth?` — THE CANONICAL, REFUSING OBJECT.**

    `circDepth? env [] (elabProg env) = some (12n − 5)`.  This is STRICTLY STRONGER than the
    `ExH.circDepth` equation below: `some` cannot be produced by a refused walk, so this single
    equation carries BOTH conjunct 1 (`isSome`) and conjunct 2 of `measAdder_R_depth`.  ⚠ It is the
    only statement in the MeasAdder depth column that is not exposed to the
    `supportsOf = (opSupports …).getD []` reading. -/
theorem measAdder_R_depth_canonical (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env) :
    FormalRV.Shor.Program.Layering.circDepth? env [] (elabProg env)
      = some (12 * nOf env - 5) := by
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by have := hw.1; omega⟩
  obtain ⟨M, hM, hMl⟩ := measAdderProg_elab_sw env env 5 j hj
  have hM' : opSupports env [] 0 [] [] (elabProg env) = some M := hM
  show (opSupports env [] 0 [] [] (elabProg env)).map
      (fun sups => FormalRV.Shor.Program.Layering.asapDepth (sups.map Prod.snd)) = _
  rw [hM']
  show some (FormalRV.Shor.Program.Layering.asapDepth (M.map Prod.snd)) = _
  rw [hMl, measAdder_asapDepth_dwAll, hj]
  exact congrArg some (by omega)

/-- **★★★★★ CONJUNCT 2 OF `measAdder_R_depth`, DISCHARGED** — the ASAP depth of the elaborated
    measured adder is exactly `12n − 5`, ∀-parametrically in `dim` and `env`, at every
    `W`-admitted point.  This is EXACTLY the `hd` hypothesis of `measAdder_R_depth_of_depth`.

    ⚠ **DERIVED, NOT RE-PROVED.**  The content is `measAdder_R_depth_canonical`; the only step here
    is `DepthOne.exH_circDepth_eq`, which is what makes `ExH.circDepth` the DERIVED READING of the
    canonical depth rather than a second depth model. -/
theorem measAdder_R_depth_depth (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env) :
    circDepth env [] (elabProg env) = 12 * nOf env - 5 := by
  rw [FormalRV.Lang.DepthOne.exH_circDepth_eq, measAdder_R_depth_canonical dim env hw]
  rfl

/-- **★★ THE NON-VACUITY GUARD IS A COROLLARY OF THE CANONICAL EQUATION.**  §R7's
    `measAdder_R_depth_supports` proves conjunct 1 by a separate `isSome` induction over the
    elaborate; on the canonical route it falls out of the depth equation itself, because
    `circDepth?` is `(opSupports …).map …` and `none.map _ = none ≠ some _`.  ⚠ Two independent
    proofs of the same conjunct is not a second rail — it is the SAME `opSupports` walk read twice —
    but the canonical route is the one that cannot be stated without the guard. -/
theorem measAdder_R_depth_supports_of_canonical (dim : Nat) (env : VarEnv)
    (hw : measAdder_W dim env) :
    (opSupports env [] 0 [] [] (elabProg env)).isSome = true := by
  have h := measAdder_R_depth_canonical dim env hw
  cases hS : opSupports env [] 0 [] [] (elabProg env) with
  | none =>
      rw [FormalRV.Shor.Program.Layering.circDepth?, hS] at h
      exact absurd h (by simp)
  | some _ => rfl

-- ⚠ **ATTRIBUTABLE NEGATIVE CONTROL, MOVED 2026-08-16** — `measAdder_depth_at_width_one` /
-- `measAdder_depth_false_at_width_one` (the ASAP depth at `n = 1` is `15`, not `12·1 − 5 = 7`) are
-- LIMB 2 of the repaired `measAdder_N_false_at` and now live in `Exercise/Spec/MeasAdder.lean` §5c,
-- where they can actually FILL the record's `N_refuted` slot.

/-- ★ TYPE-LEVEL PIN: this is EXACTLY the `hd` hypothesis of `measAdder_R_depth_of_depth` (§R9),
    not a lookalike. -/
theorem hd_discharged :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      circDepth env [] (elabProg env) = 12 * nOf env - 5 :=
  measAdder_R_depth_depth

/-- **★★★★★★ `measAdderSpec`'s `hRdepth` SLOT, DISCHARGED.**  All three conjuncts are now
    theorems: the `isSome` non-vacuity guard (§R7), the ASAP depth `12n − 5` (here), and the
    operation count `14n − 6` (§R9). -/
theorem measAdder_R_depth_holds : measAdder_R_depth :=
  measAdder_R_depth_of_depth measAdder_R_depth_depth

/-- ★★ …and the record accepts it positionally: `measAdder` is 6 of 10 (5 here + the `N` line,
    discharged inside `measAdderSpec` since 2026-08-16). -/
noncomputable def measAdderSpec_fiveSlotsFilled
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
    (hRspace : measAdder_R_space)
    (hNmoves : measAdder_N_moves) :
    GadgetSpec :=
  measAdderSpec_fourSlotsFilled hS hA measAdder_R_depth_holds hRspace hNmoves

/-- ⚠ **NON-TRIVIALITY, AS A THEOREM RATHER THAN AN OBSERVATION.**  The ASAP schedule is NOT the
    trivial serialisation: `12n − 5 < 14n − 6` at every admitted width, so the depth clause is a
    real claim about the schedule and not a restatement of the operation count.  ⚠ The gap is
    exactly `2n − 1` — `n` final-cascade CNOTs plus the `n − 1` leading CNOTs of the interior
    releases — and NOTHING else in the program shares a layer. -/
theorem measAdder_depth_lt_ops (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env) :
    circDepth env [] (elabProg env) < (opWires env [] (elabProg env)).length := by
  rw [measAdder_R_depth_depth dim env hw, measAdder_R_depth_ops dim env hw]
  have := hw.1
  omega

#print axioms sched_dwAll
#print axioms measAdderProg_elab_sw
#print axioms measAdder_elab_opWires
#print axioms measAdder_asapDepth_dwAll
#print axioms measAdder_R_depth_canonical
#print axioms measAdder_R_depth_supports_of_canonical
#print axioms measAdder_R_depth_depth
#print axioms measAdder_R_depth_holds
#print axioms measAdderSpec_fiveSlotsFilled
#print axioms measAdder_depth_lt_ops

#verify_clean Exercise.Spec.MeasAdder.stepAll_exact
#verify_clean Exercise.Spec.MeasAdder.chainStep
#verify_clean Exercise.Spec.MeasAdder.quietStep
#verify_clean Exercise.Spec.MeasAdder.quietStepLe
#verify_clean Exercise.Spec.MeasAdder.sched_dwRel
#verify_clean Exercise.Spec.MeasAdder.sched_dwInt
#verify_clean Exercise.Spec.MeasAdder.sched_dwLast
#verify_clean Exercise.Spec.MeasAdder.sched_dwFwd
#verify_clean Exercise.Spec.MeasAdder.sched_dwCas
#verify_clean Exercise.Spec.MeasAdder.sched_dwMLast
#verify_clean Exercise.Spec.MeasAdder.sched_dwMInt
#verify_clean Exercise.Spec.MeasAdder.sched_dwMFirst
#verify_clean Exercise.Spec.MeasAdder.sched_dwRevSeg
#verify_clean Exercise.Spec.MeasAdder.sched_dwAll
#verify_clean Exercise.Spec.MeasAdder.SupW_seq
#verify_clean Exercise.Spec.MeasAdder.SupW_unrollAsc
#verify_clean Exercise.Spec.MeasAdder.SupW_unrollAsc_head_rest
#verify_clean Exercise.Spec.MeasAdder.gidneyFirst_elab_sw
#verify_clean Exercise.Spec.MeasAdder.gidneyInterior_elab_sw
#verify_clean Exercise.Spec.MeasAdder.gidneyLast_elab_sw
#verify_clean Exercise.Spec.MeasAdder.finalCxCascade_elab_sw
#verify_clean Exercise.Spec.MeasAdder.release_elab_sw
#verify_clean Exercise.Spec.MeasAdder.gidneyMeasLastRev_elab_sw
#verify_clean Exercise.Spec.MeasAdder.gidneyMeasInteriorRev_elab_sw
#verify_clean Exercise.Spec.MeasAdder.gidneyMeasFirstRev_elab_sw
#verify_clean Exercise.Spec.MeasAdder.gidneyForwardProp_elab_sw
#verify_clean Exercise.Spec.MeasAdder.gidneyForward_elab_sw
#verify_clean Exercise.Spec.MeasAdder.gidneyMeasReverse_elab_sw
#verify_clean Exercise.Spec.MeasAdder.measAdderProg_elab_sw
#verify_clean Exercise.Spec.MeasAdder.measAdder_elab_opWires
#verify_clean Exercise.Spec.MeasAdder.measAdder_asapDepth_dwAll
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_depth_canonical
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_depth_supports_of_canonical
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_depth_depth
#verify_clean Exercise.Spec.MeasAdder.measAdder_depth_lt_ops
#verify_clean Exercise.Spec.MeasAdder.hd_discharged
#verify_clean Exercise.Spec.MeasAdder.measAdder_R_depth_holds
#verify_clean Exercise.Spec.MeasAdder.measAdderSpec_fiveSlotsFilled


end Exercise.Spec.MeasAdder
