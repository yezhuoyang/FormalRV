/-
  FormalRV.Examples.MeasAdder.Depth — ⚠⚠ `measAdder_R_depth` IS **REFUTED**, AND DISCHARGED UP TO ONE
  SIDE CONDITION ON THE RECORD BASE.  MeasAdder is 4 of 10 through this route, not 5.

  ⚠⚠⚠ **2026-08-18 — THE HEADLINE CHANGED, AND IT IS NOT A WEAKENING.**  `GateLangLower` now
  honours `Circ.measure`'s RECORD INDEX, so each release writes slot `cb + i` instead of aliasing
  the outcome onto the carry it resets.  `Layering.opSupports` puts record slots and qubits in ONE
  index space, `measAdder_W` constrains only `n` and `dim` — never `cb` — and the ASAP depth
  MEASURABLY depends on `cb`:

      cb =   0   1   2   3   4   5           (12n−5)
    n = 2:  19  20  19  20  19  19             19
    n = 3:  31  32  31  33  31  32             31
    n = 4:  43  44  43  45  43  45             43

  ⇒ `measAdder_R_depth` as shipped (`MeasAdder.lean:535`) is FALSE — `measAdder_R_depth_old_W_is_false`
  (§D5) is the refuting term, at `n = 2, cb = 1, dim = 6`, all three inside `W`.  What IS true is
  `measAdder_R_depth_holds_sep`: all three conjuncts at every `W`-admitted point whose record base
  is SEPARATED (`measAdder_RecSep`, §D2b), which the shipped `cb = 0` is.

  ⚠ **NEITHER NUMBER MOVED.**  The depth is still `12n−5` and the operation count still `14n−6`
  (re-measured: `22, 36, 50, 64` at `n = 2…5`, and `cb`-blind).  What moved is the SIDE CONDITION.

  ⚠ THE PRIOR RECON SAID A CHAIN INDUCTION "EXISTS NOWHERE" AND THAT WAS HALF WRONG — but the
  correction is not simply "use `stepAll_chain`".  `FormalRV.QParam.ExH.stepAll_chain`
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
  FormalRV.Examples.MeasAdder.Depth — `measAdder_R_depth` CONJUNCT 2:
  `circDepth env [] (elabProg env) = 12 * nOf env - 5`, ∀-parametrically under `measAdder_W`.
-/
import FormalRV.Examples.MeasAdder.Resource
import FormalRV.Verifier.ProofGate
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Examples.MeasAdder.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (Sched stepAll schedAll circDepth opWires)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.QParamSpec.Programs (measAdder)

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

/-- The X-basis measured AND-uncompute release of carry `i` WRITING RECORD SLOT `s`: `H`,
    `measure`, and the four cells of the `cif` body — every one of the latter five carries the
    RECORD `s` (the `measure`'s second index, then the `cif`'s classical dependency).

    ⚠ **RESTATED 2026-08-18 — THE SECOND INDEX IS NOW A PARAMETER.**  It used to read
    `[[3i+2], [3i+2, 3i+2], …]`: the lowering DISCARDED `Circ.measure`'s record index, so the cell
    aliased the outcome onto the carry it was about to reset and the whole chain rode on `3i+2`.
    The lowering honours the index and the cell is `measANDNRelease r t c s` with `s = cb + i`
    (`GidneyPrograms.lean:145/249-250/258-259/264`), so ops 2…6 ride on `s` and only op 1 (`H c`)
    is about `3i+2` alone.  The OPERATION COUNT is unchanged (6); the ENTRIES changed value. -/
def dwRel (i s : Nat) : List (List Nat) :=
  [[3*i+2], [3*i+2, s], [3*i+1, s], [3*i+1, 3*i, s], [3*i+1, s], [3*i+2, s]]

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

/-- ⚠⚠★ **SLOTS ARE HANDED OUT IN TIME ORDER (2026-08-19), SO A CELL TAKES ITS SLOT.**
    These used to read `dwRel i (cb+i)`: every cell wrote `cb + <its own index>`, and since the
    reverse sweep runs cell `n-1` FIRST that made the record band DESCENDING in time.  The
    release cells now write the slot they are HANDED, so the first argument here is a SLOT, not
    a base -- which is why `dwRevSeg` below has to compute `cb+1+m` rather than pass `cb` down. -/
def dwMLast (s i : Nat) : List (List Nat) := [[3*(i-1)+2, 3*i+2]] ++ dwRel i s

def dwMInt (s i : Nat) : List (List Nat) :=
  [[3*i+2, 3*(i+1)+1], [3*i+2, 3*(i+1)], [3*(i-1)+2, 3*i+2]] ++ dwRel i s

/-- ⚠ `gidneyMeasFirstRev` writes the slot it is handed.  It runs LAST in time, so the caller
    hands it `cb + n - 1`, the TOP of the band -- where before the re-allocation it was handed
    `cb` itself.  The definition is unchanged; what changed is what callers pass. -/
def dwMFirst (s : Nat) : List (List Nat) := [[2, 4], [2, 3]] ++ dwRel 0 s

/-- The measured reverse sweep's interior loop, DESCENDING: cells `j, j-1, …, j-m+1`. -/
def dwRevSeg (cb j : Nat) : Nat → List (List Nat)
  | 0 => []
  | m+1 => dwRevSeg cb j m ++ dwMInt (cb+1+m) (j - m)

/-- **THE WHOLE PROGRAM'S SUPPORT LIST AT `n = j + 2`, RECORD BASE `cb`.** -/
def dwAll (cb j : Nat) : List (List Nat) :=
  (dwFwd j ++ dwLast (j+1))
    ++ (dwCas (j+2) ++ (dwMLast cb (j+1) ++ (dwRevSeg cb j j ++ dwMFirst (cb+j+1))))

/-! ### §D2b. THE SEPARATION THE SCHEDULE NEEDS — and it is NOT free

⚠⚠ **NEW 2026-08-18, AND IT IS A CHANGE OF CONTENT, NOT OF PRESENTATION.**  While the release
measured the carry INTO ITSELF the support list was a function of `n` alone and the ASAP depth was
too.  It is now a function of `n` AND the record base `cb`, and **the depth genuinely moves with
`cb`** — measured on the shipped `elabProg`, `ExH.circDepth`:

```
      cb =   0   1   2   3   4   5
  n = 2:    19  20  19  20  19  19      (12n−5 = 19)
  n = 3:    31  32  31  33  31  32      (12n−5 = 31)
  n = 4:    43  44  43  45  43  45      (12n−5 = 43)
```
The OPERATION COUNT over the same grid is flat — `22` at `n = 2` and `36` at `n = 3` for every
`cb ∈ {0,…,5}` — so this is a DEPTH-ONLY effect, exactly as `measAdder_R_depth_ops` (§R9, no `cb`
anywhere in its proof) already implies.

Two aliases do it, both inside cell `i` of the reverse sweep, whose record slot is `cb + i`:
* `cb + i = 3(i−1)+2` (i.e. `cb = 2i−1`) — the release then BUSIES the incoming carry `3i−1` that
  the cell has just consumed, and the next cell down can no longer start its leading `CX` in an
  existing layer;
* `cb + i = 3i+1` (i.e. `cb = 2i+1`) — the release then leaves the operand `3i+1` busy one tick
  LATE, and the next cell down's leading `CX` (which reads it) is pushed by one.

Both require `cb` ODD and `cb ≤ 2n−3` / `cb ≤ 2n−1`; `n = 3, cb = 3` hits BOTH (at `i = 2` and
`i = 1`) and costs `+2`, which is exactly the measured `33`.  ⇒ the condition below is not a
convenience hypothesis, it is the truth condition of the `12n−5` claim. -/

/-- ⚠⚠★ **RESTATED 2026-08-19, BECAUSE THE SLOT MAP CHANGED.**  This used to read

        ∀ i, 1 ≤ i → i ≤ m → cb + i ≠ 3*(i-1)+2 ∧ cb + i ≠ 3*i+1

    which named cell `i`'s slot as `cb + i`.  Slots are now handed out in TIME order, so cell
    `i` no longer owns slot `cb+i` and that formulation is about the wrong wires.  The condition
    the schedule actually needs is that the WHOLE band `[cb, cb+m+1)` clears the qubit register:
    every cell `i ≤ m` consumes `3(i-1)+2` and `3i+1`, both `< 3(m+1)`, so one inequality
    discharges every alias at once, whichever cell holds whichever slot.
    ★ It is also STRONGER than what it replaces, and that is the point: it no longer depends on
    the cell-to-slot assignment, so a future re-allocation cannot silently invalidate it. -/
def RecSep (cb m : Nat) : Prop := 3*(m+1) ≤ cb

/-- ⚠⚠ **`recSep_of_even` IS WITHDRAWN, AND IT IS NOW FALSE — NOT MERELY UNUSED.**  It said
    "an even record base is always separated, in particular `cb = 0`, the shipped configuration".
    `cb = 0` put the record band ON the data qubits; it was separated only in the narrow sense
    that the parity dodged two specific aliases, and it is refuted outright by the band
    condition above (`3*(m+1) ≤ 0` is false for every `m`).  The witness it served is gone with
    it: the program now passes `3·n` as its record base, so no even-but-low base is reachable.
    Kept as a refutation rather than deleted, because it is what the old depth guard rested on. -/
theorem recSep_of_even_is_false : ¬ (∀ cb m : Nat, cb % 2 = 0 → RecSep cb m) := by
  intro h
  have := h 0 0 rfl
  simp [RecSep] at this

/-- ★ **THE BAND ABOVE THE QUBIT REGISTER IS SEPARATED**, which after the 0-based change is
    exactly where every record band sits.  At `m = n-1` this asks for `3n ≤ cb`, and the
    program passes `cb = 3·n`, so it holds with equality and no caller has to supply it. -/
theorem recSep_of_high (cb m : Nat) (h : 3*(m+1) ≤ cb) : RecSep cb m := h

/-! ## §D3. THE SCHEDULE, BLOCK BY BLOCK -/

/-- **THE RELEASE IS SIX SERIAL LAYERS.**  Nothing in it can be parallelised: op 1 (`H c`) busies
    the carry `3i+2`, op 2 (`measure c s`) reads it and busies the RECORD `s`, and ops 3–6 all carry
    `s` as the `cif`'s classical dependency.

    ⚠ **RESTATED 2026-08-18.**  The chain used to ride on `3i+2` throughout, because the release
    measured the carry into itself.  It now rides on `3i+2` for one tick and on the record slot `s`
    thereafter — the DEPTH `+6` and the operand exit times are unchanged, but the frame clause has
    gained `q ≠ s`, which is not cosmetic: at `s = 3(i−1)+2` the release busies the incoming carry
    and the schedule of the NEXT cell down really does change (§D2b).

    ⚠ **THE TWO OPERAND CLAUSES ARE NOW GUARDED, AND THE GUARDS ARE NOT FREE.**  They used to be
    unconditional; both are FALSE at the corresponding alias.  At `s = 3i+1` op 6 re-busies the
    target and it exits at `+6`, not `+5`; at `s = 3i` ops 5 and 6 re-busy the read wire and it
    exits at `+6`, not `+4`.  The DEPTH, the `SBnd` invariant, the carry's exit time and the frame
    are unconditional — a six-step chain does not care which wire it rides on.

    ⚠ Clause 5 (`3i`) is dead weight for the schedule below (nothing reads `3i` again) and is kept
    only so that the fact is not silently dropped; hanging its guard on the depth claim would have
    excluded `cb = 0`, `i = 0`, i.e. the SHIPPED configuration. -/
theorem sched_dwRel (i s : Nat) (st : Sched) (hb : SBnd st) (hc : st.ready (3*i+2) = st.depth) :
    (schedAll st (dwRel i s)).depth = st.depth + 6
      ∧ SBnd (schedAll st (dwRel i s))
      ∧ (schedAll st (dwRel i s)).ready (3*i+2) = st.depth + 6
      ∧ (s ≠ 3*i+1 → (schedAll st (dwRel i s)).ready (3*i+1) = st.depth + 5)
      ∧ (s ≠ 3*i → (schedAll st (dwRel i s)).ready (3*i) = st.depth + 4)
      ∧ (∀ q, q ≠ 3*i → q ≠ 3*i+1 → q ≠ 3*i+2 → q ≠ s →
            (schedAll st (dwRel i s)).ready q = st.ready q) := by
  have hunf : schedAll st (dwRel i s)
      = stepAll (stepAll (stepAll (stepAll (stepAll (stepAll st
          [3*i+2]) [3*i+2, s]) [3*i+1, s]) [3*i+1, 3*i, s]) [3*i+1, s])
          [3*i+2, s] := rfl
  obtain ⟨d1, b1, e1, f1⟩ := chainStep st [3*i+2] (3*i+2) hb (m1 _ _) hc
  obtain ⟨d2, b2, e2, f2⟩ := chainStep _ [3*i+2, s] (3*i+2) b1 (m1 _ _)
    (by rw [e1 (3*i+2) (m1 _ _), d1])
  obtain ⟨d3, b3, e3, f3⟩ := chainStep _ [3*i+1, s] s b2 (m2 _ _ _)
    (by rw [e2 s (m2 _ _ _), d2])
  obtain ⟨d4, b4, e4, f4⟩ := chainStep _ [3*i+1, 3*i, s] s b3 (m3 _ _ _ _)
    (by rw [e3 s (m2 _ _ _), d3])
  obtain ⟨d5, b5, e5, f5⟩ := chainStep _ [3*i+1, s] s b4 (m2 _ _ _)
    (by rw [e4 s (m3 _ _ _ _), d4])
  obtain ⟨d6, b6, e6, f6⟩ := chainStep _ [3*i+2, s] s b5 (m2 _ _ _)
    (by rw [e5 s (m2 _ _ _), d5])
  rw [hunf]
  refine ⟨by omega, b6, ?_, ?_, ?_, ?_⟩
  · rw [e6 (3*i+2) (m1 _ _)]; omega
  · intro hs1
    rw [f6 (3*i+1) (nm2 (by omega) (fun h => hs1 h.symm)), e5 (3*i+1) (m1 _ _)]; omega
  · intro hs0
    rw [f6 (3*i) (nm2 (by omega) (fun h => hs0 h.symm)),
      f5 (3*i) (nm2 (by omega) (fun h => hs0 h.symm)), e4 (3*i) (m2 _ _ _)]
    omega
  · intro q h0 h1 h2 h3
    rw [f6 q (nm2 h2 h3), f5 q (nm2 h1 h3), f4 q (nm3 h1 h0 h3), f3 q (nm2 h1 h3),
      f2 q (nm2 h2 h3), f1 q (nm1 h2)]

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

/-- ⚠ `hs1`/`hs2` are the two aliases of §D2b, instantiated at this cell: the record slot `cb+i`
    must be neither the operand `3i+1` the next cell reads nor the incoming carry `3(i−1)+2` this
    cell has just consumed. -/
theorem sched_dwMLast (sl i : Nat) (hi : 1 ≤ i) (st : Sched) (hb : SBnd st)
    (hr : st.ready (3*i+2) = st.depth)
    (hs1 : sl ≠ 3*i+1) (hs2 : sl ≠ 3*(i-1)+2) :
    SEnt (i-1) (st.depth + 6) (schedAll st (dwMLast sl i)) := by
  have hunf : schedAll st (dwMLast sl i)
      = schedAll (stepAll st [3*(i-1)+2, 3*i+2]) (dwRel i sl) := rfl
  obtain ⟨d1, b1, e1, f1⟩ := chainStep st [3*(i-1)+2, 3*i+2] (3*i+2) hb (m2 _ _ _) hr
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sched_dwRel i sl _ b1
    (by rw [e1 (3*i+2) (m2 _ _ _), d1])
  have hi1 : i - 1 + 1 = i := by omega
  rw [hunf]
  refine ⟨r2, by omega, ?_, ?_⟩
  · rw [hi1, r4 hs1]; omega
  · rw [r6 (3*(i-1)+2) (by omega) (by omega) (by omega) (fun h => hs2 h.symm),
      e1 (3*(i-1)+2) (m1 _ _)]
    omega

theorem sched_dwMInt (sl i : Nat) (hi : 1 ≤ i) (D : Nat) (st : Sched) (h : SEnt i D st)
    (hs1 : sl ≠ 3*i+1) (hs2 : sl ≠ 3*(i-1)+2) :
    SEnt (i-1) (D+8) (schedAll st (dwMInt sl i)) := by
  obtain ⟨hb, hd, hr1, hr2⟩ := h
  have hunf : schedAll st (dwMInt sl i)
      = schedAll (stepAll (stepAll (stepAll st
          [3*i+2, 3*(i+1)+1]) [3*i+2, 3*(i+1)]) [3*(i-1)+2, 3*i+2]) (dwRel i sl) := rfl
  obtain ⟨d1, b1, e1, f1⟩ := quietStep st [3*i+2, 3*(i+1)+1] D (3*(i+1)+1) hb
    (ub2 hr2 (le_of_eq hr1)) (m2 _ _ _) hr1 (by omega)
  obtain ⟨d2, b2, e2, f2⟩ := chainStep _ [3*i+2, 3*(i+1)] (3*i+2) b1 (m1 _ _)
    (by rw [e1 (3*i+2) (m1 _ _), d1, hd])
  obtain ⟨d3, b3, e3, f3⟩ := chainStep _ [3*(i-1)+2, 3*i+2] (3*i+2) b2 (m2 _ _ _)
    (by rw [e2 (3*i+2) (m1 _ _), d2])
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sched_dwRel i sl _ b3
    (by rw [e3 (3*i+2) (m2 _ _ _), d3])
  have hi1 : i - 1 + 1 = i := by omega
  rw [hunf]
  refine ⟨r2, by omega, ?_, ?_⟩
  · rw [hi1, r4 hs1]; omega
  · rw [r6 (3*(i-1)+2) (by omega) (by omega) (by omega) (fun h => hs2 h.symm),
      e3 (3*(i-1)+2) (m1 _ _)]
    omega

/-- ⚠ The FIRST cell needs no separation hypothesis: only its DEPTH is read afterwards, and the
    depth of a six-step chain does not care which wires it rides on. -/
theorem sched_dwMFirst (cb D : Nat) (st : Sched) (h : SEnt 0 D st) :
    (schedAll st (dwMFirst cb)).depth = D + 8 := by
  obtain ⟨hb, hd, hr1, hr2⟩ := h
  have hr1' : st.ready 4 = D := hr1
  have hr2' : st.ready 2 ≤ D := hr2
  have hunf : schedAll st (dwMFirst cb)
      = schedAll (stepAll (stepAll st [2, 4]) [2, 3]) (dwRel 0 cb) := rfl
  obtain ⟨d1, b1, e1, f1⟩ := quietStep st [2, 4] D 4 hb (ub2 hr2' (le_of_eq hr1')) (m2 _ _ _)
    hr1' (by omega)
  obtain ⟨d2, b2, e2, f2⟩ := chainStep _ [2, 3] 2 b1 (m1 _ _)
    (by rw [e1 2 (m1 _ _), d1, hd])
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sched_dwRel 0 cb _ b2
    (by rw [show (3*0+2 : Nat) = 2 from rfl, e2 2 (m1 _ _), d2])
  rw [hunf]
  omega

/-- **THE DESCENDING INTERIOR REVERSE LOOP** — `8` layers per cell, ∀ `m ≤ j`, PROVIDED the record
    band is separated from the two wires each cell carries across (§D2b). -/
theorem sched_dwRevSeg (cb j : Nat) (hsep : RecSep cb j) :
    ∀ m, m ≤ j → ∀ (D : Nat) (st : Sched), SEnt j D st →
      SEnt (j - m) (D + 8*m) (schedAll st (dwRevSeg cb j m)) := by
  intro m
  induction m with
  | zero => intro _ D st h; exact h
  | succ m ih =>
      intro hm D st h
      have h1 := ih (by omega) D st h
      have hunf : dwRevSeg cb j (m+1) = dwRevSeg cb j m ++ dwMInt (cb+1+m) (j - m) := rfl
      rw [hunf, schedAll_append]
      -- ★ trip `m` releases cell `j-m` into slot `cb+1+m`; both aliases of that cell are below
      --   `3*(j+1)`, and `hsep` puts the whole band at or above it, so `omega` closes both.
      have hsep' : 3*(j+1) ≤ cb := hsep
      have h2 := sched_dwMInt (cb+1+m) (j - m) (by omega) (D + 8*m) _ h1 (by omega) (by omega)
      have e1 : j - m - 1 = j - (m+1) := by omega
      have e2 : D + 8*m + 8 = D + 8*(m+1) := by ring
      rw [e1, e2] at h2
      exact h2

/-! ### The whole schedule -/

/-- **★★★★★ THE ASAP DEPTH OF THE MEASURED ADDER'S OPERATION LIST IS `12n − 5`** (`n = j+2`), at
    ABSTRACT width: `4n−3` for the forward sweep, `0` for the final CX cascade, `7` for the last
    carry's measured release, `8` per interior release, `7` for the first. -/
theorem sched_dwAll (cb j : Nat) (hsep : RecSep cb (j+1)) :
    (schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwAll cb j)).depth = 12*j + 19 := by
  have hunf : schedAll (⟨fun _ => 0, 0⟩ : Sched) (dwAll cb j)
      = schedAll (schedAll (schedAll (schedAll (schedAll (schedAll
          (⟨fun _ => 0, 0⟩ : Sched) (dwFwd j)) (dwLast (j+1))) (dwCas (j+2))) (dwMLast cb (j+1)))
          (dwRevSeg cb j j)) (dwMFirst (cb+j+1)) := by
    show schedAll (⟨fun _ => 0, 0⟩ : Sched) ((dwFwd j ++ dwLast (j+1))
        ++ (dwCas (j+2) ++ (dwMLast cb (j+1) ++ (dwRevSeg cb j j ++ dwMFirst (cb+j+1))))) = _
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
  have hsep' : 3*(j+2) ≤ cb := hsep
  -- ★ the LAST cell is released FIRST now, into slot `cb` itself.
  have hC := sched_dwMLast cb (j+1) (by omega) _ e2 (by rw [hcarry, hdB]) (by omega) (by omega)
  rw [hdB] at hC
  have hC' : SEnt j (4*j+11) (schedAll (schedAll (schedAll (schedAll
      (⟨fun _ => 0, 0⟩ : Sched) (dwFwd j)) (dwLast (j+1))) (dwCas (j+2))) (dwMLast cb (j+1))) := by
    have e : 4*j+5+6 = 4*j+11 := by omega
    rw [e] at hC
    exact hC
  have hRS : RecSep cb j := by show 3*(j+1) ≤ cb; omega
  have hR := sched_dwRevSeg cb j hRS j (le_refl j)
    (4*j+11) _ hC'
  rw [Nat.sub_self] at hR
  -- ★ the FIRST cell is released LAST now, into the TOP of the band.
  have hF := sched_dwMFirst (cb+j+1) (4*j+11 + 8*j) _ hR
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

/-- ★ **`SupW` IS AN INSTANCE OF THE ONE TRAVERSAL** (`FormalRV/QParamSpec/Core/Ledger.lean`): the
    list-concatenation ledger, with `SupW_skip`/`SupW_seq` as its two facts.  Everything below
    that walks the elaborate — both loop rules and both `ite` arms — comes from there. -/
def supWLedger (env : VarEnv) (aenv : ArrEnv) : FormalRV.QParamSpec.Core.Ledger (List (List Nat)) :=
  FormalRV.QParamSpec.Core.Ledger.ofList (SupW env aenv) SupW_skip (fun ha hb => SupW_seq ha hb)

private theorem sw_elab_ite_pos {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = true) {L : List (List Nat)}
    (ha : SupW lenv aenv (elabAt genv aenv f eenv a) L) :
    SupW lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_pos (Q := fun c => SupW lenv aenv c L) genv aenv f eenv a b hp ha

private theorem sw_elab_ite_neg {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (p : GPred)
    (a b : Circ) (hp : p.eval eenv aenv = false) {L : List (List Nat)}
    (hbb : SupW lenv aenv (elabAt genv aenv f eenv b) L) :
    SupW lenv aenv (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) L :=
  FormalRV.QParamSpec.Core.Ledger.elab_ite_neg (Q := fun c => SupW lenv aenv c L) genv aenv f eenv a b hp hbb

/-- An unrolled loop emits the concatenation of its cells' supports, at abstract trip count. -/
theorem SupW_unrollAsc (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (F : Nat → List (List Nat)) (hg : ∀ k, SupW env aenv (g k) (F k))
    (G : Nat → List (List Nat)) (h0 : G 0 = []) (hs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, SupW env aenv (FormalRV.QParam.unrollAsc g m) (G m) :=
  fun m => (supWLedger env aenv).unrollAsc F G h0 hs m (fun k _ => hg k)

/-- …and the head/rest variant, for `measAdder`'s forward loop — the one loop in the suite whose
    first cell differs from the rest. -/
theorem SupW_unrollAsc_head_rest (env : VarEnv) (aenv : ArrEnv) {g : Nat → Circ}
    (L0 : List (List Nat)) (F : Nat → List (List Nat))
    (h0 : SupW env aenv (g 0) L0) (hs : ∀ k, SupW env aenv (g (k+1)) (F k))
    (G : Nat → List (List Nat)) (hG0 : G 0 = L0) (hGs : ∀ m, G (m+1) = G m ++ F m) :
    ∀ m, SupW env aenv (FormalRV.QParam.unrollAsc g (m+1)) (G m) :=
  fun m => (supWLedger env aenv).unrollAsc_head_rest L0 F G hG0 hGs m h0 (fun k _ => hs k)

/-! ### The per-gadget ledger -/

theorem gidneyFirst_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (args : List GExpr)
    (mp : MapExpr) (hm : mp.isId = true) :
    SupW lenv aenv (elabAt genv aenv (f + 4) eenv (Circ.call "gidneyFirst" args mp)) dwFirst := by
  obtain ⟨d, hfind, _, hbody⟩ := gidneyFirst_defines
  show SupW lenv aenv (elabAt genv aenv (f + 3 + 1) eenv (Circ.call "gidneyFirst" args mp)) dwFirst
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind args hm, hbody]
  exact ⟨_, rfl, rfl⟩

theorem gidneyInterior_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (iE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (i : Nat) (hi : iE.eval eenv aenv = i) :
    SupW lenv aenv (elabAt genv aenv (f + 5) eenv (Circ.call "gidneyInterior" [iE] mp))
      (dwInt i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyInterior_defines
  show SupW lenv aenv (elabAt genv aenv (f + 4 + 1) eenv (Circ.call "gidneyInterior" [iE] mp))
    (dwInt i)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 4) eenv hfind [iE] hm, hparams, hbody]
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 3) eenv hfind [iE] hm, hparams, hbody]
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 2) eenv hfind [nE] hm, hparams, hbody,
    show f + 2 = f+1+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show SupW lenv aenv (FormalRV.QParam.unrollAsc
      (fun k => elabAt genv aenv (f+1) (("i", (0:Nat) + k) :: eenv)
        (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                 (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1))))
      (nE.eval eenv aenv - 0)) (dwCas nv)
  rw [Nat.sub_zero, hnE]
  exact SupW_unrollAsc lenv aenv (fun k => [[3*k, 3*k+1]])
    (fun k => ⟨_, rfl, by simp; and_intros <;> rfl⟩)
    dwCas rfl (fun _ => rfl) nv

/-- **★ THE X-BASIS MEASURED AND-UNCOMPUTE RELEASE EMITS `dwRel i s`.**  ⚠ The four `cif` cells all
    carry the RECORD SLOT `s` as a classical DEPENDENCY (`Layering.opSupports`'s `cif` arm pushes it
    onto `deps`), and the `CZ` fixup is a `ctrl` over an `Rz`, so its support carries the
    accumulated control `3i` as well.  That is what makes the release a serial chain.

    ⚠ 2026-08-18 — `s` IS A FOURTH ARGUMENT NOW (`measANDNRelease r t c s`), and it is genuinely
    read: the `measure`'s second index and the `cif`'s index are `s`, not `c`.  Six entries before,
    six entries after; five of them changed VALUE. -/
theorem release_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (r t c s : GExpr)
    (i sv : Nat)
    (hr : r.eval eenv aenv = 3*i) (ht : t.eval eenv aenv = 3*i+1)
    (hc : c.eval eenv aenv = 3*i+2) (hs : s.eval eenv aenv = sv) :
    SupW lenv aenv (elabAt genv aenv (f + 8) eenv
        (Circ.H c ⨾ (Circ.measure c s ⨾ Circ.cif s
          ((Circ.X t ⨾ (Circ.ctrl r (Circ.Rz t (.lit 0)) ⨾ Circ.X t))
            ⨾ Circ.X c)))) (dwRel i sv) := by
  rw [show f + 8 = f+1+1+1+1+1+1+1+1 from rfl]
  refine ⟨_, rfl, ?_⟩
  simp [hr, ht, hc, hs, dwRel]; and_intros <;> rfl

theorem gidneyMeasLastRev_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) (hi0 : i ≠ 0) :
    SupW lenv aenv (elabAt genv aenv (f + 10) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp))
      (dwMLast cb i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasLastRev_defines
  show SupW lenv aenv
    (elabAt genv aenv (f + 9 + 1) eenv (Circ.call "gidneyMeasLastRev" [iE, cbE] mp)) (dwMLast cb i)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show f + 9 = f+8+1 from rfl]
  refine SupW_seq (La := [[3*(i-1)+2, 3*i+2]]) (Lb := dwRel i cb)
    (sw_elab_ite_pos eenv lenv (f+7) _ _ _ ?_ ⟨_, rfl, by simp; and_intros <;> rfl⟩)
    (release_elab_sw eenv lenv f _ _ _ _ i cb rfl rfl rfl rfl)
  show (i != 0) = true
  simp [hi0]

theorem gidneyMeasInteriorRev_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (i cb : Nat)
    (hi : iE.eval eenv aenv = i) (hcb : cbE.eval eenv aenv = cb) :
    SupW lenv aenv
      (elabAt genv aenv (f + 12) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
      (dwMInt cb i) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasInteriorRev_defines
  show SupW lenv aenv
    (elabAt genv aenv (f + 11 + 1) eenv (Circ.call "gidneyMeasInteriorRev" [iE, cbE] mp))
    (dwMInt cb i)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 11) eenv hfind [iE, cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hi, hcb, show f + 11 = f+8+1+1+1 from rfl]
  exact SupW_seq (La := [[3*i+2, 3*(i+1)+1]]) ⟨_, rfl, by simp; and_intros <;> rfl⟩
    (SupW_seq (La := [[3*i+2, 3*(i+1)]]) ⟨_, rfl, by simp; and_intros <;> rfl⟩
      (SupW_seq (La := [[3*(i-1)+2, 3*i+2]]) ⟨_, rfl, by simp; and_intros <;> rfl⟩
        (release_elab_sw eenv lenv f _ _ _ _ i cb rfl rfl rfl rfl)))

/-- ⚠ 2026-08-18 — this used to be stated at an ARBITRARY argument list, because `cb` was a
    parameter the body never mentioned.  The body mentions it now (`measure (lit 2) (v "cb")`), so
    the statement has to say WHICH argument is passed; a generic `args` would no longer be
    substitutable. -/
theorem gidneyMeasFirstRev_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (cb : Nat)
    (hcb : cbE.eval eenv aenv = cb) :
    SupW lenv aenv (elabAt genv aenv (f + 11) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp))
      (dwMFirst cb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasFirstRev_defines
  show SupW lenv aenv
    (elabAt genv aenv (f + 10 + 1) eenv (Circ.call "gidneyMeasFirstRev" [cbE] mp)) (dwMFirst cb)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 10) eenv hfind [cbE] hm, hparams, hbody]
  simp only [List.map_cons, List.map_nil]
  rw [hcb, show f + 10 = f+8+1+1 from rfl]
  exact SupW_seq (La := [[2, 4]]) ⟨_, rfl, rfl⟩
    (SupW_seq (La := [[2, 3]]) ⟨_, rfl, rfl⟩
      (release_elab_sw eenv lenv f _ _ _ _ 0 cb rfl rfl rfl rfl))

theorem gidneyForwardProp_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (mE : GExpr)
    (mp : MapExpr) (hm : mp.isId = true) (j : Nat) (hmE : mE.eval eenv aenv = j + 1) :
    SupW lenv aenv (elabAt genv aenv (f + 8) eenv (Circ.call "gidneyForwardProp" [mE] mp))
      (dwFwd j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyForwardProp_defines
  show SupW lenv aenv
    (elabAt genv aenv (f + 7 + 1) eenv (Circ.call "gidneyForwardProp" [mE] mp)) (dwFwd j)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 7) eenv hfind [mE] hm, hparams, hbody,
    show f + 7 = f+6+1 from rfl]
  simp only [Circ.substE, List.map_cons, List.map_nil, FormalRV.QParam.elab_forRange]
  show SupW lenv aenv (FormalRV.QParam.unrollAsc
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
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 9) eenv hfind [nE] hm, hparams, hbody,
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
    (nE cbE : GExpr) (mp : MapExpr) (hm : mp.isId = true) (j cb : Nat)
    (hnE : nE.eval eenv aenv = j + 2) (hcb : cbE.eval eenv aenv = cb) :
    SupW lenv aenv (elabAt genv aenv (f + 16) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
      (dwMLast cb (j+1) ++ (dwRevSeg cb j j ++ dwMFirst (cb+j+1))) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyMeasReverse_defines
  show SupW lenv aenv
    (elabAt genv aenv (f + 15 + 1) eenv (Circ.call "gidneyMeasReverse" [nE, cbE] mp))
    (dwMLast cb (j+1) ++ (dwRevSeg cb j j ++ dwMFirst (cb+j+1)))
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 15) eenv hfind [nE, cbE] hm, hparams, hbody,
    show f + 15 = f+14+1 from rfl]
  have hloop :
      SupW lenv aenv
        (elabAt genv aenv (f + 13) eenv
          (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2)) (.var "k"),
               GExpr.add (GExpr.add (.lit (cbE.eval eenv aenv)) (.lit 1)) (.var "k")]
              MapExpr.idM))) (dwRevSeg cb j j) := by
    rw [show f + 13 = f+12+1 from rfl, FormalRV.QParam.elab_forRange, hnE, hcb]
    show SupW lenv aenv (FormalRV.QParam.unrollAsc
        (fun k => elabAt genv aenv (f+12) (("k", (0:Nat) + k) :: eenv)
          (Circ.call "gidneyMeasInteriorRev"
            [GExpr.sub (GExpr.sub (.lit (j+2)) (.lit 2)) (.var "k"),
             GExpr.add (GExpr.add (.lit cb) (.lit 1)) (.var "k")] MapExpr.idM))
        (j + 2 - 2 - 0)) (dwRevSeg cb j j)
    rw [show j + 2 - 2 - 0 = j from by omega]
    -- ★ THE SLOT NOW VARIES WITH THE TRIP.  Trip `k` releases cell `j-k` into slot `cb+1+k`, so
    --   the walk family is indexed by BOTH, where it used to hand every trip the same `cb`.
    refine SupW_unrollAsc lenv aenv (fun k => dwMInt (cb+1+k) (j - k)) (fun k => ?_)
      (dwRevSeg cb j) rfl (fun _ => rfl) j
    refine gidneyMeasInteriorRev_elab_sw _ lenv f _ _ _ rfl (j - k) (cb+1+k) ?_ ?_
    · show j + 2 - 2 - (0 + k) = j - k
      omega
    · show cb + 1 + (0 + k) = cb + 1 + k
      omega
  refine SupW_seq (gidneyMeasLastRev_elab_sw eenv lenv (f+4) _ _ _ rfl (j+1) cb ?_ hcb (by omega))
    (SupW_seq hloop (gidneyMeasFirstRev_elab_sw eenv lenv (f+2) _ _ rfl (cb+j+1) ?_))
  · show nE.eval eenv aenv - 1 = j + 1
    rw [hnE]
    omega
  · show cbE.eval eenv aenv + nE.eval eenv aenv - 1 = cb + j + 1
    rw [hnE, hcb]
    omega

/-- **★★★★★ THE SHIPPED SUPPORTS WALK EMITS EXACTLY `dwAll j` ON THE ELABORATE, AT ABSTRACT
    `n = j+2`** — at abstract elaboration and analysis environments. -/
theorem measAdderProg_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j cb : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2)
    (hcb : (GExpr.mul (GExpr.lit 3) (GExpr.var "n")).eval eenv aenv = cb) :
    SupW lenv aenv (elabAt genv aenv (f + 19) eenv measAdder) (dwAll cb j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  -- ⚠ THE PROGRAM NO LONGER PASSES `GExpr.var "cb"`.  Under the 0-based convention it hands the
  --   callee its OWN qubit width, `3·n`, so `cb` is DERIVED here rather than read from the
  --   environment — and `hcb` is `rfl` at every caller, since `cbOf` is defined as this very
  --   expression.  Naming the argument is what keeps this a drift detector.
  show SupW lenv aenv (elabAt genv aenv (f + 18 + 1) eenv
    (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")]
      MapExpr.idM)) (dwAll cb j)
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 18) eenv hfind
        [GExpr.var "n", GExpr.mul (GExpr.lit 3) (GExpr.var "n")] rfl, hparams, hbody,
    show f + 18 = f+17+1 from rfl]
  exact SupW_seq (gidneyForward_elab_sw eenv lenv (f+7) (GExpr.var "n") MapExpr.idM rfl j hn)
    (SupW_seq (finalCxCascade_elab_sw eenv lenv (f+13) (GExpr.var "n") MapExpr.idM rfl (j+2) hn)
      (gidneyMeasReverse_elab_sw eenv lenv f (GExpr.var "n")
        (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) MapExpr.idM rfl j cb hn hcb))

/-! ## §D5. `hRdepth` CONJUNCT 2, DISCHARGED — **ON THE CANONICAL DEPTH OBJECT**

⚠⚠ **THE OBJECT CHANGED HERE ON 2026-08-16, THE NUMBER DID NOT.**  Every depth number below used to
be proved directly about `FormalRV.QParam.ExH.circDepth`, which is a SECOND scheduler
(`ExH.schedAll`/`ExH.stepAll`) reading the walk through `Layering.supportsOf = (opSupports …).getD
[]`.  `FormalRV/QParam/DepthOne.lean` proves that scheduler EQUAL to `Layering`'s
(`DepthOne.schedAll_eq`) and `ExH.circDepth` equal to `(Layering.circDepth?).getD 0`
(`DepthOne.exH_circDepth_eq`), and its own docstring records which of the two is canonical:
`circDepth?` REFUSES where the walk refuses, `ExH.circDepth` reports `0`.

⇒ the depth claim is now stated ONCE, on `Layering.circDepth?`, and the `ExH.circDepth` equation the
shipped `measAdder_R_depth` names is DERIVED from it by `DepthOne.exH_circDepth_eq`.  Nothing is
re-proved: `sched_dwAll` (§D3) is transported through `DepthOne.schedAll_eq` and
`Layering.asapDepth_eq_acc`, and `measAdderProg_elab_sw` (§D4) is reused verbatim.

⚠⚠⚠ **AND ON 2026-08-18 THE *STATEMENT* CHANGED, BECAUSE THE OLD ONE IS FALSE.**  See §D2b: the
release writes RECORD SLOT `cb + i`, `Layering.opSupports` puts qubits and record slots in ONE index
space, and `measAdder_W` constrains only `n` and `dim` — never `cb`.  Measured on the shipped
`elabProg`: at `n = 2, cb = 1` the ASAP depth is **20**, not `12·2 − 5 = 19`.  ⇒ the shipped
`measAdder_R_depth` (`MeasAdder.lean:535`) is REFUTED as written — `measAdder_R_depth_old_W_is_false`
below is the term.  Everything here is therefore stated under `measAdder_RecSep`, the exact
condition the schedule needs, and the two ways of meeting it (`cb` even — in particular the shipped
`cb = 0` — or `cb` above the aliasing window) are theorems.

⚠ The other two conjuncts are UNTOUCHED and remain unconditional: the `isSome` guard
(`measAdder_R_depth_supports`, §R7) and the operation count `14n − 6` (`measAdder_R_depth_ops`,
§R9) are both `cb`-blind — that is a THEOREM in §R9, quantified over every `env`, not an
observation — and `14n−6` was re-measured at `n = 2…5`: `22, 36, 50, 64`.  IT DID NOT MOVE.  Only
the depth column acquired a hypothesis. -/

/-- The shipped walk's output at the SHIPPED fuel, in `measAdder_W`'s own vocabulary.
    ⚠ Now a function of the RECORD BASE as well as the width. -/
theorem measAdder_elab_opWires (env : VarEnv) (j : Nat) (hj : nOf env = j + 2) :
    opWires env [] (elabProg env) = dwAll (cbOf env) j := by
  have h : SupW env [] (elabProg env) (dwAll (cbOf env) j) :=
    measAdderProg_elab_sw env env 5 j (cbOf env) hj rfl
  obtain ⟨M, hM, hMl⟩ := h
  show ((opSupports env [] 0 [] [] (elabProg env)).getD []).map Prod.snd = _
  rw [hM]
  exact hMl

/-- **THE SEPARATION CONDITION, IN `measAdder_W`'s VOCABULARY** — §D2b's `RecSep` at the record base
    the program actually reads and over the cells the reverse sweep actually visits (`1 ≤ i ≤ n−1`).
    ⚠ This is a genuine side condition on the ENVIRONMENT, not a tidiness clause: without it the
    `12n − 5` equation is false (`measAdder_R_depth_old_W_is_false`). -/
def measAdder_RecSep (env : VarEnv) : Prop := RecSep (cbOf env) (nOf env - 1)

/-! ⚠⚠ **`measAdder_RecSep_of_even` IS WITHDRAWN.**  It said "the shipped configuration is
    separated: `cb = 0` is even, and both aliases need `cb` odd".  Both halves are gone: `cb = 0`
    is not the shipped configuration any more (the program passes `3·n`), and parity no longer
    decides separation now that `RecSep` asks for the whole band to clear the qubit register.
    See `recSep_of_even_is_false`. -/

/-- ★ **A RECORD BAND PLACED ABOVE THE QUBIT BAND IS SEPARATED** — and that is now exactly what
    `RecSep` says, so this is a repackaging rather than a derivation.  ⚠ The hypothesis moved from
    `2n ≤ cb` to `3n ≤ cb`: the weaker bound was enough only while separation meant dodging two
    aliases per cell.  Nothing is lost — `measAdder_RecSep_holds` below shows the program meets the
    stronger bound with equality, unconditionally. -/
theorem measAdder_RecSep_of_high (env : VarEnv) (hpos : 1 ≤ nOf env)
    (h : 3 * nOf env ≤ cbOf env) : measAdder_RecSep env := by
  show 3 * (nOf env - 1 + 1) ≤ cbOf env
  omega

/-- ★★★ **AND IT IS UNCONDITIONAL.**  The program passes its own qubit width `3·n` as the
    record base, so the band starts exactly where the qubits end.  Every site that used to carry
    separation as a hypothesis now discharges it from here, at EVERY environment — including the
    ones `measAdder_W` excludes. -/
theorem measAdder_RecSep_holds (env : VarEnv) (hpos : 1 ≤ nOf env) :
    measAdder_RecSep env :=
  measAdder_RecSep_of_high env hpos (Nat.le_of_eq (cbOf_eq env).symm)

/-- **★★ §D3's SCHEDULE, ON THE CANONICAL SCHEDULER.**  `sched_dwAll` is stated with `ExH.schedAll`;
    `Layering.asapDepth` is the canonical fold of the same list.  TRANSPORTED, not re-proved —
    `Layering.asapDepth_eq_acc` moves the recursive presentation onto the accumulator one and
    `DepthOne.schedAll_eq` identifies that accumulator with `ExH`'s. -/
theorem measAdder_asapDepth_dwAll (cb j : Nat) (hsep : RecSep cb (j+1)) :
    FormalRV.Shor.Program.Layering.asapDepth (dwAll cb j) = 12 * j + 19 := by
  rw [FormalRV.Shor.Program.Layering.asapDepth_eq_acc,
    ← FormalRV.QParam.DepthOne.schedAll_eq (dwAll cb j) (fun _ => 0) 0]
  exact sched_dwAll cb j hsep

/-- **★★★★★ THE DEPTH CLAIM, ON `Layering.circDepth?` — THE CANONICAL, REFUSING OBJECT.**

    `circDepth? env [] (elabProg env) = some (12n − 5)`, at every `W`-admitted point WHOSE RECORD
    BASE IS SEPARATED.  This is STRICTLY STRONGER than the `ExH.circDepth` equation below: `some`
    cannot be produced by a refused walk, so this single equation carries BOTH conjunct 1
    (`isSome`) and conjunct 2 of `measAdder_R_depth`.  ⚠ It is the only statement in the MeasAdder
    depth column that is not exposed to the `supportsOf = (opSupports …).getD []` reading.

    ⚠ 2026-08-18 — `hsep` IS NEW AND IS NOT DECORATION; drop it and the theorem is false at
    `n = 2, cb = 1`. -/
theorem measAdder_R_depth_canonical (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (hsep : measAdder_RecSep env) :
    FormalRV.Shor.Program.Layering.circDepth? env [] (elabProg env)
      = some (12 * nOf env - 5) := by
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by have := ((measAdder_W_eq dim env).mp hw).1; omega⟩
  obtain ⟨M, hM, hMl⟩ := measAdderProg_elab_sw env env 5 j (cbOf env) hj rfl
  have hsep' : RecSep (cbOf env) (j+1) := by
    have h : 3 * (nOf env - 1 + 1) ≤ cbOf env := hsep
    show 3 * (j + 1 + 1) ≤ cbOf env
    omega
  have hM' : opSupports env [] 0 [] [] (elabProg env) = some M := hM
  show (opSupports env [] 0 [] [] (elabProg env)).map
      (fun sups => FormalRV.Shor.Program.Layering.asapDepth (sups.map Prod.snd)) = _
  rw [hM']
  show some (FormalRV.Shor.Program.Layering.asapDepth (M.map Prod.snd)) = _
  rw [hMl, measAdder_asapDepth_dwAll (cbOf env) j hsep', hj]
  exact congrArg some (by omega)

/-- **★★★★★ THE ASAP DEPTH OF THE ELABORATED MEASURED ADDER IS `12n − 5`**, ∀-parametrically in
    `dim` and `env`, at every `W`-admitted point WITH A SEPARATED RECORD BASE.

    ⚠ 2026-08-18 — this used to be exactly the `hd` hypothesis of `measAdder_R_depth_of_depth`.
    It is no longer, and the difference is the point: `hd` quantifies over every `W`-admitted `env`,
    and that statement is FALSE (`measAdder_R_depth_old_W_is_false`).  The pin below,
    `hd_discharged_sep`, records the strongest true form.

    ⚠ **DERIVED, NOT RE-PROVED.**  The content is `measAdder_R_depth_canonical`; the only step here
    is `DepthOne.exH_circDepth_eq`, which is what makes `ExH.circDepth` the DERIVED READING of the
    canonical depth rather than a second depth model. -/
theorem measAdder_R_depth_depth (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (hsep : measAdder_RecSep env) :
    circDepth env [] (elabProg env) = 12 * nOf env - 5 := by
  rw [FormalRV.QParam.DepthOne.exH_circDepth_eq, measAdder_R_depth_canonical dim env hw hsep]
  rfl

/-- **★★ THE NON-VACUITY GUARD, AND IT NEEDS NO SEPARATION.**  ⚠ 2026-08-18 — this used to be a
    corollary of the canonical depth equation (`circDepth?` is `(opSupports …).map …`, and
    `none.map _ = none ≠ some _`).  That derivation would now drag `hsep` in, and conjunct 1 does
    not need it: the walk SUCCEEDS at every `cb`, aliasing or not.  So it is re-pointed at
    `measAdderProg_elab_sw`, which produces the `some M` witness directly.  ⚠ Two proofs of the same
    conjunct (this and §R7's `measAdder_R_depth_supports`) is not a second rail — it is the SAME
    `opSupports` walk read twice. -/
theorem measAdder_R_depth_supports_of_canonical (dim : Nat) (env : VarEnv)
    (hw : measAdder_W dim env) :
    (opSupports env [] 0 [] [] (elabProg env)).isSome = true := by
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by have := ((measAdder_W_eq dim env).mp hw).1; omega⟩
  obtain ⟨M, hM, _⟩ := measAdderProg_elab_sw env env 5 j (cbOf env) hj rfl
  have hM' : opSupports env [] 0 [] [] (elabProg env) = some M := hM
  rw [hM']
  rfl

/-! ### ⚠⚠ THE ATTRIBUTABLE NEGATIVE CONTROL ON `cb` — the obligation as shipped is REFUTED

⚠ **ATTRIBUTABLE NEGATIVE CONTROL, MOVED 2026-08-16** — `measAdder_depth_at_width_one` /
`measAdder_depth_false_at_width_one` (the ASAP depth at `n = 1` is `15`, not `12·1 − 5 = 7`) are
LIMB 2 of the repaired `measAdder_N_false_at` and live in `FormalRV/QParamSpec/MeasAdder.lean` §5c.

The control below is a DIFFERENT one and it bites INSIDE `W`: `n = 2` is admitted, `dim = 6` is
admitted, and the depth is still not `12n − 5`.  It is attributable to the record base alone — the
same `n`, the same `dim`, `cb = 0` gives `19` and `cb = 1` gives `20`. -/

/-! ⚠⚠★ **THIS PAIR NO LONGER SEPARATES ANYTHING, AND SAYING SO IS THE POINT.**

`envAlias` was `[("n",2),("cb",1)]` and `envSep` `[("n",2),("cb",0)]`, and the contrast
`circDepth envAlias = 20` vs `circDepth envSep = 19` was the evidence that an aliasing record
base really costs a layer.  Since the 0-based change the PROGRAM derives its record base from
its own width (`cb = 3·n`) and reads no `"cb"` binding at all, so both environments elaborate
to the SAME term and both depths are 19.  The old pair is therefore not "stale numbers" — it is
a comparison with nothing on either side.

⚠ The sweep had already found this pair was never attributable even on its own terms:
`envSep` was called "the separated sibling", but at `cb = 0` the record slots ARE qubit wires
`0` and `1` — a worse alias than `envAlias`'s.  So the contrast was alias-vs-alias.

★ WHAT REPLACES IT: the inertness itself, pinned by `rfl`.  A future change that lets `"cb"`
reach the program again breaks `measAdder_cb_binding_is_inert` loudly.  The depth-vs-base
evidence lives where the base is still a free parameter — on the GADGET, in §7 of
`FormalRV/QParamSpec/MeasAdder.lean`, which sweeps it. -/
def envAlias : VarEnv := [("n", 2), ("cb", 1)]

def envSep : VarEnv := [("n", 2), ("cb", 0)]

/-- ★★ **THE `"cb"` BINDING IS INERT AT THE PROGRAM.**  Two environments differing only in it
    give the SAME elaborate — which is what makes every `cb`-swept guard on `elabProg` a single
    measurement repeated, and why they were moved to the gadget. -/
theorem measAdder_cb_binding_is_inert : elabProg envAlias = elabProg envSep := rfl

/-- ⚠ WAS `= 20`.  Re-measured, not adjusted: the binding is dead, so this is the `n = 2`
    depth `12·2−5 = 19`, the same number its former sibling reports. -/
theorem measAdder_depth_at_cb_one : circDepth envAlias [] (elabProg envAlias) = 19 := rfl

theorem measAdder_depth_at_cb_zero : circDepth envSep [] (elabProg envSep) = 19 := rfl

/-! ⚠⚠★★★★★ **THE `measAdder_R_depth` THAT SHIPPED UNTIL 2026-08-18 WAS FALSE, AND HERE WAS THE
    TERM.**  Not unproved — refuted, at a point the OLD `W` admitted.

    ⚠⚠ **READ THE STATEMENT: THE HYPOTHESIS IS THE *OLD* `measAdder_W`, SPELLED OUT.**  It was
    `2 ≤ n ∧ 3n ≤ dim` and said nothing about `cb`; the depth depends on `cb` now that the lowering
    honours `Circ.measure`'s record index, and `n = 2, cb = 1, dim = 6` satisfies every clause of
    it while the depth is `20`, not `12·2 − 5 = 19`.  ⇒ the obligation was UNSATISFIABLE and
    `measAdderSpec` could not be built through it — the same shape as the `measAdder_R_space`
    defect repaired on 2026-08-17, and found the same way: by measuring at a `cb` the record
    admits.

    ★★ **THE REPAIR LANDED IN `W`, NOT IN A GUARD.**  `measAdder_W` now carries `3n ≤ cb` (and
    `cb + n ≤ dim`), so `envAlias` is no longer admitted and the depth line needs no guard at all
    (`measAdder_R_depth_holds` below).  This theorem is KEPT, with the old `W` written out inline,
    because deleting it would erase the evidence that removing the guard was a consequence of
    strengthening `W` rather than a weakening of the depth claim. -/

/-! ⚠⚠★ **`measAdder_R_depth_old_W_is_false` IS WITHDRAWN, AND ITS CLAIM IS NOW FALSE.**

It read: the unguarded depth law `2 ≤ n ∧ 3n ≤ dim → circDepth = 12n−5` is FALSE, witnessed
by `envAlias` (`n = 2`, `cb = 1`) whose depth was `20`.  Both halves are gone: the witness no
longer aliases (the program derives `cb = 3·n`, so `"cb"` is inert and the depth there is `19`),
and with the base pinned above the qubit register NO reachable base aliases at all.
★ So the guard the refutation existed to justify is not needed, and the honest replacement is
the positive statement below.  Kept as history rather than deleted, because the guard it
motivated (`cbOf env % 2 = 0`, later `3n ≤ cb`) shaped `measAdder_W` for two revisions. -/

/-- ★★★ **THE UNGUARDED DEPTH LAW NOW HOLDS.**  `circDepth` reads `elabProg env`, which does
    not mention `dim` — so the containment clause is irrelevant to it and the law can be lifted
    from any width that admits the environment.  Proved at `4n`, the least such, and transported
    to the caller's `dim` for free. -/
theorem measAdder_R_depth_unguarded_now_holds :
    ∀ (dim : Nat) (env : VarEnv), 2 ≤ nOf env ∧ 3 * nOf env ≤ dim →
      circDepth env [] (elabProg env) = 12 * nOf env - 5 := by
  rintro dim env ⟨h2, -⟩
  have hcb : cbOf env = 3 * nOf env := cbOf_eq env
  -- ⚠ 2026-08-20: THROUGH `.mpr`.  `W` is the parse of `MeasAdderLegacy.prog`'s `requires` line, so the
  -- three goals of a bare anonymous constructor come out spelled `GExpr.eval (…) …` and `omega`
  -- sees no linear facts about them.
  exact measAdder_R_depth_depth (4 * nOf env) env
    ((measAdder_W_eq (4 * nOf env) env).mpr ⟨h2, by omega, by omega⟩)
    (measAdder_RecSep_holds env (by omega))

/-- ★ …and the old `W` really did admit it: `envAlias` satisfies every clause of the pre-2026-08-18
    `W` and violates exactly one clause of the current one — the SEPARATION clause `3n ≤ cb`, at
    `3·2 = 6 ≰ 1`.  ⇒ the refutation above is attributable to the clause that was added, and to
    nothing else. -/
theorem measAdder_envAlias_is_excluded_by_the_new_W :
    (2 ≤ nOf envAlias ∧ 3 * nOf envAlias ≤ 6) ∧ ¬ measAdder_W 6 envAlias := by
  have hn : nOf envAlias = 2 := rfl
  have hc : cbOf envAlias = 6 := rfl
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  intro hw
  obtain ⟨-, -, hfit⟩ := (measAdder_W_eq 6 envAlias).mp hw
  rw [hn, hc] at hfit
  omega

/-- ⚠⚠ **AND THE CLAUSE THAT EXCLUDES IT IS NO LONGER THE ONE THE NAME SAYS.**  The theorem
    above used to be attributable to `W`'s SEPARATION clause `3n ≤ cb`, at `3·2 = 6 ≰ 1`.  That
    clause is gone from `W` — it became the unconditional theorem `measAdder_recSep` once the
    program started deriving its base — and `cbOf envAlias` is now `6`, not `1`.  What excludes
    `dim = 6` today is CONTAINMENT (`cb + n = 8 ≰ 6`), a different clause for a different reason.
    ★ So the honest partner is the admission: widen the device and the point is fine. -/
theorem measAdder_envAlias_is_admitted_at_its_real_width : measAdder_W 8 envAlias := by
  have hn : nOf envAlias = 2 := rfl
  have hc : cbOf envAlias = 6 := rfl
  exact (measAdder_W_eq 8 envAlias).mpr ⟨by omega, by omega, by rw [hn, hc]⟩

/-- ★ TYPE-LEVEL PIN: the `hd` hypothesis of `measAdder_R_depth_of_depth` (§R9), EXACTLY.

    ⚠⚠ **2026-08-18, SECOND PASS — `hsep` IS GONE FROM THE PIN, BECAUSE `W` NOW IMPLIES IT.**  The
    first pass on this date kept `measAdder_RecSep env →` as a hypothesis and recorded that the
    unguarded form was refuted; the repair then landed one level up, in `measAdder_W`, which
    carries `3n ≤ cb`.  `measAdder_RecSep_of_high` needs only `2n ≤ cb`, so the separation is now
    DERIVED at every `W`-admitted point and the pin matches `hd` on the nose again. -/
theorem hd_discharged :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      circDepth env [] (elabProg env) = 12 * nOf env - 5 :=
  fun dim env hw =>
    measAdder_R_depth_depth dim env hw (measAdder_RecSep_holds env (by have := ((measAdder_W_eq dim env).mp hw).1; omega))

/-- ★ …and the stronger, hypothesis-carrying form is kept: it is what a caller with an
    UNSEPARATED record base would need, and it is the statement the schedule actually proves. -/
theorem hd_discharged_sep :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_RecSep env →
      circDepth env [] (elabProg env) = 12 * nOf env - 5 :=
  measAdder_R_depth_depth

/-- **★★★★★ `measAdderSpec`'s `hRdepth` SLOT, DISCHARGED UP TO THE RECORD-BASE SEPARATION.**  All
    three conjuncts are theorems at every separated point: the `isSome` non-vacuity guard (§R7), the
    ASAP depth `12n − 5` (here), and the operation count `14n − 6` (§R9).  Two of the three hold
    unconditionally; only the depth needs `hsep`.

    ⚠ **THIS IS NOT `measAdder_R_depth`, AND THE DIFFERENCE IS A REFUTATION, NOT A WEAKENING.**
    `measAdder_R_depth_holds : measAdder_R_depth` STOOD HERE UNTIL 2026-08-18 and it cannot: see
    `measAdder_R_depth_old_W_is_false`. -/
theorem measAdder_R_depth_holds_sep :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_RecSep env →
      (opSupports env [] 0 [] [] (elabProg env)).isSome = true
        ∧ circDepth env [] (elabProg env) = 12 * nOf env - 5
        ∧ (opWires env [] (elabProg env)).length = 14 * nOf env - 6 :=
  fun dim env hw hsep =>
    ⟨measAdder_R_depth_supports_of_canonical dim env hw,
     measAdder_R_depth_depth dim env hw hsep,
     measAdder_R_depth_ops dim env hw⟩

/-- **★★★★★★ `measAdderSpec`'s `hRdepth` SLOT, DISCHARGED — UNCONDITIONALLY, AT EVERY
    `W`-ADMITTED POINT.**  All three conjuncts: the `isSome` non-vacuity guard (§R7), the ASAP
    depth `12n − 5` (here), and the operation count `14n − 6` (§R9).

    ⚠⚠ **RE-DERIVED 2026-08-18 AFTER `W` GREW `3n ≤ cb`.**  Between 2026-08-16 and that change this
    theorem could only be stated with a `cbOf env % 2 = 0` guard INSIDE the obligation, because the
    unguarded depth equation is refuted at `n = 2, cb = 1` (`measAdder_R_depth_old_W_is_false`).
    The guard is gone from `measAdder_R_depth` and the separation comes from `W` instead —
    `measAdder_RecSep_of_high` asks for `2n ≤ cb` and `W` gives `3n ≤ cb`.  ⇒ ONE mechanism, in the
    place a well-formedness condition belongs, rather than a parity guard that excluded the
    aliasing bases by accident of their parity. -/
theorem measAdder_R_depth_holds : measAdder_R_depth :=
  fun dim env hw =>
    ⟨measAdder_R_depth_supports_of_canonical dim env hw,
     measAdder_R_depth_depth dim env hw
       (measAdder_RecSep_holds env (by have := ((measAdder_W_eq dim env).mp hw).1; omega)),
     measAdder_R_depth_ops dim env hw⟩

noncomputable def measAdderSpec_fiveSlotsFilled
    (hS : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      ∀ C : BaseCom dim, lowerProg dim env = some C → measAdder_S dim env C)
    (hA : ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_A dim env)
    (hRspace : measAdder_R_space)
    (hNmoves : measAdder_N_moves) :
    GadgetSpec :=
  measAdderSpec_fourSlotsFilled hS hA measAdder_R_depth_holds hRspace hNmoves

/-- ⚠ **NON-TRIVIALITY, AS A THEOREM RATHER THAN AN OBSERVATION.**  The ASAP schedule is NOT the
    trivial serialisation: `12n − 5 < 14n − 6` at every admitted, SEPARATED width, so the depth
    clause is a real claim about the schedule and not a restatement of the operation count.  ⚠ The
    gap is exactly `2n − 1` — `n` final-cascade CNOTs plus the `n − 1` leading CNOTs of the interior
    releases — and NOTHING else in the program shares a layer.  ⚠ Re-measured 2026-08-18: `14n − 6`
    is `22, 36, 50, 64` at `n = 2…5`, and `measAdder_R_depth_ops` (§R9) proves it `cb`-blind, so the
    gap `2n − 1` did NOT move either. -/
theorem measAdder_depth_lt_ops (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (hsep : measAdder_RecSep env) :
    circDepth env [] (elabProg env) < (opWires env [] (elabProg env)).length := by
  rw [measAdder_R_depth_depth dim env hw hsep, measAdder_R_depth_ops dim env hw]
  -- ⚠ 2026-08-20: THROUGH `.mp`.  `W` is the parse of `MeasAdderLegacy.prog`'s `requires` line now, so a
  -- bare `hw.1` is stated in `GExpr.eval (("dim", dim) :: env) …` — defeq to `nOf env`, but `omega`
  -- matches atoms SYNTACTICALLY and the goal names `nOf env`.
  have := ((measAdder_W_eq dim env).mp hw).1
  omega

#print axioms sched_dwAll
#print axioms measAdderProg_elab_sw
#print axioms measAdder_elab_opWires
#print axioms measAdder_asapDepth_dwAll
#print axioms measAdder_R_depth_canonical
#print axioms measAdder_R_depth_supports_of_canonical
#print axioms measAdder_R_depth_depth
#print axioms measAdder_R_depth_unguarded_now_holds
#print axioms measAdder_envAlias_is_excluded_by_the_new_W
#print axioms hd_discharged
#print axioms measAdder_R_depth_holds_sep
#print axioms measAdderSpec_fiveSlotsFilled
#print axioms measAdder_depth_lt_ops

#verify_clean FormalRV.Examples.MeasAdder.Spec.stepAll_exact
#verify_clean FormalRV.Examples.MeasAdder.Spec.chainStep
#verify_clean FormalRV.Examples.MeasAdder.Spec.quietStep
#verify_clean FormalRV.Examples.MeasAdder.Spec.quietStepLe
#verify_clean FormalRV.Examples.MeasAdder.Spec.recSep_of_even_is_false
#verify_clean FormalRV.Examples.MeasAdder.Spec.recSep_of_high
#verify_clean FormalRV.Examples.MeasAdder.Spec.sched_dwRel
#verify_clean FormalRV.Examples.MeasAdder.Spec.sched_dwInt
#verify_clean FormalRV.Examples.MeasAdder.Spec.sched_dwLast
#verify_clean FormalRV.Examples.MeasAdder.Spec.sched_dwFwd
#verify_clean FormalRV.Examples.MeasAdder.Spec.sched_dwCas
#verify_clean FormalRV.Examples.MeasAdder.Spec.sched_dwMLast
#verify_clean FormalRV.Examples.MeasAdder.Spec.sched_dwMInt
#verify_clean FormalRV.Examples.MeasAdder.Spec.sched_dwMFirst
#verify_clean FormalRV.Examples.MeasAdder.Spec.sched_dwRevSeg
#verify_clean FormalRV.Examples.MeasAdder.Spec.sched_dwAll
#verify_clean FormalRV.Examples.MeasAdder.Spec.SupW_seq
#verify_clean FormalRV.Examples.MeasAdder.Spec.SupW_unrollAsc
#verify_clean FormalRV.Examples.MeasAdder.Spec.SupW_unrollAsc_head_rest
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyFirst_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyInterior_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyLast_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.finalCxCascade_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.release_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasLastRev_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasInteriorRev_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasFirstRev_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyForwardProp_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyForward_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.gidneyMeasReverse_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderProg_elab_sw
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_elab_opWires
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_asapDepth_dwAll
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_canonical
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_supports_of_canonical
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_depth
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_depth_lt_ops
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_RecSep_holds
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_cb_binding_is_inert
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_envAlias_is_admitted_at_its_real_width
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_RecSep_of_high
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_depth_at_cb_one
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_depth_at_cb_zero
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_unguarded_now_holds
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_envAlias_is_excluded_by_the_new_W
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_holds
#verify_clean FormalRV.Examples.MeasAdder.Spec.hd_discharged
#verify_clean FormalRV.Examples.MeasAdder.Spec.hd_discharged_sep
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdder_R_depth_holds_sep
#verify_clean FormalRV.Examples.MeasAdder.Spec.measAdderSpec_fiveSlotsFilled


end FormalRV.Examples.MeasAdder.Spec
