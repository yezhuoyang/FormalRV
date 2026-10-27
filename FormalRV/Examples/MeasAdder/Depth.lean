import FormalRV.Examples.MeasAdder.Resource
import FormalRV.Verifier.ProofGate

/-!
# ASAP depth `12n − 5` of the measured Gidney adder

This module proves the depth slot of the measured adder's resource spec: at every `measAdder_W`-admitted
point the canonical ASAP depth of the elaborated program is `12n − 5` (`measAdder_R_depth_canonical`,
`measAdder_R_depth_depth`), and `measAdder_R_depth_holds` packages it with the `isSome` guard and the
operation count `14n − 6`. It characterises one scheduler step exactly (`stepAll_exact`, with the
frame-carrying `chainStep`, `quietStep` and `quietStepLe`), writes the operation supports in closed form
(`dwAll`), and shows through the support ledger `SupW` that the shipped walk emits exactly them
(`measAdderProg_elab_sw`); the schedule is a chain plus `2n − 1` quiet steps that land in an existing layer.
Since record slots and qubits share one index space, the schedule needs a record base separated from the
qubit register (`RecSep`, `measAdder_RecSep_holds`), and the `envAlias`/`envSep` pair pins that the
program ignores an environment's `"cb"` binding (`measAdder_cb_binding_is_inert`).

## Proof structure

§D1 exists because `ExH.stepAll_chain` has no frame clause, and the schedule needs one in four places: the
final CX cascade must not disturb the carry `3(n−1)+2`, a release must not disturb `3(i−1)+2`, the last
forward cell must leave every operand strictly below the depth, and `b_{i+1}` must survive the release at
depth − 1. The program is also not a pure chain: of its `14n − 6` operations, `2n − 1` (the `n` final-cascade
CNOTs and the `n − 1` leading CNOTs of the interior measured-reverse cells) run in an existing layer, which
`quietStep` covers; this is exactly the gap between operation count and depth (`measAdder_depth_lt_ops`).
§D2 gives the supports (cell `i` owns the addend `3i`, the target `3i+1` and the carry `3i+2`), §D3 the
schedule block by block, §D4 the support ledger, and §D5 the depth on the canonical scheduler
`Layering.circDepth?`, transported from §D3 rather than re-proved.

## Record base

A release writes its outcome to a record slot, so an aliasing record base changes the ASAP depth (never the
operation count, which is `cb`-blind). The program passes `cb = 3n`, so the record band starts where the
qubits end and `RecSep` holds unconditionally.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Examples.MeasAdder.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (Sched stepAll schedAll schedAll_append circDepth opWires)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.QParamSpec.Programs (measAdder)

/-! ## §D1. The scheduler step, exactly -/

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

/-! ## §D2. The operation supports of the measured adder, in closed form

Cell `i` owns three wires: the addend `3i`, the target `3i+1`, and the carry ancilla `3i+2`. -/

/-- The X-basis measured AND-uncompute release of carry `i` writing record slot `s`: `H`,
    `measure`, and the four cells of the `cif` body — every one of the latter five carries the
    record `s` (the `measure`'s second index, then the `cif`'s classical dependency).

    The lowering honours `Circ.measure`'s record index and the cell is `measANDNRelease r t c s`
    (`FormalRV/Shor/Program/GidneyPrograms.lean`), so ops 2…6 ride on `s` and only op 1 (`H c`)
    is about `3i+2` alone.  The operation count is 6. -/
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

/-- Slots are handed out in time order, so a release cell writes the slot it is handed: the
    first argument here is a slot, not a base, which is why `dwRevSeg` below computes `cb+1+m`
    rather than passing `cb` down. -/
def dwMLast (s i : Nat) : List (List Nat) := [[3*(i-1)+2, 3*i+2]] ++ dwRel i s

def dwMInt (s i : Nat) : List (List Nat) :=
  [[3*i+2, 3*(i+1)+1], [3*i+2, 3*(i+1)], [3*(i-1)+2, 3*i+2]] ++ dwRel i s

/-- `gidneyMeasFirstRev` writes the slot it is handed.  It runs LAST in time, so the caller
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

/-! ### §D2b. The separation the schedule needs

The release writes its outcome to a record slot, and `Layering.opSupports` puts qubits and record
slots in one index space, so the support list and the ASAP depth are functions of `n` and the record
base `cb`.  A slot that aliases a qubit wire of the reverse sweep changes the schedule:
* a slot equal to the incoming carry `3(i−1)+2` busies a wire the cell has just consumed, and the
  next cell down can no longer start its leading `CX` in an existing layer;
* a slot equal to the target `3i+1` leaves that operand busy one tick late, and the next cell
  down's leading `CX` (which reads it) is pushed by one.

The operation count is `cb`-blind (`measAdder_R_depth_ops`, §R9), so this is a depth-only effect.
The condition below excludes every alias, so it is the truth condition of the `12n−5` claim. -/

/-- The whole record band `[cb, cb+m+1)` clears the qubit register.  Every cell `i ≤ m` consumes
    `3(i-1)+2` and `3i+1`, both `< 3(m+1)`, so one inequality discharges every alias at once,
    whichever cell holds whichever slot; the condition does not depend on the cell-to-slot
    assignment. -/
def RecSep (cb m : Nat) : Prop := 3*(m+1) ≤ cb

/-- **`recSep_of_even` IS WITHDRAWN, AND IT IS NOW FALSE — NOT MERELY UNUSED.**  It said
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

/-- **THE BAND ABOVE THE QUBIT REGISTER IS SEPARATED**, which after the 0-based change is
    exactly where every record band sits.  At `m = n-1` this asks for `3n ≤ cb`, and the
    program passes `cb = 3·n`, so it holds with equality and no caller has to supply it. -/
theorem recSep_of_high (cb m : Nat) (h : 3*(m+1) ≤ cb) : RecSep cb m := h

/-! ## §D3. The schedule, block by block -/

/-- The release is six serial layers.  Nothing in it can be parallelised: op 1 (`H c`) busies
    the carry `3i+2`, op 2 (`measure c s`) reads it and busies the record `s`, and ops 3–6 all carry
    `s` as the `cif`'s classical dependency.  The chain rides on `3i+2` for one tick and on `s`
    thereafter, so the frame clause carries `q ≠ s`: at `s = 3(i−1)+2` the release busies the
    incoming carry and the schedule of the next cell down changes (§D2b).

    The two operand clauses are guarded, and both are false at the corresponding alias.  At
    `s = 3i+1` op 6 re-busies the target and it exits at `+6`, not `+5`; at `s = 3i` ops 5 and 6
    re-busy the read wire and it exits at `+6`, not `+4`.  The depth, the `SBnd` invariant, the
    carry's exit time and the frame are unconditional.

    Clause 5 (`3i`) is not used by the schedule below (nothing reads `3i` again); it is stated so
    that the fact is recorded. -/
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

/-- `hs1`/`hs2` are the two aliases of §D2b, instantiated at this cell: the record slot `cb+i`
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

/-- The FIRST cell needs no separation hypothesis: only its DEPTH is read afterwards, and the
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
      -- trip `m` releases cell `j-m` into slot `cb+1+m`; both aliases of that cell are below
      --   `3*(j+1)`, and `hsep` puts the whole band at or above it, so `omega` closes both.
      have hsep' : 3*(j+1) ≤ cb := hsep
      have h2 := sched_dwMInt (cb+1+m) (j - m) (by omega) (D + 8*m) _ h1 (by omega) (by omega)
      have e1 : j - m - 1 = j - (m+1) := by omega
      have e2 : D + 8*m + 8 = D + 8*(m+1) := by ring
      rw [e1, e2] at h2
      exact h2

/-! ### The whole schedule -/

/-- **THE ASAP DEPTH OF THE MEASURED ADDER'S OPERATION LIST IS `12n − 5`** (`n = j+2`), at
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
  -- the LAST cell is released FIRST now, into slot `cb` itself.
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
  -- the FIRST cell is released LAST now, into the TOP of the band.
  have hF := sched_dwMFirst (cb+j+1) (4*j+11 + 8*j) _ hR
  rw [hunf, hF]
  omega

/-! ## §D4. THE SUPPORT LEDGER — the shipped walk EMITS exactly `dwAll`

The §R7/§R9 skeleton of `MeasAdderResource.lean`, refined from a LENGTH to the wire supports
themselves: one lemma per gadget, at the SAME fuel budgets, composed by the same three loop rules.

Stated as `some M` with `M.map Prod.snd = L`, never through
`supportsOf = (opSupports …).getD []`: a REFUSED walk reads as `[]` there and every claim below
would be refusal-satisfiable — the `supportsof-getd` defect class.  Fixed at offset `0`, no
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

/-- **`SupW` IS AN INSTANCE OF THE ONE TRAVERSAL** (`FormalRV/QParamSpec/Core/Ledger.lean`): the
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

/-- Same `i ≠ 0` truncation guard as `gidneyLast_elab_len` (§R9): where the guard fires the cell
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

/-- The X-basis measured AND-uncompute release emits `dwRel i s`.  The four `cif` cells all
    carry the record slot `s` as a classical dependency (`Layering.opSupports`'s `cif` arm pushes it
    onto `deps`), and the `CZ` fixup is a `ctrl` over an `Rz`, so its support carries the
    accumulated control `3i` as well.  That is what makes the release a serial chain.  The fourth
    argument `s` of `measANDNRelease r t c s` is read: the `measure`'s second index and the `cif`'s
    index are `s`, not `c`. -/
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

/-- Stated at the argument list `[cbE]`, not an arbitrary one: the body reads `cb`
    (`measure (lit 2) (v "cb")`), so the statement says which argument is passed. -/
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
    -- THE SLOT NOW VARIES WITH THE TRIP.  Trip `k` releases cell `j-k` into slot `cb+1+k`, so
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

/-- **THE SHIPPED SUPPORTS WALK EMITS EXACTLY `dwAll j` ON THE ELABORATE, AT ABSTRACT
    `n = j+2`** — at abstract elaboration and analysis environments. -/
theorem measAdderProg_elab_sw {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat) (j cb : Nat)
    (hn : (GExpr.var "n").eval eenv aenv = j + 2)
    (hcb : (GExpr.mul (GExpr.lit 3) (GExpr.var "n")).eval eenv aenv = cb) :
    SupW lenv aenv (elabAt genv aenv (f + 19) eenv measAdder) (dwAll cb j) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gidneyAddMeasured_defines
  -- THE PROGRAM NO LONGER PASSES `GExpr.var "cb"`.  Under the 0-based convention it hands the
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

/-! ## §D5. `hRdepth` conjunct 2, discharged — on the canonical depth object

The depth claim is stated once, on `Layering.circDepth?`, and the `ExH.circDepth` equation that
`measAdder_R_depth` names is derived from it by `DepthOne.exH_circDepth_eq`.
`FormalRV/QParam/DepthOne.lean` proves the `ExH` scheduler (`ExH.schedAll`/`ExH.stepAll`, reading
the walk through `Layering.supportsOf = (opSupports …).getD []`) equal to `Layering`'s
(`DepthOne.schedAll_eq`) and `ExH.circDepth` equal to `(Layering.circDepth?).getD 0`
(`DepthOne.exH_circDepth_eq`); `circDepth?` refuses where the walk refuses, `ExH.circDepth` reports
`0`.  Nothing is re-proved: `sched_dwAll` (§D3) is transported through `DepthOne.schedAll_eq` and
`Layering.asapDepth_eq_acc`, and `measAdderProg_elab_sw` (§D4) is reused.

The release writes a record slot and `Layering.opSupports` puts qubits and record slots in one
index space, so the depth equation needs the record base separated from the qubit register
(`measAdder_RecSep`, §D2b).  The program passes `cb = 3n`, so the separation holds unconditionally
(`measAdder_RecSep_holds`).  The other two conjuncts need no separation: the `isSome` guard
(`measAdder_R_depth_supports`, §R7) and the operation count `14n − 6` (`measAdder_R_depth_ops`,
§R9) are `cb`-blind, which §R9 proves for every `env`. -/

/-- The shipped walk's output at the SHIPPED fuel, in `measAdder_W`'s own vocabulary.
    Now a function of the RECORD BASE as well as the width. -/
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
    This is a side condition on the environment: at an aliasing record base the `12n − 5`
    equation fails (§D2b). -/
def measAdder_RecSep (env : VarEnv) : Prop := RecSep (cbOf env) (nOf env - 1)

/-- A record band placed above the qubit band is separated; this is what `RecSep` says, so the
    proof is a repackaging.  `measAdder_RecSep_holds` below shows the program meets the bound with
    equality, unconditionally. -/
theorem measAdder_RecSep_of_high (env : VarEnv) (hpos : 1 ≤ nOf env)
    (h : 3 * nOf env ≤ cbOf env) : measAdder_RecSep env := by
  show 3 * (nOf env - 1 + 1) ≤ cbOf env
  omega

/-- **AND IT IS UNCONDITIONAL.**  The program passes its own qubit width `3·n` as the
    record base, so the band starts exactly where the qubits end.  Every site that used to carry
    separation as a hypothesis now discharges it from here, at EVERY environment — including the
    ones `measAdder_W` excludes. -/
theorem measAdder_RecSep_holds (env : VarEnv) (hpos : 1 ≤ nOf env) :
    measAdder_RecSep env :=
  measAdder_RecSep_of_high env hpos (Nat.le_of_eq (cbOf_eq env).symm)

/-- **§D3's SCHEDULE, ON THE CANONICAL SCHEDULER.**  `sched_dwAll` is stated with `ExH.schedAll`;
    `Layering.asapDepth` is the canonical fold of the same list.  TRANSPORTED, not re-proved —
    `Layering.asapDepth_eq_acc` moves the recursive presentation onto the accumulator one and
    `DepthOne.schedAll_eq` identifies that accumulator with `ExH`'s. -/
theorem measAdder_asapDepth_dwAll (cb j : Nat) (hsep : RecSep cb (j+1)) :
    FormalRV.Shor.Program.Layering.asapDepth (dwAll cb j) = 12 * j + 19 := by
  rw [FormalRV.Shor.Program.Layering.asapDepth_eq_acc,
    ← FormalRV.QParam.DepthOne.schedAll_eq (dwAll cb j) (fun _ => 0) 0]
  exact sched_dwAll cb j hsep

/-- **THE DEPTH CLAIM, ON `Layering.circDepth?` — THE CANONICAL, REFUSING OBJECT.**

    `circDepth? env [] (elabProg env) = some (12n − 5)`, at every `W`-admitted point WHOSE RECORD
    BASE IS SEPARATED.  This is STRICTLY STRONGER than the `ExH.circDepth` equation below: `some`
    cannot be produced by a refused walk, so this single equation carries BOTH conjunct 1
    (`isSome`) and conjunct 2 of `measAdder_R_depth`.  It is the only statement in the MeasAdder
    depth column that is not exposed to the `supportsOf = (opSupports …).getD []` reading.

    `hsep` is the hypothesis `sched_dwAll` is proved under; `measAdder_RecSep_holds` discharges it
    at every point with `1 ≤ n`. -/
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

/-- The ASAP depth of the elaborated measured adder is `12n − 5`, ∀-parametrically in `dim` and
    `env`, at every `W`-admitted point with a separated record base.  `hd_discharged` below
    discharges the separation and states the `hd` hypothesis of `measAdder_R_depth_of_depth`.

    Derived, not re-proved: the content is `measAdder_R_depth_canonical`; the only step here is
    `DepthOne.exH_circDepth_eq`, which makes `ExH.circDepth` a derived reading of the canonical
    depth rather than a second depth model. -/
theorem measAdder_R_depth_depth (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (hsep : measAdder_RecSep env) :
    circDepth env [] (elabProg env) = 12 * nOf env - 5 := by
  rw [FormalRV.QParam.DepthOne.exH_circDepth_eq, measAdder_R_depth_canonical dim env hw hsep]
  rfl

/-- The non-vacuity guard, which needs no separation: the walk succeeds at every `cb`, aliasing
    or not, so the proof takes the `some M` witness from `measAdderProg_elab_sw` directly rather
    than from the canonical depth equation (which would bring in `hsep`).  This and §R7's
    `measAdder_R_depth_supports` read the same `opSupports` walk. -/
theorem measAdder_R_depth_supports_of_canonical (dim : Nat) (env : VarEnv)
    (hw : measAdder_W dim env) :
    (opSupports env [] 0 [] [] (elabProg env)).isSome = true := by
  obtain ⟨j, hj⟩ : ∃ j, nOf env = j + 2 := ⟨nOf env - 2, by have := ((measAdder_W_eq dim env).mp hw).1; omega⟩
  obtain ⟨M, hM, _⟩ := measAdderProg_elab_sw env env 5 j (cbOf env) hj rfl
  have hM' : opSupports env [] 0 [] [] (elabProg env) = some M := hM
  rw [hM']
  rfl

/-! ### The record-base binding is inert

The depth at `n = 1` (`15`, not `12·1 − 5 = 7`) is limb 2 of `measAdder_N_false_at`:
`measAdder_depth_at_width_one` and `measAdder_depth_false_at_width_one` in `GadgetSpec.lean` §5c.

The program derives its record base from its own width (`cb = 3·n`) and reads no `"cb"` binding,
so `envAlias = [("n",2),("cb",1)]` and `envSep = [("n",2),("cb",0)]` elaborate to the same term
and both depths are `19`.  `measAdder_cb_binding_is_inert` pins this by `rfl`, so a change that
lets `"cb"` reach the program breaks it.  The depth's dependence on the record base is measured
on the gadget, where the base is a parameter: the `cb` sweep in `GadgetSpec.lean` §7. -/
def envAlias : VarEnv := [("n", 2), ("cb", 1)]

def envSep : VarEnv := [("n", 2), ("cb", 0)]

/-- **THE `"cb"` BINDING IS INERT AT THE PROGRAM.**  Two environments differing only in it
    give the SAME elaborate — which is what makes every `cb`-swept guard on `elabProg` a single
    measurement repeated, and why they were moved to the gadget. -/
theorem measAdder_cb_binding_is_inert : elabProg envAlias = elabProg envSep := rfl

/-- The binding is inert, so this is the `n = 2` depth `12·2−5 = 19`, the same number
    `envSep` gives. -/
theorem measAdder_depth_at_cb_one : circDepth envAlias [] (elabProg envAlias) = 19 := rfl

theorem measAdder_depth_at_cb_zero : circDepth envSep [] (elabProg envSep) = 19 := rfl

/-- **The unguarded depth law holds.**  `circDepth` reads `elabProg env`, which does
    not mention `dim` — so the containment clause is irrelevant to it and the law can be lifted
    from any width that admits the environment.  Proved at `4n`, the least such, and transported
    to the caller's `dim` for free. -/
theorem measAdder_R_depth_unguarded_now_holds :
    ∀ (dim : Nat) (env : VarEnv), 2 ≤ nOf env ∧ 3 * nOf env ≤ dim →
      circDepth env [] (elabProg env) = 12 * nOf env - 5 := by
  rintro dim env ⟨h2, -⟩
  have hcb : cbOf env = 3 * nOf env := cbOf_eq env
  -- Through `.mpr`: `W` is the parse of `MeasAdderLegacy.spec`'s `requires` line, so the three
  -- goals of a bare anonymous constructor come out spelled `GExpr.eval (…) …` and `omega` sees no
  -- linear facts about them.
  exact measAdder_R_depth_depth (4 * nOf env) env
    ((measAdder_W_eq (4 * nOf env) env).mpr ⟨h2, by omega, by omega⟩)
    (measAdder_RecSep_holds env (by omega))

/-- `envAlias` satisfies `2 ≤ n ∧ 3n ≤ dim` at `dim = 6` but `measAdder_W 6` excludes it: its
    record base is `cbOf envAlias = 6`, and the containment clause `cb + n ≤ dim` fails
    (`8 ≰ 6`). -/
theorem measAdder_envAlias_is_excluded_by_the_new_W :
    (2 ≤ nOf envAlias ∧ 3 * nOf envAlias ≤ 6) ∧ ¬ measAdder_W 6 envAlias := by
  have hn : nOf envAlias = 2 := rfl
  have hc : cbOf envAlias = 6 := rfl
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  intro hw
  obtain ⟨-, -, hfit⟩ := (measAdder_W_eq 6 envAlias).mp hw
  rw [hn, hc] at hfit
  omega

/-- At `dim = 8` the containment clause holds (`cb + n = 8`) and `envAlias` is admitted. -/
theorem measAdder_envAlias_is_admitted_at_its_real_width : measAdder_W 8 envAlias := by
  have hn : nOf envAlias = 2 := rfl
  have hc : cbOf envAlias = 6 := rfl
  exact (measAdder_W_eq 8 envAlias).mpr ⟨by omega, by omega, by rw [hn, hc]⟩

/-- Type-level pin: the `hd` hypothesis of `measAdder_R_depth_of_depth` (§R9), exactly.  The
    separation is derived at every `W`-admitted point by `measAdder_RecSep_holds`, so the pin
    carries no `measAdder_RecSep` hypothesis. -/
theorem hd_discharged :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env →
      circDepth env [] (elabProg env) = 12 * nOf env - 5 :=
  fun dim env hw =>
    measAdder_R_depth_depth dim env hw (measAdder_RecSep_holds env (by have := ((measAdder_W_eq dim env).mp hw).1; omega))

/-- …and the stronger, hypothesis-carrying form is kept: it is what a caller with an
    UNSEPARATED record base would need, and it is the statement the schedule actually proves. -/
theorem hd_discharged_sep :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_RecSep env →
      circDepth env [] (elabProg env) = 12 * nOf env - 5 :=
  measAdder_R_depth_depth

/-- **`measAdderSpec`'s `hRdepth` SLOT, DISCHARGED UP TO THE RECORD-BASE SEPARATION.**  All
    three conjuncts are theorems at every separated point: the `isSome` non-vacuity guard (§R7), the
    ASAP depth `12n − 5` (here), and the operation count `14n − 6` (§R9).  Two of the three hold
    unconditionally; only the depth needs `hsep`.  `measAdder_R_depth_holds` below is the
    hypothesis-free form. -/
theorem measAdder_R_depth_holds_sep :
    ∀ (dim : Nat) (env : VarEnv), measAdder_W dim env → measAdder_RecSep env →
      (opSupports env [] 0 [] [] (elabProg env)).isSome = true
        ∧ circDepth env [] (elabProg env) = 12 * nOf env - 5
        ∧ (opWires env [] (elabProg env)).length = 14 * nOf env - 6 :=
  fun dim env hw hsep =>
    ⟨measAdder_R_depth_supports_of_canonical dim env hw,
     measAdder_R_depth_depth dim env hw hsep,
     measAdder_R_depth_ops dim env hw⟩

/-- `measAdderSpec`'s `hRdepth` slot, discharged unconditionally at every `W`-admitted point.
    All three conjuncts: the `isSome` non-vacuity guard (§R7), the ASAP depth `12n − 5` (here), and
    the operation count `14n − 6` (§R9).  The record-base separation comes from
    `measAdder_RecSep_holds`, since the program passes `cb = 3n`. -/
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

/-- **NON-TRIVIALITY, AS A THEOREM RATHER THAN AN OBSERVATION.**  The ASAP schedule is NOT the
    trivial serialisation: `12n − 5 < 14n − 6` at every admitted, SEPARATED width, so the depth
    clause is a real claim about the schedule and not a restatement of the operation count.  The
    gap is exactly `2n − 1` — `n` final-cascade CNOTs plus the `n − 1` leading CNOTs of the interior
    releases — and nothing else in the program shares a layer.  `14n − 6` is `22, 36, 50, 64` at
    `n = 2…5`, and `measAdder_R_depth_ops` (§R9) proves it `cb`-blind. -/
theorem measAdder_depth_lt_ops (dim : Nat) (env : VarEnv) (hw : measAdder_W dim env)
    (hsep : measAdder_RecSep env) :
    circDepth env [] (elabProg env) < (opWires env [] (elabProg env)).length := by
  rw [measAdder_R_depth_depth dim env hw hsep, measAdder_R_depth_ops dim env hw]
  -- Through `.mp`: `W` is the parse of `MeasAdderLegacy.spec`'s `requires` line, so a bare `hw.1`
  -- is stated in `GExpr.eval (("dim", dim) :: env) …` — defeq to `nOf env`, but `omega` matches
  -- atoms syntactically and the goal names `nOf env`.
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
