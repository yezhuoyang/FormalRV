/-
  FormalRV.QParam.DepthOne — ★★★★★ ONE DEPTH PATH, AND THE PROOF THAT IT IS ONE.
  ══════════════════════════════════════════════════════════════════════════════

  ⚠⚠ **THE DEFECT THIS MODULE CLOSES.**  The all-gate ASAP depth of a `Circ` was implemented FOUR
  times, by THREE independent schedulers:

    | function              | file:line                 | scheduler                | extractor          |
    |-----------------------|---------------------------|--------------------------|--------------------|
    | `ExA.circDepth?`      | `ExA_Reversible.lean:661` | `dep`/`sstep`/`tick`     | `Layering.opSupports` |
    | `ExB.gateDepth`       | `ExB_HPhase.lean:362`     | `ExB.Sched.run` (accum.) | `Layering.opSupports` |
    | `ExH.circDepth`       | `ExH_QFT.lean:965`        | `schedAll`/`stepAll`     | `Layering.supportsOf` |
    | `ExE.circLayerDepth`  | `ExE_Loops.lean:1124`     | `ExE.Sched.layerDepth`   | `ExE.cellsOf` ⚠ SECOND |

  and the five `R_depth` spec fields in `FormalRV/QParamSpec/` then sat on three of these notions with NO
  theorem relating any two of them.  A depth claim is only as good as the one model everybody means
  by it; four unrelated models is the "same concept N times, no bridge" pattern.

  ★ **WHAT IS ESTABLISHED HERE.**  `FormalRV.Shor.Program.Layering` §5 now carries THE canonical
  all-gate depth — one extractor (`opSupports`, which already tags each operation with whether it is
  a Toffoli), one scheduler, and the metric as a PARAMETER: `Layering.toffoliDepth` counts only
  tagged operations as occupying a layer, `Layering.circDepth?` counts every operation.  Two
  READINGS OF ONE WALK, not two walks.  This module proves each duplicate EQUAL to the canonical
  one, so the four names denote one function.

  ⚠ **THE ORDER MATTERS AND IS DELIBERATE**: the equalities are proved BEFORE anything is rewired.
  Redefining first and checking later would silently change what five spec files claim.

  ⚠⚠ **`ExE.circLayerDepth` CANNOT BE BRIDGED AT ALL — §5 PROVES IT DISAGREES.**  `ExE_Loops.lean`
  does not import `Layering`, so its `cellsOf` is a genuinely SECOND EXTRACTOR — and it is not an
  equivalent one: it emits a spurious extra operation for every `.cif`, and it never refuses where
  `opSupports` does.  `exE_disagrees_on_cif` compiles the gap (`some 3` against `some 2` on one
  `measure ⨾ cif`).  ⇒ **the merge for `ExE` is a DELETION, not a theorem.**  Since `Circ.mzRecord`
  is `measure ⨾ cif …`, every record band in the suite is affected; this is not a corner case.

  ⚠ An earlier draft of this header said bridging `ExE` "requires proving `cellsOf` agrees with
  `opSupports`".  That is refuted by §5 below: they do not agree, so no such proof exists.
-/
import FormalRV.QParam.ExA_Reversible
import FormalRV.QParam.ExB_HPhase
import FormalRV.QParam.ExE_Loops
import FormalRV.QParam.ExH_QFT

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.DepthOne

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Layering

/-! ## §1. `ExA` — the canonical implementation's origin -/

/-- `ExA.dep` is `asapFrom`.  ⚠ NOT `rfl`: `Layering` §5's scheduler was hoisted from here, so the
    two bodies are character-identical — but they are separately compiled structural recursions, and
    two such recursors are not definitionally equal.  The induction is the price of the hoist. -/
theorem exA_dep_eq : ∀ (l : List (List Nat)) (st : Nat → Nat),
    FormalRV.QParam.ExA.dep st l = asapFrom st l := by
  intro l
  induction l with
  | nil => intro st; rfl
  | cons s r ih =>
      intro st
      show max (FormalRV.QParam.ExA.tick st s)
        (FormalRV.QParam.ExA.dep (FormalRV.QParam.ExA.sstep st s) r) = _
      rw [ih]
      rfl

theorem exA_asapDepth_eq (l : List (List Nat)) :
    FormalRV.QParam.ExA.asapDepth l = asapDepth l := exA_dep_eq l _

/-- ★ **`ExA.circDepth?` IS the canonical depth**, on the nose — same extractor, same refusal. -/
theorem exA_circDepth_eq (env : VarEnv) (aenv : ArrEnv) (c : Circ) :
    FormalRV.QParam.ExA.circDepth? env aenv c = circDepth? env aenv c := by
  show (opSupports env aenv 0 [] [] c).map
    (fun sups => FormalRV.QParam.ExA.asapDepth (sups.map Prod.snd)) = _
  rw [circDepth?]
  cases opSupports env aenv 0 [] [] c with
  | none => rfl
  | some sups => exact congrArg some (exA_asapDepth_eq _)

/-! ## §2. `ExH` — the accumulator scheduler `FormalRV/QParamSpec/DJ.lean` depends on -/

/-- One `ExH` step is one canonical step: the `ready` update differs only in spelling
    (`List.contains` versus `∈`), and the `depth` field is the running maximum. -/
theorem stepAll_eq (ready : Nat → Nat) (d : Nat) (s : List Nat) :
    FormalRV.QParam.ExH.stepAll ⟨ready, d⟩ s
      = ⟨readyAfter ready s, max d (tickOf ready s)⟩ := by
  have hf : (fun q => if s.contains q then 1 + s.foldl (fun a r => max a (ready r)) 0 else ready q)
      = readyAfter ready s := by
    funext q
    by_cases hq : q ∈ s
    · rw [if_pos (by simpa using hq)]
      rw [readyAfter, if_pos hq, tickOf]
    · rw [if_neg (by simpa using hq)]
      rw [readyAfter, if_neg hq]
  show FormalRV.QParam.ExH.Sched.mk _ _ = _
  rw [hf]
  rfl

/-- `ExH`'s whole run is the canonical accumulator run. -/
theorem schedAll_eq : ∀ (l : List (List Nat)) (ready : Nat → Nat) (d : Nat),
    (FormalRV.QParam.ExH.schedAll ⟨ready, d⟩ l).depth = (asapAcc (d, ready) l).1 := by
  intro l
  induction l with
  | nil => intro ready d; rfl
  | cons s r ih =>
      intro ready d
      show (FormalRV.QParam.ExH.schedAll (FormalRV.QParam.ExH.stepAll ⟨ready, d⟩ s) r).depth = _
      rw [stepAll_eq]
      exact ih (readyAfter ready s) (max d (tickOf ready s))

/-- ★★ **`ExH.circDepth` IS THE CANONICAL DEPTH, THROUGH `getD 0`.**

    ⚠ The `getD 0` is not incidental: `ExH.circDepth` goes through `Layering.supportsOf`, which is
    `(opSupports …).getD []`, so it reports `0` on a program the walk REFUSED.  That is exactly the
    vacuity `FormalRV/QParamSpec/DJ.lean`'s `circDepth_is_vacuous_on_an_uninlined_call` compiles, and it is
    why `circDepth?` — which refuses — is the canonical one and this is the derived reading. -/
theorem exH_circDepth_eq (env : VarEnv) (aenv : ArrEnv) (c : Circ) :
    FormalRV.QParam.ExH.circDepth env aenv c = (circDepth? env aenv c).getD 0 := by
  show (FormalRV.QParam.ExH.schedAll ⟨fun _ => 0, 0⟩
    (FormalRV.QParam.ExH.opWires env aenv c)).depth = _
  rw [schedAll_eq, ← asapDepth_eq_acc]
  show asapDepth ((supportsOf env aenv c).map Prod.snd) = _
  rw [circDepth?, supportsOf]
  cases opSupports env aenv 0 [] [] c <;> rfl

/-! ## §3. `ExB` — the second accumulator scheduler -/

/-- One `ExB` step is one canonical step. -/
theorem exB_step_eq (ready : Nat → Nat) (d : Nat) (s : List Nat) :
    FormalRV.QParam.ExB.Sched.step ⟨ready, d⟩ s
      = ⟨readyAfter ready s, max d (tickOf ready s)⟩ := by
  have htick : FormalRV.QParam.ExB.startAt ready s + 1 = tickOf ready s := by
    rw [tickOf, FormalRV.QParam.ExB.startAt, Nat.add_comm]
  show FormalRV.QParam.ExB.Sched.mk
      (fun q => if q ∈ s then FormalRV.QParam.ExB.startAt ready s + 1 else ready q)
      (max d (FormalRV.QParam.ExB.startAt ready s + 1)) = _
  -- ⚠ the `ready` field needs no work: `readyAfter` unfolds to exactly `ExB`'s lambda.
  rw [htick]
  rfl

theorem exB_run_eq : ∀ (l : List (List Nat)) (ready : Nat → Nat) (d : Nat),
    (FormalRV.QParam.ExB.Sched.run l ⟨ready, d⟩).depth = (asapAcc (d, ready) l).1 := by
  intro l
  induction l with
  | nil => intro ready d; rfl
  | cons s r ih =>
      intro ready d
      show (FormalRV.QParam.ExB.Sched.run r (FormalRV.QParam.ExB.Sched.step ⟨ready, d⟩ s)).depth = _
      rw [exB_step_eq]
      exact ih (readyAfter ready s) (max d (tickOf ready s))

/-- ★★ **`ExB.gateDepth` IS the canonical depth.**  Here there is NO `getD`: `ExB.opWires` maps over
    the `Option`, so the refusal survives and the equality is on the nose. -/
theorem exB_gateDepth_eq (env : VarEnv) (aenv : ArrEnv) (c : Circ) :
    FormalRV.QParam.ExB.gateDepth env aenv c = circDepth? env aenv c := by
  show (FormalRV.QParam.ExB.opWires env aenv c).map FormalRV.QParam.ExB.depthOfOps = _
  rw [FormalRV.QParam.ExB.opWires, circDepth?, Option.map_map]
  cases opSupports env aenv 0 [] [] c with
  | none => rfl
  | some sups =>
      show some (FormalRV.QParam.ExB.depthOfOps (sups.map Prod.snd)) = _
      rw [FormalRV.QParam.ExB.depthOfOps]
      show some (FormalRV.QParam.ExB.Sched.run (sups.map Prod.snd)
        ⟨fun _ => 0, 0⟩).depth = _
      rw [exB_run_eq, ← asapDepth_eq_acc]
      rfl

/-! ## §4. The census, as a theorem: three names, one function -/

/-- ★★★★★ **THE MERGE, IN ONE STATEMENT.**  The three all-gate depth functions that fold this
    repository's canonical extractor are ONE function.  ⚠ `ExE.circLayerDepth` is deliberately absent
    — see this module's header; it folds a second extractor and is not yet bridged. -/
theorem all_gate_depth_is_one (env : VarEnv) (aenv : ArrEnv) (c : Circ) :
    FormalRV.QParam.ExA.circDepth? env aenv c = circDepth? env aenv c
      ∧ FormalRV.QParam.ExB.gateDepth env aenv c = circDepth? env aenv c
      ∧ FormalRV.QParam.ExH.circDepth env aenv c = (circDepth? env aenv c).getD 0 :=
  ⟨exA_circDepth_eq env aenv c, exB_gateDepth_eq env aenv c, exH_circDepth_eq env aenv c⟩

#verify_clean FormalRV.QParam.DepthOne.exA_dep_eq
#verify_clean FormalRV.QParam.DepthOne.exA_asapDepth_eq
#verify_clean FormalRV.QParam.DepthOne.exA_circDepth_eq
#verify_clean FormalRV.QParam.DepthOne.stepAll_eq
#verify_clean FormalRV.QParam.DepthOne.schedAll_eq
#verify_clean FormalRV.QParam.DepthOne.exH_circDepth_eq
#verify_clean FormalRV.QParam.DepthOne.exB_step_eq
#verify_clean FormalRV.QParam.DepthOne.exB_run_eq
#verify_clean FormalRV.QParam.DepthOne.exB_gateDepth_eq
#verify_clean FormalRV.QParam.DepthOne.all_gate_depth_is_one


/-! ## §5. ⚠⚠ **`ExE.circLayerDepth` CANNOT BE BRIDGED — IT DISAGREES.**

★ The fourth all-gate depth is not a re-implementation of the same analysis; it is a DIFFERENT one,
and on a program with a `cif` it returns a different number.  Two arms of `ExE.cellsOf`
(`ExE_Loops.lean:1076`) diverge from `Layering.opSupports` (§1):

  1. **`.cif` EMITS A SPURIOUS OPERATION.**  `cellsOf` returns `[c] :: cs.map (c :: ·)` — an extra
     cell `[c]` for the classical read, on top of adding `c` to every body cell.  `opSupports` adds
     `c` to `deps` and emits NO extra operation.  So every `cif` costs `ExE` one extra ASAP layer.
  2. **`cellsOf` NEVER REFUSES WHERE `opSupports` DOES.**  `opSupports` refuses a `.cif` under a
     quantum control, a `.measure` under any control, and an `.Rz` under two or more; `cellsOf` has
     no `ctrls` parameter at all and accepts all three.

⇒ **the merge for `ExE` is a DELETION, not a bridge theorem.**  `Circ.mzRecord` is
`measure ⨾ cif …` (`GateLang.lean:450`), so every record band in the suite hits arm 1 — this is not
an exotic corner.  The disagreement used to be an `#eval` in an audit scratch file that printed it
into the build log where nothing asserted it; the two theorems below are those `#eval`s turned into
claims, which is why that scratch file has been deleted.

⚠ The first is a NEGATIVE CONTROL and it is what makes the second ATTRIBUTABLE: on three disjoint
`H`s the two models agree, so the gap at `probeCif` is the `cif` arm and not a constant offset. -/

private def probeH : Circ := Circ.H (.lit 0) ⨾ Circ.H (.lit 1) ⨾ Circ.H (.lit 2)
private def probeCif : Circ :=
  Circ.measure (.lit 0) (.lit 5) ⨾ Circ.cif (.lit 5) (Circ.X (.lit 1))

/-- The control: with no `cif`, the two models agree. -/
theorem exE_agrees_without_cif :
    FormalRV.QParam.ExE.circLayerDepth [] [] probeH = some 1
      ∧ circDepth? [] [] probeH = some 1 := ⟨rfl, rfl⟩

/-- ★★ **THE DISAGREEMENT, COMPILED.**  One `cif`, one extra layer. -/
theorem exE_disagrees_on_cif :
    FormalRV.QParam.ExE.circLayerDepth [] [] probeCif = some 3
      ∧ circDepth? [] [] probeCif = some 2 := ⟨rfl, rfl⟩

/-- ★★★ **THE FOURTH MODEL IS NOT THE CANONICAL ONE**, as a single statement. -/
theorem exE_circLayerDepth_ne_circDepth :
    FormalRV.QParam.ExE.circLayerDepth [] [] probeCif ≠ circDepth? [] [] probeCif := by
  rw [exE_disagrees_on_cif.1, exE_disagrees_on_cif.2]
  exact fun h => absurd (Option.some.inj h) (by omega)

#verify_clean FormalRV.QParam.DepthOne.exE_agrees_without_cif
#verify_clean FormalRV.QParam.DepthOne.exE_disagrees_on_cif
#verify_clean FormalRV.QParam.DepthOne.exE_circLayerDepth_ne_circDepth

end FormalRV.QParam.DepthOne

/-! ## §6. ★★★ **THE RIPPLE RULE** — a strict generalisation of `ExG.layerWidthsOf_serial`.

⚠ `ExG.layerWidthsOf_serial` requires ONE wire present in EVERY operation.  Real programs are not
shaped like that: Grover's elaborate opens with an `H` band contributing pairwise-disjoint
singletons, so no such wire exists and that rule is uninstantiable there.  What Grover's AND chain
DOES satisfy is weaker and enough — each operation shares a wire with its PREDECESSOR (`CCX 0 1 anc`,
then `CCX (j+1) (anc+j−1) (anc+j)`), a RIPPLE rather than a common wire.

★ Lives here, not in an `Exercise` spec file: nothing below mentions Grover, and a general
scheduling rule parked in a spec file is how the depth models fragmented in the first place. -/

/-! # §A-§D. THE GENERAL RULE.  Nothing here mentions Grover. -/

namespace FormalRV.Shor.Program.Layering.Serial

open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.GateLang

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §A. Scheduler helpers — ⚠ DUPLICATES of `FormalRV.QParam.ExG`; delete on integration. -/

theorem getD_modify_cases (arr : Array Nat) (i q v : Nat) :
    (arr.modify i (fun _ => v)).getD q 0 = v
    ∨ (arr.modify i (fun _ => v)).getD q 0 = arr.getD q 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
  by_cases h : i = q
  · subst h
    cases arr[i]? with
    | none => right; simp
    | some w => left; simp
  · right; simp [h]

theorem getD_modify_eq (arr : Array Nat) (i v : Nat) (h : i < arr.size) :
    (arr.modify i (fun _ => v)).getD i 0 = v := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  simp [Array.getElem?_eq_getElem h]

theorem getD_modify_ne (arr : Array Nat) (i q v : Nat) (h : i ≠ q) :
    (arr.modify i (fun _ => v)).getD q 0 = arr.getD q 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
  simp [h]

theorem getD_replicate_zero (n q : Nat) : (Array.replicate n 0).getD q 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem foldl_modify_size (v : Nat) : ∀ (s : List Nat) (arr : Array Nat),
    (s.foldl (fun a i => a.modify i (fun _ => v)) arr).size = arr.size := by
  intro s
  induction s with
  | nil => intro arr; rfl
  | cons a t ih => intro arr; rw [List.foldl_cons, ih, Array.size_modify]

theorem foldl_modify_notMem (v : Nat) : ∀ (s : List Nat) (arr : Array Nat) (q : Nat),
    q ∉ s → (s.foldl (fun a i => a.modify i (fun _ => v)) arr).getD q 0 = arr.getD q 0 := by
  intro s
  induction s with
  | nil => intro arr q _; rfl
  | cons a t ih =>
      intro arr q hq
      have hane : a ≠ q := by
        intro h; subst h; exact hq (List.mem_cons_self ..)
      rw [List.foldl_cons, ih _ q (fun hm => hq (List.mem_cons_of_mem _ hm)),
        getD_modify_ne _ _ _ _ hane]

theorem foldl_modify_mem (v : Nat) : ∀ (s : List Nat) (arr : Array Nat) (q : Nat),
    q ∈ s → q < arr.size → (s.foldl (fun a i => a.modify i (fun _ => v)) arr).getD q 0 = v := by
  intro s
  induction s with
  | nil => intro _ q hq _; exact absurd hq (by simp)
  | cons a t ih =>
      intro arr q hq hlt
      rw [List.foldl_cons]
      by_cases hqt : q ∈ t
      · exact ih _ q hqt (by rw [Array.size_modify]; exact hlt)
      · rcases List.mem_cons.mp hq with h | h
        · subst h
          rw [foldl_modify_notMem v t _ q hqt, getD_modify_eq _ _ _ hlt]
        · exact absurd h hqt

theorem foldl_modify_cases (v : Nat) : ∀ (s : List Nat) (arr : Array Nat) (q : Nat),
    (s.foldl (fun a i => a.modify i (fun _ => v)) arr).getD q 0 = v
    ∨ (s.foldl (fun a i => a.modify i (fun _ => v)) arr).getD q 0 = arr.getD q 0 := by
  intro s
  induction s with
  | nil => intro arr q; exact Or.inr rfl
  | cons a t ih =>
      intro arr q
      rw [List.foldl_cons]
      rcases ih (arr.modify a (fun _ => v)) q with h | h
      · exact Or.inl h
      · rcases getD_modify_cases arr a q v with h2 | h2
        · exact Or.inl (h.trans h2)
        · exact Or.inr (h.trans h2)

theorem foldl_max_le (r : Nat → Nat) (B : Nat) (hle : ∀ q, r q ≤ B) :
    ∀ (s : List Nat) (acc : Nat), acc ≤ B → s.foldl (fun m q => max m (r q)) acc ≤ B := by
  intro s
  induction s with
  | nil => intro acc h; exact h
  | cons a t ih => intro acc h; exact ih _ (Nat.max_le.mpr ⟨h, hle a⟩)

theorem le_foldl_max (r : Nat → Nat) : ∀ (s : List Nat) (acc : Nat),
    acc ≤ s.foldl (fun m q => max m (r q)) acc := by
  intro s
  induction s with
  | nil => intro acc; exact Nat.le_refl _
  | cons a t ih => intro acc; exact Nat.le_trans (Nat.le_max_left acc (r a)) (ih _)

theorem mem_le_foldl_max (r : Nat → Nat) : ∀ (s : List Nat) (acc q : Nat), q ∈ s →
    r q ≤ s.foldl (fun m q => max m (r q)) acc := by
  intro s
  induction s with
  | nil => intro _ q hq; exact absurd hq (by simp)
  | cons a t ih =>
      intro acc q hq
      rcases List.mem_cons.mp hq with h | h
      · subst h; exact Nat.le_trans (Nat.le_max_right acc (r q)) (le_foldl_max r t _)
      · exact ih _ q h

theorem stepSched_toff (st : SchedSt) (s : List Nat) :
    stepSched st (true, s)
      = { ready := s.foldl (fun a q => a.modify q
              (fun _ => s.foldl (fun m q => max m (st.ready.getD q 0)) 0 + 1)) st.ready
        , counts :=
            if s.foldl (fun m q => max m (st.ready.getD q 0)) 0 + 1 ≤ st.counts.size
            then st.counts.modify (s.foldl (fun m q => max m (st.ready.getD q 0)) 0 + 1 - 1)
                   (· + 1)
            else st.counts.push 1 } := rfl

theorem stepSched_cliff (st : SchedSt) (s : List Nat) :
    stepSched st (false, s)
      = { st with ready := s.foldl (fun a q => a.modify q
              (fun _ => s.foldl (fun m q => max m (st.ready.getD q 0)) 0)) st.ready } := rfl

/-! ## §B. ★★ THE MOVING-FRONTIER INVARIANT

`T` = Toffolis already scheduled, `p` = support of the last of them (`none` before the first).

* `dom`   — no wire is ever ahead of `T`.
* `front` — every IN-RANGE wire of the last Toffoli sits exactly AT `T`, so a new Toffoli meeting
  that frontier reads `m = T` and lands at `T+1`, i.e. in a NEW layer.
* `cnt`   — the histogram so far is `T` ones, hence `counts.size = T`, hence `t = T+1 > size`
  forces the `push 1` branch of `stepSched` and never `modify (·+1)`.  THAT is "no second Toffoli
  in an existing layer", read straight off the scheduler.

⚠ `front` is guarded by `q < bound`: `stepSched` writes through `Array.modify`, a NO-OP out of
range (the silent under-reporting `Layering.lean:171` warns about).  It is why the shared wire in
`Ripple` must be in range. -/

/-- Scheduler-state invariant: `T` Toffolis done, frontier `p`, nothing ahead of `T`. -/
structure RippleInv (bound T : Nat) (p : Option (List Nat)) (st : SchedSt) : Prop where
  size  : st.ready.size = bound
  dom   : ∀ q, st.ready.getD q 0 ≤ T
  cnt   : st.counts.toList = List.replicate T 1
  front : ∀ l, p = some l → ∀ q ∈ l, q < bound → st.ready.getD q 0 = T
  zero  : p = none → T = 0

/-- ★★ A TAGGED OPERATION THAT MEETS THE FRONTIER OPENS A NEW LAYER — and becomes the frontier. -/
theorem stepSched_ripple_toff (bound T : Nat) (p : Option (List Nat)) (st : SchedSt)
    (s : List Nat) (hinv : RippleInv bound T p st)
    (hshare : ∀ l, p = some l → ∃ w, w ∈ l ∧ w ∈ s ∧ w < bound) :
    RippleInv bound (T + 1) (some s) (stepSched st (true, s)) := by
  obtain ⟨hsz, hdom, hcnt, hfront, hzero⟩ := hinv
  have hmle : s.foldl (fun m q => max m (st.ready.getD q 0)) 0 ≤ T :=
    foldl_max_le (fun q => st.ready.getD q 0) T hdom s 0 (Nat.zero_le _)
  have hmge : T ≤ s.foldl (fun m q => max m (st.ready.getD q 0)) 0 := by
    cases hp : p with
    | none => rw [hzero hp]; exact Nat.zero_le _
    | some l =>
        obtain ⟨w, hwl, hws, hwb⟩ := hshare l hp
        calc T = st.ready.getD w 0 := (hfront l hp w hwl hwb).symm
        _ ≤ _ := mem_le_foldl_max (fun q => st.ready.getD q 0) s 0 w hws
  have hm : s.foldl (fun m q => max m (st.ready.getD q 0)) 0 = T := Nat.le_antisymm hmle hmge
  have hcsz : st.counts.size = T := by rw [← Array.length_toList, hcnt, List.length_replicate]
  rw [stepSched_toff, hm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (foldl_modify_size (T + 1) s st.ready).trans hsz
  · intro q
    rcases foldl_modify_cases (T + 1) s st.ready q with h | h
    · exact Nat.le_of_eq h
    · exact Nat.le_trans (Nat.le_of_eq h) (Nat.le_trans (hdom q) (Nat.le_succ _))
  · have hif : ¬ (T + 1 ≤ st.counts.size) := by omega
    show (if T + 1 ≤ st.counts.size then st.counts.modify (T + 1 - 1) (· + 1)
            else st.counts.push 1).toList = _
    rw [if_neg hif, Array.toList_push, hcnt, ← List.replicate_succ']
  · intro l hl q hq hqb
    obtain rfl : s = l := Option.some_inj.mp hl
    exact foldl_modify_mem _ s st.ready q hq (by rw [hsz]; exact hqb)
  · intro h; exact absurd h (by simp)

/-- ★★ A CLIFFORD OPERATION IMPOSES NO CONDITION.  It can only pull wires UP to the maximum of its
    own support, which `dom` already bounds by `T`, so it neither opens a layer nor moves the
    frontier off `T`.  ⚠ THIS is what lets Grover's opening `H` band — disjoint singletons, no
    shared wire anywhere — through an argument `ExG.layerWidthsOf_serial` cannot state. -/
theorem stepSched_ripple_cliff (bound T : Nat) (p : Option (List Nat)) (st : SchedSt)
    (s : List Nat) (hinv : RippleInv bound T p st) :
    RippleInv bound T p (stepSched st (false, s)) := by
  obtain ⟨hsz, hdom, hcnt, hfront, hzero⟩ := hinv
  have hmle : s.foldl (fun m q => max m (st.ready.getD q 0)) 0 ≤ T :=
    foldl_max_le (fun q => st.ready.getD q 0) T hdom s 0 (Nat.zero_le _)
  rw [stepSched_cliff]
  refine ⟨?_, ?_, hcnt, ?_, hzero⟩
  · exact (foldl_modify_size _ s st.ready).trans hsz
  · intro q
    rcases foldl_modify_cases (s.foldl (fun m q => max m (st.ready.getD q 0)) 0) s st.ready q
      with h | h
    · exact Nat.le_trans (Nat.le_of_eq h) hmle
    · exact Nat.le_trans (Nat.le_of_eq h) (hdom q)
  · intro l hl q hq hqb
    by_cases hqs : q ∈ s
    · refine (foldl_modify_mem _ s st.ready q hqs (by rw [hsz]; exact hqb)).trans ?_
      refine Nat.le_antisymm hmle ?_
      calc T = st.ready.getD q 0 := (hfront l hl q hq hqb).symm
      _ ≤ _ := mem_le_foldl_max (fun q => st.ready.getD q 0) s 0 q hqs
    · exact (foldl_modify_notMem _ s st.ready q hqs).trans (hfront l hl q hq hqb)

/-! ## §C. ★★★ THE RIPPLE PREDICATE AND THE SERIALISATION RULE -/

/-- **THE RIPPLE CONDITION.**  Walk the supports list in program order carrying `p` = the support
    of the last Toffoli-tagged operation: every Toffoli-tagged operation must share an IN-RANGE
    wire with `p`.  Clifford operations are skipped.

    ⚠ A predicate on a CONCRETE list, deliberately: `∀ L, opSupports … = some L → …` is satisfied
    by a REFUSED walk and is the trap this shape avoids. -/
def Ripple (bound : Nat) : Option (List Nat) → List (Bool × List Nat) → Prop
  | _, []                => True
  | p, (true,  s) :: r   => (∀ l, p = some l → ∃ w, w ∈ l ∧ w ∈ s ∧ w < bound)
                              ∧ Ripple bound (some s) r
  | p, (false, _) :: r   => Ripple bound p r

theorem Ripple_nil (bound : Nat) (p : Option (List Nat)) : Ripple bound p [] := trivial

theorem Ripple_true (bound : Nat) (p : Option (List Nat)) (s : List Nat)
    (r : List (Bool × List Nat)) :
    Ripple bound p ((true, s) :: r)
      ↔ (∀ l, p = some l → ∃ w, w ∈ l ∧ w ∈ s ∧ w < bound) ∧ Ripple bound (some s) r := Iff.rfl

theorem Ripple_false (bound : Nat) (p : Option (List Nat)) (s : List Nat)
    (r : List (Bool × List Nat)) :
    Ripple bound p ((false, s) :: r) ↔ Ripple bound p r := Iff.rfl

/-- The fold, at an ARBITRARY starting frontier and count — which is what makes the induction go
    through, exactly as `Layering.asapAcc_fst` needs an arbitrary starting accumulator. -/
theorem foldl_stepSched_ripple (bound : Nat) :
    ∀ (sups : List (Bool × List Nat)) (p : Option (List Nat)) (T : Nat) (st : SchedSt),
      Ripple bound p sups → RippleInv bound T p st →
      ∃ p', RippleInv bound (T + sups.countP (fun op => op.1)) p' (sups.foldl stepSched st) := by
  intro sups
  induction sups with
  | nil => intro p T st _ hinv; exact ⟨p, by simpa using hinv⟩
  | cons a t ih =>
      intro p T st hrip hinv
      obtain ⟨b, s⟩ := a
      cases b with
      | true =>
          obtain ⟨hsh, hrest⟩ := (Ripple_true bound p s t).mp hrip
          obtain ⟨p', h⟩ := ih (some s) (T + 1) (stepSched st (true, s)) hrest
            (stepSched_ripple_toff bound T p st s hinv hsh)
          refine ⟨p', ?_⟩
          have harith : T + ((true, s) :: t).countP (fun op => op.1)
              = (T + 1) + t.countP (fun op => op.1) := by simp; omega
          rw [List.foldl_cons, harith]
          exact h
      | false =>
          have hrest := (Ripple_false bound p s t).mp hrip
          obtain ⟨p', h⟩ := ih p T (stepSched st (false, s)) hrest
            (stepSched_ripple_cliff bound T p st s hinv)
          refine ⟨p', ?_⟩
          have harith : T + ((false, s) :: t).countP (fun op => op.1)
              = T + t.countP (fun op => op.1) := by simp
          rw [List.foldl_cons, harith]
          exact h

/-- ★★★★★ **THE RIPPLE SERIALISATION RULE.**  If every Toffoli-tagged operation shares an in-range
    wire with the PREVIOUS Toffoli-tagged one, the ASAP layer histogram is exactly `toffCount`
    layers of width one.  No two Toffolis ever share a layer.

    Strictly generalises `FormalRV.QParam.ExG.layerWidthsOf_serial` — and that claim is now PROVED,
    not asserted: see `Ripple_of_common_wire` in §F. -/
theorem layerWidthsOf_ripple (bound : Nat) (sups : List (Bool × List Nat))
    (h : Ripple bound none sups) :
    layerWidthsOf bound sups = List.replicate (sups.countP (fun op => op.1)) 1 := by
  have hinit : RippleInv bound 0 none { ready := Array.replicate bound 0, counts := #[] } := by
    refine ⟨Array.size_replicate .., fun q => ?_, ?_, ?_, fun _ => rfl⟩
    · exact Nat.le_of_eq (getD_replicate_zero bound q)
    · rfl
    · intro l hl; exact absurd hl (by simp)
  obtain ⟨p', hfin⟩ := foldl_stepSched_ripple bound sups none 0 _ h hinit
  show (sups.foldl stepSched { ready := Array.replicate bound 0, counts := #[] }).counts.toList = _
  rw [hfin.cnt, Nat.zero_add]

/-! ## §D. ★★★★ THE CIRCUIT-LEVEL READ-OFF -/

theorem foldl_max_replicate_one : ∀ (m acc : Nat), acc ≤ 1 →
    (List.replicate m 1).foldl max acc ≤ 1 := by
  intro m
  induction m with
  | zero => intro acc h; exact h
  | succ j ih =>
      intro acc h
      rw [List.replicate_succ, List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨h, Nat.le_refl 1⟩)

/-- ★★★★ **RIPPLE ⇒ FULLY SERIAL, AT THE CIRCUIT LEVEL.**

    ⚠ REDUNDANCY NOTE (mine, not the submission's): the FIRST conjunct duplicates
    `FormalRV.QParamSpec.Grover.depth_of_width` (`Grover.lean:3839`), which derives the same equation
    from `maxLayerWidth ≤ 1` alone.  On integration keep the WIDTH half here and route depth
    through `grover_depth_of_width` — one rail, not two. -/
theorem depth_and_width_of_ripple (env : VarEnv) (aenv : ArrEnv) (c : Circ)
    (hrip : Ripple (Circ.wireBound env aenv c + 1) none (supportsOf env aenv c)) :
    toffoliDepth env aenv c = (supportsOf env aenv c).countP (fun op => op.1)
      ∧ maxLayerWidth env aenv c ≤ 1 := by
  have h : layerWidths env aenv c
      = List.replicate ((supportsOf env aenv c).countP (fun op => op.1)) 1 :=
    layerWidthsOf_ripple _ _ hrip
  refine ⟨?_, ?_⟩
  · show (layerWidths env aenv c).length = _
    rw [h, List.length_replicate]
  · show (layerWidths env aenv c).foldl max 0 ≤ 1
    rw [h]; exact foldl_max_replicate_one _ 0 (Nat.zero_le 1)

/-! ### §D′. TWO COMPILED CONTROLS ON THE RULE ITSELF -/

/-- ★ POSITIVE: a rippling list WITH an interposed Clifford whose support (`[7]`) is disjoint from
    everything else — the miniature of Grover's `H` band — still serialises. -/
theorem ripple_positive_control :
    layerWidthsOf 10 [(true, [0,1,2]), (false, [7]), (true, [2,3,4]), (true, [4,5,6])]
      = [1, 1, 1] :=
  layerWidthsOf_ripple 10 _ (by
    refine ⟨by simp, ?_⟩
    refine ⟨fun l hl => ⟨2, by cases hl; simp, by simp, by omega⟩, ?_⟩
    exact ⟨fun l hl => ⟨4, by cases hl; simp, by simp, by omega⟩, trivial⟩)

/-- ⚠ NEGATIVE, AND ATTRIBUTABLE: delete the sharing and the SAME scheduler puts two Toffolis in
    one layer.  So `Ripple` is load-bearing. -/
theorem ripple_negative_control :
    layerWidthsOf 10 [(true, [0,1,2]), (true, [3,4,5])] = [2] := rfl

/-! ## §F. ★★ NEW (mine): THE COMPOSITIONAL RUNGS.

`opSupports` is `x ++ y` on `.seq` and a `foldl (· ++ ·)` on `forRange`/`forRangeDown`
(`Layering.lean:115-132`), so `Ripple` splits along the SAME block decomposition §13 already uses
for cost.  These are the two lemmas the submission's §F only sketched. -/

/-- The frontier carried out of a block: the support of its LAST tagged operation, or `p` if it
    has none.  Cliffords are transparent. -/
def lastTagged : Option (List Nat) → List (Bool × List Nat) → Option (List Nat)
  | p, []                => p
  | _, (true,  s) :: r   => lastTagged (some s) r
  | p, (false, _) :: r   => lastTagged p r

theorem lastTagged_append : ∀ (x y : List (Bool × List Nat)) (p : Option (List Nat)),
    lastTagged p (x ++ y) = lastTagged (lastTagged p x) y := by
  intro x
  induction x with
  | nil => intro y p; rfl
  | cons a t ih =>
      intro y p
      obtain ⟨b, s⟩ := a
      cases b <;> simpa [lastTagged] using ih y _

/-- ★★ `Ripple` IS COMPOSITIONAL.  This is what turns the abstract-`n` obligation into a
    per-gadget ledger instead of a symbolic computation of the whole supports list. -/
theorem Ripple_append (bound : Nat) : ∀ (x y : List (Bool × List Nat)) (p : Option (List Nat)),
    Ripple bound p (x ++ y) ↔ Ripple bound p x ∧ Ripple bound (lastTagged p x) y := by
  intro x
  induction x with
  | nil => intro y p; simp [Ripple, lastTagged]
  | cons a t ih =>
      intro y p
      obtain ⟨b, s⟩ := a
      cases b
      · simpa [Ripple, lastTagged] using ih y p
      · simp only [List.cons_append, Ripple, lastTagged, ih y (some s)]
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- ★★ THE "STRICTLY GENERALISES" CLAIM, PROVED.  The submission ASSERTED in prose that `Ripple`
    is weaker than `ExG.layerWidthsOf_serial`'s hypothesis (one wire present in every operation)
    but never compiled it.  Here it is: a common in-range wire across all TAGGED operations gives
    `Ripple`, and `Ripple` additionally does NOT constrain the Clifford operations at all. -/
theorem Ripple_of_common_wire (bound w : Nat) (hwb : w < bound) :
    ∀ (sups : List (Bool × List Nat)) (p : Option (List Nat)),
      (∀ op ∈ sups, op.1 = true → w ∈ op.2) → (∀ l, p = some l → w ∈ l) →
      Ripple bound p sups := by
  intro sups
  induction sups with
  | nil => intro p _ _; trivial
  | cons a t ih =>
      intro p hall hp
      obtain ⟨b, s⟩ := a
      cases b
      · exact ih p (fun op hop => hall op (List.mem_cons_of_mem _ hop)) hp
      · refine ⟨fun l hl => ⟨w, hp l hl, hall (true, s) (List.mem_cons_self ..) rfl, hwb⟩, ?_⟩
        exact ih (some s) (fun op hop => hall op (List.mem_cons_of_mem _ hop))
          (fun l hl => by cases hl; exact hall (true, s) (List.mem_cons_self ..) rfl)

/-! ## §G. ★ NEW (mine): THE RUNG AT THE `Circ` LEVEL — `.seq`. -/

theorem opSupports_seq_eq (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (a b : Circ) (x y : List (Bool × List Nat))
    (ha : opSupports env aenv off ctrls deps a = some x)
    (hb : opSupports env aenv off ctrls deps b = some y) :
    opSupports env aenv off ctrls deps (Circ.seq a b) = some (x ++ y) := by
  show (match opSupports env aenv off ctrls deps a, opSupports env aenv off ctrls deps b with
        | some x, some y => some (x ++ y) | _, _ => none) = _
  rw [ha, hb]

/-- ★ `Ripple` for a `.seq`, with the outgoing frontier tracked so blocks CHAIN.  This is the
    shape a per-gadget ledger consumes. -/
theorem Ripple_seq (bound : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat) (ctrls deps : List Nat)
    (a b : Circ) (x y : List (Bool × List Nat)) (p : Option (List Nat))
    (ha : opSupports env aenv off ctrls deps a = some x)
    (hb : opSupports env aenv off ctrls deps b = some y)
    (hx : Ripple bound p x) (hy : Ripple bound (lastTagged p x) y) :
    ∃ z, opSupports env aenv off ctrls deps (Circ.seq a b) = some z ∧ Ripple bound p z
      ∧ lastTagged p z = lastTagged (lastTagged p x) y := by
  refine ⟨x ++ y, opSupports_seq_eq env aenv off ctrls deps a b x y ha hb,
          (Ripple_append bound x y p).mpr ⟨hx, hy⟩, ?_⟩
  clear ha hb hx hy
  induction x generalizing p with
  | nil => rfl
  | cons c t ih =>
      obtain ⟨bb, s⟩ := c
      cases bb <;> simpa [lastTagged] using ih _

end FormalRV.Shor.Program.Layering.Serial

/-! # §E. THE GROVER READ-OFF -/
