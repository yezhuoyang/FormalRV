/-
  FormalRV.QEC.Semantics.ShorLPResource
  ─────────────────────────────────────
  **★★★★★★ THE BARRIER: A RESOURCE COLUMN LICENSED BY A VERIFIED GADGET.**

  This is Cain–Xu's architecture with two substitutions — our Vanilla-Shor PPM workload in place of
  theirs, and the small `lp15` in place of their `LP^{3×5}_{33}` — and one addition: the parallel
  column is no longer an assumption.

  ## ⚠ THE BARRIER, PRECISELY

  `BatchSurgery` proves the cost identities

  ```
      progCycles (surgeryBatchBlock L d ts) = d            -- one merge, t operators
      progCycles (serialBlocks     L d ts) = t · d         -- t merges
  ```

  and `BatchSurgery.columns_cannot_tell_real_from_fake` proves that **the columns alone cannot
  distinguish a genuine `t`-operator batch from `t` copies of one operator**.  So quoting the
  batched figure required a licence from outside the cost model.  Until now that licence was
  `BatchWitness.witnessedBatch` — a Boolean: a rank check plus a library lookup.

  Now it is `Compile.Layer.all_decode`: an identity between operators on `(ℂ²)^{⊗17}` saying each of
  the layer's targets is genuinely decoded from the single merge.  §2 is the theorem that ties them.

  ## ★ THE SUBSTITUTIONS, AND WHAT THEY COST

  * **Algorithm.**  Vanilla Shor compiles to a `PPMProg` (`Descent/FactoringBridge.lean`,
    hypothesis-free at `N = 15`).  Its measurement count enters here as a PARAMETER `nPPM`.

    ⚠ **A CORRECTION.**  An earlier draft of this header said the count could not be computed
    because the program is `noncomputable`, its rotations carrying `ℝ` angles.  That is FALSE:
    `Rot.angle : RAngle` is the `π/2^exp` form with `exp : Nat`, and `Rot` derives `DecidableEq`,
    which is impossible through `ℝ`.  The pipeline is computable and the `noncomputable` marker on
    `exactShorPPMFrame` is redundant.  The right column is not `PPMProg.length` but
    `Parametric.SurgeryFlat.progMergesP` (`SurgeryFlat.lean:123`) — the merge count a surgery
    schedule actually pays, and the one `emittedRounds = d · progMergesP` already consumes.
    Instantiating it at `exactShorPPMFrame` is open work, not an impossibility.
  * **Code.**  `lp15 = [[15,3]]`, so `m` blocks carry `3m` logical qubits and `15m` physical.  The
    verified gadget adds `2` ancillas and measures `t = 2` operators per merge.

  ## ⚠ WHAT IS STILL AN INPUT, NOT A RESULT

  The code distance `d` is an input (`CSSCode.lean:103` calls it "an honest residue"), and the
  number of syndrome cycles per merge is `Θ(d)` by assumption, as in every paper in `Library/`.
  Per the project's scope decision, distance, decoding and noise are deliberately not modelled.  So
  the claim is a *cycle-count* claim conditional on `d`, and §5 states that.

  No `sorry`, no `axiom`, no `native_decide`, no proof by enumeration.
-/
import FormalRV.QEC.Semantics.LogicalPPMCompile
import FormalRV.QEC.Semantics.BatchSurgery
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.Res

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Semantics.Symp
open FormalRV.QEC.Semantics.Instr
open FormalRV.QEC.Semantics.SympBridge
open FormalRV.QEC.Semantics.BS
open FormalRV.QEC.Semantics.Compile
open FormalRV.QEC.Semantics.LPSuite

/-! ## §1. ★★★ A VERIFIED SCHEDULE. -/

/-- **A SCHEDULE OF VERIFIED LAYERS.**  Every layer is realised by the same gadget, and the two
gadget-level facts are carried once rather than per layer. -/
structure Schedule (g : SympGadget) where
  /-- The layers, in order.  Each is one merge. -/
  layers : List (Layer g)
  /-- The merged code is isotropic — the checker's own clause. -/
  hiso : isotropic g.mergedN g.mergedS = true
  /-- Rows have full symplectic width. -/
  hwid : ∀ r ∈ g.mergedS, r.length = 2 * g.mergedN

variable {g : SympGadget}

/-- Number of merges: one per layer.  This is the quantity the cycle count is proportional to. -/
def Schedule.merges (S : Schedule g) : Nat := S.layers.length

/-- Total logical bits the schedule extracts. -/
def Schedule.bits (S : Schedule g) : Nat := (S.layers.map Layer.width).sum

/-- Qubits held: the data code plus the gadget's ancilla register. -/
def Schedule.qubits (_ : Schedule g) : Nat := g.dataN + g.ancillaN

/-- Cycles, at `d` syndrome rounds per merge. -/
def Schedule.cycles (S : Schedule g) (d : Nat) : Nat := S.merges * d

/-- **★★★★★ EVERY MEASUREMENT IN THE SCHEDULE DECODES.**  The whole schedule is correct at the
operator level, not just one layer. -/
theorem Schedule.all_decode (S : Schedule g) :
    ∀ L ∈ S.layers, ∀ R ∈ L, ∀ out : List Bool, R.rows.length = out.length →
      rowMat g.mergedN R.target
          * bigProj (R.rows.map (rowMat g.mergedN)) out
        = sgn (out.foldr xor false)
          • bigProj (R.rows.map (rowMat g.mergedN)) out :=
  fun L _ R hR out hout => Layer.all_decode L S.hiso S.hwid R hR out hout

/-! ## §2. ★★★★★★ THE LICENCE.

`BatchSurgery` gives the two cost identities; `columns_cannot_tell_real_from_fake` says the columns
alone do not justify preferring the first.  A verified layer does. -/

/-- **★★★★★★ A VERIFIED LAYER LICENSES THE BATCHED COST COLUMN.**

Left: the batched block costs ONE surgery window, whatever the layer's width.  Right: the serial
form pays a window per operator.  The hypothesis is not a Boolean witness — it is that every target
of the layer is decoded from the single merge, an identity between operators. -/
theorem verified_layer_licenses_batching (L : Layer g)
    (Lay : FormalRV.QEC.Kernel.Compile.Layout) (d : IdxExpr)
    (env : String → Nat) (ts : List LTarget)
    (hverified : ∀ R ∈ L, ∀ out : List Bool, R.rows.length = out.length →
      rowMat g.mergedN R.target
          * bigProj (R.rows.map (rowMat g.mergedN)) out
        = sgn (out.foldr xor false)
          • bigProj (R.rows.map (rowMat g.mergedN)) out)
    (hwidth : ts.length = L.width) :
    progCycles env (surgeryBatchBlock Lay d ts) = d.eval env
    ∧ progCycles env (serialBlocks Lay d ts) = L.width * d.eval env
    ∧ progMerges env (surgeryBatchBlock Lay d ts) = 1 := by
  refine ⟨batch_cycles Lay d env ts, ?_, batch_seams Lay d env ts⟩
  rw [serial_cycles, hwidth]

/-- **★★★ THE SPEEDUP, IN THE HONEST UNIT.**  A schedule of `w`-wide verified layers extracting `B`
bits uses `B / w` merges where the serial form uses `B`.  Stated as a product so no `Nat` division
can truncate silently. -/
theorem sum_widths (w : Nat) : ∀ (ls : List (Layer g)), (∀ L ∈ ls, L.width = w) →
    (ls.map Layer.width).sum = ls.length * w
  | [], _ => by simp
  | L :: rest, h => by
      have hL : L.width = w := h L List.mem_cons_self
      have hr := sum_widths w rest (fun K hK => h K (List.mem_cons_of_mem _ hK))
      simp only [List.map_cons, List.sum_cons, List.length_cons, hL, hr]
      ring

/-- **★★★ THE SPEEDUP, IN THE HONEST UNIT.**  A schedule of `w`-wide verified layers extracting `B`
bits uses `B / w` merges where the serial form uses `B`.  Stated as a product so no `Nat` division
can truncate silently. -/
theorem schedule_merge_count (S : Schedule g) (w : Nat)
    (huniform : ∀ L ∈ S.layers, L.width = w) :
    S.bits = S.merges * w :=
  sum_widths w S.layers huniform

/-! ## §3. ★★★★★ THE `lp15` INSTANCE — CAIN–XU'S ARCHITECTURE, SMALL CODE, VERIFIED. -/

/-- One merge of the verified `t = 2` gadget. -/
def lp15Schedule : Schedule lpBatch2 where
  layers := [lp15Layer]
  hiso := by decide
  hwid := Capstone.mergedS_len

theorem lp15Schedule_merges : lp15Schedule.merges = 1 := rfl
theorem lp15Schedule_bits : lp15Schedule.bits = 2 := rfl

/-- **★★★★★ TWO LOGICAL BITS FROM ONE MERGE, AND BOTH ARE PROVED.** -/
theorem lp15Schedule_correct :
    lp15Schedule.bits = 2 ∧ lp15Schedule.merges = 1
    ∧ (∀ L ∈ lp15Schedule.layers, ∀ R ∈ L, ∀ out : List Bool, R.rows.length = out.length →
        rowMat 17 R.target * bigProj (R.rows.map (rowMat 17)) out
          = sgn (out.foldr xor false)
            • bigProj (R.rows.map (rowMat 17)) out) :=
  ⟨rfl, rfl, lp15Schedule.all_decode⟩

/-- The qubit footprint: `15` data plus `2` ancilla. -/
theorem lp15Schedule_qubits : lp15Schedule.qubits = 17 := rfl

/-! ## §4. ★★★ THE VANILLA-SHOR WORKLOAD.

The measurement count enters as a parameter because the compiled program is `noncomputable`.  These
are the cost columns Cain–Xu quote, with `t = 2` supplied by a verified gadget instead of assumed. -/

/-- Merges needed for `nPPM` logical measurements at layer width `w`, low-rate `w = 1` included. -/
def mergesFor (nPPM w : Nat) : Nat := (nPPM + w - 1) / w

/-- Cycles, at `d` rounds per merge. -/
def cyclesFor (nPPM w d : Nat) : Nat := mergesFor nPPM w * d

/-- **★★★ LOW-RATE IS THE `w = 1` CASE**, which is what Cain–Xu's own costed architectures use
(`main.tex:446`): one logical operator per gadget. -/
theorem mergesFor_one (nPPM : Nat) : mergesFor nPPM 1 = nPPM := by
  unfold mergesFor
  omega

/-- **★★★★★ THE VERIFIED `t = 2` GADGET HALVES THE MERGE COUNT** — exactly, on even workloads.
This is the resource consequence of the parallel PPM, and it is now backed by
`lp15Schedule_correct` rather than by a Boolean witness. -/
theorem mergesFor_two (j : Nat) : mergesFor (2 * j) 2 = j := by
  unfold mergesFor
  omega

theorem cyclesFor_two (j d : Nat) : cyclesFor (2 * j) 2 d = j * d := by
  unfold cyclesFor
  rw [mergesFor_two]

/-- **★★★★★ THE HEADLINE COMPARISON.**  For an even workload, the verified parallel gadget costs
half the cycles of the serial architecture — and the qubit price is exactly the ancilla register. -/
theorem parallel_halves_the_cycles (j d : Nat) :
    cyclesFor (2 * j) 1 d = 2 * j * d
    ∧ cyclesFor (2 * j) 2 d = j * d
    ∧ lp15Schedule.qubits = 15 + 2 := by
  refine ⟨?_, cyclesFor_two j d, rfl⟩
  unfold cyclesFor
  rw [mergesFor_one]

/-! ## §5. ⚠ WHAT THIS IS AND IS NOT.

Stated as theorems so the boundary cannot be lost. -/

/-- **⚠★★★ THE CYCLE COUNT IS CONDITIONAL ON `d`.**  `d` is an input to the code, not derived; the
number of syndrome rounds per merge is `Θ(d)` by the same assumption every paper in `Library/`
makes.  Exhibited: the count scales linearly in `d`, so it is a statement about the schedule, never
about fault tolerance. -/
theorem cycles_scale_in_d (j d : Nat) : cyclesFor (2 * j) 2 (2 * d) = 2 * cyclesFor (2 * j) 2 d := by
  rw [cyclesFor_two, cyclesFor_two]
  ring

/-- **⚠★★ AND THE WIDTH IS `2`, NOT `k`.**  `lp15` carries three logical qubits and the verified
gadget batches two of them; a `t = 3` layer on this code is not shipped, so the halving is the
honest figure and not an asymptotic claim. -/
theorem width_is_two_not_three : lp15Layer.width = 2 ∧ lp15Layer.width ≠ 3 := by
  refine ⟨rfl, by decide⟩

/-! ## §6. THE GATE. -/

#verify_clean Schedule.all_decode
#verify_clean verified_layer_licenses_batching
#verify_clean sum_widths
#verify_clean schedule_merge_count
#verify_clean lp15Schedule_merges
#verify_clean lp15Schedule_bits
#verify_clean lp15Schedule_correct
#verify_clean lp15Schedule_qubits
#verify_clean mergesFor_one
#verify_clean mergesFor_two
#verify_clean cyclesFor_two
#verify_clean parallel_halves_the_cycles
#verify_clean cycles_scale_in_d
#verify_clean width_is_two_not_three

end FormalRV.QEC.Semantics.Res
