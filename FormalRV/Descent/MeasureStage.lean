/-
  FormalRV.Descent.MeasureStage
  ─────────────────────────────
  **THE FINAL STAGE OF `shorProgram`: `prim "measure_phase" [m]`, AND HOW IT COMPOSES.**

  `FormalRV/Shor/Program/ShorFull.lean:33` ends with `prim "measure_phase" [var "m"]`.
  `Descent.Prims` §2 gives that stage a body (`measurePhase`) and a PPM realisation

      measurePhasePPM a s m := lowerEGate a s (mzList (sweepWires m))

  and proves its slot count, its magic count and a per-branch basis-state semantics.
  What `Prims` does NOT do is say anything about the stage IN CONTEXT — the sweep only ever
  runs AFTER the unitary stages (H layer ⨾ oracle ⨾ IQFT), whose PPM image is
  `lowerFlat n outs.length (qpeRots (k+1) (gateRots oracleG))` and whose per-branch semantics is
  `lowerShorQPE_denote` (PauliRotation/Compiler/ToPPM/GadgetLowering.lean:203).

  This module supplies exactly the missing piece: the sweep's **normal form**, its
  **well-formedness from a slot base**, and its **composition law**, and then welds it onto
  `lowerShorQPE_denote`'s conclusion.

    §1  NUMERIC VALIDATION FIRST (`#guard`) — statement counts, slot counts, `wf`, magic = 0
        at m = 1, 2, 3, plus the normal form and the concatenation recursion, checked by
        evaluation BEFORE any of it is proved.
    §2  **The normal form**: `measurePhasePPM a s (m+1) = measurePhasePPM a s m ++ lowerMz (s+m) m`
        — the sweep is a left-nested concatenation of per-wire blocks, wire `i` at slot `s+i`.
        Everything below is an induction over this one equation.
    §3  **Well-formedness**: `measurePhasePPM_wfFrom` (from any slot base `s`), `measurePhasePPM_wf`
        (from 0), and — the one the capstone needs — `wf_append_sweep`: appending the sweep to a
        well-formed unitary-stage program at the RIGHT slot base keeps the whole program
        well-formed.
    §4  **Resource**: `cwidth = m` outcome slots, `2m` statements, ZERO magic (measurement is
        free).  `cwidth`/`magicT` are re-exported from `Prims`; the length is proved here.
    §5  **THE COMPOSITION THEOREM** (`progDenote_append_sweep`, `progDenote_append_sweep_mulVec`):
        for ANY prefix program `P` and the sweep placed at the slot base `P` leaves behind,
        `progDenote (P ++ M)` factors as `M`'s denotation on the trace `P` extended, times `P`'s.
        This is `progDenote_append'` specialised so that the slot bookkeeping matches
        `measurePhasePPM`'s own convention — the point where an off-by-one would silently make the
        sweep read the WRONG outcome slots.
    §6  **THE SEMANTIC CONTENT of the sweep**, lifted from `lowerMz_denote_basis` wire by wire:
        on a basis state the sweep is a 0/1 **branch selector** — it returns `|x⟩` with the low
        `m` wires cleared when the outcome trace agrees with `x` on every phase wire, and the ZERO
        vector otherwise (`measurePhasePPM_denote_basis_exact`).  This STRENGTHENS `Prims`'
        `measurePhasePPM_denote_basis`, which leaves the scalar existentially quantified.
    §7  **The consequence that survives past the basis**: every matrix ENTRY of the sweep into a
        row whose low `m` bits are not all zero vanishes, hence for an ARBITRARY input vector the
        output has the phase register cleared on every branch (`measurePhasePPM_mulVec_clears`).
        This is the bridge that lets §8 say something about the QPE output state, which is NOT a
        basis state.
    §8  **THE WELD**: `lowerShorQPE_then_sweep` — the full compiled program
        `lowerFlat n outs.length (qpeRots (k+1) (gateRots oracleG)) ++ measurePhasePPM …`
        applied to `stateOver … ψ` equals `lowerShorQPE_denote`'s branch scalar times the sweep
        acting on `stateOver … ((iqftMat · applyMat · hLayerMat).mulVec ψ)`; and
        `lowerShorQPE_then_sweep_clears` reads off that in every branch the phase register of the
        result is `|0…0⟩`.

  ## HONESTY BOUNDARY (read this before citing anything here)

  * §6/§7/§8 are **per-branch (ω-indexed), un-normalised** statements.  `progDenote` is the
    branch operator for the outcome function `ω`; a `Pi.single`-supported conclusion says which
    basis states survive that branch, NOT with what probability.  **No Born-rule statement is
    proved here** — there is no sum over `ω`, no norm, and no probability anywhere in this file.
    Turning §8 into "the measured phase is `⌊2^m φ⌉` with probability ≥ …" needs the Born layer
    and is NOT done.
  * §8 factors the program but does **not** evaluate the sweep on the QPE output state to a
    closed form.  What is proved about the post-sweep vector is the SUPPORT statement (§7): the
    phase register is cleared.  Identifying the surviving amplitude as the `ω`-consistent slice of
    `(iqftMat · applyMat · hLayerMat).mulVec ψ` is a further step and is NOT claimed.
  * The sweep implements measure-AND-RESET (`lowerMz` = measure `Z[q]`, then `X[q]` on outcome 1).
    The frozen `measureAll` gadget writes a BARE measure; the difference is exactly the
    `PPMStmt.correct`, as `Prims` §2.5 already records.  §7's "phase register cleared" conclusion
    is a property of the RESET variant and would be false for the bare one.
-/
import FormalRV.Descent.Prims
import FormalRV.PauliRotation.Compiler.ToPPM.GadgetLowering
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.MeasureStage

open FormalRV.Descent
open FormalRV.Descent.Prims
open FormalRV.PauliRotation
open FormalRV.PauliRotation.EGateLowering
open FormalRV.PPM.Prog
open FormalRV.Shor.MeasUncompute (EGate mzList)
open Matrix

/-! ## §1. NUMERIC VALIDATION, BEFORE ANY PROOF.

Everything in §2–§8 is an induction over `measurePhasePPM_succ`.  Check by evaluation, at
m = 1, 2, 3, that the object really is what the induction assumes: `2m` statements, `m` slots
bound sequentially from the slot base, well formed, magic-free — and that the recursion
`sweep (m+1) = sweep m ++ lowerMz (s+m) m` holds on the nose. -/

-- statement counts: two statements (measure + reset) per phase wire
#guard (measurePhasePPM 0 0 1).length == 2
#guard (measurePhasePPM 0 0 2).length == 4
#guard (measurePhasePPM 0 0 3).length == 6

-- slot counts: exactly one outcome slot per phase wire
#guard PPMProg.cwidth (measurePhasePPM 0 0 1) == 1
#guard PPMProg.cwidth (measurePhasePPM 0 0 2) == 2
#guard PPMProg.cwidth (measurePhasePPM 0 0 3) == 3

-- well formed from slot base 0 …
#guard PPMProg.wf (measurePhasePPM 0 0 1)
#guard PPMProg.wf (measurePhasePPM 0 0 2)
#guard PPMProg.wf (measurePhasePPM 0 0 3)

-- … and from a nonzero slot base, `wfFrom` (a program that binds slots 7,8,9 is NOT `wf`)
#guard PPMProg.wfFrom 7 (measurePhasePPM 0 7 3)
#guard PPMProg.wf (measurePhasePPM 0 7 3) == false

-- measurement is magic-free
#guard FormalRV.Resource.countMagicT (measurePhasePPM 0 0 1) == 0
#guard FormalRV.Resource.countMagicT (measurePhasePPM 0 0 2) == 0
#guard FormalRV.Resource.countMagicT (measurePhasePPM 0 0 3) == 0
#guard FormalRV.Resource.countMagicCCZ (measurePhasePPM 0 0 3) == 0

-- THE RECURSION §2 proves, checked by evaluation first
#guard measurePhasePPM 0 0 1 == measurePhasePPM 0 0 0 ++ lowerMz 0 0
#guard measurePhasePPM 0 0 2 == measurePhasePPM 0 0 1 ++ lowerMz 1 1
#guard measurePhasePPM 0 0 3 == measurePhasePPM 0 0 2 ++ lowerMz 2 2
#guard measurePhasePPM 0 5 3 == measurePhasePPM 0 5 2 ++ lowerMz 7 2

-- the empty sweep is the empty program (the base case of every induction below)
#guard measurePhasePPM 0 0 0 == ([] : PPMProg)

-- appending the sweep at the slot base the prefix leaves behind keeps `wf` (§3)
#guard PPMProg.wf (lowerFlat 4 0 (hLayerRots 2) ++
    measurePhasePPM 4 (PPMProg.cwidth (lowerFlat 4 0 (hLayerRots 2))) 2)
-- … and placing it at the WRONG base breaks `wf` — the guard is not vacuous
#guard PPMProg.wf (lowerFlat 4 0 (hLayerRots 2) ++ measurePhasePPM 4 0 2) == false

/-! ## §2. THE NORMAL FORM.

`measurePhasePPM a s m` is `lowerEGate a s (mzList (sweepWires m))` with
`sweepWires m = (List.range m).reverse`, so `mzList` measures wire `0` first.  Unfolding one
step of `sweepWires` turns that into a plain concatenation. -/

/-- `sweepWires (m+1) = m :: sweepWires m` — the reversed range peels off its LARGEST element
first, which is why `mzList` reaches wire `0` first. -/
theorem sweepWires_succ (m : Nat) : sweepWires (m + 1) = m :: sweepWires m := by
  show (List.range (m + 1)).reverse = m :: (List.range m).reverse
  rw [List.range_succ, List.reverse_append]
  rfl

theorem sweepWires_length (m : Nat) : (sweepWires m).length = m := by
  show (List.range m).reverse.length = m
  rw [List.length_reverse, List.length_range]

theorem sweepWires_lt (m : Nat) : ∀ q ∈ sweepWires m, q < m := by
  intro q hq
  exact List.mem_range.mp (List.mem_reverse.mp hq)

/-- **THE NORMAL FORM.**  The `m+1`-wire sweep is the `m`-wire sweep followed by the single
measure-and-reset block for wire `m`, at slot `s + m`.  Wire `i` is therefore measured into
slot `s + i`, in increasing order — the convention every later section relies on. -/
theorem measurePhasePPM_succ (a s m : Nat) :
    measurePhasePPM a s (m + 1) = measurePhasePPM a s m ++ lowerMz (s + m) m := by
  show lowerEGate a s (mzList (sweepWires (m + 1))) = _
  rw [sweepWires_succ]
  show lowerEGate a s (mzList (sweepWires m))
      ++ lowerEGate (a + eAnc (mzList (sweepWires m)))
          (s + eSlots (mzList (sweepWires m))) (EGate.mz m) = _
  rw [eSlots_mzList, sweepWires_length]
  rfl

/-- The empty sweep is the empty program. -/
theorem measurePhasePPM_zero (a s : Nat) : measurePhasePPM a s 0 = ([] : PPMProg) := rfl

/-! ## §3. WELL-FORMEDNESS. -/

/-- One measure-and-reset block is well formed from its own slot base: it binds slot `c` with a
canonical singleton `Z` product, and the `X` reset then reads slot `c`, which by then IS bound. -/
theorem lowerMz_wfFrom (c q : Nat) : PPMProg.wfFrom c (lowerMz c q) = true := by
  show (PPMStmt.wfAt c (PPMStmt.measure c [⟨q, PKind.z⟩])
      && PPMProg.wfFrom (c + 1) [PPMStmt.correct [c] [⟨q, PKind.x⟩] []]) = true
  simp [PPMStmt.wfAt, PPMProg.wfFrom, sortedStrict]

/-- **THE SWEEP IS WELL FORMED FROM ANY SLOT BASE.**  Placed so that its first outcome lands on
slot `s`, the `m`-wire sweep binds `s, s+1, …, s+m-1` in order and every reset reads a slot that
is already bound. -/
theorem measurePhasePPM_wfFrom (a m : Nat) :
    ∀ s : Nat, PPMProg.wfFrom s (measurePhasePPM a s m) = true := by
  induction m with
  | zero => intro s; rfl
  | succ m ih =>
      intro s
      rw [measurePhasePPM_succ, PPMProg.wfFrom_append, ih s,
          measurePhasePPM_cwidth, lowerMz_wfFrom, Bool.and_self]

/-- **`measurePhasePPM_wf`** — the sweep standing alone (slot base 0) is a well-formed
`PPMProg`. -/
theorem measurePhasePPM_wf (a m : Nat) : PPMProg.wf (measurePhasePPM a 0 m) = true :=
  measurePhasePPM_wfFrom a m 0

/-- **THE FORM THE CAPSTONE NEEDS**: appending the sweep to a well-formed unitary-stage program
`P`, at the slot base `P` leaves behind, keeps the whole thing well formed.  The slot base
`PPMProg.cwidth P` is forced — §1's last `#guard` exhibits a program that fails `wf` when the
sweep is placed at base 0 instead. -/
theorem wf_append_sweep (P : PPMProg) (hP : PPMProg.wf P = true) (a m : Nat) :
    PPMProg.wf (P ++ measurePhasePPM a (PPMProg.cwidth P) m) = true := by
  show PPMProg.wfFrom 0 (P ++ _) = true
  rw [PPMProg.wfFrom_append, show PPMProg.wfFrom 0 P = true from hP, Nat.zero_add,
      measurePhasePPM_wfFrom, Bool.and_self]

/-! ## §4. RESOURCE — the capstone's cost column. -/

/-- **`measurePhasePPM_cwidth`** — the sweep binds EXACTLY `m` outcome slots, one per phase wire.
(Proved in `Prims`; re-exported here so §8's resource column has a local name.) -/
theorem sweep_cwidth (a s m : Nat) : PPMProg.cwidth (measurePhasePPM a s m) = m :=
  measurePhasePPM_cwidth a s m

/-- **`measurePhasePPM_magicT`** — the sweep consumes ZERO magic states: measurement is free.
(Proved in `Prims`; re-exported.) -/
theorem sweep_magicT (a s m : Nat) :
    FormalRV.Resource.countMagicT (measurePhasePPM a s m) = 0 :=
  measurePhasePPM_magicT a s m

/-- No CCZ magic either. -/
theorem sweep_magicCCZ (a s m : Nat) :
    FormalRV.Resource.countMagicCCZ (measurePhasePPM a s m) = 0 :=
  lowerEGate_magicCCZ (mzList (sweepWires m)) a s

/-- The sweep is exactly `2m` statements — one `measure` and one `correct` per phase wire. -/
theorem sweep_length (a m : Nat) : ∀ s : Nat, (measurePhasePPM a s m).length = 2 * m := by
  induction m with
  | zero => intro s; rfl
  | succ m ih =>
      intro s
      rw [measurePhasePPM_succ, List.length_append, ih s]
      show 2 * m + 2 = 2 * (m + 1)
      omega

/-- Appending the sweep adds `m` slots and no magic to whatever came before — the two columns
the capstone reads off a composed program. -/
theorem append_sweep_cwidth (P : PPMProg) (a s m : Nat) :
    PPMProg.cwidth (P ++ measurePhasePPM a s m) = PPMProg.cwidth P + m := by
  rw [PPMProg.cwidth_append, sweep_cwidth]

theorem append_sweep_magicT (P : PPMProg) (a s m : Nat) :
    FormalRV.Resource.countMagicT (P ++ measurePhasePPM a s m)
      = FormalRV.Resource.countMagicT P := by
  rw [FormalRV.Resource.countMagicT_append, sweep_magicT, Nat.add_zero]

/-! ## §5. THE COMPOSITION THEOREM.

`progDenote_append'` (Induction.lean:133) splits a concatenation with the outcome trace threaded.
The only content added here is that the sweep's OWN slot convention (`measurePhasePPM a s m` reads
slots `s …`) is instantiated at exactly the trace position the prefix leaves behind — so the sweep
reads the outcomes it actually binds, and not a shifted window. -/

/-- The trace after a prefix program of classical width `c`. -/
abbrev afterTrace (ω : Nat → Bool) (outs : List Bool) (P : PPMProg) : List Bool :=
  extendTrace ω outs (PPMProg.cwidth P)

theorem afterTrace_length (ω : Nat → Bool) (outs : List Bool) (P : PPMProg) :
    (afterTrace ω outs P).length = outs.length + PPMProg.cwidth P :=
  extendTrace_length ω (PPMProg.cwidth P) outs

/-- **THE COMPOSITION THEOREM (matrix form).**  For ANY prefix program `P` and the `m`-wire sweep
placed at the slot base `P` leaves behind, the composed program's branch operator is the sweep's
branch operator (on the extended trace) times `P`'s. -/
theorem progDenote_append_sweep (d : Nat) (ω : Nat → Bool) (outs : List Bool) (P : PPMProg)
    (a m : Nat) :
    progDenote d ω outs (P ++ measurePhasePPM a (afterTrace ω outs P).length m)
      = progDenote d ω (afterTrace ω outs P)
            (measurePhasePPM a (afterTrace ω outs P).length m)
          * progDenote d ω outs P :=
  progDenote_append' d ω P _ outs

/-- **THE COMPOSITION THEOREM (vector form)** — the shape §8 uses: the sweep acts on whatever
state the prefix produced. -/
theorem progDenote_append_sweep_mulVec (d : Nat) (ω : Nat → Bool) (outs : List Bool) (P : PPMProg)
    (a m : Nat) (v : Fin (2 ^ d) → ℂ) :
    (progDenote d ω outs (P ++ measurePhasePPM a (afterTrace ω outs P).length m)).mulVec v
      = (progDenote d ω (afterTrace ω outs P)
            (measurePhasePPM a (afterTrace ω outs P).length m)).mulVec
          ((progDenote d ω outs P).mulVec v) := by
  rw [progDenote_append_sweep, Matrix.mulVec_mulVec]

/-! ## §6. THE SEMANTIC CONTENT OF THE SWEEP, on basis states.

`lowerMz_denote_basis` (Shor/EGatePPMLowering.lean:247) is the one-wire statement: the block
`c = Measure Z[q]; if c then X[q]` keeps the branch with `ω c = x_q` and clears wire `q`.  Lifting
it wire by wire along §2's normal form gives the sweep — and the scalar comes out EXACTLY, not
existentially: it is `1` on the unique consistent branch and `0` on every other. -/

/-- **The branch selector.**  `sweepSel ω s bits m` is `true` iff the outcome trace agrees with the
bit string on every phase wire: `ω (s+i) = bits i` for all `i < m`. -/
def sweepSel (ω : Nat → Bool) (s : Nat) (bits : Nat → Bool) : Nat → Bool
  | 0     => true
  | m + 1 => sweepSel ω s bits m && (ω (s + m) == bits m)

#guard sweepSel (fun i => i == 1) 0 (fun i => i == 1) 3
#guard sweepSel (fun _ => true) 0 (fun _ => false) 1 == false
#guard sweepSel (fun i => decide (i ≥ 2)) 0 (fun i => decide (i ≥ 2)) 4
-- the selector ignores wires ≥ m (it is a predicate on the phase register only)
#guard sweepSel (fun i => i == 0) 0 (fun i => i == 0) 1
#guard sweepSel (fun i => i == 0) 0 (fun i => i == 0 || i == 5) 3

/-- **★★ THE SWEEP IS A 0/1 BRANCH SELECTOR ON BASIS STATES.**  On `|x⟩`, the `m`-wire sweep
placed at slot base `outs.length` returns

  * `|x⟩ with wires 0 … m−1 cleared`, when the branch's outcomes agree with `x` on every phase
    wire (`sweepSel = true`), and
  * the ZERO vector on every other branch.

This strengthens `Prims.measurePhasePPM_denote_basis`, which leaves the scalar existential; the
output index is pinned bit by bit (low `m` bits zero, everything above untouched), which pins it
uniquely.  Proved by induction along §2's normal form, reusing `lowerMz_denote_basis` verbatim at
each wire. -/
theorem measurePhasePPM_denote_basis_exact (d : Nat) :
    ∀ (m : Nat), m ≤ d → ∀ (a : Nat) (ω : Nat → Bool) (outs : List Bool) (x : Fin (2 ^ d)),
      ∃ y : Fin (2 ^ d),
        (∀ b, (y : Nat).testBit b = if b < m then false else (x : Nat).testBit b)
        ∧ (progDenote d ω outs (measurePhasePPM a outs.length m)).mulVec (Pi.single x (1 : ℂ))
            = (if sweepSel ω outs.length (fun i => (x : Nat).testBit i) m = true then (1 : ℂ)
                else 0)
              • (Pi.single y (1 : ℂ) : Fin (2 ^ d) → ℂ) := by
  intro m
  induction m with
  | zero =>
      intro _ a ω outs x
      refine ⟨x, fun b => by rw [if_neg (Nat.not_lt_zero b)], ?_⟩
      rw [measurePhasePPM_zero,
          show progDenote d ω outs ([] : PPMProg)
            = (1 : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) from rfl,
          Matrix.one_mulVec]
      show _ = (if true = true then (1 : ℂ) else 0) • _
      rw [if_pos rfl, one_smul]
  | succ m ih =>
      intro hm a ω outs x
      have hmd : m < d := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm
      obtain ⟨y1, hy1bits, hy1⟩ := ih (Nat.le_of_lt hmd) a ω outs x
      -- the trace after the first `m` wires
      have hlen : (extendTrace ω outs m).length = outs.length + m :=
        extendTrace_length ω m outs
      refine ⟨clearBitFin d m hmd y1, ?_, ?_⟩
      · -- the bits of the new index
        intro b
        rw [clearBitFin_testBit d m hmd y1 b]
        show Function.update (fun k => (y1 : Nat).testBit k) m false b = _
        by_cases hb : b = m
        · subst hb
          rw [Function.update_self, if_pos (Nat.lt_succ_self b)]
        · rw [Function.update_of_ne hb, hy1bits b]
          by_cases hlt : b < m
          · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
          · rw [if_neg hlt, if_neg (fun h => hlt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hb))]
      · -- the scalar and the vector
        rw [measurePhasePPM_succ, progDenote_append', measurePhasePPM_cwidth,
            ← Matrix.mulVec_mulVec, hy1, Matrix.mulVec_smul,
            show outs.length + m = (extendTrace ω outs m).length from hlen.symm,
            lowerMz_denote_basis d m hmd ω (extendTrace ω outs m) y1, smul_smul]
        congr 1
        have hy1m : (y1 : Nat).testBit m = (x : Nat).testBit m := by
          rw [hy1bits m, if_neg (Nat.lt_irrefl m)]
        rw [hlen, hy1m]
        show (if sweepSel ω outs.length (fun i => (x : Nat).testBit i) m = true then (1 : ℂ)
              else 0)
            * (if ω (outs.length + m) = (x : Nat).testBit m then (1 : ℂ) else 0)
          = if (sweepSel ω outs.length (fun i => (x : Nat).testBit i) m
                && (ω (outs.length + m) == (x : Nat).testBit m)) = true then (1 : ℂ) else 0
        by_cases h1 : sweepSel ω outs.length (fun i => (x : Nat).testBit i) m = true
        · by_cases h2 : ω (outs.length + m) = (x : Nat).testBit m
          · rw [if_pos h1, if_pos h2, if_pos (by rw [h1, beq_iff_eq.mpr h2]; rfl), one_mul]
          · rw [if_pos h1, if_neg h2, mul_zero,
                if_neg (by
                  intro h
                  exact h2 (beq_iff_eq.mp (Bool.and_elim_right h)))]
        · rw [if_neg h1, zero_mul,
              if_neg (by intro h; exact h1 (Bool.and_elim_left h))]

/-- The `Prims` form (existential scalar) is an immediate consequence — recorded so the two
statements are visibly the same theorem, not two independent claims, and with the extra content
that the scalar is 0 or 1 (never anything else). -/
theorem measurePhasePPM_denote_basis_of_exact (d m : Nat) (hm : m ≤ d) (a : Nat) (ω : Nat → Bool)
    (outs : List Bool) (x : Fin (2 ^ d)) :
    ∃ (sc : ℂ) (y : Fin (2 ^ d)),
      (progDenote d ω outs (measurePhasePPM a outs.length m)).mulVec (Pi.single x (1 : ℂ))
          = sc • (Pi.single y (1 : ℂ) : Fin (2 ^ d) → ℂ)
        ∧ (sc = 0 ∨ sc = 1) := by
  obtain ⟨y, _, hy⟩ := measurePhasePPM_denote_basis_exact d m hm a ω outs x
  refine ⟨_, y, hy, ?_⟩
  by_cases h : sweepSel ω outs.length (fun i => (x : Nat).testBit i) m = true
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

/-- The selector says what it looks like it says: on a selected branch the outcome at slot `s+i`
IS the `i`-th bit, for every phase wire `i < m`. -/
theorem sweepSel_agrees (ω : Nat → Bool) (s : Nat) (bits : Nat → Bool) :
    ∀ (m i : Nat), i < m → sweepSel ω s bits m = true → ω (s + i) = bits i := by
  intro m
  induction m with
  | zero => intro i hi _; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
      intro i hi hsel
      have hsel' : (sweepSel ω s bits m && (ω (s + m) == bits m)) = true := hsel
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact ih i h (Bool.and_elim_left hsel')
      · subst h; exact beq_iff_eq.mp (Bool.and_elim_right hsel')

/-- **A KILLED BRANCH, EXHIBITED** — the sweep is genuinely non-unitary: if the branch's outcome
on wire `i < m` disagrees with `x`, the whole vector is annihilated.  (No rotation sequence can do
this: `seqDenote` is a product of invertible `rotOf`s.) -/
theorem measurePhasePPM_kills_branch (d m : Nat) (hm : m ≤ d) (a : Nat) (ω : Nat → Bool)
    (outs : List Bool) (x : Fin (2 ^ d)) (i : Nat) (hi : i < m)
    (hω : ω (outs.length + i) ≠ (x : Nat).testBit i) :
    (progDenote d ω outs (measurePhasePPM a outs.length m)).mulVec (Pi.single x (1 : ℂ)) = 0 := by
  obtain ⟨y, _, hy⟩ := measurePhasePPM_denote_basis_exact d m hm a ω outs x
  rw [hy, if_neg (fun hsel =>
        hω (sweepSel_agrees ω outs.length (fun j => (x : Nat).testBit j) m i hi hsel)),
      zero_smul]

/-! ## §7. PAST THE BASIS: the phase register is cleared for ANY input.

The QPE output state is not a basis state, so §6 does not apply to it directly.  What DOES
transfer is a statement about the sweep's matrix ENTRIES: every row whose low `m` bits are not all
zero is identically zero.  That is a linear-algebraic fact, so it holds against an arbitrary input
vector — which is exactly what §8 needs. -/

/-- Every matrix entry of the sweep into a row `y` with a SET low bit vanishes. -/
theorem measurePhasePPM_entry_zero (d m : Nat) (hm : m ≤ d) (a : Nat) (ω : Nat → Bool)
    (outs : List Bool) (y x : Fin (2 ^ d)) (b : Nat) (hb : b < m)
    (hyb : (y : Nat).testBit b = true) :
    progDenote d ω outs (measurePhasePPM a outs.length m) y x = 0 := by
  obtain ⟨y0, hy0bits, hy0⟩ := measurePhasePPM_denote_basis_exact d m hm a ω outs x
  have hcol : progDenote d ω outs (measurePhasePPM a outs.length m) y x
      = ((progDenote d ω outs (measurePhasePPM a outs.length m)).mulVec
          (Pi.single x (1 : ℂ))) y := by
    rw [mulVec_single_one]
  rw [hcol, hy0]
  have hne : y ≠ y0 := by
    intro h
    rw [h, hy0bits b, if_pos hb] at hyb
    exact Bool.noConfusion hyb
  rw [Pi.smul_apply, Pi.single_apply, if_neg hne, smul_zero]

/-- **★★ THE PHASE REGISTER IS CLEARED, ON EVERY BRANCH, FOR EVERY INPUT STATE.**  Whatever
(un-normalised) vector the unitary stages produced, after the sweep the amplitude of every basis
index with a SET phase-register bit is zero.  This is the statement §8 welds onto the QPE
conclusion — and note it is a per-branch SUPPORT statement, not a probability. -/
theorem measurePhasePPM_mulVec_clears (d m : Nat) (hm : m ≤ d) (a : Nat) (ω : Nat → Bool)
    (outs : List Bool) (v : Fin (2 ^ d) → ℂ) (y : Fin (2 ^ d)) (b : Nat) (hb : b < m)
    (hyb : (y : Nat).testBit b = true) :
    (progDenote d ω outs (measurePhasePPM a outs.length m)).mulVec v y = 0 := by
  show ∑ x, progDenote d ω outs (measurePhasePPM a outs.length m) y x * v x = 0
  refine Finset.sum_eq_zero (fun x _ => ?_)
  rw [measurePhasePPM_entry_zero d m hm a ω outs y x b hb hyb, zero_mul]

/-! ## §8. THE WELD: the whole compiled program, unitary stages THEN the sweep. -/

/-- **★★★ THE FULL COMPILED SHOR PROGRAM, MEASUREMENT INCLUDED.**  Take `lowerShorQPE_denote`'s
program (H layer ⨾ oracle ⨾ banded IQFT, lowered by `lowerFlat`) and append the phase-register
sweep at the slot base it leaves behind.  On every branch the composed PPM program sends
`stateOver … ψ` to `lowerShorQPE_denote`'s branch scalar times the SWEEP applied to
`stateOver … ((iqftMat · applyMat · hLayerMat).mulVec ψ)`.

The hypotheses are EXACTLY `lowerShorQPE_denote`'s — nothing new is assumed, and in particular no
bound on `m` is needed for the factorisation itself. -/
theorem lowerShorQPE_then_sweep (n k m : Nat) (oracleG : FormalRV.Framework.Gate)
    (hops : opsOK oracleG = true) (hw : FormalRV.Resource.width oracleG ≤ n) (hk : k + 1 ≤ n)
    (hb : ∀ r ∈ qpeRots (k + 1) (gateRots oracleG),
        sortedStrict r.axis = true ∧ PauliProduct.width r.axis ≤ n)
    (a : Nat) (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ n) → ℂ) :
    (progDenote
        (ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots oracleG)))) ω outs
        (lowerFlat n outs.length (qpeRots (k + 1) (gateRots oracleG))
          ++ measurePhasePPM a
              (afterTrace ω outs
                (lowerFlat n outs.length (qpeRots (k + 1) (gateRots oracleG)))).length m)).mulVec
      (stateOver (ancAmps (qpeRots (k + 1) (gateRots oracleG)))
        (ancAmps (qpeRots (k + 1) (gateRots oracleG))) n ψ)
    = (branchScalar ω (qpeRots (k + 1) (gateRots oracleG)) outs.length
        * (iqftPhase k * gphase oracleG
            * ((-Complex.I) * (((Real.sqrt 2 : ℝ) / 2 : ℝ) : ℂ)) ^ (k + 1)))
      • (progDenote
          (ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots oracleG)))) ω
          (afterTrace ω outs (lowerFlat n outs.length (qpeRots (k + 1) (gateRots oracleG))))
          (measurePhasePPM a
            (afterTrace ω outs
              (lowerFlat n outs.length (qpeRots (k + 1) (gateRots oracleG)))).length m)).mulVec
        (stateOver (ancAmps (qpeRots (k + 1) (gateRots oracleG)))
          (ancOutAmps ω (qpeRots (k + 1) (gateRots oracleG)) outs.length) n
          ((iqftMat n k * applyMat n oracleG * hLayerMat n (k + 1)).mulVec ψ)) := by
  rw [progDenote_append_sweep_mulVec,
      lowerShorQPE_denote n k oracleG hops hw hk hb ω outs ψ, Matrix.mulVec_smul]

/-- **★★★ THE READ-OFF.**  In every branch of the full compiled program (unitary stages then the
sweep), the output amplitude of every basis index whose phase register is NOT all-zero vanishes:
the phase register really has been measured and cleared.

HONEST SCOPE: this is a support statement for a fixed outcome function `ω`.  It says nothing about
the probability of `ω`, and it does not identify the surviving amplitudes.  Note also that it does
NOT carry `lowerShorQPE_denote`'s hypotheses (`hops`/`hw`/`hk`/`hb`) — because it does not use
them: §7 clears the phase register whatever the prefix program did.  The theorem that genuinely
consumes the QPE semantics is `lowerShorQPE_then_sweep` above; this one is its structural
companion, and it would be dishonest to present it as more. -/
theorem lowerShorQPE_then_sweep_clears (n k m : Nat) (oracleG : FormalRV.Framework.Gate)
    (hm : m ≤ ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots oracleG))))
    (a : Nat) (ω : Nat → Bool) (outs : List Bool) (ψ : Fin (2 ^ n) → ℂ)
    (y : Fin (2 ^ ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots oracleG)))))
    (b : Nat) (hb : b < m) (hyb : (y : Nat).testBit b = true) :
    (progDenote
        (ampsWidth n (ancAmps (qpeRots (k + 1) (gateRots oracleG)))) ω outs
        (lowerFlat n outs.length (qpeRots (k + 1) (gateRots oracleG))
          ++ measurePhasePPM a
              (afterTrace ω outs
                (lowerFlat n outs.length (qpeRots (k + 1) (gateRots oracleG)))).length m)).mulVec
      (stateOver (ancAmps (qpeRots (k + 1) (gateRots oracleG)))
        (ancAmps (qpeRots (k + 1) (gateRots oracleG))) n ψ) y = 0 := by
  rw [progDenote_append_sweep_mulVec]
  exact measurePhasePPM_mulVec_clears _ m hm a ω _ _ y b hb hyb

/-- **THE COMPOSED PROGRAM IS WELL FORMED** — the resource/structure companion of the weld:
appending the sweep to a well-formed lowered rotation program keeps `wf`. -/
theorem lowerFlat_append_sweep_wf (n : Nat) (rs : List Rot) (a m : Nat)
    (hwf : PPMProg.wf (lowerFlat n 0 rs) = true) :
    PPMProg.wf (lowerFlat n 0 rs ++ measurePhasePPM a (PPMProg.cwidth (lowerFlat n 0 rs)) m)
      = true :=
  wf_append_sweep _ hwf a m

/-! ## §9. GATES. -/

#verify_clean FormalRV.Descent.MeasureStage.sweepWires_succ
#verify_clean FormalRV.Descent.MeasureStage.sweepWires_length
#verify_clean FormalRV.Descent.MeasureStage.sweepWires_lt
#verify_clean FormalRV.Descent.MeasureStage.measurePhasePPM_succ
#verify_clean FormalRV.Descent.MeasureStage.measurePhasePPM_zero
#verify_clean FormalRV.Descent.MeasureStage.lowerMz_wfFrom
#verify_clean FormalRV.Descent.MeasureStage.measurePhasePPM_wfFrom
#verify_clean FormalRV.Descent.MeasureStage.measurePhasePPM_wf
#verify_clean FormalRV.Descent.MeasureStage.wf_append_sweep
#verify_clean FormalRV.Descent.MeasureStage.sweep_cwidth
#verify_clean FormalRV.Descent.MeasureStage.sweep_magicT
#verify_clean FormalRV.Descent.MeasureStage.sweep_magicCCZ
#verify_clean FormalRV.Descent.MeasureStage.sweep_length
#verify_clean FormalRV.Descent.MeasureStage.append_sweep_cwidth
#verify_clean FormalRV.Descent.MeasureStage.append_sweep_magicT
#verify_clean FormalRV.Descent.MeasureStage.afterTrace_length
#verify_clean FormalRV.Descent.MeasureStage.progDenote_append_sweep
#verify_clean FormalRV.Descent.MeasureStage.progDenote_append_sweep_mulVec
#verify_clean FormalRV.Descent.MeasureStage.measurePhasePPM_denote_basis_exact
#verify_clean FormalRV.Descent.MeasureStage.measurePhasePPM_denote_basis_of_exact
#verify_clean FormalRV.Descent.MeasureStage.sweepSel_agrees
#verify_clean FormalRV.Descent.MeasureStage.measurePhasePPM_kills_branch
#verify_clean FormalRV.Descent.MeasureStage.measurePhasePPM_entry_zero
#verify_clean FormalRV.Descent.MeasureStage.measurePhasePPM_mulVec_clears
#verify_clean FormalRV.Descent.MeasureStage.lowerShorQPE_then_sweep
#verify_clean FormalRV.Descent.MeasureStage.lowerShorQPE_then_sweep_clears
#verify_clean FormalRV.Descent.MeasureStage.lowerFlat_append_sweep_wf

end FormalRV.Descent.MeasureStage
