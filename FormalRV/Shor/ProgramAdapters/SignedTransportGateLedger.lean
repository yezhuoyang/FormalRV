import FormalRV.Shor.ProgramAdapters.SignedTransportGateWitness

/-!
# ★★★★★★ THE GATE LEDGER COMPLETED — all five instances characterised, none left on `≠ cskip`

`SignedTransportGateWitness` closed two of the five: `powerProductRelease` (a named `X` at every
environment) and `cxCascade` (degenerate at width 0, a named `CNOT` at width 1).  This module closes
the remaining three, reusing `forRange_one_iteration` — all three bodies turn out to be `forRange`, so
no new loop machinery was needed:

    mzDescending    forRange "k" 0 W  (Circ.mz (base + stride*(W-1-k)))      GidneyPrograms.lean:679
    ventCorrectAt   forRange "b" 0 width (cif (mBase+stride*b) (Z (…)))      Gidney2025Vocab.lean:293
    maskedPhaseFlips  forRange "mL" … (forRange "mH" … (ite (bitOf Tbar[…]) CZ skip))
                                                                             GidneyPrograms.lean:458

## The lowering atoms used (all `rfl`, from `GateLangLower.lean`)

* `.measure q _`  → `Com.meas (off + q) cskip cskip`                              (`:78`)
* `.cif c b`      → `Com.meas (off + c) ⟨b's lowering⟩ cskip`                     (`:80`)
* `.X q`          → `Com.embedU (BaseUCom.X (off + q))`                           (`:67`)
* `.Rz q k`       → `Com.embedU (BaseUCom.Rz (-(π/2^k)) (off + q))`               (`:74`)
* `.ctrl q (.Rz t k)` → a five-gate `UCom.seq` chain (the controlled-phase arm)   (`:101`)

## ★ `maskedPhaseFlips` is the interesting one

Its cell is guarded by `bitOf (idx "Tbar" …) mH`, and `ArrEnv` is `List (String × (Nat → Nat))` with a
missing array reading as the constant `0`.  So at `aenv = []` EVERY cell takes the `skip` arm and the
phase source emits NOTHING — §3 proves it.  With `Tbar` populated the same program emits a UNITARY in
exactly that position.  That contrast proves the CLASSICAL TABLE REACHES THE CIRCUIT, which no
`≠ cskip` statement could establish.

⚠ It also means the §2.3 header of `SignedTransportNonvacuous` calling this "a PHASE SOURCE" is only
true at a populated `aenv` — recorded in §3.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Descent.CallInv

set_option autoImplicit false

/-! ## §1. ★★★★★★ `mzDescending` — a real MEASUREMENT and a conditional `X` -/

/-- **★★★★★★ `mzDescending` AT WIDTH 1 EMITS A MEASUREMENT AND A CONDITIONAL `X`.**

`Circ.mz q = measure q q ⨾ cif q (X q)` (`GateLang.lean:209`), so the single cell lowers to a genuine
`Com.meas` pair at wire `off + 4` — named gates at a named wire, not a `useq` shape.

⚠ This is the MEASURED rail, so the witness being a `Com.meas` rather than an `embedU` is the correct
outcome, not a weaker one. -/
theorem mzDescending_emits_a_measurement_at_width_one {dim : Nat} (aenv : ArrEnv) (off : Nat) :
    (theDef "mzDescending").body.toBaseCom aenv dim
        [("W", 1), ("base", 4), ("stride", 3), ("cb", 0)] off
      = some (Com.useq Com.cskip
          (Com.useq (Com.meas (off + 4) Com.cskip Com.cskip)
                    (Com.meas (off + 4) (Com.embedU (BaseUCom.X (off + 4))) Com.cskip))) := rfl

/-- **⚠★ AND AT WIDTH 0 IT IS THE EMPTY PROGRAM** — the same degeneracy `cxCascade` has, so the
positivity hypothesis is load-bearing here too. -/
theorem mzDescending_degenerates_at_width_zero {dim : Nat} (aenv : ArrEnv) :
    (theDef "mzDescending").body.toBaseCom aenv dim
        [("W", 0), ("base", 4), ("stride", 3), ("cb", 0)] 0
      = some (Com.cskip : BaseCom dim) := rfl

/-! ## §2. ★★★★★★ `ventCorrectAt` — the VENT emits a CLASSICALLY CONTROLLED `Z` -/

/-- **★★★★★★ THE VENT'S CELL IS A `Com.meas` GATING AN `Rz(-π)`.**

`ventCorrectAt`'s body is `cif (mBase + stride*b) (Z (tgtBase + tgtStride*b))`, and `Circ.Z q` is
`Rz q 0`, whose angle is `-(π / 2^0) = -π`.  At width 1 the lowering names that gate at wire
`off + 9`, conditioned on wire `off + 4`.

★ This matters beyond non-degeneracy: it is the first statement in this thread showing the vent's
correction is a CLASSICALLY CONTROLLED phase — `Com.meas` on the mask wire, `Rz` on the target — which
is exactly the paper's `qpu.cz(Q_helper, phase_mask)` with a classical mask. -/
theorem ventCorrectAt_emits_a_conditional_phase_at_width_one {dim : Nat}
    (aenv : ArrEnv) (off : Nat) :
    (theDef "ventCorrectAt").body.toBaseCom aenv dim
        [("mBase", 4), ("stride", 3), ("width", 1), ("tgtBase", 9), ("tgtStride", 2)] off
      = some (Com.useq Com.cskip
          (Com.meas (off + 4)
            (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) (off + 9)))
            Com.cskip)) := rfl

/-- **★ THE ANGLE IS `-π`, i.e. a `Z`** — spelled out so the witness is readable as the paper's CZ
against a classical mask rather than as an arbitrary rotation. -/
theorem the_vent_angle_is_minus_pi : -(Real.pi / (2 : ℝ) ^ (0 : Nat)) = -Real.pi := by
  norm_num

/-! ## §3. ⚠★★★★★★ `maskedPhaseFlips` — the CLASSICAL TABLE REACHES THE CIRCUIT -/

/-- **⚠★★★★★★ AT AN EMPTY `ArrEnv` THE PHASE SOURCE EMITS NOTHING.**

`ArrEnv` is `List (String × (Nat → Nat))` and a missing array reads as the constant `0`
(`GateLang.lean`), so `bitOf 0 mH` is `Nat.testBit 0 _ = false` and EVERY cell takes the `skip` arm.

⇒ `SignedTransportNonvacuous` §2.3 describes this gadget as "a PHASE SOURCE"; at `aenv = []` that is
false — the lowering is gate-free.  A defect in my own annotation, pinned rather than edited away. -/
theorem maskedPhaseFlips_is_gateless_at_empty_aenv {dim : Nat} (off : Nat) :
    (theDef "maskedPhaseFlips").body.toBaseCom [] dim
        [("kL", 0), ("kH", 0), ("ppLow", 4), ("ppHigh", 9), ("tOff", 0)] off
      = some (Com.useq Com.cskip (Com.useq Com.cskip Com.cskip) : BaseCom dim) := rfl

/-- **★★★★★★ AND WITH `Tbar` POPULATED THE SAME PROGRAM EMITS A UNITARY.**

One set table bit turns the `skip` arm into the controlled-phase arm, so a `Com.embedU` appears exactly
where §3.1 had `Com.cskip`.

⇒ the CLASSICAL TABLE REACHES THE CIRCUIT.  That is a statement about the program's data dependence,
which no `≠ cskip` argument could reach. -/
theorem maskedPhaseFlips_emits_a_unitary_when_the_table_is_set {dim : Nat} (off : Nat) :
    ∃ u : UCom BaseUnitary dim,
      (theDef "maskedPhaseFlips").body.toBaseCom [("Tbar", fun _ => 1)] dim
          [("kL", 0), ("kH", 0), ("ppLow", 4), ("ppHigh", 9), ("tOff", 0)] off
        = some (Com.useq Com.cskip (Com.useq Com.cskip (Com.embedU u))) :=
  ⟨_, rfl⟩

/-! ### §3.1 ⚠ SELF-AUDIT — pinning the unitary

The theorem above says `∃ u, … Com.embedU u`, which does NOT say what `u` is: an identity `UCom` would
satisfy it.  That is the same weak-form trap as `≠ cskip`, one level down, and this thread has now hit
it three times.  So the witness is written out below. -/

/-- The five-gate `CP(λ)` chain the controlled-phase arm emits (`GateLangLower.lean:101-110`), at
`λ = -(π/2⁰) = -π` — i.e. a CZ between wires `c` and `t`. -/
noncomputable def czChain {dim : Nat} (c t : Nat) : UCom BaseUnitary dim :=
  UCom.seq (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat)) / 2) c)
    (UCom.seq (BaseUCom.CNOT c t)
      (UCom.seq (BaseUCom.Rz (-(-(Real.pi / (2 : ℝ) ^ (0 : Nat)) / 2)) t)
        (UCom.seq (BaseUCom.CNOT c t)
          (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat)) / 2) t))))

/-- **⚠★★★★★★ THE UNITARY IS PINNED TO FIVE NAMED GATES, not left existential.** -/
theorem maskedPhaseFlips_emits_the_cz_decomposition {dim : Nat} (off : Nat) :
    (theDef "maskedPhaseFlips").body.toBaseCom [("Tbar", fun _ => 1)] dim
        [("kL", 0), ("kH", 0), ("ppLow", 4), ("ppHigh", 9), ("tOff", 0)] off
      = some (Com.useq Com.cskip (Com.useq Com.cskip
          (Com.embedU (czChain (off + 4) (off + 9))))) := rfl

/-- **★ AND THE ANGLE IS THE CZ ONE** — `λ/2 = -π/2`, so the chain is `CP(-π)` = CZ, matching the
paper's `qpu.cz`.  Spelled out so the five gates read as one CZ rather than as a rotation of
unexamined angle. -/
theorem the_masked_flip_is_a_cz : -(Real.pi / (2 : ℝ) ^ (0 : Nat)) / 2 = -(Real.pi / 2) := by
  rw [pow_zero, div_one, neg_div]

/-- **★ AND THE CHAIN CONTAINS TWO REAL `CNOT`s** — so it is not an identity `UCom` dressed up.  This
is what the bare `∃ u, Com.embedU u` above could not say. -/
theorem the_cz_chain_contains_cnots {dim : Nat} (c t : Nat) :
    ∃ r1 r2 r3 : UCom BaseUnitary dim,
      (czChain c t : UCom BaseUnitary dim)
        = UCom.seq r1 (UCom.seq (BaseUCom.CNOT c t)
            (UCom.seq r2 (UCom.seq (BaseUCom.CNOT c t) r3))) :=
  ⟨_, _, _, rfl⟩

/-- **★★★★★★ THE TWO LOWERINGS DIFFER** — the discriminating statement.

Same program, same `env`, same offset; only the classical table changes, and the emitted circuit
changes with it.  This is the non-degeneracy that matters for a phase source. -/
theorem maskedPhaseFlips_lowering_depends_on_the_table {dim : Nat} (off : Nat) :
    (theDef "maskedPhaseFlips").body.toBaseCom [] dim
        [("kL", 0), ("kH", 0), ("ppLow", 4), ("ppHigh", 9), ("tOff", 0)] off
      ≠ (theDef "maskedPhaseFlips").body.toBaseCom [("Tbar", fun _ => 1)] dim
        [("kL", 0), ("kH", 0), ("ppLow", 4), ("ppHigh", 9), ("tOff", 0)] off := by
  obtain ⟨u, hu⟩ := maskedPhaseFlips_emits_a_unitary_when_the_table_is_set (dim := dim) off
  rw [maskedPhaseFlips_is_gateless_at_empty_aenv, hu]
  simp

/-! ## §4. ★★★★★ THE COMPLETED LEDGER -/

/-- **★★★★★★ ALL FIVE INSTANCES ARE NOW CHARACTERISED, NONE ON `≠ cskip`.**

| instance | witness |
|---|---|
| `powerProductRelease` @ `lookupPP` | named `X`, at EVERY env (`…ends_in_an_X_gate`) |
| `cxCascade` @ `gLoop1` | named `CNOT` at width 1; `cskip` at width 0 |
| `mzDescending` @ `gLoop3` | `Com.meas` pair + conditional `X` at width 1 |
| `ventCorrectAt` @ `gUnloop3` | `Com.meas` gating `Rz(-π)` at width 1 |
| `maskedPhaseFlips` @ `ventPhaseup` | a `Com.embedU` iff the table bit is set |

⚠ FOUR OF THE FIVE ARE CONDITIONAL on a non-degenerate environment (width ≥ 1, or a set table bit).
That is a property of the PROGRAM — a zero-width loop really does emit nothing — not a weakness of the
proofs.  Only `powerProductRelease` is unconditional, because its body ends in an unconditional gate.

This theorem records the split rather than letting "all five characterised" read as "all five
unconditional". -/
theorem only_one_of_the_five_is_unconditional :
    isLoopHead (theDef "powerProductRelease").body = false
      ∧ isLoopHead (theDef "cxCascade").body = true
      ∧ isLoopHead (theDef "mzDescending").body = true
      ∧ isLoopHead (theDef "ventCorrectAt").body = true
      ∧ isLoopHead (theDef "maskedPhaseFlips").body = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **⚠ AND THE WEAK TEST IS NOW UNUSED** — every witness above names a `Com.meas` or a `Com.embedU`,
so none of them could be satisfied by the gateless loop of
`an_empty_body_loop_still_has_a_useq_head`.  Stated as the closing check on the whole thread. -/
theorem the_gateless_loop_satisfies_none_of_them {dim : Nat} (aenv : ArrEnv) (env : VarEnv) :
    (Circ.forRange "i" (.lit 0) (.lit 2) Circ.skip).toBaseCom aenv dim env 0
      = some (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip)
    ∧ ∀ u : UCom BaseUnitary dim,
        (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) ≠ Com.embedU u := by
  refine ⟨rfl, ?_⟩
  intro u h
  simp at h

#verify_clean mzDescending_emits_a_measurement_at_width_one
#verify_clean mzDescending_degenerates_at_width_zero
#verify_clean ventCorrectAt_emits_a_conditional_phase_at_width_one
#verify_clean the_vent_angle_is_minus_pi
#verify_clean maskedPhaseFlips_is_gateless_at_empty_aenv
#verify_clean maskedPhaseFlips_emits_a_unitary_when_the_table_is_set
#verify_clean maskedPhaseFlips_emits_the_cz_decomposition
#verify_clean the_masked_flip_is_a_cz
#verify_clean the_cz_chain_contains_cnots
#verify_clean maskedPhaseFlips_lowering_depends_on_the_table
#verify_clean only_one_of_the_five_is_unconditional
#verify_clean the_gateless_loop_satisfies_none_of_them

end FormalRV.Shor.ProgramAdapters.SignedBasis
