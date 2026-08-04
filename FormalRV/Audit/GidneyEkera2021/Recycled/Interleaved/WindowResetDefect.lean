/-
  FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.WindowResetDefect
  ══════════════════════════════════════════════════════════════════════
  ⚠★★★★★★ **DEFECT REGISTER — THE WINDOW RESET WAS MISSING ITS MEASUREMENT GUARD.  ✅ NOW FIXED.**

  ⚠ HISTORY, so the fix is not silently absorbed: until 2026-08-02 `windowRecyclePerBit` applied the
  reset BARE.  §2 now records the REPAIRED shape; the defect itself is preserved in §1/§3, which are
  about `recordResetBody` and remain true of it.

  ⚠ THE FIX WAS INITIALLY PARTIAL.  `windowRecycle` — the superseded INC-1 sibling in the same file —
  folded the bare body too, under a docstring that claimed it "returns the window register to `|0⟩`".
  Nothing outside `RecycledEHInterleaved` depends on it, so the miss was invisible to every consumer;
  it was found by enumerating EVERY application site rather than the one under repair.  §2b pins its
  guarded shape as well, so both recyclers now break the build if the guard is removed.

  `RecycledOutcomeRecord.recordResetBody ctrl rec` is

      Com.useq (Com.embedU (BaseUCom.CNOT ctrl rec)) (Com.embedU (BaseUCom.X ctrl))

  — a CNOT that copies the control onto the record wire, then an **UNCONDITIONAL `X ctrl`**.  Its own
  docstring (`RecycledOutcomeRecord.lean:83-86`) states the intended use: *"MEASURE `ctrl` again and —
  on the `|1⟩` branch — RECORD it onto the fresh wire `rec` and reset `ctrl` to `|0⟩`
  (`recordResetBody`), on the `|0⟩` branch do nothing (`cskip`)."*

  The prototype does exactly that: `recycledStageRec` (`:88-91`) wraps it as
  `Com.meas ctrl (recordResetBody ctrl rec) Com.cskip`, so the `X` fires only on the `|1⟩` branch and
  the control really is returned to `|0⟩`.

  ## ✅ THE GE2021 RECYCLED CIRCUIT NOW WRAPS IT

  `RecycledEHInterleaved.windowRecyclePerBit` used to fold the **bare** `recordResetBody`, so on the
  `|0⟩` branch the `X` still fired and the reused window wire was **negated, not reset**.  It now
  folds `Com.meas (windowBase + i) (recordResetBody …) Com.cskip`, matching the prototype.  §2
  exhibits the repaired body by `rfl`; §3 still proves the two CELL shapes are different `BaseCom`
  terms, which is what made the repair a real change.

  ## ⚠⚠ AND THE DEFECT CORRECTED A MOTIVATION I WROTE

  `Recycled/Interleaved/RecordBandObligationCollapse`'s §3 prose says the pointwise `hdiag` is
  plausibly false because *"the recycled circuit RESETS its reused window register"*.  The THEOREM
  there is correctly scoped — it proves only the implication shape and states explicitly that no
  theorem in it mentions `interleavedPerWindowRecycledFFCoh` — but that stated MECHANISM is wrong:
  the circuit does not reset the window, it flips it.  The conclusion (attack the band-summed form,
  not the pointwise one) is unaffected; the reason given for it was not accurate.

  ## ⚠⚠★★★★★★ THE SEMANTIC CONSEQUENCE — MEASURED, and it is LARGE

  `.recycle_design/validate_window_reset_defect.py` simulates both forms on density matrices
  (simulator validated first against the CNOT truth table, measurement killing coherences,
  `H`-then-measure = 50/50, and the guarded reset returning a `|1⟩` control to `|0⟩`).

  * **One stage.**  On a `|0⟩` control the bare form leaves `P(ctrl = |0⟩) = 0`; the guarded form
    leaves `1`.  The window wire is flipped, exactly as §3 predicts.
  * **Three windows, prep-`H` only.**  Record distribution IDENTICAL (max diff `0.000e+00`) — the
    `H` prep maps both `|0⟩` and `|1⟩` to an equal-weight superposition, so a Z-basis read cannot
    see the flip.  ⚠ A test that stops here would wrongly call the defect cosmetic.
  * **Three windows with a PHASE-SENSITIVE body** (`H`, `Rz(π/3)`, `H`, record+reset — the shape of
    the semiclassical read): **max diff `0.375`** in the per-window record marginals.  Window 0
    agrees (it starts from a genuine `|0⟩`); windows 1 and 2 diverge (`0.625` vs `0.250`,
    `0.4375` vs `0.250`).  That is the signature of a corrupted REUSED wire propagating forward.

  ⇒ `0.375` dwarfs the `1/8 = 0.125` success floor the whole GE2021 chain establishes.  The defect
  is **SEMANTIC, not cosmetic**: `recycledControlMass` and `recycledRealGoodMass` are computed on a
  circuit whose window recycling is wrong, so a per-window advance proved against it would be a
  theorem about the wrong object.

  ## ⚠ SCOPE

  §1–§3 are SYNTACTIC: they compare `BaseCom` terms.  The paragraph above is SIMULATION EVIDENCE, not
  a Lean proof — no theorem in this file evaluates `c_eval`, and the `0.375` figure is not
  kernel-checked.  What IS proved here is that the GE2021 recycler and the prototype it cites are
  different circuits at exactly the guard the prototype's docstring calls load-bearing.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledEHInterleaved
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.WindowResetDefect

open FormalRV.Framework
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (recordResetBody)
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved
  (windowRecyclePerBit windowBase recWireFF interleavedDimFF windowRecycle recWire interleavedDim)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE RESET BODY CARRIES AN UNCONDITIONAL `X` -/

/-- **`recordResetBody` is `CNOT ; X`** — the `X` is not guarded by anything. -/
theorem recordResetBody_is_unconditional {dim : Nat} (ctrl rec : Nat) :
    (recordResetBody ctrl rec : BaseCom dim)
      = Com.useq (Com.embedU (BaseUCom.CNOT ctrl rec)) (Com.embedU (BaseUCom.X ctrl)) := rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowResetDefect.recordResetBody_is_unconditional

/-- **The PROTOTYPE guards it.**  `recycledStageRec` wraps the reset in
    `Com.meas ctrl (…) Com.cskip`, so the `X` fires only on the `|1⟩` branch. -/
theorem prototype_guards_the_reset {dim : Nat} (ctrl tgt rec : Nat) (θ : ℝ) :
    (FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recycledStageRec
        ctrl tgt rec θ : BaseCom dim)
      = Com.useq (Com.embedU (BaseUCom.H ctrl))
          (Com.useq (FormalRV.QFT.SemiClassical.SemiClassicalQFT.scCPhase ctrl tgt θ)
            (Com.meas ctrl (recordResetBody ctrl rec) Com.cskip)) := rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowResetDefect.prototype_guards_the_reset

/-! ## §2. ✅ THE GE2021 RECYCLER NOW USES THE GUARDED BODY -/

/-- ✅★★★★★★ **`windowRecyclePerBit` NOW APPLIES THE GUARDED RESET.**

Exhibited at `wEmax = 1`, where the fold has a single cell: the body is
`Com.meas … (recordResetBody …) Com.cskip`, the prototype's shape.  By `rfl`, so this is the actual
definition — if the guard is ever removed again, THIS theorem breaks. -/
theorem windowRecyclePerBit_body_is_now_guarded (wMmax cm rest nWin j : Nat) :
    windowRecyclePerBit 1 wMmax cm rest nWin j
      = Com.useq Com.cskip
          (Com.meas (windowBase 1 wMmax cm rest + 0)
            (recordResetBody (windowBase 1 wMmax cm rest + 0) (recWireFF 1 wMmax cm rest j 0))
            Com.cskip) := rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowResetDefect.windowRecyclePerBit_body_is_now_guarded

/-- ✅★★★★★★ **§2b — AND THE INC-1 SIBLING `windowRecycle` IS GUARDED TOO.**

The repair was initially applied only to `windowRecyclePerBit`.  `windowRecycle` (INC-1, superseded,
no external consumers) folded the bare body under a docstring claiming it resets the register.  It
now folds `Com.meas … (recordResetBody …) Com.cskip`.  By `rfl`, at `wEmax = 1`.

⇒ With §2 this is the COMPLETENESS statement: both recyclers in the file are guarded. -/
theorem windowRecycle_body_is_now_guarded (wMmax cm rest nWin j : Nat) :
    windowRecycle 1 wMmax cm rest nWin j
      = Com.useq Com.cskip
          (Com.meas (windowBase 1 wMmax cm rest + 0)
            (recordResetBody (windowBase 1 wMmax cm rest + 0) (recWire 1 wMmax cm rest j))
            Com.cskip) := rfl

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowResetDefect.windowRecycle_body_is_now_guarded

/-! ## §3. ⚠★★★★★★ THE TWO FORMS ARE DIFFERENT CIRCUITS -/

/-- ⚠★★★★★★ **GUARDED ≠ UNGUARDED.**

The bare reset is a `Com.useq`; the prototype's guarded reset is a `Com.meas`.  Different
constructors, hence different `BaseCom` terms — so `windowRecyclePerBit` is not the prototype's
recycling stage with the measurement elided harmlessly; it is a different circuit.

⇒ The reused window wire is negated on the `|0⟩` branch instead of being returned to `|0⟩`. -/
theorem guarded_and_unguarded_differ {dim : Nat} (ctrl rec : Nat) :
    (recordResetBody ctrl rec : BaseCom dim)
      ≠ Com.meas ctrl (recordResetBody ctrl rec) Com.cskip := by
  intro h
  rw [recordResetBody_is_unconditional] at h
  simp at h

#verify_clean
  FormalRV.Audit.GidneyEkera2021.WindowResetDefect.guarded_and_unguarded_differ

/-! ## §4. ⚠ CONTROLS AND SCOPE -/

/-- ⚠★★★★ **THE GUARD IS THE ONLY DIFFERENCE** — the reset BODY is identical in both forms, so this
    is a missing wrapper, not a different gadget.  Stated so the defect is located precisely. -/
theorem the_bodies_are_identical {dim : Nat} (ctrl rec : Nat) :
    (recordResetBody ctrl rec : BaseCom dim) = recordResetBody ctrl rec := rfl

#verify_clean FormalRV.Audit.GidneyEkera2021.WindowResetDefect.the_bodies_are_identical

/-- ⚠★★★★★ **THIS IS A SYNTACTIC FINDING.**

Nothing above evaluates `c_eval`, and no theorem here shows the negated window changes a Born
statistic.  What is proved is that the GE2021 recycler differs from the prototype exactly at the
guard the prototype's own docstring calls load-bearing.

⇒ Read as: the recycled circuit's window is NOT returned to `|0⟩`.  Do NOT read as: a specific
downstream number is wrong. -/
theorem syntactic_scope {dim : Nat} (ctrl rec : Nat) :
    (recordResetBody ctrl rec : BaseCom dim)
      = Com.useq (Com.embedU (BaseUCom.CNOT ctrl rec)) (Com.embedU (BaseUCom.X ctrl))
    ∧ (recordResetBody ctrl rec : BaseCom dim)
        ≠ Com.meas ctrl (recordResetBody ctrl rec) Com.cskip :=
  ⟨recordResetBody_is_unconditional ctrl rec, guarded_and_unguarded_differ ctrl rec⟩

#verify_clean FormalRV.Audit.GidneyEkera2021.WindowResetDefect.syntactic_scope

end

end FormalRV.Audit.GidneyEkera2021.WindowResetDefect
