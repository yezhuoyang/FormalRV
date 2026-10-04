/-
  FormalRV.Shor.ProgramAdapters.GE2021.PhaseLayerSemantics
  ════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE PHASE LAYER GETS SEMANTICS — `Circ.CZ` IS `BaseUCom.CZ`.**

  ## The blocker this removes

  `Circ.CZ a b` is `.ctrl a (.Rz b 0)` (`GateLang.lean:202`).  Its density lowering
  (`GateLangLower.lean:101-110`) is the FIVE-GATE `controlled_Rz` chain at `λ = -π`, NOT a syntactic
  `BaseUCom.CZ`.  So every phase gadget in the library lowered to something no theorem was stated
  about, and the repo worked around it in two places:

  * `GidneyPrograms.lean:261-267` records that the corrected QROM reader `unaryQROMSegCoh` spells its
    CZ correction as `H ; CX ; H` **deliberately**, because this identification was missing;
  * `Unlookup/MeasuredRelease.czBody_c_equiv_embedU_CZ` is the ~40-line detour that spelling costs.

  And on every OTHER rail the phase layer is invisible: `Circ.applyNat`, `Circ.denote`, `toGate`,
  `toGate?` and `toEGate` all send `.Rz` and `.ctrl` to the identity, and
  `CircBaseComGateFragment.straightLine` excludes both — so the `Gate`-collapse route can never reach
  a phase gadget at all.

  ## What §1 proves, and why it is cheap

      uc_eval (controlled_Rz q t (-π))  =  uc_eval (BaseUCom.CZ q t)

  Both sides are DIAGONAL on basis states and the repo already computes both actions:
  `QPE/ControlledGates.controlled_Rz_acts_on_basis_correct` gives `exp(iλ)` on the both-bits-set
  branch, `MeasuredANDUncompute.f_to_vec_CZ` gives `-1`.  At `λ = -π` they agree, and
  `matrix_eq_of_f_to_vec_action` lifts it.  ⇒ The only arithmetic is `exp(-iπ) = -1`.

  ## What it unlocks, immediately

  §3  `Circ.CZ`'s channel, hypothesis-free.
  §4  `powerProductRelease`'s cell channel becomes UNCONDITIONAL — `LoopLeafSemantics` had to take the
      correction's lowering as a hypothesis; it no longer does.
  §5  `maskedPhaseFlips`' cell, the Gidney-2025 phase layer's only gate, which had ZERO semantics.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.LoopLeafSemantics
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.SweepDeferral
import FormalRV.QPE.ControlledGates
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open FormalRV.Shor.MeasuredLookupUncompute (measBitUncompute)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease
  (measStep)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupDeferral (cifU measBlock)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupSweepDeferral (sweep_defers)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
  (blockProd forRange_blockProd_congr forRangeDown_blockProd_congr
   forRange_blockProd_congr_of_lt forRangeDown_blockProd_congr_of_lt)

/-- Local alias for the cell-identification rule, to keep §4 on one line. -/
abbrev measStepEquiv := @FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.measStep_c_equiv_measBitUncompute_of_equiv

set_option autoImplicit false

noncomputable section

/-! ## §1. ★★★★★ THE IDENTIFICATION -/

/-- `exp(-iπ) = -1`. -/
theorem exp_neg_pi_mul_I : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- **★★★★★ THE FIVE-GATE CONTROLLED-`Rz` AT `λ = -π` IS EXACTLY `CZ`.**

This is the lemma whose absence forced the corrected QROM reader to spell its correction as
`H ; CX ; H` and forced a 40-line detour in the unlookup column. -/
theorem uc_eval_controlled_Rz_neg_pi_eq_CZ {dim : Nat} (q t : Nat)
    (hq : q < dim) (ht : t < dim) (hqt : q ≠ t) :
    uc_eval (FormalRV.Framework.BaseUCom.controlled_Rz q t (-Real.pi) : BaseUCom dim)
      = uc_eval (BaseUCom.CZ q t : BaseUCom dim) := by
  have hdefeq : (FormalRV.Framework.BaseUCom.controlled_Rz q t (-Real.pi) : BaseUCom dim)
      = FormalRV.SQIRPort.controlled_Rz q t (-Real.pi) := rfl
  rw [hdefeq]
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [FormalRV.SQIRPort.controlled_Rz_acts_on_basis_correct dim q t hq ht hqt (-Real.pi) f,
    FormalRV.Shor.MeasuredANDUncompute.f_to_vec_CZ dim q t hq ht hqt f]
  congr 1
  by_cases h1 : f q = true <;> by_cases h2 : f t = true <;>
    simp [h1, h2, exp_neg_pi_mul_I]

/-! ## §2. THE LOWERING — `Circ.CZ`'s density image, verbatim -/

/-- `Circ.CZ` lowers to the five-gate chain, by `rfl`.  Stated so §3 is about the real image of
`Circ.toBaseCom` and not about a term chosen to make the proof convenient. -/
theorem circCZ_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : GExpr) :
    (Circ.CZ a b).toBaseCom aenv dim env off
      = some (Com.embedU (FormalRV.Framework.BaseUCom.controlled_Rz
          (off + a.eval env aenv) (off + b.eval env aenv)
          (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit 0).eval env aenv)) : ℝ))) := rfl

/-! ## §3. ★★★★★ `Circ.CZ`'s CHANNEL — hypothesis-free -/

/-- **★★★★★ THE FROZEN LANGUAGE'S `CZ` IS THE REAL `CZ`, ON THE DENSITY RAIL.**

At every `dim`, `aenv`, `env`, `off`, for any two in-range distinct wires. -/
theorem circCZ_c_equiv_embedU_CZ (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b : GExpr)
    (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (hab : off + a.eval env aenv ≠ off + b.eval env aenv) :
    ∃ C : BaseCom dim, (Circ.CZ a b).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (Com.embedU (BaseUCom.CZ (off + a.eval env aenv)
          (off + b.eval env aenv) : BaseUCom dim)) := by
  refine ⟨_, circCZ_toBaseCom dim aenv env off a b, ?_⟩
  have hlam : (-(Real.pi / (2 : ℝ) ^ ((GExpr.lit 0).eval env aenv)) : ℝ) = -Real.pi := by
    show (-(Real.pi / (2 : ℝ) ^ (0 : Nat)) : ℝ) = _
    norm_num
  rw [hlam]
  exact c_equiv_of_uc_equiv (uc_eval_controlled_Rz_neg_pi_eq_CZ _ _ ha hb hab)

/-! ## §4. ★★★★★ `powerProductRelease`'s CELL CHANNEL, NOW UNCONDITIONAL

`LoopLeafSemantics.ppRelease_cell_channel` had to take the correction's lowering as a hypothesis
because nothing named `Circ.CZ`'s unitary.  §3 names it, so the hypothesis goes away. -/

/-- **★★★★★ EVERY CELL OF THE SHIPPED PAPER-FAITHFUL MEASURED UNCOMPUTE IS
`measBitUncompute … (CZ …)` — no hypotheses about the correction.**

Combined with `LoopLeafSemantics.ppRelease_is_a_measStep_sweep` (the `rfl` anchor showing the frozen
`powerProductRelease` IS this sweep), the gadget's per-cell semantics is now closed: it is exactly
Gidney's measured AND-uncompute with a genuine `CZ` fixup, on the density rail, at every layout. -/
theorem ppRelease_cell_channel_unconditional (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (ha : off + (GExpr.add (.var "ppBase") (.var "S")).eval env aenv < dim)
    (hb : off + (GExpr.add (.var "addrBase") (.var "i")).eval env aenv < dim)
    (hab : off + (GExpr.add (.var "ppBase") (.var "S")).eval env aenv
         ≠ off + (GExpr.add (.var "addrBase") (.var "i")).eval env aenv) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom aenv dim
        (measStep FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseWire
          FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseFixup) env off = some C
      ∧ c_equiv C (measBitUncompute dim
          (off + FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseWire.eval env aenv)
          (BaseUCom.CZ (off + (GExpr.add (.var "ppBase") (.var "S")).eval env aenv)
            (off + (GExpr.add (.var "addrBase") (.var "i")).eval env aenv))) := by
  obtain ⟨B, hB, hBP⟩ := circCZ_c_equiv_embedU_CZ dim aenv env off
    (.add (.var "ppBase") (.var "S")) (.add (.var "addrBase") (.var "i")) ha hb hab
  exact measStepEquiv aenv dim env off _ _ _ B hB hBP

/-! ## §5. ★★★★★ `maskedPhaseFlips` — the Gidney-2025 phase layer's only gate

Its cell is `Circ.ctrl (ppLow + mL) (Circ.Z (ppHigh + mH))`, gated by a table bit.  Since
`Circ.Z q = .Rz q 0` (`GateLang.lean:199`), that cell IS `Circ.CZ` — §5a is that by `rfl` — so §3
gives it semantics.  ⇒ The Gidney-2025 phase layer, which had ZERO semantic theorems, now has one. -/

/-- **⚠★★★★ §5a — `maskedPhaseFlips`' CELL IS A `Circ.CZ`.**  `rfl`: `Circ.Z` is `Rz _ 0`. -/
theorem maskedPhaseFlips_cell_is_CZ (a b : GExpr) :
    Circ.ctrl a (Circ.Z b) = Circ.CZ a b := rfl

/-- **⚠★★★ §5b — and the frozen gadget really is built from that cell.** -/
theorem maskedPhaseFlips_is_library :
    ((gidneyGadgets.find "maskedPhaseFlips").map (·.body))
      = some (Circ.forRange "mL" (.lit 0) (.pow (.lit 2) (.var "kL"))
          (Circ.forRange "mH" (.lit 0) (.pow (.lit 2) (.var "kH"))
            (Circ.ite (.testBit (.idx "Tbar" (.add (.var "tOff") (.var "mL"))) (.var "mH"))
              (Circ.CZ (.add (.var "ppLow") (.var "mL")) (.add (.var "ppHigh") (.var "mH")))
              Circ.skip))) := rfl

/-- **★★★★★ §5c — `maskedPhaseFlips`' CELL CHANNEL.**

When the table bit is set the cell is a genuine `CZ` between the two power-product wires; when it is
clear the cell is `cskip`.  ⇒ The first semantic statement about the Gidney-2025 phase layer. -/
theorem maskedPhaseFlips_cell_channel (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (p : GPred) (a b : GExpr)
    (ha : off + a.eval env aenv < dim) (hb : off + b.eval env aenv < dim)
    (hab : off + a.eval env aenv ≠ off + b.eval env aenv) :
    ∃ C : BaseCom dim,
      (Circ.ite p (Circ.ctrl a (Circ.Z b)) Circ.skip).toBaseCom aenv dim env off = some C
      ∧ c_equiv C (if p.eval env aenv
          then Com.embedU (BaseUCom.CZ (off + a.eval env aenv) (off + b.eval env aenv))
          else Com.cskip) := by
  by_cases hp : p.eval env aenv
  · obtain ⟨C, hC, hCZ⟩ := circCZ_c_equiv_embedU_CZ dim aenv env off a b ha hb hab
    refine ⟨C, ?_, ?_⟩
    · show (if p.eval env aenv then _ else _) = some C
      rw [if_pos hp]; exact hC
    · rw [if_pos hp]; exact hCZ
  · refine ⟨Com.cskip, ?_, ?_⟩
    · show (if p.eval env aenv then _ else _) = some Com.cskip
      rw [if_neg hp]; rfl
    · rw [if_neg hp]
      exact c_equiv_refl _

/-! ## §6. ⚠ NON-DEGENERACY -/

/-- ⚠★★ **The phase layer is invisible on the basis rails** — `Circ.CZ`'s `toGate?` image refuses to
exist, which is why §1–§5 had to be done on the density rail and could not have been done anywhere
else. -/
theorem circCZ_has_no_gate_image (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (Circ.CZ a b).toGate? env aenv = none := rfl

/-! ## §6. ★★★★★ `powerProductRelease`'s LAYER SWEEP, CLOSED

§4 gives ONE cell.  §6 gives a whole layer: the inner `forRange "S"` of the shipped release is,
as a channel, the `blockProd` of Gidney measured-uncomputes with genuine `CZ` fixups — at every layer
index, every layout, every `dim`.

Route: `FoldAlgebra.forRange_blockProd_congr` (the rung that turns an `∃`-shaped per-cell channel
theorem into a whole sweep) applied to §4's `ppRelease_cell_channel_unconditional`.  No new algebra. -/

/-- The wire the release measures at mask index `m` of the current layer. -/
def ppWireAt (aenv : ArrEnv) (env : VarEnv) (off m : Nat) : Nat :=
  off + FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseWire.eval
    (("S", (GExpr.lit 1).eval env aenv + m) :: env) aenv

/-- The two operands of its `CZ` fixup at mask index `m`. -/
def ppCzLoAt (aenv : ArrEnv) (env : VarEnv) (off m : Nat) : Nat :=
  off + (GExpr.add (.var "ppBase") (.var "S")).eval
    (("S", (GExpr.lit 1).eval env aenv + m) :: env) aenv

def ppCzHiAt (aenv : ArrEnv) (env : VarEnv) (off m : Nat) : Nat :=
  off + (GExpr.add (.var "addrBase") (.var "i")).eval
    (("S", (GExpr.lit 1).eval env aenv + m) :: env) aenv

/-- **★★★★★ ONE LAYER OF THE SHIPPED RELEASE IS A SWEEP OF MEASURED UNCOMPUTES.**

    forRange "S" 1 (2^i) (measStep …)   ⩮   ∏ₘ measBitUncompute dim (wireₘ) (CZ loₘ hiₘ)

⇒ Combined with `LoopLeafSemantics.ppRelease_is_a_measStep_sweep` (the `rfl` anchor pinning the frozen
`powerProductRelease` to exactly this shape), the paper-faithful measured uncompute's inner structure
is now fully characterised on the density rail: layer by layer, mask by mask, it is Gidney's measured
AND-uncompute with a real `CZ` correction.

The only hypotheses are wire bounds — in range and distinct — which is where and only where `dim`
enters.

⚠★★★★★ **CORRECTED 2026-07-31 — this theorem was VACUOUS and is now not.**

It read `hlo : ∀ m, ppCzLoAt aenv env off m < dim`, quantified over ALL `m`.  But
`ppCzLoAt aenv env off m = off + ppBase + 1 + m` (`:214`) grows without bound in `m`, so `m := dim`
falsifies the hypothesis: it was **unsatisfiable**, and §6, §7 and §8 all proved nothing.

The hypotheses are now quantified over the loop's OWN range (`m < 2^i − 1`), which is the only place
the sweep evaluates a cell, via `FoldAlgebra.forRange_blockProd_congr_of_lt`.
`ppRelease_layer_hypotheses_inhabited` below exhibits a joint witness, so the class is non-empty.

⚠ This is the same defect as the retracted `∀ ctrl, ctrl < dim` in the QROM column one session
earlier, and neither `#verify_clean` nor the adjacent `ppRelease_layer_is_nonempty` control could see
it — the latter checks that the *loop range* is non-empty, which was never in doubt.  **When removing
or widening a hypothesis, first ask what makes it satisfiable.** -/
theorem ppRelease_layer_channel (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hlo : ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval env aenv - (GExpr.lit 1).eval env aenv →
      ppCzLoAt aenv env off m < dim)
    (hhi : ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval env aenv - (GExpr.lit 1).eval env aenv →
      ppCzHiAt aenv env off m < dim)
    (hne : ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval env aenv - (GExpr.lit 1).eval env aenv →
      ppCzLoAt aenv env off m ≠ ppCzHiAt aenv env off m) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom aenv dim
        (Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
          (measStep FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseWire
            FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseFixup)) env off = some C
      ∧ c_equiv C (blockProd
          (fun m => measBitUncompute dim (ppWireAt aenv env off m)
            (BaseUCom.CZ (ppCzLoAt aenv env off m) (ppCzHiAt aenv env off m)))
          (List.range ((GExpr.pow (.lit 2) (.var "i")).eval env aenv
            - (GExpr.lit 1).eval env aenv))) :=
  forRange_blockProd_congr_of_lt aenv env off "S" (.lit 1) (.pow (.lit 2) (.var "i")) _ _
    (fun m hm => ppRelease_cell_channel_unconditional dim aenv _ off (hlo m hm) (hhi m hm)
      (hne m hm))

/-- ⚠★★ **The layer is not empty**: at `i = 2` the layer sweeps three masks, so §6 is not a
statement about `cskip`.

⚠ This control was ALREADY HERE while §6 was vacuous, and it passed — because an empty loop range was
never the problem.  Kept, but read it as what it is: a statement about the RANGE, not about the
hypotheses.  `ppRelease_layer_hypotheses_inhabited` is the one that guards vacuity. -/
theorem ppRelease_layer_is_nonempty :
    ((GExpr.pow (.lit 2) (.var "i")).eval [("i", 2)] [] - (GExpr.lit 1).eval [("i", 2)] []) = 3 := by
  decide

/-- ⚠★★★★★ **§6's HYPOTHESIS CLASS IS INHABITED** — the control that was missing while the theorem
was vacuous.

At `i = 2` the layer sweeps `m ∈ {0,1,2}`; with `ppBase = 25`, `addrBase = 19`, `off = 0` and
`dim = 64` the three bounded hypotheses hold simultaneously.  These are the frozen program's own
window-0 numbers (`Unlookup/Workspace.envShipped`), not a convenient fiction.

⇒ §6 has content.  Compare `no_universal_growing_wire_bound` (`FoldAlgebra`), which shows the OLD
unbounded form could not have been satisfied by these or any other numerals. -/
theorem ppRelease_layer_hypotheses_inhabited :
    (∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval [("i", 2), ("ppBase", 25), ("addrBase", 19)] []
              - (GExpr.lit 1).eval [("i", 2), ("ppBase", 25), ("addrBase", 19)] [] →
        ppCzLoAt [] [("i", 2), ("ppBase", 25), ("addrBase", 19)] 0 m < 64)
    ∧ (∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval [("i", 2), ("ppBase", 25), ("addrBase", 19)] []
              - (GExpr.lit 1).eval [("i", 2), ("ppBase", 25), ("addrBase", 19)] [] →
        ppCzHiAt [] [("i", 2), ("ppBase", 25), ("addrBase", 19)] 0 m < 64)
    ∧ (∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval [("i", 2), ("ppBase", 25), ("addrBase", 19)] []
              - (GExpr.lit 1).eval [("i", 2), ("ppBase", 25), ("addrBase", 19)] [] →
        ppCzLoAt [] [("i", 2), ("ppBase", 25), ("addrBase", 19)] 0 m
          ≠ ppCzHiAt [] [("i", 2), ("ppBase", 25), ("addrBase", 19)] 0 m) := by
  have hb : (GExpr.pow (.lit 2) (.var "i")).eval [("i", 2), ("ppBase", 25), ("addrBase", 19)] []
      - (GExpr.lit 1).eval [("i", 2), ("ppBase", 25), ("addrBase", 19)] [] = 3 := by decide
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩ <;>
    rw [hb] at hm <;> interval_cases m <;> decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_layer_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_layer_is_nonempty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_layer_hypotheses_inhabited
/-! ## §7. ★★★★★ THE WHOLE DOUBLE SWEEP — `powerProductRelease`'s measured half, CLOSED

§6 gives one layer.  §7 gives the descending sweep over ALL layers, which is the entire measured half
of the shipped gadget.

Route: `FoldAlgebra.forRangeDown_blockProd_congr` applied to §6.  §6's conclusion is already
`∃`-shaped, which is exactly what that rung consumes — so this is a two-line composition, not a new
induction. -/

/-- **★★★★★ THE SHIPPED PAPER-FAITHFUL MEASURED UNCOMPUTE, AS A NESTED SWEEP OF `measBitUncompute`.**

    forRangeDown "i" k (forRange "S" 1 (2^i) (measStep …))
      ⩮  ∏ᵢ ∏ₘ measBitUncompute dim (wireᵢₘ) (CZ loᵢₘ hiᵢₘ)

at every layout and every `dim`, on the density rail.

⇒ With `LoopLeafSemantics.ppRelease_is_a_measStep_sweep` (the `rfl` anchor to `gidneyGadgets`) this
says: the frozen `powerProductRelease`'s measured half IS, layer by layer and mask by mask, Gidney's
measured AND-uncompute with a genuine `CZ` fixup — the object
`MeasuredANDUncompute.measANDUncompute_perfect` is stated about.

⚠ SCOPE: this is the measured half.  The gadget's trailing Clifford copy-back
(`forRange "i" 0 k (CX …)`) and `|1⟩`-slot reset (`X ppBase`) are separate factors; the copy-back is
covered by `LoopLeafSemantics.cxLoop_c_equiv_npar`.

⚠★★★★★ **CORRECTED 2026-07-31 — vacuous before, for the same reason as §6.**  Both quantifiers are
now bounded by the sweeps they range over: the layer index by the gadget's own `k`, the mask index by
that layer's `2^i − 1`. -/
theorem ppRelease_sweep_channel (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hlo : ∀ i, i < (GExpr.var "k").eval env aenv →
      ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
              - (GExpr.lit 1).eval (("i", i) :: env) aenv →
        ppCzLoAt aenv (("i", i) :: env) off m < dim)
    (hhi : ∀ i, i < (GExpr.var "k").eval env aenv →
      ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
              - (GExpr.lit 1).eval (("i", i) :: env) aenv →
        ppCzHiAt aenv (("i", i) :: env) off m < dim)
    (hne : ∀ i, i < (GExpr.var "k").eval env aenv →
      ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
              - (GExpr.lit 1).eval (("i", i) :: env) aenv →
        ppCzLoAt aenv (("i", i) :: env) off m
          ≠ ppCzHiAt aenv (("i", i) :: env) off m) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom aenv dim
        (Circ.forRangeDown "i" (.var "k")
          (Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
            (measStep FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseWire
              FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseFixup)))
          env off = some C
      ∧ c_equiv C (blockProd
          (fun i => blockProd
            (fun m => measBitUncompute dim (ppWireAt aenv (("i", i) :: env) off m)
              (BaseUCom.CZ (ppCzLoAt aenv (("i", i) :: env) off m)
                (ppCzHiAt aenv (("i", i) :: env) off m)))
            (List.range ((GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
              - (GExpr.lit 1).eval (("i", i) :: env) aenv)))
          (List.range ((GExpr.var "k").eval env aenv)).reverse) :=
  forRangeDown_blockProd_congr_of_lt aenv env off "i" (.var "k") _ _
    (fun i hi => ppRelease_layer_channel dim aenv (("i", i) :: env) off (hlo i hi) (hhi i hi)
      (hne i hi))

/-- ⚠★★ **The sweep is not empty**: at `k = 3` it runs three layers, descending.

⚠ Same caveat as `ppRelease_layer_is_nonempty`: this is a fact about the RANGE and it passed
throughout the period §7 was vacuous. -/
theorem ppRelease_sweep_is_nonempty :
    (List.range ((GExpr.var "k").eval [("k", 3)] [])).reverse = [2, 1, 0] := by decide

/-- ⚠★★★★★ **§7/§8's HYPOTHESIS CLASS IS INHABITED**, at the frozen program's own window-0 layout.

`k = 2` is the low half's width at the shipped `w = 3` (`⌊w/2⌋ = 1`… taken here at the wider `k = 2`
so both layers `i ∈ {0,1}` are exercised), `ppBase = 25`, `addrBase = 19`, `off = 0`, `dim = 64`.
Layer `i` sweeps `m < 2^i − 1`, so the live indices are `i = 1, m = 0` — the sweep is not empty and
the bounds hold on it.

⇒ §7 and §8 have content.  The OLD unbounded hypotheses admitted no witness whatsoever. -/
theorem ppRelease_sweep_hypotheses_inhabited :
    (∀ i, i < (GExpr.var "k").eval [("k", 2), ("ppBase", 25), ("addrBase", 19)] [] →
      ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval
                 (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) []
              - (GExpr.lit 1).eval (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) [] →
        ppCzLoAt [] (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) 0 m < 64)
    ∧ (∀ i, i < (GExpr.var "k").eval [("k", 2), ("ppBase", 25), ("addrBase", 19)] [] →
      ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval
                 (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) []
              - (GExpr.lit 1).eval (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) [] →
        ppCzHiAt [] (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) 0 m < 64)
    ∧ (∀ i, i < (GExpr.var "k").eval [("k", 2), ("ppBase", 25), ("addrBase", 19)] [] →
      ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval
                 (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) []
              - (GExpr.lit 1).eval (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) [] →
        ppCzLoAt [] (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) 0 m
          ≠ ppCzHiAt [] (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) 0 m) := by
  have hk : (GExpr.var "k").eval [("k", 2), ("ppBase", 25), ("addrBase", 19)] [] = 2 := by decide
  have h0 : ∀ i : Nat,
      (GExpr.pow (.lit 2) (.var "i")).eval
          (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) []
        - (GExpr.lit 1).eval (("i", i) :: [("k", 2), ("ppBase", 25), ("addrBase", 19)]) []
      = 2 ^ i - 1 := fun _ => rfl
  refine ⟨fun i hi m hm => ?_, fun i hi m hm => ?_, fun i hi m hm => ?_⟩ <;>
    rw [hk] at hi <;> rw [h0] at hm <;> interval_cases i <;> simp at hm <;>
    subst hm <;> decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_sweep_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_sweep_is_nonempty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_sweep_hypotheses_inhabited
/-! ## §8. ★★★★★ THE WHOLE GADGET — `powerProductRelease`'s COMPLETE DENSITY CHANNEL

The frozen body has three factors: the measured double sweep (§7), the Clifford copy-back
(a CX loop, `LoopLeafSemantics.cxLoop_c_equiv_npar`), and the `|1⟩`-slot reset (a bare `X`).
`LeafBridge.toBaseCom_seq3_c_equiv` composes them.

⇒ §8 is the complete semantic characterisation of the shipped paper-faithful measured uncompute, on
the density rail, at every layout: measured sweep, then `npar` of CNOTs, then one `X`. -/

/-- **★★★★★ `powerProductRelease`'s COMPLETE CHANNEL.**

Every factor of the frozen gadget, characterised:

    (∏ᵢ ∏ₘ measBitUncompute … (CZ …))  ⨾  embedU (npar k CNOT)  ⨾  embedU (X ppBase)

⇒ Composed with `LoopLeafSemantics.ppRelease_is_a_measStep_sweep`, which pins the frozen body to this
shape by `rfl`, this is the gadget's semantics — not a fragment of it, and not a re-transcription.

⚠★★★★★ **CORRECTED 2026-07-31 — vacuous before, inherited from §7.**  The wire hypotheses are now
bounded by the two sweeps' own ranges; `ppRelease_sweep_hypotheses_inhabited` witnesses them. -/
theorem ppRelease_full_channel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hlo : ∀ i, i < (GExpr.var "k").eval env aenv →
      ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
              - (GExpr.lit 1).eval (("i", i) :: env) aenv →
        ppCzLoAt aenv (("i", i) :: env) off m < dim)
    (hhi : ∀ i, i < (GExpr.var "k").eval env aenv →
      ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
              - (GExpr.lit 1).eval (("i", i) :: env) aenv →
        ppCzHiAt aenv (("i", i) :: env) off m < dim)
    (hne : ∀ i, i < (GExpr.var "k").eval env aenv →
      ∀ m, m < (GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
              - (GExpr.lit 1).eval (("i", i) :: env) aenv →
        ppCzLoAt aenv (("i", i) :: env) off m
          ≠ ppCzHiAt aenv (("i", i) :: env) off m) :
    ∃ A B C : BaseCom dim,
      Circ.toBaseCom aenv dim
        (Circ.seq
          (Circ.forRangeDown "i" (.var "k")
            (Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
              (measStep FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseWire
                FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseFixup)))
          (Circ.seq
            (Circ.forRange "i" (.lit 0) (.var "k")
              (Circ.CX (.add (.var "addrBase") (.var "i"))
                       (.add (.var "ppBase") (.pow (.lit 2) (.var "i")))))
            (Circ.X (.var "ppBase")))) env off
        = some (Com.useq A (Com.useq B C))
      ∧ c_equiv (Com.useq A (Com.useq B C))
          (Com.useq
            (blockProd
              (fun i => blockProd
                (fun m => measBitUncompute dim (ppWireAt aenv (("i", i) :: env) off m)
                  (BaseUCom.CZ (ppCzLoAt aenv (("i", i) :: env) off m)
                    (ppCzHiAt aenv (("i", i) :: env) off m)))
                (List.range ((GExpr.pow (.lit 2) (.var "i")).eval (("i", i) :: env) aenv
                  - (GExpr.lit 1).eval (("i", i) :: env) aenv)))
              (List.range ((GExpr.var "k").eval env aenv)).reverse)
            (Com.useq
              (Com.embedU (FormalRV.Framework.BaseUCom.npar
                ((GExpr.var "k").eval env aenv - (GExpr.lit 0).eval env aenv)
                (fun m => BaseUCom.CNOT
                  (FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.cxWire aenv env off "i"
                    (.lit 0) (.add (.var "addrBase") (.var "i")) m)
                  (FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.cxWire aenv env off "i"
                    (.lit 0) (.add (.var "ppBase") (.pow (.lit 2) (.var "i"))) m))))
              (Com.embedU (BaseUCom.X (off + (GExpr.var "ppBase").eval env aenv))))) := by
  obtain ⟨A, hA, hAe⟩ := ppRelease_sweep_channel dim aenv env off hlo hhi hne
  obtain ⟨B, hB, hBe⟩ :=
    FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.cxLoop_c_equiv_npar dim hd aenv env off
      "i" (.lit 0) (.var "k") (.add (.var "addrBase") (.var "i"))
      (.add (.var "ppBase") (.pow (.lit 2) (.var "i")))
  obtain ⟨hseq, hseqE⟩ := FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.toBaseCom_seq3_c_equiv
    aenv env off
    (Circ.forRangeDown "i" (.var "k")
      (Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
        (measStep FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseWire
          FormalRV.Shor.ProgramAdapters.GE2021LoopLeafSemantics.ppReleaseFixup)))
    (Circ.forRange "i" (.lit 0) (.var "k")
      (Circ.CX (.add (.var "addrBase") (.var "i"))
               (.add (.var "ppBase") (.pow (.lit 2) (.var "i")))))
    (Circ.X (.var "ppBase"))
    A B (Com.embedU (BaseUCom.X (off + (GExpr.var "ppBase").eval env aenv)))
    _ _ (Com.embedU (BaseUCom.X (off + (GExpr.var "ppBase").eval env aenv)))
    hA hB rfl hAe hBe (c_equiv_refl _)
  exact ⟨A, B, _, hseq, hseqE⟩

/-! ## §9. ★★★★★ `hP` IS DISCHARGED FOR THE `CZ` CORRECTION

`measBitUncompute_perfect` (`MeasuredLookupUncompute.lean:207`) carries four hypotheses.  Two are
about the correction unitary:

    hP : ∀ f, uc_eval P * f_to_vec dim f = (if φj f then (-1:ℂ) else 1) • f_to_vec dim f
    hφ : ∀ f v, φj (update f q v) = φj f

Both are now closed for Gidney's `CZ` fixup, and neither needs new matrix work.  `f_to_vec_CZ`
(`MeasuredANDUncompute.lean:92`) is **verbatim** `hP`'s conclusion at `φj f := f lo && f hi`, so the
proof is a literal application; `hφ` is `update_neq` twice.

★ The wire hypotheses `lo < dim`, `hi < dim`, `lo ≠ hi` are exactly the ones
`ppRelease_cell_channel_unconditional` (§4) already takes, and that theorem hands the correction over
as a SYNTACTIC `BaseUCom.CZ` — so no `controlled_Rz → CZ` step survives at the point of use.

⚠★★★ **What this does NOT close, stated plainly.**  Discharging `hP`/`hφ` removes the hypotheses
about the CORRECTION.  It leaves `hbit`, which is about the STATE:

    hbit : ∀ i ∈ s, g i q = φj (g i)     i.e.   pp[S + 2^i] = pp[S] ∧ addr[i]

That is precisely `powerProduct`'s value invariant, which does not exist anywhere in the repo.  So
`hbit` is not one obligation among several — it is the single load-bearing obligation of the whole
release column, and `measANDUncompute_perfect`'s `hAND` is the same demand under another name.
Switching theorems renames the work; it does not remove it. -/

/-- **★★★★★ `hP`, DISCHARGED.**  A `CZ` is a ±1 diagonal on every basis state, with sign given by the
AND of its two wires — which is exactly the phase predicate the release needs. -/
theorem ppRelease_hP (dim lo hi : Nat) (hlo : lo < dim) (hhi : hi < dim) (hne : lo ≠ hi) :
    ∀ f : Nat → Bool, uc_eval (BaseUCom.CZ lo hi : BaseUCom dim) * f_to_vec dim f
      = (if (f lo && f hi) then (-1 : ℂ) else 1) • f_to_vec dim f :=
  fun f => FormalRV.Shor.MeasuredANDUncompute.f_to_vec_CZ dim lo hi hlo hhi hne f

/-- **★★★★ `hφ`, DISCHARGED.**  The phase predicate reads only the two correction wires, so writing
the MEASURED wire cannot change it — provided the measured wire is neither of them. -/
theorem ppRelease_hphi (q lo hi : Nat) (hql : lo ≠ q) (hqh : hi ≠ q) :
    ∀ (f : Nat → Bool) (v : Bool),
      (FormalRV.Framework.update f q v lo && FormalRV.Framework.update f q v hi)
        = (f lo && f hi) := by
  intro f v
  rw [FormalRV.Framework.update_neq f q lo v hql, FormalRV.Framework.update_neq f q hi v hqh]

open Matrix in
/-- **★★★★★ THE PER-CELL PERFECT UNCOMPUTE, WITH ONLY THE STATE OBLIGATION LEFT.**

Every hypothesis of `measBitUncompute_perfect` about the correction is gone; the one that remains,
`hbit`, is `powerProduct`'s value invariant and is named as such.  ★ Writing it this way is the
point: it makes the residual obligation a single, citable hypothesis instead of four entangled ones,
so the powerProduct value theorem — when it lands — plugs straight in. -/
theorem ppRelease_cell_perfect {ι : Type*} (dim q lo hi : Nat)
    (hq : q < dim) (hlo : lo < dim) (hhi : hi < dim) (hne : lo ≠ hi)
    (hql : lo ≠ q) (hqh : hi ≠ q)
    (s : Finset ι) (α : ι → ℂ) (g : ι → Nat → Bool)
    (hbit : ∀ i ∈ s, g i q = (g i lo && g i hi)) :
    c_eval (measBitUncompute dim q (BaseUCom.CZ lo hi))
        ((∑ i ∈ s, α i • f_to_vec dim (g i))
          * (∑ i ∈ s, α i • f_to_vec dim (g i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (FormalRV.Framework.update (g i) q false))
          * (∑ i ∈ s, α i • f_to_vec dim (FormalRV.Framework.update (g i) q false))ᴴ :=
  FormalRV.Shor.MeasuredLookupUncompute.measBitUncompute_perfect q hq
    (BaseUCom.CZ lo hi) (fun f => f lo && f hi)
    (ppRelease_hP dim lo hi hlo hhi hne)
    (ppRelease_hphi q lo hi hql hqh)
    s α g hbit

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_hP
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_hphi
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_cell_perfect
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_full_channel
/-! ## §9. ★★★★★ THE CORRECTION COMMUTES WITH EVERY PROJECTOR — no layout hypothesis at all

`SweepDeferral.sweep_defers` carries three obligations on the correction family.  The FIRST,
`hUproj` — the correction commutes with the projector at every output wire — is FREE for a
`CZ`-shaped correction, and §9 proves it.

Why it is free: `CZ` is DIAGONAL in the computational basis (it is a pure phase, `f_to_vec_CZ`), and
so is `proj`.  Two diagonal matrices commute whatever wires they touch.  ⇒ **No relation between the
correction wires and the measured wire is needed** — which is exactly why this obligation, unlike the
other two, costs the caller nothing. -/

/-- **★★★★★ A `CZ` COMMUTES WITH THE PROJECTOR AT ANY WIRE — INCLUDING ITS OWN.**

No disjointness, no distinctness from `q`: both operators are diagonal on basis states, so the two
scalars simply commute.

⇒ This discharges `SweepDeferral.sweep_defers`' `hUproj` for every `CZ` correction — in particular
for `maskedPhaseFlips`, whose every cell is a `CZ` (§5) or `cskip`. -/
theorem cz_proj_comm (dim a b q : Nat) (ha : a < dim) (hb : b < dim) (hq : q < dim)
    (hab : a ≠ b) (v : Bool) :
    uc_eval (BaseUCom.CZ a b : BaseUCom dim) * FormalRV.Framework.BaseUCom.proj q dim v
      = FormalRV.Framework.BaseUCom.proj q dim v * uc_eval (BaseUCom.CZ a b : BaseUCom dim) := by
  refine FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.mul_assoc, Matrix.mul_assoc,
    FormalRV.Shor.MeasuredANDUncompute.f_to_vec_CZ dim a b ha hb hab f]
  cases v with
  | false =>
      rw [proj_false_on_f_to_vec dim q hq]
      by_cases h : f q
      · rw [if_pos h, Matrix.mul_zero]
        rw [Matrix.mul_smul, proj_false_on_f_to_vec dim q hq, if_pos h, smul_zero]
      · rw [if_neg h, Matrix.mul_smul, proj_false_on_f_to_vec dim q hq, if_neg h,
          FormalRV.Shor.MeasuredANDUncompute.f_to_vec_CZ dim a b ha hb hab f]
  | true =>
      rw [proj_true_on_f_to_vec dim q hq]
      by_cases h : f q
      · rw [if_pos h, Matrix.mul_smul, proj_true_on_f_to_vec dim q hq, if_pos h,
          FormalRV.Shor.MeasuredANDUncompute.f_to_vec_CZ dim a b ha hb hab f]
      · rw [if_neg h, Matrix.mul_zero, Matrix.mul_smul,
          proj_true_on_f_to_vec dim q hq, if_neg h, smul_zero]

/-- ⚠★★★ **AND IT REALLY IS UNCONDITIONAL IN `q`** — the wire may be one of the `CZ` operands.

⇒ So the discharge covers the diagonal case `q = a`, which is where a naive disjointness argument
would fail and where the measured wire of the unlookup actually sits. -/
theorem cz_proj_comm_at_its_own_wire (dim a b : Nat) (ha : a < dim) (hb : b < dim)
    (hab : a ≠ b) (v : Bool) :
    uc_eval (BaseUCom.CZ a b : BaseUCom dim) * FormalRV.Framework.BaseUCom.proj a dim v
      = FormalRV.Framework.BaseUCom.proj a dim v * uc_eval (BaseUCom.CZ a b : BaseUCom dim) :=
  cz_proj_comm dim a b a ha hb ha hab v

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.cz_proj_comm
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.cz_proj_comm_at_its_own_wire
/-! ## §10. ★★★★★ THE LAST TWO OBLIGATIONS — and what is left after them

`SweepDeferral.sweep_defers` carries three obligations on the correction family.  §9 discharged
`hUproj` unconditionally.  §10 discharges `hUH` and `hUX`, which need only that the correction misses
the wire in question.

`BaseUCom.CZ a b` is `H b ; CNOT a b ; H b` (`QuantumGate.lean:171-172`), so its support is `{a, b}`;
a single-qubit gate at `p ∉ {a, b}` commutes with each of the three factors and hence with the
product.  ⇒ After §10 **every remaining hypothesis of the unlookup sweep is a LAYOUT fact** — no
unitary algebra is left. -/

/-- If a matrix commutes with `X` and with `Y`, it commutes with `X * Y`. -/
private theorem comm_mul {dim : Nat} (P X Y : Square dim)
    (hX : P * X = X * P) (hY : P * Y = Y * P) : P * (X * Y) = (X * Y) * P := by
  rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, ← Matrix.mul_assoc]

/-- **★★★★★ A SINGLE-QUBIT GATE OFF A `CZ`'s TWO WIRES COMMUTES WITH IT.**

Generic in the gate, so it covers the measurement sweep's `H` (`hUH`) and the reset sweep's `X`
(`hUX`) at once.

⇒ With §9 this leaves `SweepDeferral.sweep_defers` needing nothing but wire facts. -/
theorem cz_app1_comm (dim a b p : Nat) (U : BaseUnitary 1) (hpa : p ≠ a) (hpb : p ≠ b) :
    uc_eval (UCom.app1 U p : BaseUCom dim) * uc_eval (BaseUCom.CZ a b : BaseUCom dim)
      = uc_eval (BaseUCom.CZ a b : BaseUCom dim) * uc_eval (UCom.app1 U p : BaseUCom dim) := by
  have hCZ : uc_eval (BaseUCom.CZ a b : BaseUCom dim)
      = uc_eval (BaseUCom.H b : BaseUCom dim) * uc_eval (BaseUCom.CNOT a b : BaseUCom dim)
        * uc_eval (BaseUCom.H b : BaseUCom dim) := rfl
  cases U with
  | R x y z =>
      have hH : uc_eval (UCom.app1 (BaseUnitary.R x y z) p : BaseUCom dim)
            * uc_eval (BaseUCom.H b : BaseUCom dim)
          = uc_eval (BaseUCom.H b : BaseUCom dim)
            * uc_eval (UCom.app1 (BaseUnitary.R x y z) p : BaseUCom dim) :=
        pad_u_disjoint_comm' dim p b _ _ hpb
      have hC : uc_eval (UCom.app1 (BaseUnitary.R x y z) p : BaseUCom dim)
            * uc_eval (BaseUCom.CNOT a b : BaseUCom dim)
          = uc_eval (BaseUCom.CNOT a b : BaseUCom dim)
            * uc_eval (UCom.app1 (BaseUnitary.R x y z) p : BaseUCom dim) :=
        pad_u_pad_ctrl_disjoint_comm dim p a b _ _ hpa hpb
      rw [hCZ]
      exact comm_mul _ _ _ (comm_mul _ _ _ hH hC) hH

/-- **★★★★★ THE UNLOOKUP SWEEP'S THREE OBLIGATIONS, ALL DISCHARGED FOR A `CZ` CORRECTION.**

For a correction that is a `CZ` on wires `a`, `b`, and any output wire `p` distinct from both:

* `hUproj` — free (§9, no hypothesis at all: both operators are diagonal);
* `hUH`    — the measurement sweep's Hadamard commutes with it;
* `hUX`    — the reset sweep's `X` commutes with it.

⇒ **Every remaining hypothesis of `SweepDeferral.sweep_defers` is now a LAYOUT fact** — that the
correction's wires are in range and differ from the output wire.  No unitary-algebra obligation
survives.  For the shipped unlookup that means the residual is precisely "`maskedPhaseFlips` acts on
the power-product registers, not on the output word", which is a `Unlookup/Layout` statement. -/
theorem cz_correction_meets_all_three (dim a b p : Nat)
    (ha : a < dim) (hb : b < dim) (hp : p < dim) (hab : a ≠ b)
    (hpa : p ≠ a) (hpb : p ≠ b) :
    (∀ v : Bool, uc_eval (BaseUCom.CZ a b : BaseUCom dim)
        * FormalRV.Framework.BaseUCom.proj p dim v
      = FormalRV.Framework.BaseUCom.proj p dim v * uc_eval (BaseUCom.CZ a b : BaseUCom dim))
    ∧ (uc_eval (BaseUCom.CZ a b : BaseUCom dim) * uc_eval (BaseUCom.H p : BaseUCom dim)
      = uc_eval (BaseUCom.H p : BaseUCom dim) * uc_eval (BaseUCom.CZ a b : BaseUCom dim))
    ∧ (uc_eval (BaseUCom.X p : BaseUCom dim) * uc_eval (BaseUCom.CZ a b : BaseUCom dim)
      = uc_eval (BaseUCom.CZ a b : BaseUCom dim) * uc_eval (BaseUCom.X p : BaseUCom dim)) :=
  ⟨fun v => cz_proj_comm dim a b p ha hb hp hab v,
   (cz_app1_comm dim a b p _ hpa hpb).symm,
   cz_app1_comm dim a b p _ hpa hpb⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.cz_app1_comm
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.cz_correction_meets_all_three
/-! ## §11. ★★★★★ THE CAPSTONE — the deferred sweep fuses for ANY `CZ` correction, on LAYOUT ALONE

§9 and §10 discharged all three of `sweep_defers`' correction obligations.  §11 packages that: for a
correction family that is a `CZ` per bit, the shipped `measure-all ⨾ correct-all ⨾ reset-all` fuses
into `∏ₖ measBitUncompute` given **nothing but wire facts** — every operand in range, the two `CZ`
wires distinct, and both distinct from every output wire.

⇒ No unitary-algebra hypothesis survives.  For `ge2021Unlookup`, whose correction is
`maskedPhaseFlips` and whose every cell is a `CZ` or `cskip` (§5), the entire residual is the layout
claim "the phase flips act on the power-product registers, not the output word". -/

/-- **★★★★★ THE DEFERRED SWEEP FUSES FOR A `CZ` CORRECTION FAMILY — LAYOUT HYPOTHESES ONLY.** -/
theorem sweep_defers_for_cz (dim : Nat) (pos : Nat → Nat) (czA czB : Nat → Nat) (l : List Nat)
    (hnd : l.Nodup)
    (hlt : ∀ k ∈ l, pos k < dim)
    (hinj : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → pos k ≠ pos k')
    (hA : ∀ k ∈ l, czA k < dim) (hB : ∀ k ∈ l, czB k < dim)
    (hAB : ∀ k ∈ l, czA k ≠ czB k)
    (hoffA : ∀ k ∈ l, ∀ k' ∈ l, pos k' ≠ czA k)
    (hoffB : ∀ k ∈ l, ∀ k' ∈ l, pos k' ≠ czB k) :
    c_equiv
      (Com.useq
        (Com.useq
          (blockProd (fun k => measBlock (pos k)) l)
          (blockProd (fun k => cifU (pos k)
            (BaseUCom.CZ (czA k) (czB k) : BaseUCom dim)) l))
        (blockProd (fun k => cifU (pos k) (BaseUCom.X (pos k))) l))
      (blockProd (fun k => measBitUncompute dim (pos k)
        (BaseUCom.CZ (czA k) (czB k) : BaseUCom dim)) l) :=
  sweep_defers dim pos (fun k => BaseUCom.CZ (czA k) (czB k)) l hnd hlt hinj
    (fun k hk k' hk' v =>
      cz_proj_comm dim (czA k) (czB k) (pos k') (hA k hk) (hB k hk) (hlt k' hk') (hAB k hk) v)
    (fun k hk k' hk' =>
      (cz_app1_comm dim (czA k) (czB k) (pos k') _ (hoffA k hk k' hk') (hoffB k hk k' hk')).symm)
    (fun k hk k' hk' =>
      cz_app1_comm dim (czA k) (czB k) (pos k') _ (hoffA k hk k' hk') (hoffB k hk k' hk'))

/-- ⚠★★★ **THE LAYOUT HYPOTHESES ARE SATISFIABLE** — output wires `0,2,4`, phase wires `10,11`.

⇒ §11 is not a theorem whose hypothesis class is empty; a real separated layout meets it. -/
theorem sweep_defers_for_cz_is_inhabited :
    (∀ k ∈ [0, 1, 2], 2 * k < 16) ∧ (∀ k ∈ [0, 1, 2], (10 : Nat) < 16)
    ∧ (∀ k ∈ [0, 1, 2], (10 : Nat) ≠ 11)
    ∧ (∀ k ∈ [0, 1, 2], ∀ k' ∈ [0, 1, 2], 2 * k' ≠ 10) := by decide

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.sweep_defers_for_cz
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.sweep_defers_for_cz_is_inhabited
/-! ## §12. ★★★★★ THE OBLIGATIONS ARE CLOSED UNDER COMPOSITION — the last algebraic step

⚠ `maskedPhaseFlips` is NOT a single `CZ`: it is a doubly-nested loop of them (§5b), so its
correction is a PRODUCT.  §11 as stated takes one `CZ` per bit and therefore does not yet apply to it.

§12 removes that gap: all three of `sweep_defers` obligations are closed under `UCom.seq`.  So a
correction built from ANY number of `CZ`s, each off the output register, satisfies them — which is
exactly the shape `maskedPhaseFlips` has.

⇒ After §12 **the unitary-algebra side of the unlookup sweep is finished for the real correction**,
not merely for a single-gate stand-in.  The only thing left anywhere in the chain is the layout claim
that the phase wires miss the output word. -/

/-- **★★★★ `hUproj` IS CLOSED UNDER COMPOSITION.** -/
theorem proj_comm_seq {dim : Nat} (X Y : BaseUCom dim) (q : Nat) (v : Bool)
    (hX : uc_eval X * FormalRV.Framework.BaseUCom.proj q dim v
        = FormalRV.Framework.BaseUCom.proj q dim v * uc_eval X)
    (hY : uc_eval Y * FormalRV.Framework.BaseUCom.proj q dim v
        = FormalRV.Framework.BaseUCom.proj q dim v * uc_eval Y) :
    uc_eval (UCom.seq X Y : BaseUCom dim) * FormalRV.Framework.BaseUCom.proj q dim v
      = FormalRV.Framework.BaseUCom.proj q dim v * uc_eval (UCom.seq X Y : BaseUCom dim) := by
  show uc_eval Y * uc_eval X * _ = _ * (uc_eval Y * uc_eval X)
  rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, hY, Matrix.mul_assoc]

/-- **★★★★ `hUH` / `hUX` ARE CLOSED UNDER COMPOSITION** — same argument, stated for an arbitrary
single-qubit gate so it covers both. -/
theorem app1_comm_seq {dim : Nat} (X Y : BaseUCom dim) (p : Nat) (U : BaseUnitary 1)
    (hX : uc_eval (UCom.app1 U p : BaseUCom dim) * uc_eval X
        = uc_eval X * uc_eval (UCom.app1 U p : BaseUCom dim))
    (hY : uc_eval (UCom.app1 U p : BaseUCom dim) * uc_eval Y
        = uc_eval Y * uc_eval (UCom.app1 U p : BaseUCom dim)) :
    uc_eval (UCom.app1 U p : BaseUCom dim) * uc_eval (UCom.seq X Y : BaseUCom dim)
      = uc_eval (UCom.seq X Y : BaseUCom dim) * uc_eval (UCom.app1 U p : BaseUCom dim) := by
  show _ * (uc_eval Y * uc_eval X) = (uc_eval Y * uc_eval X) * _
  rw [← Matrix.mul_assoc, hY, Matrix.mul_assoc, hX, ← Matrix.mul_assoc]

/-- **★★★★★ A `CZ`-PRODUCT CORRECTION MEETS ALL THREE OBLIGATIONS.**

By induction over the product: each `CZ` factor meets them (§9/§10) and §12 closes them under
composition.  `npar n g` is the left-nested `UCom.seq` fold the repo builds loops with, so this is
directly the shape `maskedPhaseFlips` lowers to.

⇒ **The unitary-algebra side of the shipped unlookup is closed.** -/
theorem czProduct_meets_all_three (dim : Nat) (hd : 0 < dim)
    (czA czB : Nat → Nat) (n p : Nat) (hp : p < dim)
    (hA : ∀ i, i < n → czA i < dim) (hB : ∀ i, i < n → czB i < dim)
    (hAB : ∀ i, i < n → czA i ≠ czB i)
    (hpA : ∀ i, i < n → p ≠ czA i) (hpB : ∀ i, i < n → p ≠ czB i) :
    (∀ v : Bool,
        uc_eval (FormalRV.Framework.BaseUCom.npar n
            (fun i => BaseUCom.CZ (czA i) (czB i)) : BaseUCom dim)
          * FormalRV.Framework.BaseUCom.proj p dim v
        = FormalRV.Framework.BaseUCom.proj p dim v
          * uc_eval (FormalRV.Framework.BaseUCom.npar n
              (fun i => BaseUCom.CZ (czA i) (czB i)) : BaseUCom dim))
    ∧ (∀ U : BaseUnitary 1,
        uc_eval (UCom.app1 U p : BaseUCom dim)
          * uc_eval (FormalRV.Framework.BaseUCom.npar n
              (fun i => BaseUCom.CZ (czA i) (czB i)) : BaseUCom dim)
        = uc_eval (FormalRV.Framework.BaseUCom.npar n
              (fun i => BaseUCom.CZ (czA i) (czB i)) : BaseUCom dim)
          * uc_eval (UCom.app1 U p : BaseUCom dim)) := by
  induction n with
  | zero =>
      refine ⟨fun v => ?_, fun U => ?_⟩
      · show uc_eval (BaseUCom.SKIP : BaseUCom dim) * _ = _ * uc_eval (BaseUCom.SKIP : BaseUCom dim)
        rw [show (BaseUCom.SKIP : BaseUCom dim) = BaseUCom.ID 0 from rfl, uc_eval_ID_eq_one hd]
        simp
      · show _ * uc_eval (BaseUCom.SKIP : BaseUCom dim) = uc_eval (BaseUCom.SKIP : BaseUCom dim) * _
        rw [show (BaseUCom.SKIP : BaseUCom dim) = BaseUCom.ID 0 from rfl, uc_eval_ID_eq_one hd]
        simp
  | succ n ih =>
      obtain ⟨ihp, iha⟩ := ih (fun i hi => hA i (Nat.lt_succ_of_lt hi))
        (fun i hi => hB i (Nat.lt_succ_of_lt hi)) (fun i hi => hAB i (Nat.lt_succ_of_lt hi))
        (fun i hi => hpA i (Nat.lt_succ_of_lt hi)) (fun i hi => hpB i (Nat.lt_succ_of_lt hi))
      refine ⟨fun v => ?_, fun U => ?_⟩
      · exact proj_comm_seq _ _ p v (ihp v)
          (cz_proj_comm dim (czA n) (czB n) p (hA n (Nat.lt_succ_self n))
            (hB n (Nat.lt_succ_self n)) hp (hAB n (Nat.lt_succ_self n)) v)
      · exact app1_comm_seq _ _ p U (iha U)
          (cz_app1_comm dim (czA n) (czB n) p U (hpA n (Nat.lt_succ_self n))
            (hpB n (Nat.lt_succ_self n)))

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.proj_comm_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.app1_comm_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.czProduct_meets_all_three
/-! ## §13. ★★★★★ THE FINAL CAPSTONE — the sweep fuses for a PER-BIT `CZ`-PRODUCT correction

This is the shape `ge2021Unlookup` actually has: per output bit, the correction is
`maskedPhaseFlips` — a product of `CZ`s over the two power-product blocks (§5b), NOT a single gate.

§13 closes the algebra for exactly that shape.  The hypotheses that remain are, in full:
the output wires are in range and distinct (a `Nodup`/injectivity fact), and **every `CZ` operand of
every bit's correction differs from every output wire** — one LAYOUT separation, named
`PhaseWiresOffOutput` below so a call site has a single obligation to discharge rather than five
scattered ones.

⇒ Nothing else is left on the algebraic side of the shipped unlookup's deferral. -/

/-- **The one layout obligation.**  Every `CZ` operand of every bit's correction misses every output
wire, and each `CZ` acts on two distinct in-range wires.

⚠ Named as a single predicate deliberately: it is what a call site must prove about where the
power-product blocks sit relative to the output word, and nothing else about the correction matters. -/
def PhaseWiresOffOutput (dim : Nat) (pos : Nat → Nat) (czA czB : Nat → Nat → Nat)
    (nCZ : Nat → Nat) (l : List Nat) : Prop :=
  (∀ k ∈ l, ∀ i, i < nCZ k → czA k i < dim ∧ czB k i < dim ∧ czA k i ≠ czB k i)
  ∧ (∀ k ∈ l, ∀ k' ∈ l, ∀ i, i < nCZ k → pos k' ≠ czA k i ∧ pos k' ≠ czB k i)

/-- **★★★★★ THE DEFERRED SWEEP FUSES FOR A PER-BIT `CZ`-PRODUCT CORRECTION.**

    (∏ₖ H pₖ ⨾ meas pₖ) ⨾ (∏ₖ cif pₖ Cₖ) ⨾ (∏ₖ cif pₖ (X pₖ))  ⩮  ∏ₖ measBitUncompute dim pₖ Cₖ

with `Cₖ = npar (nCZ k) (fun i => CZ (czA k i) (czB k i))` — a product of `CZ`s per bit, which is what
`maskedPhaseFlips` lowers to.

**Every hypothesis is a wire fact.**  ⇒ This is the end of the algebraic road for the shipped
unlookup: what remains is `PhaseWiresOffOutput` at the actual layout, and nothing else. -/
theorem sweep_defers_for_cz_product (dim : Nat) (hd : 0 < dim) (pos : Nat → Nat)
    (czA czB : Nat → Nat → Nat) (nCZ : Nat → Nat) (l : List Nat)
    (hnd : l.Nodup) (hlt : ∀ k ∈ l, pos k < dim)
    (hinj : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → pos k ≠ pos k')
    (hsep : PhaseWiresOffOutput dim pos czA czB nCZ l) :
    c_equiv
      (Com.useq
        (Com.useq
          (blockProd (fun k => measBlock (pos k)) l)
          (blockProd (fun k => cifU (pos k)
            (FormalRV.Framework.BaseUCom.npar (nCZ k)
              (fun i => BaseUCom.CZ (czA k i) (czB k i)) : BaseUCom dim)) l))
        (blockProd (fun k => cifU (pos k) (BaseUCom.X (pos k))) l))
      (blockProd (fun k => measBitUncompute dim (pos k)
        (FormalRV.Framework.BaseUCom.npar (nCZ k)
          (fun i => BaseUCom.CZ (czA k i) (czB k i)) : BaseUCom dim)) l) := by
  obtain ⟨hwire, hoff⟩ := hsep
  refine sweep_defers dim pos _ l hnd hlt hinj ?_ ?_ ?_
  · intro k hk k' hk' v
    exact (czProduct_meets_all_three dim hd (czA k) (czB k) (nCZ k) (pos k') (hlt k' hk')
      (fun i hi => (hwire k hk i hi).1) (fun i hi => (hwire k hk i hi).2.1)
      (fun i hi => (hwire k hk i hi).2.2)
      (fun i hi => (hoff k hk k' hk' i hi).1) (fun i hi => (hoff k hk k' hk' i hi).2)).1 v
  · intro k hk k' hk'
    exact ((czProduct_meets_all_three dim hd (czA k) (czB k) (nCZ k) (pos k') (hlt k' hk')
      (fun i hi => (hwire k hk i hi).1) (fun i hi => (hwire k hk i hi).2.1)
      (fun i hi => (hwire k hk i hi).2.2)
      (fun i hi => (hoff k hk k' hk' i hi).1)
      (fun i hi => (hoff k hk k' hk' i hi).2)).2 _).symm
  · intro k hk k' hk'
    exact (czProduct_meets_all_three dim hd (czA k) (czB k) (nCZ k) (pos k') (hlt k' hk')
      (fun i hi => (hwire k hk i hi).1) (fun i hi => (hwire k hk i hi).2.1)
      (fun i hi => (hwire k hk i hi).2.2)
      (fun i hi => (hoff k hk k' hk' i hi).1) (fun i hi => (hoff k hk k' hk' i hi).2)).2 _

/-- ⚠★★★ **THE LAYOUT OBLIGATION IS SATISFIABLE** — output wires `{2,4,6}`, phase blocks at `31,33`.

A separated layout of the kind the GE2021 window uses meets `PhaseWiresOffOutput`.
⇒ §13 is not a theorem whose hypothesis class is empty. -/
theorem phaseWiresOffOutput_is_inhabited :
    PhaseWiresOffOutput 64 (fun k => 2 * k) (fun _ i => 31 + i) (fun _ i => 33 + i)
      (fun _ => 2) [0, 1, 2] := by
  refine ⟨?_, ?_⟩
  · intro k _ i hi
    simp only at hi ⊢
    interval_cases i <;> exact ⟨by omega, by omega, by omega⟩
  · intro k _ k2 hk2 i hi
    simp only at hi ⊢
    fin_cases hk2 <;> interval_cases i <;> exact ⟨by omega, by omega⟩

/-! ## §14. ★★★★★ THE **MASK-TOLERANT** FORM — the shape `maskedPhaseFlips` ACTUALLY has

⚠ ADDED 2026-07-31, and §13 alone was not enough — an adversarial audit established why.

§13 is about `npar n (fun i => CZ (czA i) (czB i))`: a FLAT, UNCONDITIONAL product.  The frozen
`maskedPhaseFlips` (§5b, `rfl`) is a doubly-nested loop whose cells are

    Circ.ite (testBit (idx "Tbar" (tOff + mL)) mH) (Circ.CZ (ppLow + mL) (ppHigh + mH)) Circ.skip

so **some cells are `skip`** — the table decides which.  Its density image therefore contains
`Com.cskip` factors and is NOT an unconditional `npar`.  §13 had zero call sites and could not have
acquired one.

**The design choice, and why this one.**  Two repairs were available:

  (i)  ENUMERATE only the table-SET cells and re-index them onto `range count`.  That needs a
       bijection onto a table-dependent subset — real work, and it moves the table condition OUT of
       the place the gadget puts it.
  (ii) Make the ALGEBRA tolerate a mask: allow each factor to be `CZ` **or** `SKIP`.

(ii) is taken.  It is strictly less work, it is faithful (the `ite` stays where `maskedPhaseFlips`
has it), and it costs one `by_cases` in the induction — because a `SKIP` factor commutes with
everything, trivially.  ⇒ The layout obligation is UNCHANGED: masking never moves a wire, so
`PhaseWiresOffOutput` is still exactly the right predicate and
`Unlookup/PhaseSeparation.phaseWiresOffOutput_flattened` still discharges it. -/

/-- A `SKIP` factor commutes with every projector. -/
private theorem skip_proj_comm (dim : Nat) (hd : 0 < dim) (q : Nat) (v : Bool) :
    uc_eval (BaseUCom.SKIP : BaseUCom dim) * FormalRV.Framework.BaseUCom.proj q dim v
      = FormalRV.Framework.BaseUCom.proj q dim v * uc_eval (BaseUCom.SKIP : BaseUCom dim) := by
  rw [show (BaseUCom.SKIP : BaseUCom dim) = BaseUCom.ID 0 from rfl, uc_eval_ID_eq_one hd]
  simp

/-- A `SKIP` factor commutes with every single-qubit gate. -/
private theorem skip_app1_comm (dim : Nat) (hd : 0 < dim) (q : Nat) (U : BaseUnitary 1) :
    uc_eval (UCom.app1 U q : BaseUCom dim) * uc_eval (BaseUCom.SKIP : BaseUCom dim)
      = uc_eval (BaseUCom.SKIP : BaseUCom dim) * uc_eval (UCom.app1 U q : BaseUCom dim) := by
  rw [show (BaseUCom.SKIP : BaseUCom dim) = BaseUCom.ID 0 from rfl, uc_eval_ID_eq_one hd]
  simp

/-- **★★★★★ A MASKED `CZ`-PRODUCT MEETS ALL THREE OBLIGATIONS.**

Identical to §12 except each factor is `if msk i then CZ (czA i) (czB i) else SKIP`.  The wire
hypotheses are demanded at EVERY `i < n`, masked or not — deliberately: they are then independent of
the table, so a caller discharges one layout fact rather than a table-dependent family.  (A `SKIP`
cell would not need them; requiring them anyway is what keeps `PhaseWiresOffOutput` table-free.) -/
theorem czProductMasked_meets_all_three (dim : Nat) (hd : 0 < dim)
    (msk : Nat → Bool) (czA czB : Nat → Nat) (n q : Nat) (hq : q < dim)
    (hA : ∀ i, i < n → czA i < dim) (hB : ∀ i, i < n → czB i < dim)
    (hAB : ∀ i, i < n → czA i ≠ czB i)
    (hqA : ∀ i, i < n → q ≠ czA i) (hqB : ∀ i, i < n → q ≠ czB i) :
    (∀ v : Bool,
        uc_eval (FormalRV.Framework.BaseUCom.npar n
            (fun i => if msk i then BaseUCom.CZ (czA i) (czB i)
                      else (BaseUCom.SKIP : BaseUCom dim)) : BaseUCom dim)
          * FormalRV.Framework.BaseUCom.proj q dim v
        = FormalRV.Framework.BaseUCom.proj q dim v
          * uc_eval (FormalRV.Framework.BaseUCom.npar n
              (fun i => if msk i then BaseUCom.CZ (czA i) (czB i)
                        else (BaseUCom.SKIP : BaseUCom dim)) : BaseUCom dim))
    ∧ (∀ U : BaseUnitary 1,
        uc_eval (UCom.app1 U q : BaseUCom dim)
          * uc_eval (FormalRV.Framework.BaseUCom.npar n
              (fun i => if msk i then BaseUCom.CZ (czA i) (czB i)
                        else (BaseUCom.SKIP : BaseUCom dim)) : BaseUCom dim)
        = uc_eval (FormalRV.Framework.BaseUCom.npar n
              (fun i => if msk i then BaseUCom.CZ (czA i) (czB i)
                        else (BaseUCom.SKIP : BaseUCom dim)) : BaseUCom dim)
          * uc_eval (UCom.app1 U q : BaseUCom dim)) := by
  induction n with
  | zero =>
      refine ⟨fun v => ?_, fun U => ?_⟩
      · exact skip_proj_comm dim hd q v
      · exact skip_app1_comm dim hd q U
  | succ n ih =>
      obtain ⟨ihp, iha⟩ := ih (fun i hi => hA i (Nat.lt_succ_of_lt hi))
        (fun i hi => hB i (Nat.lt_succ_of_lt hi)) (fun i hi => hAB i (Nat.lt_succ_of_lt hi))
        (fun i hi => hqA i (Nat.lt_succ_of_lt hi)) (fun i hi => hqB i (Nat.lt_succ_of_lt hi))
      refine ⟨fun v => ?_, fun U => ?_⟩
      · refine proj_comm_seq _ _ q v (ihp v) ?_
        cases hmn : msk n with
        | false => simpa [hmn] using skip_proj_comm dim hd q v
        | true =>
            simpa [hmn] using cz_proj_comm dim (czA n) (czB n) q (hA n (Nat.lt_succ_self n))
              (hB n (Nat.lt_succ_self n)) hq (hAB n (Nat.lt_succ_self n)) v
      · refine app1_comm_seq _ _ q U (iha U) ?_
        cases hmn : msk n with
        | false => simpa [hmn] using skip_app1_comm dim hd q U
        | true =>
            simpa [hmn] using cz_app1_comm dim (czA n) (czB n) q U
              (hqA n (Nat.lt_succ_self n)) (hqB n (Nat.lt_succ_self n))

/-- **★★★★★ THE DEFERRED SWEEP FUSES FOR A **MASKED** PER-BIT `CZ`-PRODUCT.**

The §13 capstone at the arity and the conditionality `maskedPhaseFlips` actually has.

⚠ Note the hypothesis list is IDENTICAL to §13's — same `PhaseWiresOffOutput`, same wire facts. The
mask buys tolerance for free. ⇒ Anything that discharges §13's layout obligation discharges this
one's. -/
theorem sweep_defers_for_masked_cz_product (dim : Nat) (hd : 0 < dim) (pos : Nat → Nat)
    (msk : Nat → Nat → Bool) (czA czB : Nat → Nat → Nat) (nCZ : Nat → Nat) (l : List Nat)
    (hnd : l.Nodup) (hlt : ∀ k ∈ l, pos k < dim)
    (hinj : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → pos k ≠ pos k')
    (hsep : PhaseWiresOffOutput dim pos czA czB nCZ l) :
    c_equiv
      (Com.useq
        (Com.useq
          (blockProd (fun k => measBlock (pos k)) l)
          (blockProd (fun k => cifU (pos k)
            (FormalRV.Framework.BaseUCom.npar (nCZ k)
              (fun i => if msk k i then BaseUCom.CZ (czA k i) (czB k i)
                        else (BaseUCom.SKIP : BaseUCom dim)))) l))
        (blockProd (fun k => cifU (pos k) (BaseUCom.X (pos k))) l))
      (blockProd (fun k => measBitUncompute dim (pos k)
        (FormalRV.Framework.BaseUCom.npar (nCZ k)
          (fun i => if msk k i then BaseUCom.CZ (czA k i) (czB k i)
                    else (BaseUCom.SKIP : BaseUCom dim)))) l) := by
  obtain ⟨hwire, hoff⟩ := hsep
  refine sweep_defers dim pos _ l hnd hlt hinj ?_ ?_ ?_
  · intro k hk k' hk' v
    exact (czProductMasked_meets_all_three dim hd (msk k) (czA k) (czB k) (nCZ k) (pos k')
      (hlt k' hk') (fun i hi => (hwire k hk i hi).1) (fun i hi => (hwire k hk i hi).2.1)
      (fun i hi => (hwire k hk i hi).2.2)
      (fun i hi => (hoff k hk k' hk' i hi).1) (fun i hi => (hoff k hk k' hk' i hi).2)).1 v
  · intro k hk k' hk'
    exact ((czProductMasked_meets_all_three dim hd (msk k) (czA k) (czB k) (nCZ k) (pos k')
      (hlt k' hk') (fun i hi => (hwire k hk i hi).1) (fun i hi => (hwire k hk i hi).2.1)
      (fun i hi => (hwire k hk i hi).2.2)
      (fun i hi => (hoff k hk k' hk' i hi).1) (fun i hi => (hoff k hk k' hk' i hi).2)).2 _).symm
  · intro k hk k' hk'
    exact (czProductMasked_meets_all_three dim hd (msk k) (czA k) (czB k) (nCZ k) (pos k')
      (hlt k' hk') (fun i hi => (hwire k hk i hi).1) (fun i hi => (hwire k hk i hi).2.1)
      (fun i hi => (hwire k hk i hi).2.2)
      (fun i hi => (hoff k hk k' hk' i hi).1) (fun i hi => (hoff k hk k' hk' i hi).2)).2 _

/-- ⚠★★★ **THE MASK IS NOT COSMETIC** — §14 strictly generalises §13.

At the all-true mask the masked family IS the unconditional one, pointwise.  So §13 is the special
case, and §14 is not a differently-shaped theorem that happens to also be true. -/
theorem masked_all_true_is_unconditional (dim : Nat) (czA czB : Nat → Nat) (i : Nat) :
    (if (fun _ => true) i then BaseUCom.CZ (czA i) (czB i) else (BaseUCom.SKIP : BaseUCom dim))
      = BaseUCom.CZ (czA i) (czB i) := rfl

/-- ⚠★★ **…and the all-FALSE mask really is the identity family**, so a table of zeros makes the
correction trivial — which is exactly the "elaborate identity" failure mode the phase layer has
suffered before, now visible rather than hidden. -/
theorem masked_all_false_is_skip (dim : Nat) (czA czB : Nat → Nat) (i : Nat) :
    (if (fun _ => false) i then BaseUCom.CZ (czA i) (czB i) else (BaseUCom.SKIP : BaseUCom dim))
      = BaseUCom.SKIP := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.czProductMasked_meets_all_three
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.sweep_defers_for_masked_cz_product
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.masked_all_true_is_unconditional
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.masked_all_false_is_skip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.sweep_defers_for_cz_product
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.phaseWiresOffOutput_is_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.exp_neg_pi_mul_I
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.uc_eval_controlled_Rz_neg_pi_eq_CZ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.circCZ_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.circCZ_c_equiv_embedU_CZ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.ppRelease_cell_channel_unconditional
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.maskedPhaseFlips_cell_is_CZ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.maskedPhaseFlips_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.maskedPhaseFlips_cell_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics.circCZ_has_no_gate_image

end

end FormalRV.Shor.ProgramAdapters.GE2021PhaseLayerSemantics
