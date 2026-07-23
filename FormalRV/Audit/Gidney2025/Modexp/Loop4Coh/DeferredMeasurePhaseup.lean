/-
  FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasurePhaseup
  ==============================================================================
  THE CONCRETE (paper-faithful, NO abstract phase) deferred-measurement word clear.

  `DeferredMeasurePrimitive.coherentClearWord_qrom` left the per-bit deferred phaseup
  `P` as an abstract `BaseUCom` input (the interface residual).  The repo ALREADY
  constructs the paper's actual vent phaseup: `FormalRV.Arithmetic.Phaseup.phaseup`
  (the Berry-2019 SELECT-SWAP sqrt-cost phase lookup) with `measWordUncompute_phaseup`
  proving it is the PERFECT measurement-uncompute of a lookup word at the sqrt cost.
  This is exactly the paper's `qpu.z(V[Q_b])` vent phaseup (main.tex:1307, `V` = the
  lookup's vent table; here the per-bit table `fun v => (T v).testBit j`).

  So this file wires the CONCRETE phaseup into the reusable prefix combinator:
  `coherentClearWord_phaseup` = `coherentClearWord` with `P j := phaseup ... (fun v =>
  (T v).testBit j) ...`, and `coherentClearWord_phaseup_channel` proves its density
  channel = the word-cleared prefix-output family density -- with the deferred phase
  discharged by the paper's own sqrt-cost vent phaseup (NO abstract `hP`).

  This closes the "phaseup phase-inert / abstract `hP`" residual for the word clears:
  the deferred phase is now the paper's concrete Berry vent phaseup, verified diagonal
  on the phaseup's operating frame (`SplitGoodState`: ctrl set, AND-ladder + one-hot
  ancillas clean) -- exactly the loop3/unloop3 loaded-lookup family.

  No `sorry` / `native_decide` / new axiom.
-/
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasurePrimitive
import FormalRV.Arithmetic.Phaseup.PhaseupCorrectness

set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025.DeferredMeasure

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework.BaseCom (c_eval c_eval_useq)
open FormalRV.Shor.MeasuredLookupUncompute (measWordUncompute clearWord)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Arithmetic.Phaseup (phaseup measWordUncompute_phaseup)
open FormalRV.Shor.PhaseLookupFixup (decAddr)
open FormalRV.Shor.SplitPhaseFixup (SplitGoodState)
open Matrix

noncomputable section

/-- **The CONCRETE deferred-measurement word clear** (paper-faithful, sqrt-cost): a reversible
    prefix `G` then the X-basis measure-uncompute of the `W`-bit lookup word, with the deferred
    phase realized by the paper's ACTUAL Berry vent phaseup `phaseup` (per bit `j`, table
    `fun v => (T v).testBit j`).  NO abstract phase input. -/
def coherentClearWord_phaseup (dim : Nat) (G : Gate) (pos : Nat → Nat) (T : Nat → Nat)
    (w1 w2 base W : Nat) : BaseCom dim :=
  coherentClearWord dim G pos (fun j => phaseup dim (fun v => (T v).testBit j) w1 w2 base) W

/-- **★ THE CONCRETE COHERENT WORD-CLEAR CHANNEL (no abstract phase).**  On the encoded
    family, the density channel of the concrete coherent word clear EQUALS the pure density of
    the word-cleared prefix-output family -- coherences preserved, at the Berry sqrt cost.  The
    deferred phase is the paper's own `phaseup` vent lookup, discharged by
    `measWordUncompute_phaseup`; the client supplies only the phaseup operating frame `hgood`
    (`SplitGoodState`: ctrl set + ladders/one-hot clean) and the loaded-lookup invariant `hword`
    (word bit `j` = `T[addr].bit j`, i.e. the `lookupReadAt_selects` contract).  This is the
    paper-faithful `del_measure_x` + `qpu.z(V[Q_b])` schedule as a reusable combinator. -/
theorem coherentClearWord_phaseup_channel {dim : Nat} {ι : Type*}
    (G : Gate) (pos : Nat → Nat) (T : Nat → Nat) (w1 w2 base W : Nat)
    (hwt : Gate.WellTyped dim G)
    (hbase : 2 * (w1 + w2) < base)
    (hdim : base + 2 ^ w1 ≤ dim)
    (hpos : ∀ j, j < W → pos j < dim)
    (hpos_high : ∀ j, j < W → base + 2 ^ w1 ≤ pos j)
    (hinj : ∀ j, j < W → ∀ k, k < W → j ≠ k → pos j ≠ pos k)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hgood : ∀ i ∈ s, SplitGoodState w1 w2 base (Gate.applyNat G (e i)))
    (hword : ∀ i ∈ s, ∀ j, j < W →
        Gate.applyNat G (e i) (pos j)
          = (T (decAddr (w1 + w2) (Gate.applyNat G (e i)))).testBit j) :
    c_eval (coherentClearWord_phaseup dim G pos T w1 w2 base W)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (Gate.applyNat G (e i))))
          * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (Gate.applyNat G (e i))))ᴴ := by
  unfold coherentClearWord_phaseup coherentClearWord
  rw [c_eval_useq, embedU_gate_on_superposition G hwt s α e,
      measWordUncompute_phaseup w1 w2 base W pos T hbase hdim hpos hpos_high hinj s α
        (fun i => Gate.applyNat G (e i)) hgood hword]

end -- noncomputable section

/-! ## Verification gate. -/
#verify_clean FormalRV.Audit.Gidney2025.DeferredMeasure.coherentClearWord_phaseup_channel

end FormalRV.Audit.Gidney2025.DeferredMeasure
