/-
  FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasurePrimitive
  ==============================================================================
  THE REUSABLE DEFERRED-MEASUREMENT PRIMITIVE (generalization of `contigReduceGateCoh`).

  Gidney 2025's headline compression uses X-basis measurement-based uncomputation
  (`qpu.mx_rz`, main.tex:1289) with a DEFERRED diagonal phase fixup, instead of a
  destructive Z-basis reset (`EGate.mz`, which decoheres a superposition) or an
  expensive reversible re-read.  `Loop4CohReduce.contigReduceGateCoh` realized this
  for ONE object (the loop4 reduce borrow flag).  This file EXTRACTS the pattern into
  reusable combinators so loop3 / loop4 / unloop3 can all replace their `EGate.mz`
  clears with the paper-faithful X-basis uncompute UNIFORMLY.

  ## The pattern

  A measured clear is `reversible-prefix ; EGate.mz(bits)`.  Its coherence-preserving
  twin is `Com.embedU (prefix) ; measBitUncompute/measWordUncompute(bits, P)`, where
  `measBitUncompute`/`measWordUncompute` (`FormalRV.Shor.MeasuredLookupUncompute`) is
  Gidney's `H ; meas ; (P ; X) skip` X-basis uncompute and `P` is the deferred phase
  fixup.  On a LOADED family (the prefix output re-derives the cleared bits as a
  phase predicate), the density channel EQUALS the pure density of the flag/word-cleared
  output family -- ALL coherences preserved (`measBitUncompute_perfect` /
  `measWordUncompute_perfect`).

  ## What this file provides (the reusable primitive)

    * `coherentClearBit  dim G q  P`   :=  `embedU(G) ; measBitUncompute  dim q  P`
    * `coherentClearWord dim G pos P W` :=  `embedU(G) ; measWordUncompute dim pos P W`
    * `coherentClearBit_perfect`   -- channel = flag-cleared prefix-output family density.
    * `coherentClearWord_perfect`  -- channel = word-cleared prefix-output family density.
    * `coherentClearWord_qrom`     -- the LOOKUP-TABLE interface (word bit `j` holds
        `T[addr].bit j`): exactly loop3/unloop3's addend-word clears; the client discharges
        only `hP` (the concrete deferred phaseup) + `hdec` (word-independent address) + the
        loaded-lookup invariant `hword` (from `lookupReadAt_selects`).

  The proofs are one line each: `c_eval_useq` + `embedU_gate_on_superposition` (the
  prefix pushes the encoded family to the loaded family) + the `_perfect` atom.

  No `sorry` / `native_decide` / new axiom.  Counts N/A (this is the semantic primitive).
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.MeasuredLookupUncompute
import FormalRV.Shor.MeasuredCoherentUncompute
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.BorrowPhaseCircuit

set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025.DeferredMeasure

open FormalRV.Framework FormalRV.BQAlgo
open FormalRV.Framework.BaseCom (c_eval c_eval_useq)
open FormalRV.Shor.MeasuredLookupUncompute
  (measBitUncompute measWordUncompute measWordUncompute_perfect measWordUncompute_qrom clearWord)
open FormalRV.Shor.MeasuredCoherentUncompute (embedU_gate_on_superposition)
open FormalRV.Audit.Gidney2025.BorrowPhaseCircuit (measBitUncompute_perfect_restricted)
open Matrix

noncomputable section

/-============================================================================
  PART 1 -- THE SINGLE-BIT COHERENT CLEAR (generalizes `contigReduceGateCoh`).
============================================================================-/

/-- **The coherence-preserving single-bit clear**: a reversible prefix `G` (as a unitary
    density block) THEN the X-basis measure-uncompute of bit `q` with deferred phase `P`. -/
def coherentClearBit (dim : Nat) (G : Gate) (q : Nat) (P : BaseUCom dim) : BaseCom dim :=
  Com.useq (Com.embedU (Gate.toUCom dim G)) (measBitUncompute dim q P)

/-- **★ THE REUSABLE PRIMITIVE (single bit).**  On the encoded family `∑ αᵢ|eᵢ⟩`, if the
    prefix output `G(eᵢ)` re-derives bit `q` as the phase predicate `φ` (`hbit`) and `P`
    acts as the diagonal `(-1)^φ` on those loaded states (`hP1`, restricted), then the
    coherent clear's density channel EQUALS the pure density of the `q`-cleared prefix-output
    family `∑ αᵢ|update (G eᵢ) q false⟩` -- all coherences preserved.  (The client rewrites
    `update (G eᵢ) q false` to its measured gate via a `_eq_prefix_then_clear`-style bridge.) -/
theorem coherentClearBit_perfect {dim : Nat} {ι : Type*}
    (G : Gate) (q : Nat) (P : BaseUCom dim) (φ : (Nat → Bool) → Bool)
    (hq : q < dim) (hwt : Gate.WellTyped dim G)
    (hφ : ∀ f v, φ (update f q v) = φ f)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hbit : ∀ i ∈ s, Gate.applyNat G (e i) q = φ (Gate.applyNat G (e i)))
    (hP1 : ∀ i ∈ s,
        uc_eval P * f_to_vec dim (update (Gate.applyNat G (e i)) q true)
          = (if φ (update (Gate.applyNat G (e i)) q true) then (-1 : ℂ) else 1)
              • f_to_vec dim (update (Gate.applyNat G (e i)) q true)) :
    c_eval (coherentClearBit dim G q P)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (update (Gate.applyNat G (e i)) q false))
          * (∑ i ∈ s, α i • f_to_vec dim (update (Gate.applyNat G (e i)) q false))ᴴ := by
  unfold coherentClearBit
  rw [c_eval_useq, embedU_gate_on_superposition G hwt s α e,
      measBitUncompute_perfect_restricted q hq P φ hφ s α (fun i => Gate.applyNat G (e i)) hbit hP1]

/-============================================================================
  PART 2 -- THE WORD COHERENT CLEAR (for loop3 / unloop3 addend-word clears).
============================================================================-/

/-- **The coherence-preserving word clear**: reversible prefix `G` THEN the X-basis
    measure-uncompute of the `W`-bit word at `pos 0..W-1` with per-bit deferred phases `P`. -/
def coherentClearWord (dim : Nat) (G : Gate) (pos : Nat → Nat) (P : Nat → BaseUCom dim)
    (W : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (Gate.toUCom dim G)) (measWordUncompute dim pos P W)

/-- **★ THE REUSABLE PRIMITIVE (word).**  Same as the single-bit version over a `W`-bit
    word: if the prefix output re-derives each word bit `pos j` as the phase predicate `φ j`
    (`hword`), and each `P j` is the diagonal `(-1)^(φ j)`, the channel EQUALS the pure
    density of the word-cleared prefix-output family. -/
theorem coherentClearWord_perfect {dim : Nat} {ι : Type*}
    (G : Gate) (pos : Nat → Nat) (P : Nat → BaseUCom dim) (W : Nat)
    (φ : Nat → (Nat → Bool) → Bool)
    (hwt : Gate.WellTyped dim G)
    (hpos : ∀ j, j < W → pos j < dim)
    (hinj : ∀ j, j < W → ∀ k, k < W → j ≠ k → pos j ≠ pos k)
    (hP : ∀ j, j < W → ∀ f, uc_eval (P j) * f_to_vec dim f
            = (if φ j f then (-1 : ℂ) else 1) • f_to_vec dim f)
    (hφ : ∀ j, j < W → ∀ k, k < W → ∀ f v, φ j (update f (pos k) v) = φ j f)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hword : ∀ i ∈ s, ∀ j, j < W →
        Gate.applyNat G (e i) (pos j) = φ j (Gate.applyNat G (e i))) :
    c_eval (coherentClearWord dim G pos P W)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (Gate.applyNat G (e i))))
          * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (Gate.applyNat G (e i))))ᴴ := by
  unfold coherentClearWord
  rw [c_eval_useq, embedU_gate_on_superposition G hwt s α e,
      measWordUncompute_perfect W pos P φ hpos hinj hP hφ s α (fun i => Gate.applyNat G (e i)) hword]

/-- **★ THE LOOP3/UNLOOP3 INTERFACE (lookup-table word clear).**  The addend word holds
    the looked-up table row `T[addr]` (bit `j` = `(T (decAddr f)).testBit j`), with the
    address decoder `decAddr` word-independent (`hdec`).  Given a concrete deferred phaseup
    `P` realizing the table-lookup phase (`hP`), and the loaded-lookup invariant `hword`
    (from `lookupReadAt_selects` / `grayLookupReadAt_selects`), the coherent word clear
    perfectly uncomputes the lookup word.  This is the drop-in for `measModNLookupAddStep`'s
    two `mzList` addend-word clears -- the client discharges only `hP` (the phaseup circuit),
    `hdec`, and `hword`. -/
theorem coherentClearWord_qrom {dim : Nat} {ι : Type*}
    (G : Gate) (pos : Nat → Nat) (P : Nat → BaseUCom dim) (W : Nat)
    (T : Nat → Nat) (decAddr : (Nat → Bool) → Nat)
    (hwt : Gate.WellTyped dim G)
    (hpos : ∀ j, j < W → pos j < dim)
    (hinj : ∀ j, j < W → ∀ k, k < W → j ≠ k → pos j ≠ pos k)
    (hP : ∀ j, j < W → ∀ f, uc_eval (P j) * f_to_vec dim f
            = (if (T (decAddr f)).testBit j then (-1 : ℂ) else 1) • f_to_vec dim f)
    (hdec : ∀ k, k < W → ∀ f v, decAddr (update f (pos k) v) = decAddr f)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hword : ∀ i ∈ s, ∀ j, j < W →
        Gate.applyNat G (e i) (pos j) = (T (decAddr (Gate.applyNat G (e i)))).testBit j) :
    c_eval (coherentClearWord dim G pos P W)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (Gate.applyNat G (e i))))
          * (∑ i ∈ s, α i • f_to_vec dim (clearWord pos W (Gate.applyNat G (e i))))ᴴ :=
  coherentClearWord_perfect G pos P W (fun j f => (T (decAddr f)).testBit j) hwt hpos hinj hP
    (fun j hj k hk f v => congrArg (fun a => (T a).testBit j) (hdec k hk f v)) s α e hword

end -- noncomputable section

/-! ## Verification gate -- axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.DeferredMeasure.coherentClearBit_perfect
#verify_clean FormalRV.Audit.Gidney2025.DeferredMeasure.coherentClearWord_perfect
#verify_clean FormalRV.Audit.Gidney2025.DeferredMeasure.coherentClearWord_qrom

end FormalRV.Audit.Gidney2025.DeferredMeasure
