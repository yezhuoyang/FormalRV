/-
  FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3CohClear
  ==============================================================================
  WIRING the reusable deferred-measurement primitive (`DeferredMeasurePrimitive`)
  through loop3's addend-word clears.

  The measured loop3 step `measModNLookupAddStep` clears the looked-up addend word with
  two destructive `mzList` (Z-basis) — which DECOHERE a superposition (the schedule gap in
  the faithfulness map).  Gidney's actual schedule uses X-basis measurement uncomputation
  (`del_measure_x` / `mx_rz` with a deferred phase lookup `qpu.z(table.vent)`).  This file
  builds the coherence-preserving loop3 addend-clear `loop3AddendClearCoh` DIRECTLY from the
  reusable `coherentClearWord` primitive on loop3's OWN `read ; add` prefix, and proves its
  density channel via the primitive's lookup-table interface `coherentClearWord_qrom`.

  So loop3's `mz`-clear is now realized as the paper-faithful X-basis measurement-uncompute,
  built from the same primitive that realizes loop4's `contigReduceGateCoh`.  The client
  discharges exactly the `measWordUncompute_qrom` interface:
    * `hword`  -- the loaded-lookup invariant (addend bit `j` = `(T addr).bit j`), which is the
                  `lookupReadAt_selects` contract (the read loads `T[v]`, the adder restores it);
    * `hP`     -- the concrete deferred phaseup circuit realizing the `qpu.z(table.vent)` phase
                  (the loop3 analogue of loop4's `borrowPhaseU`);
    * `hdec`   -- the address decoder is word-independent.

  No `sorry` / `native_decide` / new axiom.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Shor.MeasuredWindowedModN
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.DeferredMeasurePrimitive

set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3CohClear

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.BQAlgo.WindowedModNShor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.MeasuredLookupUncompute (clearWord)
open FormalRV.Audit.Gidney2025.DeferredMeasure (coherentClearWord coherentClearWord_qrom)
open Matrix

noncomputable section

/-- **The reversible prefix of loop3's addend clear**: `read ; add` — the QROM read that loads
    the addend word `T[v]` followed by the Cuccaro adder (which restores the addend word).
    This is loop3's own `measModNLookupAddStep` prefix up to the first `mzList`. -/
def loop3ClearPrefix (w bits q_start : Nat) (T : Nat → Nat) : Gate :=
  Gate.seq (lookupReadAt w (addendIdx q_start) bits T) (cuccaro_n_bit_adder_full bits q_start)

/-- **[loop3] THE COHERENCE-PRESERVING ADDEND CLEAR** built from the reusable primitive:
    `coherentClearWord` on loop3's `read ; add` prefix — i.e. the paper-faithful X-basis
    measurement-uncompute of the looked-up addend word, replacing the destructive `mzList`.
    Per-bit deferred phaseups `P` realize `qpu.z(table.vent)`. -/
def loop3AddendClearCoh (dim w bits q_start : Nat) (T : Nat → Nat)
    (P : Nat → BaseUCom dim) : BaseCom dim :=
  coherentClearWord dim (loop3ClearPrefix w bits q_start T) (addendIdx q_start) P bits

/-- **★ [loop3] THE COHERENT ADDEND-CLEAR CHANNEL (via the reusable primitive).**  On the
    encoded family, the coherent loop3 addend-clear's density channel EQUALS the pure density
    of the addend-word-cleared prefix-output family -- all coherences preserved (X-basis, NOT
    the decohering Z-basis `mzList`).  A direct instance of the primitive's lookup-table
    interface `coherentClearWord_qrom` on loop3's `read ; add` prefix: the loaded-lookup
    invariant `hword` is the `lookupReadAt_selects` contract, `hP` the concrete `table.vent`
    phaseup, `hdec` the word-independent address decoder. -/
theorem loop3AddendClearCoh_channel {dim : Nat} {ι : Type*}
    (w bits q_start : Nat) (T : Nat → Nat) (decAddr : (Nat → Bool) → Nat)
    (P : Nat → BaseUCom dim)
    (hwt : Gate.WellTyped dim (loop3ClearPrefix w bits q_start T))
    (hpos : ∀ j, j < bits → addendIdx q_start j < dim)
    (hinj : ∀ j, j < bits → ∀ k, k < bits → j ≠ k → addendIdx q_start j ≠ addendIdx q_start k)
    (hP : ∀ j, j < bits → ∀ f, uc_eval (P j) * f_to_vec dim f
            = (if (T (decAddr f)).testBit j then (-1 : ℂ) else 1) • f_to_vec dim f)
    (hdec : ∀ k, k < bits → ∀ f v, decAddr (update f (addendIdx q_start k) v) = decAddr f)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hword : ∀ i ∈ s, ∀ j, j < bits →
        Gate.applyNat (loop3ClearPrefix w bits q_start T) (e i) (addendIdx q_start j)
          = (T (decAddr (Gate.applyNat (loop3ClearPrefix w bits q_start T) (e i)))).testBit j) :
    c_eval (loop3AddendClearCoh dim w bits q_start T P)
        ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim
              (clearWord (addendIdx q_start) bits (Gate.applyNat (loop3ClearPrefix w bits q_start T) (e i))))
          * (∑ i ∈ s, α i • f_to_vec dim
              (clearWord (addendIdx q_start) bits (Gate.applyNat (loop3ClearPrefix w bits q_start T) (e i))))ᴴ :=
  coherentClearWord_qrom (loop3ClearPrefix w bits q_start T) (addendIdx q_start) P bits T decAddr
    hwt hpos hinj hP hdec s α e hword

end -- noncomputable section

/-! ## Verification gate. -/
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3CohClear.loop3AddendClearCoh_channel

end FormalRV.Audit.Gidney2025.RealModexpLoop3CohClear
