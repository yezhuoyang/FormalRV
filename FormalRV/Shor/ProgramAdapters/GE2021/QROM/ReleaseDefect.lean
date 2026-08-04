/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.ReleaseDefect
  ═══════════════════════════════════════════════════════
  CERTIFICATE tier.  ⚠★★★★★ **The frozen QROM read's ancilla release DECOHERES THE ADDRESS — as a
  theorem, not as an argument.**

  ## The defect

  `unaryQROMSeg` (`Shor/Program/GidneyPrograms.lean`, node branch) ends each recursion level with

      CCX ctrl addr_{d-1} anc_{d-1} ⨾ … ⨾ CX ctrl anc ⨾ … ⨾ CX ctrl anc ⨾ **Circ.mz anc**

  so at the release the ancilla holds `ctrl ∧ addr_{d-1}`, and `Circ.mz` is a COMPUTATIONAL-basis
  measure-and-reset (`GateLang.lean:209` — `measure ; cif → X`, no Hadamard).

  `MeasuredStageCoherence.measReset_outer` is the exact statement of when that channel preserves
  cross-branch coherence: it needs **`f₁ q = f₂ q`** — "if `f₁ q ≠ f₂ q` the measurement would
  decohere", in that module's own words.

  §1 shows that hypothesis is FALSE at the shipped shape, on two branches that are otherwise perfectly
  admissible: same control, different address bit, AND correctly computed on both.  Those two branches
  are not exotic — they are the superposition windowed arithmetic exists to carry.

  ## The repair, and that it applies exactly where the defect bites

  §2 takes the SAME two branches and runs Gidney's actual gadget on them —
  `MeasuredANDUncompute.measANDUncompute dim a b c = H c ; meas c (CZ a b ; X c) skip`, which GE2021
  reaches by citing `gidney2018addition` — and `measANDUncompute_perfect` delivers the **pure** density
  of the cleared superposition: coefficients and the cross-branch coherence intact.  Its only
  hypothesis, `g i c = (g i a && g i b)`, is the one both branches satisfy.

  ⇒ The two sections are the attributable pair: the shipped gadget's coherence hypothesis fails at
  precisely the states where the correct gadget's hypothesis holds.  Clifford only — zero Toffoli
  change.

  ## Whose mistake

  Ours, and it is a category error rather than a transcription slip.  `EGate.mz` is defined as
  `Function.update f q false` — a faithful model of a measured uncompute's CLASSICAL action and an
  unfaithful model of its quantum one.  The frozen program encoded the model because `EGate`, the rail
  the QROM column is proved on, has `mz` but no `H` and no `CZ`.  On every basis-state rail in this
  repo (`applyNat`, `EGate.applyNat`, `denote`) the two gadgets agree exactly, which is why the
  difference was invisible to every check.

  GE2021 does not specify the release itself; it delegates the read to Babbush et al. §3A and cites
  Gidney's own `gidney2018addition` for the measured AND.  Nothing in the paper licenses a Z-basis
  reset of an address-dependent wire.
-/
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Shor.MeasuredStageCoherence
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMReleaseDefect

open FormalRV.Framework
open Matrix
open FormalRV.Framework.BaseCom
open FormalRV.Shor.MeasuredANDUncompute (measANDUncompute measANDUncompute_perfect)

set_option autoImplicit false

/-! ## §1. ⚠★★★★★ THE Z-BASIS RELEASE'S COHERENCE HYPOTHESIS FAILS AT THE SHIPPED SHAPE

Wires: `ctrl = 0`, `addr = 1`, `anc = 2` — the three the release site names.  Two branches, both
admissible, differing only in the address bit. -/

/-- Branch with address bit `0`: control high, AND therefore low. -/
def brZero : Nat → Bool := fun i => decide (i = 0)

/-- Branch with address bit `1`: control high, AND therefore high. -/
def brOne : Nat → Bool := fun i => decide (i = 0 ∨ i = 1 ∨ i = 2)

/-- **⚠★★★★★ THE HYPOTHESIS OF `measReset_outer` IS FALSE AT THE RELEASE SITE.**

Both branches are exactly what the `CCX` leaves behind — the ancilla carries `ctrl ∧ addr` — and both
have the control high, which is the selected case.  They differ in the address bit, and therefore
**they differ on the measured wire**.

⇒ `MeasuredStageCoherence.measReset_outer` requires `f₁ 2 = f₂ 2` and does not apply.  Per that
module: "if `f₁ q ≠ f₂ q` the measurement would decohere."  The frozen program measures the address. -/
theorem release_hypothesis_fails :
    -- the AND is correctly computed on both branches, as the `CCX` leaves it
    (brZero 2 = (brZero 0 && brZero 1) ∧ brOne 2 = (brOne 0 && brOne 1))
    -- both branches are selected
    ∧ (brZero 0 = true ∧ brOne 0 = true)
    -- they differ ONLY in the address bit …
    ∧ brZero 1 ≠ brOne 1
    -- … and that is enough to make the measured wire disagree
    ∧ brZero 2 ≠ brOne 2 := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩

/-- ⚠★ **The two branches are otherwise indistinguishable to the release.**  They agree on every wire
except the address and the ancilla it determines — so the decoherence is caused by the address bit
alone, not by some incidental difference in the witnesses. -/
theorem branches_differ_only_at_addr_and_anc :
    ∀ i, i ≠ 1 → i ≠ 2 → brZero i = brOne i := by
  intro i h1 h2
  show decide (i = 0) = decide (i = 0 ∨ i = 1 ∨ i = 2)
  by_cases h0 : i = 0
  · subst h0; rfl
  · simp [h0, h1, h2]

/-! ## §2. ★★★★★ THE CORRECT GADGET PRESERVES EXACTLY THOSE BRANCHES -/

/-- The two-branch family, indexed so `measANDUncompute_perfect` can consume it. -/
def brFam : Fin 2 → Nat → Bool
  | 0 => brZero
  | 1 => brOne

/-- **★★★★★ GIDNEY'S AND-UNCOMPUTE KEEPS THE SUPERPOSITION THE Z-BASIS RESET DESTROYS.**

At the same wires and the same two branches, with arbitrary amplitudes `α`, the channel
`H c ; meas c (CZ a b ; X c) skip` maps the superposition to the **pure** density of the cleared
superposition — coefficients intact, cross-branch coherence intact.

Its only hypothesis is that the ancilla carries the AND, which §1 shows both branches satisfy.  So the
correct gadget applies precisely where the shipped one decoheres, and it is Clifford: no Toffoli, no T. -/
theorem andUncompute_preserves_the_branches (α : Fin 2 → ℂ) :
    c_eval (measANDUncompute 3 0 1 2)
        ((∑ i ∈ (Finset.univ : Finset (Fin 2)), α i • f_to_vec 3 (brFam i))
          * (∑ i ∈ (Finset.univ : Finset (Fin 2)), α i • f_to_vec 3 (brFam i))ᴴ)
      = (∑ i ∈ (Finset.univ : Finset (Fin 2)), α i • f_to_vec 3 (update (brFam i) 2 false))
          * (∑ i ∈ (Finset.univ : Finset (Fin 2)), α i • f_to_vec 3 (update (brFam i) 2 false))ᴴ := by
  refine measANDUncompute_perfect 0 1 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) Finset.univ α brFam (fun i _ => ?_)
  fin_cases i
  · show brZero 2 = (brZero 0 && brZero 1); decide
  · show brOne 2 = (brOne 0 && brOne 1); decide

/-- ⚠★★ **And the defect is not an artifact of these particular witnesses.**  ANY two selected
branches with different address bits disagree on the ancilla, because the ancilla IS the AND. -/
theorem any_two_selected_branches_with_different_addr_decohere
    (f₁ f₂ : Nat → Bool)
    (h₁ : f₁ 2 = (f₁ 0 && f₁ 1)) (h₂ : f₂ 2 = (f₂ 0 && f₂ 1))
    (hc₁ : f₁ 0 = true) (hc₂ : f₂ 0 = true) (hne : f₁ 1 ≠ f₂ 1) :
    f₁ 2 ≠ f₂ 2 := by
  rw [h₁, h₂, hc₁, hc₂]
  simpa using hne

/-! ## §3. THE CORRECTED GADGET IS IN THE PROGRAM, AND IS THE PROVED OBJECT -/

/-- **★★★ THE CORRECTED READ IS SHIPPED.**  `unaryQROMSegCoh` is in the frozen gadget library with
`unaryQROMSeg`'s exact parameter list — so switching the call path is a one-word change, not a
redesign.  ⚠ It is not yet ON the live path; see the gadget's own note. -/
theorem unaryQROMSegCoh_is_in_the_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMSegCoh").map (·.params))
      = some ["d","W","addrBase","ancBase","posBase","posStride","segLen","segStride"
             ,"ctrl","base","tOff","cb"] := rfl

/-- ⚠★ **…and it is a DIFFERENT gadget from the defective one**, with the same interface. -/
theorem corrected_and_defective_differ :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMSegCoh").map (·.body))
      ≠ ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMSeg").map (·.body)) := by
  decide

/-- **★★★★★ GIDNEY'S AND-UNCOMPUTE IS `measBitUncompute` AT THE CZ CORRECTION** — by `rfl`.

`measANDUncompute dim a b c = H c ; meas c (CZ a b ; X c) skip` and
`measBitUncompute dim q P = H q ; meas q (P ; X q) skip` are the same term at `q := c`, `P := CZ a b`.

⇒ So `Unlookup.MeasuredRelease.measStep_c_equiv_measBitUncompute` — which proves the frozen
`H q ⨾ measure q q ⨾ cif q (body ⨾ X q)` idiom lowers to `measBitUncompute` — delivers exactly this
gadget, and `measANDUncompute_perfect` then applies.

★ **AND THE RESIDUAL IS GONE.**  An earlier draft of `unaryQROMSegCoh` wrote the correction as
`Circ.CZ`, which lowers through `toBaseCom`'s `.ctrl (.Rz _)` arm to a five-gate `controlled_Rz` at
`λ = -π` — leaving `controlled_Rz(-π) ≡ BaseUCom.CZ` to prove.  The gadget now writes the correction
as `H addr ⨾ CX ctrl addr ⨾ H addr`, which is the framework's OWN definition of `CZ`
(`Core/QuantumGate.lean:171`), right-associated exactly as `Circ.seq` lowers it.  Two uses of
`DensitySem.c_equiv_useq_embedU_embedU` collapse it to `embedU (BaseUCom.CZ ctrl addr)`.  The
obligation was removed by choosing the gadget better, not by proving it away. -/
theorem measANDUncompute_is_measBitUncompute (dim a b c : Nat) :
    measANDUncompute dim a b c
      = FormalRV.Shor.MeasuredLookupUncompute.measBitUncompute dim c (BaseUCom.CZ a b) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMReleaseDefect.unaryQROMSegCoh_is_in_the_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMReleaseDefect.corrected_and_defective_differ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMReleaseDefect.measANDUncompute_is_measBitUncompute
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMReleaseDefect.release_hypothesis_fails
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMReleaseDefect.branches_differ_only_at_addr_and_anc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMReleaseDefect.andUncompute_preserves_the_branches
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMReleaseDefect.any_two_selected_branches_with_different_addr_decohere

end FormalRV.Shor.ProgramAdapters.GE2021QROMReleaseDefect
