/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.OracleInstantiation
  ══════════════════════════════════════════════════════════════
  ★★★★★ **PART (B) IS A PROGRAM→CIRCUIT LINK, NOT ORACLE PHYSICS — the physics is already closed.**

  `RecordMarginalSplit` reduced the seam to (A) structure, (B) oracle, (C) read.  I had been describing
  (B) as "modular-exponentiation correctness: windowed arithmetic, carry runways, QROM lookups — the
  large part."  **At the circuit level that is wrong, and this module records why.**

  `Audit/GidneyEkera2021/Oracle/GrayBennett/EHGrayBennettOracleChannel.lean` closes the L5/L6/L7 rungs
  of the oracle channel ladder, all `#verify_clean` (`:907`, `:912`, `:913`), all in the live build:

  > `ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel` (`:869`) —
  > on an **ARBITRARY finite superposition** `∑ᵢ αᵢ |eᵢ⟩` with `WorkspaceClean (e i)`,
  > `c_eval (…GrayBennett dim …) (ψψᴴ) = U · ψψᴴ · Uᴴ` for
  > `U = uc_eval (Gate.toUCom dim (…BennettRev …))`, the reversible twin.
  > Coherences intact.  Hypotheses: `WorkspaceClean` plus mechanical width bounds.

  The `SemianticLedger`'s own summary of it: *"This is the h_channel's ORACLE STAGE, done."*

  ⇒ The oracle's PHYSICS — that the measured Gray/Bennett windowed modular exponentiation acts as its
  reversible twin, on superpositions, without decohering — is proved.  What (B) still needs is the
  narrower statement that **the frozen AST program's oracle prefix lowers to THAT circuit**.  That is
  the same KIND of obligation as (C)'s frame transport: an object identification, not new analysis.

  ## What this module does

  §1 names the program→circuit link `OracleLowersToCertified`.  §2 proves that it, plus the
  `WorkspaceClean` side condition, discharges (B) — `PrefixReachesState` — with the target being the
  reversible twin's conjugation.  §3 records the boundary.

  ⚠ SCOPE.  This module does NOT prove the link.  It composes a closed circuit-level theorem with the
  split, so that what remains for (B) is stated against the object that is already certified.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Seam.RecordMarginalSplit
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettOracleChannel
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamOracle

open FormalRV.Framework
open Matrix
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo (Gate.toUCom)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett
   ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel)
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle (WorkspaceClean)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
  (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (concatWidths prefixW)
open FormalRV.Shor.ProgramAdapters.GE2021SeamSplit (PrefixReachesState)

set_option autoImplicit false

noncomputable section

/-! ## §1. THE PROGRAM→CIRCUIT LINK

The one thing (B) still needs: the frozen program's oracle prefix, once lowered, IS the circuit whose
channel is already certified. -/

/-- **(B1) THE PROGRAM→CIRCUIT LINK.**  The lowered oracle prefix is the certified Gray/Bennett
    two-base windowed in-place modular exponentiation.

    ⚠ This is an object identification.  It mentions no density, no superposition, and no analysis —
    the analysis is `ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel`, already proved. -/
def OracleLowersToCertified {dim : Nat} (pre : BaseCom dim)
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat) : Prop :=
  pre = ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett dim wEmax wMmax bits N
    wY wX nX nY g ginv y_inv y_inv_inv

/-! ## §2. ★★★★★ (B1) + `WorkspaceClean` ⟹ (B) -/

/-- **★★★★★ THE ORACLE PART OF THE SEAM, GIVEN THE OBJECT IDENTIFICATION.**

If the program's oracle prefix lowers to the certified circuit, then on any `WorkspaceClean`
superposition it carries the input density to the reversible twin's conjugation — which is exactly
`RecordMarginalSplit`'s `PrefixReachesState` at that target.

⇒ (B) reduces to `OracleLowersToCertified`.  The physics is carried entirely by the pre-existing
`#verify_clean` channel theorem; nothing about windowed arithmetic or QROM is re-derived here. -/
theorem prefixReachesState_of_certified {dim : Nat} {ι : Type*}
    (pre : BaseCom dim)
    (wEmax wMmax bits Le N : Nat) (wY wX : ℕ → ℕ)
    (nX nY g ginv y_inv y_inv_inv : Nat)
    (s : Finset ι) (α : ι → ℂ) (e : ι → Nat → Bool)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax)
      + FormalRV.BQAlgo.cuccaroAdder.span bits + bits + Le ≤ dim)
    (hwk : ∀ k, k < nY + nX → concatWidths wY wX nY k ≤ wEmax)
    (hkfit : ∀ k, k < nY + nX →
      prefixW (concatWidths wY wX nY) k + concatWidths wY wX nY k ≤ Le)
    (hwc : ∀ i ∈ s, WorkspaceClean wEmax wMmax (e i))
    (hlink : OracleLowersToCertified pre wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv) :
    PrefixReachesState pre
      ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      (uc_eval (Gate.toUCom dim (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax
            bits N wY wX nX nY g ginv y_inv y_inv_inv))
        * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
        * (uc_eval (Gate.toUCom dim (ehTwoBaseWindowedInPlaceReducedFoldAtMul_BennettRev wEmax wMmax
            bits N wY wX nX nY g ginv y_inv y_inv_inv)))ᴴ) := by
  unfold PrefixReachesState
  rw [hlink]
  exact ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett_channel wEmax wMmax bits Le N
    wY wX nX nY g ginv y_inv y_inv_inv s α e hwEM hb1 hwMmax hdim hwk hkfit hwc

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamOracle.prefixReachesState_of_certified

/-! ## §3. THE BOUNDARY -/

/-- ⚠★★★ **THE LINK IS AN EQUALITY OF COMMANDS, AND IT IS NOT FREE.**  Two `BaseCom`s need not be
    equal, so `OracleLowersToCertified` is a real demand rather than a shape tautology. -/
theorem oracleLink_is_not_free : ¬ (∀ (x y : BaseCom 1), x = y) := by
  intro h
  have := h Com.cskip (Com.meas 0 Com.cskip Com.cskip)
  exact absurd this (by simp)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamOracle.oracleLink_is_not_free

/-- ⚠★★★ **AND IT IS SATISFIABLE** — reflexively, at the certified circuit itself.  So §2 is not an
    empty implication.

    ⚠ Shape only: NOT a claim that the frozen program's prefix lowers to it. -/
theorem oracleLink_is_satisfiable {dim : Nat}
    (wEmax wMmax bits N : Nat) (wY wX : ℕ → ℕ) (nX nY g ginv y_inv y_inv_inv : Nat) :
    OracleLowersToCertified
      (ehTwoBaseWindowedInPlaceReducedFoldAtMul_GrayBennett dim wEmax wMmax bits N
        wY wX nX nY g ginv y_inv y_inv_inv)
      wEmax wMmax bits N wY wX nX nY g ginv y_inv y_inv_inv := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamOracle.oracleLink_is_satisfiable

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamOracle
