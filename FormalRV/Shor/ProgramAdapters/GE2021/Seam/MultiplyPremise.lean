/-
  FormalRV.Shor.ProgramAdapters.GE2021.Seam.MultiplyPremise
  ══════════════════════════════════════════════════════════
  ⚠★★★★★ **READ THIS FIRST — THIS MODULE DOES *NOT* DISCHARGE
  `CircForRangeChannel.windowFold_congr_threeFactor`'s PREMISES.**

  An earlier version of this header claimed it did.  An adversarial audit (2026-08-01) refuted that,
  and the refutation was independently reproduced.  The theorems below are true and `#verify_clean`;
  what was wrong was the claim about WHAT THEY DISCHARGE.  The corrected ledger:

  ## ① NO LINK TO THE FROZEN PROGRAM EXISTS IN THIS FILE

  `grep -c toBaseCom` on this file returns **0**.  `windowFold_congr_threeFactor`'s `hM`
  (`CircForRangeChannel.lean:404-408`) requires, for every window `k`,

      ∃ Cm Cm', (M k).toBaseCom aenv dim env off = some Cm ∧ … ∧ ∀ ρ, Inv ρ → c_eval Cm ρ = c_eval Cm' ρ

  — agreement between the LOWERINGS of the frozen program's multiply `Circ`.  §2's
  `multiply_agrees_with_twin` relates two **Audit-side** `BaseCom`s
  (`ehWindowInPlaceReducedAtMul_GrayBennett` and `Com.embedU (Gate.toUCom … BennettRev …)`), and
  `GE2021Paper.lean:524-531` shows `M k` is the gadget CALL `gc "gMultiplicationRwLoaded" [...]`
  whose lowering is **never computed anywhere in the repo**.  The missing theorem is

      (gc "gMultiplicationRwLoaded" …).toBaseCom aenv dim env off
        = some (ehWindowInPlaceReducedAtMul_GrayBennett dim … w k)

  and it does not exist.  Compare `Seam/ReadFrameTransport.frozenReadGadget_body`, which DOES supply
  the `rfl` anchor to `ge2021Gadgets` — that is what this file lacks.

  ## ② ★★★★★ `SuperposedClean` CANNOT BE THAT RULE'S `Inv` AT ALL — A STRUCTURAL OBSTRUCTION

  This is the most important fact in the file, and it is a REFUTATION, not a gap.

  `SuperposedClean dim wEmax wMmax ρ` (§1) says `ρ = ψψᴴ` for a single column `ψ` — it is **rank ≤ 1**,
  a PURE-state predicate.  `windowFold_congr_threeFactor` binds ONE `Inv` shared by all three limbs
  (`CircForRangeChannel.lean:398`) and its `hR` demands `∀ ρ, Inv ρ → Inv (c_eval Cr ρ)` (`:413`) for
  the READ limb.  But the read limb MEASURES: `gExpWindowRead`'s per-bit body ends in
  `Circ.mzRecord` (`GE2021Paper.lean:504`), which lowers to `Com.meas`
  (`ReadFrameTransport.mzRecord_toBaseCom_eq`, an `rfl` anchor), and
  `c_eval (Com.meas n c₁ c₂) ρ = c_eval c₁ (p₁ρp₁ᴴ) + c_eval c₂ (p₀ρp₀ᴴ)` (`DensitySem.lean:40-43`).

  Take `ρ = |e⟩⟨e|` with `e` `WorkspaceClean`.  The ladder's `scCPhase` cifs act on a basis state, so
  one projector kills each term and the rank stays 1.  The `H` at the recycled wire gives an equal
  two-term superposition — still rank 1.  The following record measurement then yields two
  **orthogonal, both non-zero** terms: they differ on the record wire, which is distinct from the
  recycled wire at the frozen program's layout (`recBase + m·wExp + i` vs `expWire + i`).  The output
  has rank 2 and is therefore NOT of the form `ψψᴴ`.

  ⇒ `hR`'s carry conjunct at `Inv := SuperposedClean` is, by this argument, FALSE.

  ⚠⚠ **BUT THE ARGUMENT ABOVE IS PROSE — NO THEOREM IN THIS REPO PROVES IT.**  Closing it needs
  `¬ SuperposedClean dim wEmax wMmax (c_eval (Com.meas …) (|e⟩⟨e|))`, i.e. a RANK/PURITY argument
  (e.g. `tr(ρ²) < (tr ρ)²` for the two-orthogonal-summand output).  What IS formalized is only the
  positive direction: `MixedCleanInvariant.measure_of_pure_is_two_summand` proves the output equals
  the two-projector sum and is `MixedClean`; it does NOT prove the output fails `SuperposedClean`.
  An audit flagged the earlier "FALSE, not merely unproved" wording as overclaiming, and that is
  correct.  Treat ② as a STRONGLY ARGUED design conclusion, not a machine-checked refutation.

  ✅ **RESOLVED — `Seam/MixedCleanInvariant.lean`.**  The fix is the convex/sum closure
  `MixedClean ρ := ρ is a finite sum of SuperposedClean densities`.  It is a genuine weakening
  (`superposedClean_imp_mixedClean`), closed under `+` (`mixedClean_add`), preserved by projector
  conjugation (`superposedClean_proj` — the branches of a measurement just FILTER the index set), and
  therefore preserved by measurement (`mixedClean_preserved_by_meas`) AND by the prep gadget's real
  `wExp`-FOLD of Hadamards (`mixedClean_preserved_by_H_fold`).  `mixedClean_survives_prep_then_record`
  is the two together — exactly what a shared `Inv` must do and what `SuperposedClean` cannot.
  So ② is best read as a refutation of the CHOICE of predicate, not of the approach — and
  `MixedClean` is the repaired choice.  ⚠ `MixedClean` currently has ZERO consumers, and
  `windowFold_congr_threeFactor` is never instantiated anywhere; the repair is available, not wired.

  (The sole degenerate escape, `wExp = 0`, makes the read fold empty; no intended instantiation has
  zero exponent bits.)

  ## ③ WHAT IS ACTUALLY TRUE HERE

  * §2 `multiply_agrees_with_twin` — a faithful restatement of the already-`#verify_clean` per-window
    rung L5 (`ehWindowInPlaceReducedAtMul_GrayBennett_channel`, `:549`) in density form.  Sound;
    Audit-side on both sides of the equation.
  * §4 `workspaceClean_update_off_band` — updating `f` off the workspace band preserves
    `WorkspaceClean`.  `WorkspaceClean` constrains exactly `ulookup_ctrl_idx` and `ulookup_and_idx i`
    for `i < wEmax + wMmax` (`EHGrayOracle.lean:238-239`) and nothing else.
  * §5 `H_keeps_branches_clean`, `superposedClean_preserved_by_H` — conjugation by a **single**
    `uc_eval (BaseUCom.H q)` at a wire off the workspace band preserves the predicate.  ⚠ This is one
    `H` at one wire on the `uc_eval · ρ · ᴴ` rail; `gExpWindowPrep` (`GE2021Paper.lean:461-464`) is
    `forRange "i" 0 (v "wExp") (Circ.H …)` — a LOOP — and `hP` wants `c_eval Cp ρ` for its lowering.
    Neither the loop nor the lowering is here.

  ## ④ WHAT IS OWED, NAMED

  1. The lowering link of ①.
  2. ✅ DONE — a mixture-closed invariant replacing `SuperposedClean`: `Seam/MixedCleanInvariant`.
  3. The `wExp`-fold of §5's single-`H` result: ✅ DONE at the mixture-closed invariant
     (`MixedCleanInvariant.mixedClean_preserved_by_H_fold`).  Its transfer to the `c_eval` of
     `gExpWindowPrep`'s LOWERING is still owed (that is obligation 1 again, for the prep limb).
  4. `∀ ρ, Inv ρ → Inv (c_eval Cm ρ)` for the multiply — the workspace-preservation lemmas
     (`passBennettRev_preserves_workspace`, `accYSwap_preserves_workspace`) exist Audit-side but are
     about the twin's action on `e`, not about a density predicate.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
  ⚠ `#verify_clean` gates AXIOMS ONLY — it did not, and could not, catch ① or ②.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircForRangeChannel
import FormalRV.Audit.GidneyEkera2021.Oracle.GrayBennett.EHGrayBennettOracleChannel
import FormalRV.Arithmetic.Correctness
import FormalRV.Core.PadAction.PadActionGateEntry.FToVecBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply

open FormalRV.Framework
open Matrix
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo (Gate.toUCom Gate.applyNat Gate.WellTyped)
open FormalRV.Audit.GidneyEkera2021.EHGrayOracle (WorkspaceClean)
open FormalRV.Audit.GidneyEkera2021.EHGrayBennettOracleChannel
  (ehWindowInPlaceReducedAtMul_GrayBennett ehWindowInPlaceReducedAtMul_BennettRev
   ehWindowInPlaceReducedAtMul_GrayBennett_channel)
open FormalRV.Audit.GidneyEkera2021.EHPartialWindow (prefixW)
open FormalRV.BQAlgo (uc_eval_toUCom_acts_on_basis)
open FormalRV.Framework (f_to_vec_H_uc_eval)

set_option autoImplicit false

noncomputable section

/-! ## §0. THE HADAMARD BASIS ACTION — ALREADY IN THE REPO

⚠ An earlier version of this file asserted that `uc_eval (BaseUCom.H q) * f_to_vec dim f` "DOES NOT
EXIST in this repo", and a whole `Core/PadAction/HadamardBasisAction.lean` was written to re-prove it.
**That was false.**  `FormalRV.Framework.f_to_vec_H_uc_eval`
(`Core/PadAction/PadActionGateEntry/FToVecBridge.lean:217-225`) has said exactly this for a long time,
and `rotation_H` (`Core/UnitarySem/GateMatricesAndPadding.lean:225`) is the entry formula that was
claimed missing.  The duplicate module has been DELETED.  Below is a two-line re-association of the
existing lemma into the shape §5 consumes — nothing new is proved.

The search that would have caught it in seconds: grep the STATEMENT SHAPE
(`BaseUCom.H.*f_to_vec`), not the name one would have chosen for it. -/

/-- ⚠ The repo's own `FormalRV.Framework.update` (`QuantumLib.lean:619`, an `ite`) and Mathlib's
    `Function.update` (a `dite` with a cast) are extensionally equal but **NOT definitionally** equal.
    `f_to_vec_H_uc_eval` is stated in the former; the workspace reasoning below needs the latter. -/
private theorem update_eq_functionUpdate (f : Nat → Bool) (c : Nat) (v : Bool) :
    FormalRV.Framework.update f c v = Function.update f c v := by
  funext i
  simp [FormalRV.Framework.update, Function.update_apply]

/-- Re-association of the pre-existing `f_to_vec_H_uc_eval`: `√2/2` factored out and the update
    encoding bridged.  No new mathematics. -/
private theorem uc_eval_H_on_f_to_vec (dim q : Nat) (h : q < dim) (f : Nat → Bool) :
    uc_eval (BaseUCom.H q : BaseUCom dim) * f_to_vec dim f
      = (Real.sqrt 2 / 2 : ℂ) •
          (f_to_vec dim (Function.update f q false)
            + (if f q then (-1 : ℂ) else 1) • f_to_vec dim (Function.update f q true)) := by
  rw [f_to_vec_H_uc_eval dim q h f, update_eq_functionUpdate, update_eq_functionUpdate]
  simp [smul_add]


/-! ## §1. THE DENSITY-SIDE INVARIANT

L5's hypothesis is about the INDEX FUNCTIONS `e i`, not about `ρ` directly.  `SuperposedClean` is the
same condition seen as a predicate on the density — which is the form `windowFold_congr_threeFactor`'s
`Inv` parameter takes.

The index type is fixed to `Nat`; any finite superposition can be re-indexed, and fixing it avoids a
universe parameter in a predicate that has to sit in `Prop` over `DensityMat dim`. -/

/-- **`ρ` is a `WorkspaceClean` superposition.**  The density-side reading of L5's hypothesis. -/
def SuperposedClean (dim wEmax wMmax : Nat) (ρ : DensityMat dim) : Prop :=
  ∃ (s : Finset Nat) (α : Nat → ℂ) (e : Nat → Nat → Bool),
    (∀ i ∈ s, WorkspaceClean wEmax wMmax (e i))
      ∧ ρ = (∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ

/-! ## §2. ★★★★★ THE MULTIPLY PREMISE'S AGREEMENT HALF -/

/-- **★★★★★ THE PER-WINDOW MULTIPLY AGREES WITH ITS REVERSIBLE TWIN, AS A CHANNEL.**

At every window index `k`, on every `SuperposedClean` density, the measured Gray/Bennett in-place
window multiply's channel equals the `Com.embedU` of its reversible twin.

This is exactly the AGREEMENT component of `windowFold_congr_threeFactor`'s `hM` premise, with
`Inv := SuperposedClean dim wEmax wMmax`.

⇒ The multiply factor's PHYSICS is settled Audit-side; the object identification is what is missing: L5 already supplies it. -/
theorem multiply_agrees_with_twin {dim : Nat}
    (wEmax wMmax bits Le g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat)
    (hwEM : 0 < wEmax + wMmax) (hb1 : 1 ≤ bits) (hwk : w k ≤ wEmax)
    (hkfit : prefixW w k + w k ≤ Le) (hwMmax : 0 < wMmax)
    (hdim : 1 + 2 * (wEmax + wMmax) + FormalRV.BQAlgo.cuccaroAdder.span bits + bits + Le ≤ dim) :
    ∀ ρ : DensityMat dim, SuperposedClean dim wEmax wMmax ρ →
      c_eval (ehWindowInPlaceReducedAtMul_GrayBennett dim wEmax wMmax bits g_k g_kinv N w k) ρ
        = c_eval (Com.embedU (Gate.toUCom dim
            (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k))) ρ := by
  rintro ρ ⟨s, α, e, hwc, rfl⟩
  show c_eval (ehWindowInPlaceReducedAtMul_GrayBennett dim wEmax wMmax bits g_k g_kinv N w k)
      ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
    = uc_eval (Gate.toUCom dim
          (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k))
        * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
        * (uc_eval (Gate.toUCom dim
            (ehWindowInPlaceReducedAtMul_BennettRev wEmax wMmax bits g_k g_kinv N w k)))ᴴ
  exact ehWindowInPlaceReducedAtMul_GrayBennett_channel wEmax wMmax bits Le g_k g_kinv N w k
    s α e hwEM hb1 hwk hkfit hwMmax hdim hwc

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.multiply_agrees_with_twin

/-! ## §3. WHAT IS STILL OWED, NAMED

The multiply premise has TWO components.  §2 gives the first.  §3 names the second so it cannot be
mistaken for discharged. -/

/-- **(M2) THE INVARIANT RE-ESTABLISHMENT — NOT PROVED HERE.**

`windowFold_congr_threeFactor` also requires that the multiply carry `Inv` forward, so window `k+1`'s
premise can fire on window `k`'s output.  Concretely: the twin's conjugation of a `WorkspaceClean`
superposition is again a `WorkspaceClean` superposition.

The Audit side has the ingredients — `passBennettRev_preserves_workspace`,
`accYSwap_preserves_workspace` — but they are stated about the twin's action on the INDEX FUNCTIONS
`e`, whereas this is a statement about the DENSITY predicate.  Bridging the two is a real step. -/
def MultiplyPreservesSuperposedClean {dim : Nat}
    (wEmax wMmax bits g_k g_kinv N : Nat) (w : Nat → Nat) (k : Nat) : Prop :=
  ∀ ρ : DensityMat dim, SuperposedClean dim wEmax wMmax ρ →
    SuperposedClean dim wEmax wMmax
      (c_eval (ehWindowInPlaceReducedAtMul_GrayBennett dim wEmax wMmax bits g_k g_kinv N w k) ρ)

/-! ### §3b. ★★★★★ THE BRIDGE — a `Gate` PERMUTES basis states, so the invariant transports

The twin is a `Gate` (`I | X | CX | CCX | seq`), so `uc_eval (Gate.toUCom dim g)` maps each basis
state to a basis state — `uc_eval_toUCom_acts_on_basis` (`Arithmetic/Correctness.lean:229`).  By
linearity it therefore maps a superposition to a superposition with the SAME coefficients and
`Gate.applyNat g`-transported index functions.

⇒ `SuperposedClean` transports along the twin's conjugation as soon as `WorkspaceClean` transports
along `Gate.applyNat` — which is exactly the form the Audit-side preservation lemmas have.  That is
the bridge §3 named as missing, and §3b supplies it. -/

/-- **The twin carries a superposition to a superposition, index-wise.**  Linearity of matrix
    multiplication plus the basis action. -/
theorem gate_maps_superposition {dim : Nat} (g : Gate) (hwt : Gate.WellTyped dim g)
    (s : Finset Nat) (α : Nat → ℂ) (e : Nat → Nat → Bool) :
    uc_eval (Gate.toUCom dim g) * (∑ i ∈ s, α i • f_to_vec dim (e i))
      = ∑ i ∈ s, α i • f_to_vec dim (Gate.applyNat g (e i)) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_smul, uc_eval_toUCom_acts_on_basis dim g hwt (e i)]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.gate_maps_superposition

/-- **★★★★★ (M2), REDUCED TO THE `e`-LEVEL PRESERVATION.**

If `Gate.applyNat` of the twin preserves `WorkspaceClean` on index functions, then its conjugation
preserves `SuperposedClean` on densities.

⇒ The density-level invariant carry that `windowFold_congr_threeFactor` demands now follows from a
BOOLEAN statement about `Gate.applyNat` — the form the Audit-side lemmas
(`passBennettRev_preserves_workspace`, `accYSwap_preserves_workspace`) already have. -/
theorem superposedClean_preserved_of_applyNat {dim : Nat} (wEmax wMmax : Nat)
    (g : Gate) (hwt : Gate.WellTyped dim g)
    (hpres : ∀ f : Nat → Bool,
      WorkspaceClean wEmax wMmax f → WorkspaceClean wEmax wMmax (Gate.applyNat g f)) :
    ∀ ρ : DensityMat dim, SuperposedClean dim wEmax wMmax ρ →
      SuperposedClean dim wEmax wMmax
        (uc_eval (Gate.toUCom dim g) * ρ * (uc_eval (Gate.toUCom dim g))ᴴ) := by
  rintro ρ ⟨s, α, e, hwc, rfl⟩
  refine ⟨s, α, fun i => Gate.applyNat g (e i), fun i hi => hpres (e i) (hwc i hi), ?_⟩
  have hmul : uc_eval (Gate.toUCom dim g)
      * ((∑ i ∈ s, α i • f_to_vec dim (e i)) * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
      * (uc_eval (Gate.toUCom dim g))ᴴ
    = (uc_eval (Gate.toUCom dim g) * (∑ i ∈ s, α i • f_to_vec dim (e i)))
      * (uc_eval (Gate.toUCom dim g) * (∑ i ∈ s, α i • f_to_vec dim (e i)))ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp [Matrix.mul_assoc]
  rw [hmul, gate_maps_superposition g hwt s α e]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.superposedClean_preserved_of_applyNat

/-- ⚠ **A DEGENERATE WITNESS — KEPT ONLY AS A LABELLED NEGATIVE EXAMPLE.**

    The empty `Finset` makes the sum `0`, so this witnesses `SuperposedClean … 0`.  Every channel
    identity holds at `ρ = 0` (`BaseCom.c_eval_zero`), so this establishes NOTHING about §2 being a
    non-empty implication.  An audit flagged it as exactly the kind of control that looks like
    evidence and is not.  `superposedClean_pure_witness` below is the one that carries weight. -/
theorem superposedClean_is_inhabited_degenerately (dim wEmax wMmax : Nat) :
    SuperposedClean dim wEmax wMmax
      ((∑ i ∈ (∅ : Finset Nat), (1 : ℂ) • f_to_vec dim (fun _ => false))
        * (∑ i ∈ (∅ : Finset Nat), (1 : ℂ) • f_to_vec dim (fun _ => false))ᴴ) :=
  ⟨∅, fun _ => 1, fun _ _ => false, fun _ h => absurd h (by simp), rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.superposedClean_is_inhabited_degenerately

/-- ★★★ **A NON-DEGENERATE WITNESS** — any single `WorkspaceClean` basis state gives a rank-ONE,
    NON-ZERO `SuperposedClean` density.  This is the control the degenerate one above only pretended
    to be: it exhibits an actual pure state the invariant accepts.

    ⚠ It also makes the obstruction of header ② concrete — the witness really is `|e⟩⟨e|`, and the
    read limb sends exactly such a state to a rank-2 mixture. -/
theorem superposedClean_pure_witness (dim wEmax wMmax : Nat) (e : Nat → Bool)
    (he : WorkspaceClean wEmax wMmax e) :
    SuperposedClean dim wEmax wMmax (f_to_vec dim e * (f_to_vec dim e)ᴴ) := by
  refine ⟨{0}, fun _ => 1, fun _ => e, ?_, ?_⟩
  · intro i _; exact he
  · simp

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.superposedClean_pure_witness

/-! ## §4. THE PREP PREMISE'S DISJOINTNESS HALF

`WorkspaceClean wEmax wMmax f` constrains exactly two wire families —
`f ulookup_ctrl_idx = true` and `f (ulookup_and_idx i) = false` for `i < wEmax + wMmax`
(`EHGrayOracle.lean:238-239`).  It says nothing about any other wire.

⇒ Updating `f` at a wire OUTSIDE that band preserves it.  Since `gExpWindowPrep` is an `H`-loop on the
EXPONENT window — disjoint from the workspace band — this is the GE2021-specific half of the prep
premise, and it is cheap.

⚠ The other half is §5: `H` maps a basis state to a two-term superposition.  The lemma for that is
`FormalRV.Framework.f_to_vec_H_uc_eval` and it ALREADY EXISTED — see §0. -/

/-- **★★★★ `WorkspaceClean` SURVIVES AN UPDATE OFF THE WORKSPACE BAND.**

The prep stage's `H`s act on the exponent window; the workspace band is the lookup control wire and
the AND ladder.  Disjointness is the whole content. -/
theorem workspaceClean_update_off_band (wEmax wMmax q : Nat) (v : Bool) (f : Nat → Bool)
    (hctrl : q ≠ FormalRV.BQAlgo.ulookup_ctrl_idx)
    (hand : ∀ i, i < wEmax + wMmax →
      q ≠ FormalRV.BQAlgo.ulookup_and_idx i)
    (h : WorkspaceClean wEmax wMmax f) :
    WorkspaceClean wEmax wMmax (Function.update f q v) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun i hi => ?_⟩
  · have hne : FormalRV.BQAlgo.ulookup_ctrl_idx ≠ q := Ne.symm hctrl
    simpa [Function.update_apply, hne] using h1
  · have hne : FormalRV.BQAlgo.ulookup_and_idx i ≠ q := Ne.symm (hand i hi)
    simpa [Function.update_apply, hne] using h2 i hi

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.workspaceClean_update_off_band

/-- ⚠★★★ **THE DISJOINTNESS HYPOTHESES ARE LOAD-BEARING** — updating AT the control wire breaks
    `WorkspaceClean` outright, so §4 is not true for arbitrary `q`. -/
theorem update_at_ctrl_breaks_workspaceClean (wEmax wMmax : Nat) (f : Nat → Bool) :
    ¬ WorkspaceClean wEmax wMmax
        (Function.update f FormalRV.BQAlgo.ulookup_ctrl_idx false) := by
  rintro ⟨h1, -⟩
  simp [Function.update_apply] at h1

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.update_at_ctrl_breaks_workspaceClean

/-- ⚠ **A GENERIC REMARK, NOT A CONTROL ABOUT THIS FILE'S OBJECTS.**  It says only that an arbitrary
    `Nat → Nat` need not preserve an arbitrary `Nat → Prop`; it mentions no channel, no density and
    no `SuperposedClean`.  An audit correctly flagged the previous docstring ("preservation is a real
    demand … so (M2) does not follow from §2") as claiming far more than the statement supports.

    The REAL preservation failure for this file is header ②, which is a refutation, not a remark. -/
theorem preservation_is_a_generic_remark :
    ¬ (∀ (P : Nat → Prop) (f : Nat → Nat) (x : Nat), P x → P (f x)) := by
  intro h
  have hc := h (fun n => n = 0) (fun _ => 1) 0 rfl
  exact absurd hc (by norm_num)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.preservation_is_a_generic_remark

/-! ## §5. ★★★★★ THE PREP STAGE — `H` KEEPS EVERY BRANCH WORKSPACE-CLEAN

Assembling §4 with the Hadamard basis action
(`Core.PadAction.HadamardBasisAction.uc_eval_H_on_f_to_vec`, proved 2026-08-01).

`H` on wire `q` sends a basis state to a TWO-TERM superposition whose terms differ ONLY at `q`.  If
`q` is off the workspace band, §4 says both terms are still `WorkspaceClean`.

⚠ That is the invariant-CARRY conjunct, for a SINGLE `H` at a SINGLE wire, on the
`uc_eval · ρ · ᴴ` rail.  It is NOT "the prep premise": `hP` has four conjuncts, `gExpWindowPrep` is a
`forRange` of `H`s, and `hP` is about `c_eval Cp ρ` for the gadget's LOWERING.  See header ③. -/

/-- **★★★★★ `H` SENDS A CLEAN BASIS STATE TO A COMBINATION OF CLEAN BASIS STATES.**

Both output branches are `WorkspaceClean`, and the output is exactly the two-term combination.

⇒ This is the prep stage's physics: `gExpWindowPrep` is an `H`-loop on the EXPONENT window, disjoint
from the lookup control wire and the AND ladder, so it cannot dirty the workspace. -/
theorem H_keeps_branches_clean {dim : Nat} (wEmax wMmax q : Nat) (h : q < dim)
    (hctrl : q ≠ FormalRV.BQAlgo.ulookup_ctrl_idx)
    (hand : ∀ i, i < wEmax + wMmax → q ≠ FormalRV.BQAlgo.ulookup_and_idx i)
    (e : Nat → Bool) (hclean : WorkspaceClean wEmax wMmax e) :
    uc_eval (BaseUCom.H q : BaseUCom dim) * f_to_vec dim e
        = (Real.sqrt 2 / 2 : ℂ) •
            (f_to_vec dim (Function.update e q false)
              + (if e q then (-1 : ℂ) else 1) • f_to_vec dim (Function.update e q true))
      ∧ WorkspaceClean wEmax wMmax (Function.update e q false)
      ∧ WorkspaceClean wEmax wMmax (Function.update e q true) :=
  ⟨uc_eval_H_on_f_to_vec dim q h e,
   workspaceClean_update_off_band wEmax wMmax q false e hctrl hand hclean,
   workspaceClean_update_off_band wEmax wMmax q true e hctrl hand hclean⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.H_keeps_branches_clean

/-! ### §5b. ★★★★★ THE SUPERPOSITION LIFT

`H` doubles the number of branches, so the witness index set grows from `s` to `2|s|`.  Encode the two
children of `i` as `2i` (the `false` branch) and `2i+1` (the `true` branch): the two images are
disjoint (evens vs odds) and each encoding map is injective, so `Finset.sum_union` +
`Finset.sum_image` + `Finset.sum_add_distrib` reassemble the doubled sum. -/

/-- Branch index functions: `2i ↦ e i` with `q` cleared, `2i+1 ↦ e i` with `q` set. -/
private def brE (q : Nat) (e : Nat → Nat → Bool) (j : Nat) : Nat → Bool :=
  Function.update (e (j / 2)) q (decide (j % 2 = 1))

/-- Branch coefficients: `√2/2` on both, with the Hadamard sign on the `true` branch. -/
private noncomputable def brA (q : Nat) (α : Nat → ℂ) (e : Nat → Nat → Bool) (j : Nat) : ℂ :=
  if j % 2 = 1 then α (j / 2) * (Real.sqrt 2 / 2 : ℂ) * (if e (j / 2) q then (-1 : ℂ) else 1)
  else α (j / 2) * (Real.sqrt 2 / 2 : ℂ)

private theorem brE_even (q i : Nat) (e : Nat → Nat → Bool) :
    brE q e (2 * i) = Function.update (e i) q false := by
  have hd : (2 * i) / 2 = i := by omega
  have hm : (2 * i) % 2 = 0 := by omega
  simp [brE, hd, hm]

private theorem brE_odd (q i : Nat) (e : Nat → Nat → Bool) :
    brE q e (2 * i + 1) = Function.update (e i) q true := by
  have hd : (2 * i + 1) / 2 = i := by omega
  have hm : (2 * i + 1) % 2 = 1 := by omega
  simp [brE, hd, hm]

private theorem brA_even (q i : Nat) (α : Nat → ℂ) (e : Nat → Nat → Bool) :
    brA q α e (2 * i) = α i * (Real.sqrt 2 / 2 : ℂ) := by
  have hd : (2 * i) / 2 = i := by omega
  have hm : (2 * i) % 2 = 0 := by omega
  simp [brA, hd, hm]

private theorem brA_odd (q i : Nat) (α : Nat → ℂ) (e : Nat → Nat → Bool) :
    brA q α e (2 * i + 1)
      = α i * (Real.sqrt 2 / 2 : ℂ) * (if e i q then (-1 : ℂ) else 1) := by
  have hd : (2 * i + 1) / 2 = i := by omega
  have hm : (2 * i + 1) % 2 = 1 := by omega
  simp [brA, hd, hm]

/-- The doubled sum: `H` applied to a clean superposition IS the branch-indexed superposition. -/
private theorem hSum {dim : Nat} (q : Nat) (h : q < dim) (s : Finset Nat)
    (α : Nat → ℂ) (e : Nat → Nat → Bool) :
    uc_eval (BaseUCom.H q : BaseUCom dim) * (∑ i ∈ s, α i • f_to_vec dim (e i))
      = ∑ j ∈ s.image (fun i => 2 * i) ∪ s.image (fun i => 2 * i + 1),
          brA q α e j • f_to_vec dim (brE q e j) := by
  classical
  have hdisj : Disjoint (s.image (fun i => 2 * i)) (s.image (fun i => 2 * i + 1)) := by
    rw [Finset.disjoint_left]
    rintro j hj1 hj2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hj2
    omega
  have hinj1 : ∀ a ∈ s, ∀ b ∈ s, 2 * a = 2 * b → a = b := by intro a _ b _ hab; omega
  have hinj2 : ∀ a ∈ s, ∀ b ∈ s, 2 * a + 1 = 2 * b + 1 → a = b := by intro a _ b _ hab; omega
  rw [Finset.sum_union hdisj, Finset.sum_image hinj1, Finset.sum_image hinj2,
      ← Finset.sum_add_distrib, Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_smul, uc_eval_H_on_f_to_vec dim q h (e i)]
  rw [brE_even, brE_odd, brA_even, brA_odd]
  simp [smul_add, smul_smul, mul_assoc]

/-- **★★★★★ `H` PRESERVES `SuperposedClean`.**

The prep stage's invariant carry, in full: applying `H` at a wire off the workspace band sends a
`WorkspaceClean` superposition to a `WorkspaceClean` superposition.

⚠ Together with `H_keeps_branches_clean` this is the invariant-CARRY conjunct for ONE `H` — not the
prep premise of `CircForRangeChannel.windowFold_congr_threeFactor`, which additionally needs the
`wExp`-fold, the lowering, the agreement conjunct, and (per header ②) an `Inv` this predicate cannot
be. -/
theorem superposedClean_preserved_by_H {dim : Nat} (wEmax wMmax q : Nat) (h : q < dim)
    (hctrl : q ≠ FormalRV.BQAlgo.ulookup_ctrl_idx)
    (hand : ∀ i, i < wEmax + wMmax → q ≠ FormalRV.BQAlgo.ulookup_and_idx i) :
    ∀ ρ : DensityMat dim, SuperposedClean dim wEmax wMmax ρ →
      SuperposedClean dim wEmax wMmax
        (uc_eval (BaseUCom.H q : BaseUCom dim) * ρ
          * (uc_eval (BaseUCom.H q : BaseUCom dim))ᴴ) := by
  rintro ρ ⟨s, α, e, hwc, rfl⟩
  classical
  refine ⟨s.image (fun i => 2 * i) ∪ s.image (fun i => 2 * i + 1),
    brA q α e, brE q e, ?_, ?_⟩
  · -- every branch is still WorkspaceClean: both children are updates off the workspace band
    intro j hj
    rcases Finset.mem_union.mp hj with hj' | hj'
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
      rw [brE_even]
      exact workspaceClean_update_off_band wEmax wMmax q false (e i) hctrl hand (hwc i hi)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
      rw [brE_odd]
      exact workspaceClean_update_off_band wEmax wMmax q true (e i) hctrl hand (hwc i hi)
  · -- the doubled sum reassembles the Hadamard image
    have hU : uc_eval (BaseUCom.H q : BaseUCom dim)
        * ((∑ i ∈ s, α i • f_to_vec dim (e i))
            * (∑ i ∈ s, α i • f_to_vec dim (e i))ᴴ)
        * (uc_eval (BaseUCom.H q : BaseUCom dim))ᴴ
      = (uc_eval (BaseUCom.H q : BaseUCom dim) * (∑ i ∈ s, α i • f_to_vec dim (e i)))
        * (uc_eval (BaseUCom.H q : BaseUCom dim) * (∑ i ∈ s, α i • f_to_vec dim (e i)))ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
    rw [hU]
    congr 1
    · exact hSum q h s α e
    · exact congrArg Matrix.conjTranspose (hSum q h s α e)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.superposedClean_preserved_by_H

/-- ⚠ **SUPERSEDED — kept only as the named form the fold rule consumes.**

    This used to carry a "WHAT REMAINS" note describing the re-indexing as future work.  It is DONE:
    `superposedClean_preserved_by_H` above proves exactly this predicate, and
    `prepPreservesSuperposedClean_holds` below discharges the `def` itself.  The re-indexing was
    `Finset.sum_union` on the disjoint even/odd images plus `Finset.sum_image`, as predicted. -/
def PrepPreservesSuperposedClean {dim : Nat} (wEmax wMmax q : Nat) : Prop :=
  ∀ ρ : DensityMat dim, SuperposedClean dim wEmax wMmax ρ →
    SuperposedClean dim wEmax wMmax
      (uc_eval (BaseUCom.H q : BaseUCom dim) * ρ
        * (uc_eval (BaseUCom.H q : BaseUCom dim))ᴴ)

/-- **★★★★★ THE `def` ABOVE IS INHABITED — the prep superposition lift, in the consumed form.**

Pure restatement of `superposedClean_preserved_by_H`; this is the shape the window-fold rule takes as
its per-stage premise. -/
theorem prepPreservesSuperposedClean_holds {dim : Nat} (wEmax wMmax q : Nat) (h : q < dim)
    (hctrl : q ≠ FormalRV.BQAlgo.ulookup_ctrl_idx)
    (hand : ∀ i, i < wEmax + wMmax → q ≠ FormalRV.BQAlgo.ulookup_and_idx i) :
    PrepPreservesSuperposedClean (dim := dim) wEmax wMmax q :=
  superposedClean_preserved_by_H wEmax wMmax q h hctrl hand

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply.prepPreservesSuperposedClean_holds

end

end FormalRV.Shor.ProgramAdapters.GE2021SeamMultiply
