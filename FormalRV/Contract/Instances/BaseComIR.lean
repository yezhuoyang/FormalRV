/-
  FormalRV.Contract.Instances.BaseComIR
  ─────────────────────────────────────
  The **SEMANTICS tier** of the `BaseCom` instance: the DENSITY-CHANNEL interpretation.

  ## Why this module exists

  The three `Interp`s the repo already had (`GateIR`, `CircIR.interp`, `CircIR.denoteInterp`) all
  carry a *basis state* — a `Nat → Bool` register, possibly paired with classical bits.  That is the
  right state space for a reversible gadget and for the measured fragment's qubit action, and it is
  the WRONG one for everything the measured chain actually ends in: a Born marginal, a success
  probability, a channel output.  Those are statements about a DENSITY matrix, and until this module
  the Contract vocabulary could not state one at all.

  The repo's density semantics is `FormalRV.Framework.BaseCom.c_eval`, and the observation that
  makes this module fifteen lines rather than a research project is that

      noncomputable def c_eval {dim} : BaseCom dim → Superoperator dim        (DensitySem.lean:36)
      abbrev Superoperator (dim) := DensityMat dim → DensityMat dim           (DensitySem.lean:25)

  unfolds to `BaseCom dim → DensityMat dim → DensityMat dim`, which is **literally** `Interp.run`'s
  type `C → S → S` at `C := BaseCom dim`, `S := DensityMat dim`.  A superoperator is a deterministic
  total map on densities: the nondeterminism of measurement is already inside the state, not in the
  arrow.  **`Interp`'s shape was never the obstruction**, and no new obligation is required.

  ## What transfers, and what does NOT

  ★ **`FunctionalCorrect` becomes the `_channel` theorem shape.**  `V` is arbitrary, so at
  `V := DensityMat d`, `decode := fun _ ρ => ρ` and `eval := fun c => pureDensity (ψ_out c)` the
  obligation IS `c_eval C ρ₀ = pureDensity φ` — the shape of the ~25 `_channel` theorems the repo
  has already proved.  Each becomes an instance by `fun c hc => <the theorem>`, with no new
  mathematics.

  ★ **`PreservesInvariant` is the density workhorse.**  `inv : Cfg → S → Prop` is arbitrary, so it
  expresses both ancilla cleanliness (`proj q d false * ρ = ρ`) and — crucially — a success LOWER
  BOUND, which `FunctionalCorrect` cannot phrase because it states equality only.

  ★ **`Sequential` is free**, by `rfl`: `c_eval_useq` (`DensitySem.lean:98`) is already `rfl`.  All
  of `Transfer` §4 is therefore available at the density level at zero proof cost.

  ⚠ **`ReturnsZero` / `RestoresBorrowed` / `ResetSafe` do NOT transfer, and are not papered over.**
  All three are stated through *readings* `o : S → Nat` (`Obligation.lean:135/:140/:144`), and there
  is no `Nat`-valued reading of a density matrix expressing `proj q d false * ρ = ρ`.  Inventing a
  `Nat` encoding would be the dishonest move; `densityRoles` below is `WorkspaceRoles.empty`,
  exactly what `empty`'s docstring exists for, and `PreservesInvariant` carries the real content.

  ## Two scope caveats a consumer must carry

  1. `DensityMat dim := Square dim` (`MatrixFoundations.lean`) is a bare matrix abbrev with **no**
     PSD and **no** trace-1 constraint.  Nothing here is vacuous, but "density" carries no
     physicality: do not read a `partialMeasDensity` conclusion as a probability without separately
     establishing normalisation.
  2. `dim` **cannot be a `Cfg` field.**  `Interp Cfg C S` fixes `C` and `S` independently of `Cfg`,
     while `BaseCom d` and `DensityMat d` depend on `d`.  So this wrapper is per-`dim` and the `∀ d`
     quantification stays OUTSIDE the Contract layer — the underlying theorems keep full generality,
     and `interp` takes `dim` as an ordinary argument.

  Everything is `noncomputable`, because `c_eval` is.  Copying `CircIR.lean:76/:94` verbatim fails
  to compile for exactly that reason, and it is the single thing that makes the naive copy wrong.

  No `sorry`, no `native_decide`.  Per `Contract/README.md` this layer carries no `#verify_clean`
  of its own — importing the gate would break the layer's second invariant — so the gates for this
  module live in `Shor/ProgramAdapters/GE2021/Density/Witness.lean`, which also runs the
  three-theorem falsification test that this `Interp` is shaped right.
-/
import FormalRV.Contract.Transfer
import FormalRV.Core.DensitySem

namespace FormalRV.Contract.BaseComIR

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

set_option autoImplicit false

universe u

variable {Cfg : Type u}

/-! ## §1. The interpretation -/

/-- **The density-channel interpretation of `BaseCom`.**  `run := c_eval`, with no coercion: the
superoperator type IS `S → S`.  `inState` is the configuration's entry density — typically
`pureDensity (basis0 …)` for a from-|0…0⟩ claim. -/
noncomputable def interp (dim : Nat) (inState : Cfg → DensityMat dim) :
    Interp Cfg (BaseCom dim) (DensityMat dim) where
  run := c_eval
  inState := inState

@[simp] theorem interp_run (dim : Nat) (inState : Cfg → DensityMat dim) :
    (interp dim inState).run = c_eval := rfl

@[simp] theorem interp_inState (dim : Nat) (inState : Cfg → DensityMat dim) :
    (interp dim inState).inState = inState := rfl

/-- The exit density of `impl` at configuration `c` — the expression every density certificate is
stated about, spelled out so a consumer never needs to unfold `Interp.out`. -/
theorem out_eq (dim : Nat) (inState : Cfg → DensityMat dim) (impl : Cfg → BaseCom dim) (c : Cfg) :
    (interp dim inState).out impl c = c_eval (impl c) (inState c) := rfl

/-! ## §2. The sequential law — free -/

/-- `Com.useq` is the sequencing constructor. -/
def seqOp (dim : Nat) : SeqOp (BaseCom dim) where
  seq := Com.useq

/-- **The sequential law, by `rfl`.**  `c_eval (useq c₁ c₂) ρ = c_eval c₂ (c_eval c₁ ρ)` is the
defining equation of `c_eval`'s `useq` arm, so every lemma in `Transfer` §4 — including the four
`*_seq_of_stages` rules — applies at the density level with no proof obligation discharged here. -/
noncomputable def sequential (dim : Nat) (inState : Cfg → DensityMat dim) :
    Sequential (interp dim inState) where
  toSeqOp := seqOp dim
  run_seq _ _ _ := rfl

/-! ## §3. The workspace vocabulary — the honest empty slot

`ReturnsZero`, `RestoresBorrowed` and `ResetSafe` are reading-based and there is no `Nat`-valued
reading of a density matrix.  Rather than invent one, the roles are declared EMPTY and the two
theorems below record — as Props, not as comments — that the reading-based obligations are then
vacuous.  A consumer reading `AncillaRestored (interp …) …` gets nothing, and can see that it gets
nothing.  The real workspace content is `PreservesInvariant`. -/

/-- The honest role assignment for a density interpretation: all three reading-based slots unused. -/
def densityRoles (dim : Nat) : WorkspaceRoles Cfg (DensityMat dim) := WorkspaceRoles.empty

/-- **The reading-based workspace column is vacuous here, and that is stated rather than implied.**
This is a NEGATIVE result: it is the reason `PreservesInvariant` is the density workhorse. -/
theorem ancillaRestored_densityRoles_vacuous (dim : Nat) (inState : Cfg → DensityMat dim)
    (Pre : Cfg → Prop) (impl : Cfg → BaseCom dim) :
    AncillaRestored (interp dim inState) Pre (densityRoles dim) impl :=
  ⟨fun _ _ _ ho => absurd ho (fun h => h),
   fun _ _ _ ho => absurd ho (fun h => h),
   fun _ _ _ _ ho => absurd ho (fun h => h)⟩

/-- …and it is vacuous because the roles are empty, not because the gadget is clean. -/
theorem densityRoles_clean_empty (dim : Nat) (c : Cfg) (o : DensityMat dim → Nat) :
    ¬ (densityRoles (Cfg := Cfg) dim).clean c o :=
  fun h => h

/-! ## §4. The two obligations that DO carry content

Named specialisations, so a consumer states the density obligation it means rather than
re-deriving the settings each time. -/

/-- **The `_channel` obligation.**  `FunctionalCorrect` at `decode := fun _ ρ => ρ` — i.e. the
channel output of `impl c` from `inState c` is exactly `target c`.  Every `_channel` theorem in the
repo is an inhabitant of this at its own `Cfg`. -/
def ChannelCorrect (dim : Nat) (inState : Cfg → DensityMat dim) (Pre : Cfg → Prop)
    (target : Cfg → DensityMat dim) (impl : Cfg → BaseCom dim) : Prop :=
  FunctionalCorrect (interp dim inState) Pre (fun _ ρ => ρ) target impl

/-- Unfolded: `ChannelCorrect` IS the equation `c_eval (impl c) (inState c) = target c`. -/
theorem channelCorrect_iff (dim : Nat) (inState : Cfg → DensityMat dim) (Pre : Cfg → Prop)
    (target : Cfg → DensityMat dim) (impl : Cfg → BaseCom dim) :
    ChannelCorrect dim inState Pre target impl ↔
      ∀ c, Pre c → c_eval (impl c) (inState c) = target c :=
  Iff.rfl

/-- **The density workspace obligation.**  `PreservesInvariant` at a density predicate — the slot
that carries both ancilla cleanliness and success LOWER BOUNDS. -/
def DensityInvariant (dim : Nat) (inState : Cfg → DensityMat dim) (Pre : Cfg → Prop)
    (inv : Cfg → DensityMat dim → Prop) (impl : Cfg → BaseCom dim) : Prop :=
  PreservesInvariant (interp dim inState) Pre inv impl

theorem densityInvariant_iff (dim : Nat) (inState : Cfg → DensityMat dim) (Pre : Cfg → Prop)
    (inv : Cfg → DensityMat dim → Prop) (impl : Cfg → BaseCom dim) :
    DensityInvariant dim inState Pre inv impl ↔
      ∀ c, Pre c → inv c (c_eval (impl c) (inState c)) :=
  Iff.rfl

/-- **A channel certificate feeds a density invariant.**  The composition a measured weld actually
performs: prove the channel output is some `target`, then any property of `target` is a
`DensityInvariant` of the implementation.  This is `good_outcome_density_transport`'s shape, made
generic — it is why a Born bound need not be re-proved per gadget. -/
theorem densityInvariant_of_channel (dim : Nat) (inState : Cfg → DensityMat dim)
    (Pre : Cfg → Prop) (target : Cfg → DensityMat dim) (inv : Cfg → DensityMat dim → Prop)
    (impl : Cfg → BaseCom dim)
    (hchan : ChannelCorrect dim inState Pre target impl)
    (htarget : ∀ c, Pre c → inv c (target c)) :
    DensityInvariant dim inState Pre inv impl := by
  intro c hc
  have h : c_eval (impl c) (inState c) = target c := hchan c hc
  show inv c (c_eval (impl c) (inState c))
  rw [h]
  exact htarget c hc

end FormalRV.Contract.BaseComIR
