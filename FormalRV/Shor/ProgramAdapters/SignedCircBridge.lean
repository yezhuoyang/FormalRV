import FormalRV.Shor.ProgramAdapters.SignedMaskedState
import FormalRV.Core.UnitarySem.SkipIdEquivalences

/-!
# The bridge — `Circ.toBaseCom`'s image, as a unitary the signed rail can read

`SignedBasisAction` / `SignedRelease` / `SignedMaskedState` are stated about `BaseUCom`, and the
frozen program is a `Circ` lowered by `Circ.toBaseCom` to a `BaseCom`.  Until those two meet, the
signed rail has no consumer and says nothing about `Gidney2025Direct`.  This module is the join.

## The obstruction, and why it is small

`c_eval : BaseCom dim → DensityMat dim → DensityMat dim` is a superoperator, so it cannot mention a
vector and therefore cannot mention a sign — that is `pureOf_is_blind_to_the_sign` again, one level
up.  But on the fragment `toBaseCom` actually emits for a unitary `Circ` — `cskip`, `embedU` and
`useq`, and nothing else (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`: `seq` emits `useq`, `embed` recurses,
`forRange`/`forRangeH`/`forRangeDown` are folds of `useq` over `cskip`) — the whole `BaseCom`
denotes conjugation by a single composite unitary.  `comUnitary` extracts it, and
`c_eval_of_comUnitary` proves the extraction is faithful.

Once you have that `u`, every theorem of the signed rail applies verbatim.

## Scope, stated precisely

`comUnitary` returns `none` on `Com.meas`, so this bridge covers the measurement-free part of a
lowering.  That is exactly the right split: Gidney's program is unitary blocks separated by measured
releases, the blocks go through here, and the releases go through `SignedRelease`.  Composing the
two along a program is the next step and is not claimed here.

Nothing in this module assumes anything.  `comUnitary_eq_some` is a decidable structural fact about
an emitted term; `c_eval_of_comUnitary` is proved by induction.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge
open Matrix

set_option autoImplicit false

/-! ## §1. Extracting the composite unitary -/

/-- The composite unitary of a measurement-free `BaseCom`.  `none` exactly at `Com.meas`. -/
def comUnitary {dim : Nat} : BaseCom dim → Option (BaseUCom dim)
  | Com.cskip => some BaseUCom.SKIP
  | Com.embedU u => some u
  | Com.useq a b =>
      match comUnitary a, comUnitary b with
      | some ua, some ub => some (UCom.seq ua ub)
      | _, _ => none
  | Com.meas _ _ _ => none

@[simp] theorem comUnitary_cskip {dim : Nat} :
    comUnitary (Com.cskip : BaseCom dim) = some BaseUCom.SKIP := rfl

@[simp] theorem comUnitary_embedU {dim : Nat} (u : BaseUCom dim) :
    comUnitary (Com.embedU u) = some u := rfl

@[simp] theorem comUnitary_meas {dim : Nat} (n : Nat) (a b : BaseCom dim) :
    comUnitary (Com.meas n a b) = none := rfl

/-- **The extraction is faithful.**  A measurement-free `BaseCom` denotes conjugation by its
composite unitary — so any statement about that unitary's action on vectors, signs included, is a
statement about the lowered program. -/
theorem c_eval_of_comUnitary {dim : Nat} (hd : 0 < dim) :
    ∀ (C : BaseCom dim) (u : BaseUCom dim), comUnitary C = some u →
      ∀ ρ : DensityMat dim, c_eval C ρ = uc_eval u * ρ * (uc_eval u)ᴴ := by
  intro C
  induction C with
  | cskip =>
      intro u h ρ
      cases h
      show ρ = _
      rw [uc_eval_SKIP_eq_one hd]
      simp
  | embedU v =>
      intro u h ρ
      cases h
      rfl
  | useq a b iha ihb =>
      intro u h ρ
      simp only [comUnitary] at h
      cases ha : comUnitary a with
      | none => rw [ha] at h; simp at h
      | some ua =>
        cases hb : comUnitary b with
        | none => rw [ha, hb] at h; simp at h
        | some ub =>
          rw [ha, hb] at h
          simp only [Option.some.injEq] at h
          subst h
          show c_eval b (c_eval a ρ) = _
          rw [iha ua ha, ihb ub hb, uc_eval_seq, Matrix.conjTranspose_mul]
          simp [Matrix.mul_assoc]
  | meas n c₁ c₂ _ _ =>
      intro u h
      simp at h

/-! ## §2. The payoff — a signed action is a statement about the lowered program

This is the first consumer the signed rail has had. -/

/-- The `Circ`-level side condition: the program lowers, and its lowering is measurement-free with
composite unitary `u`.  One decidable hypothesis, and it forces the lowering to succeed — `bind` on
`none` is `none` — which is why it can carry the `Circ` into the conclusion below. -/
def LowersToUnitary (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (dim : Nat)
    (c : FormalRV.Shor.Program.GateLang.Circ)
    (env : FormalRV.Shor.Program.GateLang.VarEnv) (off : Nat) (u : BaseUCom dim) : Prop :=
  (c.toBaseCom aenv dim env off).bind comUnitary = some u

/-- **The join.**  A `Circ` that lowers to a measurement-free `BaseCom` with composite
unitary `u` really does denote conjugation by `u` — so `u`'s signed action, invisible to every
`pureOf`-shaped theorem, is a statement about the lowered program.

The conclusion mentions the lowering, not just `u`, so `hlow` is load-bearing.  A version whose
conclusion mentions only `u` would carry the `Circ` decoratively; that was the first draft here and
it is the "prose two layers above the Lean" shape. -/
theorem circ_channel_of_signedAction {dim : Nat} (hd : 0 < dim)
    {aenv : FormalRV.Shor.Program.GateLang.ArrEnv} {c : FormalRV.Shor.Program.GateLang.Circ}
    {env : FormalRV.Shor.Program.GateLang.VarEnv} {off : Nat} {u : BaseUCom dim} {σ π}
    (hlow : LowersToUnitary aenv dim c env off u)
    (hsig : SignedBasisAction u σ π) :
    ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
      ∧ (∀ ρ : DensityMat dim, c_eval C ρ = uc_eval u * ρ * (uc_eval u)ᴴ)
      ∧ (∀ f : Nat → Bool,
          uc_eval u * f_to_vec dim f = sgn (σ f) • f_to_vec dim (π f)) := by
  unfold LowersToUnitary at hlow
  cases hC : c.toBaseCom aenv dim env off with
  | none => rw [hC] at hlow; simp at hlow
  | some C =>
    rw [hC] at hlow
    exact ⟨C, rfl, c_eval_of_comUnitary hd C u hlow, hsig⟩

/-- **The bridge, end to end over a lowering.**  A `Circ` whose lowering is measurement-free,
whose composite unitary is value-correct on the support and phase-clean there, denotes conjugation
by a unitary that prepares the masked state — the paper's `|ψ̃₁⟩`.

Every hypothesis is a proof obligation about the program, and none is an assumption:
`hlow` is decidable, `hsig` is per-gadget, `hval` is the 41 contracts, `hclean` is the vent. -/
theorem circ_preparesMaskedState {dim : Nat} (hd : 0 < dim)
    {aenv : FormalRV.Shor.Program.GateLang.ArrEnv} {c : FormalRV.Shor.Program.GateLang.Circ}
    {env : FormalRV.Shor.Program.GateLang.VarEnv} {off : Nat} {u : BaseUCom dim} {σ π}
    (hlow : LowersToUnitary aenv dim c env off u)
    (hsig : SignedBasisAction u σ π)
    (enc : Nat → Nat → (Nat → Bool)) (E W M : Nat) (V : Nat → Nat) (cc : ℂ)
    (hval : ∀ p ∈ Finset.range E ×ˢ Finset.range W,
      π (enc p.1 p.2) = enc p.1 ((p.2 + V p.1) % M))
    (hclean : PhaseCleanOn σ (Finset.range E ×ˢ Finset.range W) (fun p => enc p.1 p.2)) :
    ∃ C : BaseCom dim, c.toBaseCom aenv dim env off = some C
      ∧ (∀ ρ : DensityMat dim, c_eval C ρ = uc_eval u * ρ * (uc_eval u)ᴴ)
      ∧ PreparesMaskedState u enc E W M V cc := by
  obtain ⟨C, hC, hchan, _⟩ := circ_channel_of_signedAction hd hlow hsig
  exact ⟨C, hC, hchan, preparesMaskedState_of_phaseClean hsig enc E W M V cc hval hclean⟩

/-! ## §3. Non-vacuity and the attributable negative control -/

/-- Non-vacuity: `comUnitary` really does succeed on the shape `toBaseCom` emits for a loop —
a `foldl` of `useq` over `cskip`. -/
theorem comUnitary_useq_chain {dim : Nat} (u₁ u₂ : BaseUCom dim) :
    comUnitary (Com.useq (Com.useq Com.cskip (Com.embedU u₁)) (Com.embedU u₂))
      = some (UCom.seq (UCom.seq BaseUCom.SKIP u₁) u₂) := rfl

/-- **Attributable negative control — the bridge refuses a measurement.**

`comUnitary` is `none` on any term containing `Com.meas`, so it cannot silently treat a measured
release as a unitary.  That refusal is the reason `SignedRelease` has to exist as a separate module
rather than being folded into this one. -/
theorem comUnitary_refuses_measurement {dim : Nat} (n : Nat) (a b : BaseCom dim) (u : BaseUCom dim) :
    comUnitary (Com.useq (Com.meas n a b) (Com.embedU u)) = none := rfl

#verify_clean c_eval_of_comUnitary
#verify_clean circ_channel_of_signedAction
#verify_clean circ_preparesMaskedState
#verify_clean comUnitary_useq_chain
#verify_clean comUnitary_refuses_measurement

end FormalRV.Shor.ProgramAdapters.SignedBasis
