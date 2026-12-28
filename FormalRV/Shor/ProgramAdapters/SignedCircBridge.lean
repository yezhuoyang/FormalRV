import FormalRV.Shor.ProgramAdapters.SignedMaskedState
import FormalRV.Core.UnitarySem.SkipIdEquivalences

/-!
# From a lowered `Circ` to the unitary that a signed action describes

`SignedBasisAction`, `SignedRelease` and `SignedMaskedState` are stated about `BaseUCom`, while a
program is a `Circ` lowered by `Circ.toBaseCom` to a `BaseCom`. This module connects the two.

`c_eval` is a map on density matrices, so it cannot mention a sign. On the terms that `toBaseCom`
emits for a measurement-free `Circ`, which are built from `cskip`, `embedU` and `useq`, the whole
`BaseCom` denotes conjugation by one composite unitary. `comUnitary` extracts that unitary and
`c_eval_of_comUnitary` proves that the extraction is faithful, so the theorems about signed actions
apply to it.

`comUnitary` returns `none` on `Com.meas`. The module therefore covers only the measurement-free
part of a lowering. The measured releases are the subject of `SignedRelease`, and composing the two
along a program is not proved here.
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

/-! ## §2. A signed action as a statement about the lowered program -/

/-- The `Circ`-level side condition: the program lowers, and its lowering is measurement-free with
composite unitary `u`.  One decidable hypothesis, and it forces the lowering to succeed — `bind` on
`none` is `none` — which is why it can carry the `Circ` into the conclusion below. -/
def LowersToUnitary (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (dim : Nat)
    (c : FormalRV.Shor.Program.GateLang.Circ)
    (env : FormalRV.Shor.Program.GateLang.VarEnv) (off : Nat) (u : BaseUCom dim) : Prop :=
  (c.toBaseCom aenv dim env off).bind comUnitary = some u

/-- **A lowered `Circ` and its signed action.**  A `Circ` that lowers to a measurement-free
`BaseCom` with composite unitary `u` denotes conjugation by `u`, and `u` has the signed action
`(σ, π)`. The conclusion mentions the lowering itself, so it is a statement about the program and
not only about `u`. -/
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

/-- **A lowered `Circ` that prepares the masked state.**  If the lowering is measurement-free
(`hlow`), its composite unitary has the signed action `(σ, π)` (`hsig`), `π` adds `V e` to the
output register mod `M` on the support (`hval`), and the sign is trivial there (`hclean`), then the
program denotes conjugation by a unitary that prepares the masked state, the paper's `|ψ̃₁⟩`. The
four hypotheses are obligations about the program and are not proved here. -/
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

/-! ## §3. Non-vacuity and a negative control -/

/-- Non-vacuity: `comUnitary` really does succeed on the shape `toBaseCom` emits for a loop —
a `foldl` of `useq` over `cskip`. -/
theorem comUnitary_useq_chain {dim : Nat} (u₁ u₂ : BaseUCom dim) :
    comUnitary (Com.useq (Com.useq Com.cskip (Com.embedU u₁)) (Com.embedU u₂))
      = some (UCom.seq (UCom.seq BaseUCom.SKIP u₁) u₂) := rfl

/-- **Negative control: the bridge refuses a measurement.**  `comUnitary` is `none` on a term that
contains `Com.meas`, so it never treats a measured release as a unitary. Measured releases are
treated in `SignedRelease`. -/
theorem comUnitary_refuses_measurement {dim : Nat} (n : Nat) (a b : BaseCom dim)
    (u : BaseUCom dim) : comUnitary (Com.useq (Com.meas n a b) (Com.embedU u)) = none := rfl

#verify_clean c_eval_of_comUnitary
#verify_clean circ_channel_of_signedAction
#verify_clean circ_preparesMaskedState
#verify_clean comUnitary_useq_chain
#verify_clean comUnitary_refuses_measurement

end FormalRV.Shor.ProgramAdapters.SignedBasis
