/-
  FormalRV.PPM.Proofs.JunkChannel
  ───────────────────────────────
  **THE JUNK CHANNEL, EXHIBITED — not postulated.**

  `CompilerCorrect.ppmSpecSat_of_resourceLocal` reduces a `.qppm` obligation to a per-gadget
  question: *exhibit a channel `J`, touching only the resource wires, with
  `compiled = J ∘ source`*.  Its header calls that "genuinely leaf-local — the shape §6 wanted, but
  reachable".  Nothing had ever exhibited one.  This file does, for the shape every rotation gadget
  produces.

  ## WHAT THE JUNK ACTUALLY IS — READ OFF THE COMPUTATION, NOT GUESSED

  `QuarterRotLift.quarterRot_density` computes a quarter-rotation's output exactly:

      ½·(Sψ ⊗ |+⟩)(⋯)ᴴ  +  ½·(Sψ ⊗ |−⟩)(⋯)ᴴ

  and `plus_minus_resolve` says `|+⟩⟨+| + |−⟩⟨−| = 1`.  So the ancilla ends MAXIMALLY MIXED and
  independent of `ψ`.  The channel that does that to a wire which started in `|0⟩` is the average
  over `X` on that wire — **`mixOn`** below.  It is a two-Kraus channel, not an abstraction.

  ## ★★★★ WHY `ResourceLocal` IS THE RIGHT INTERFACE AND A TENSOR SPLIT IS NOT

  `CompilerCorrect`'s own note: `toCircFresh` allocates by INDEX, not by a tensor decomposition, so
  there is no data⊗resource factorisation of the index space to appeal to.  `ResourceLocal` asks
  only that `J` COMMUTE with the band projector, which a per-wire Kraus channel satisfies for every
  band that misses its wire — and that is checkable, per gadget, with `pad_u_disjoint_comm`.
-/
import FormalRV.PPM.Proofs.MeasBridge
import FormalRV.QParamSpecPPM.CompilerCorrect
import FormalRV.Shor.ShiftBaseCom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.JunkChannel

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix
open FormalRV.PPM.Proofs.MeasBridge
open FormalRV.QParamSpecPPM.CompilerCorrect

/-! ## §1 THE CHANNEL -/

/-- ★★★ **"FORGET WIRE `A`" — the average over `X_A`.**  On a state whose `A` is `|0⟩` it returns
`A` maximally mixed and leaves every other wire alone. -/
noncomputable def mixOn (dim A : Nat) (σ : DensityMat dim) : DensityMat dim :=
  (1 / 2 : ℂ) • (σ + pad_u dim A σx * σ * pad_u dim A σx)

/-! ## §2 ★★★★★★ **IT IS RESOURCE-LOCAL** -/

/-- ★★★★★★ **`mixOn A` COMMUTES WITH ANY OPERATOR OFF WIRE `A`.**

This is `ResourceLocal P (mixOn dim A)` — the hypothesis
`CompilerCorrect.ppmSpecSat_of_resourceLocal` consumes, discharged rather than assumed.

★ THE PROOF IS THE TWO COMMUTATIONS AND LINEARITY, nothing else: `J` is a sum of two conjugations,
and conjugation by `P` passes through each because `P` and `X_A` act on disjoint wires. -/
theorem resourceLocal_mixOn (dim A : Nat) (P : Square dim)
    (hP : P * pad_u dim A σx = pad_u dim A σx * P)
    (hPh : P.conjTranspose * pad_u dim A σx = pad_u dim A σx * P.conjTranspose) :
    ResourceLocal P (mixOn dim A) := by
  intro σ
  show P * ((1 / 2 : ℂ) • (σ + _)) * P.conjTranspose
      = (1 / 2 : ℂ) • (P * σ * P.conjTranspose + _)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  congr 1
  congr 1
  -- the junk term: push `P` through `X_A` on the left and `Pᴴ` through it on the right
  calc P * (pad_u dim A σx * σ * pad_u dim A σx) * P.conjTranspose
      = (P * pad_u dim A σx) * σ * (pad_u dim A σx * P.conjTranspose) := by
        simp only [Matrix.mul_assoc]
    _ = (pad_u dim A σx * P) * σ * (P.conjTranspose * pad_u dim A σx) := by
        rw [hP, ← hPh]
    _ = pad_u dim A σx * (P * σ * P.conjTranspose) * pad_u dim A σx := by
        simp only [Matrix.mul_assoc]

/-- ★★★ **THE INSTANCE THAT MATTERS: a computational-basis projector off wire `A`.**  A data band's
projector is a product of these, so this is what a per-gadget discharge cites. -/
theorem resourceLocal_mixOn_proj (dim A W : Nat) (hA : A < dim) (hW : W < dim) (hAW : A ≠ W)
    (b : Bool) : ResourceLocal (BaseUCom.proj W dim b) (mixOn dim A) := by
  have hc : BaseUCom.proj W dim b * pad_u dim A σx = pad_u dim A σx * BaseUCom.proj W dim b := by
    show pad_u dim W (BaseUCom.bool_to_matrix b) * _ = _
    exact pad_u_disjoint_comm dim W A _ σx hW hA (Ne.symm hAW)
  have hph : (BaseUCom.proj W dim b).conjTranspose = BaseUCom.proj W dim b := by
    have hp : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.conjTranspose = M →
        (pad_u dim W M).conjTranspose = pad_u dim W M := by
      intro M hM; rw [pad_u_conjTranspose, hM]
    cases b
    · exact hp _ (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [proj0, Matrix.conjTranspose_apply])
    · exact hp _ (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [proj1, Matrix.conjTranspose_apply])
  exact resourceLocal_mixOn dim A _ hc (by rw [hph]; exact hc)

/-! ## §3 ⚠⚠ THE ANTI-VACUITY — `mixOn` IS NOT THE IDENTITY

Without this, §2 reads as "the junk never does anything", and a `ResourceLocal` obligation
satisfied by `J = id` would prove nothing about a gadget that really does leave its ancilla mixed.

★ A CONCRETE WITNESS BEATS A GENERAL ARGUMENT HERE.  At `dim = 1` the channel takes `|0⟩⟨0|` to
`½·1` — entry `(0,0)` moves from `1` to `½` — which is exactly the "ancilla ends maximally mixed"
behaviour `quarterRot_density` exhibits, at the smallest size that can show it. -/

theorem mixOn_is_not_identity :
    mixOn 1 0 (BaseUCom.proj 0 1 false) ≠ BaseUCom.proj 0 1 false := by
  intro h
  have h00 := congrArg (fun M => M ⟨0, by norm_num⟩ ⟨0, by norm_num⟩) h
  simp [mixOn, BaseUCom.proj, FormalRV.Shor.ShiftBaseCom.pad_u_apply (by norm_num : (0:Nat) < 1),
        FormalRV.Shor.ShiftBaseCom.bitAt, σx, proj0, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.add_apply] at h00

#print axioms resourceLocal_mixOn
#print axioms resourceLocal_mixOn_proj
#print axioms mixOn_is_not_identity

end FormalRV.PPM.Proofs.JunkChannel
