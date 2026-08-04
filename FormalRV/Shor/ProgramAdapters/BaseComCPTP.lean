/-
  FormalRV.Shor.ProgramAdapters.BaseComCPTP
  ═════════════════════════════════════════
  ★★★★★★ **EVERY WELL-FORMED `BaseCom` IS A QUANTUM CHANNEL.**

  `c_eval` is defined on ALL of `BaseCom`, including terms whose `embedU` is ill-typed or whose
  `meas` names a wire off the device.  On those it is still a function — just not a channel.  So
  "the program's density image is a channel" is a real obligation, and until now the repo had none:
  `c_eval` had **no** trace-preservation and **no** positivity theorem anywhere (grep
  `c_eval.*trace` / `c_eval.*PosSemidef` → 0 structural results).

  This module supplies both, once, by structural induction, for every `BaseCom` satisfying a single
  well-formedness predicate:

      ComOK C   ≜   every `embedU u` has `UCom.WellTyped dim u`,
                    every `meas n` has `n < dim`.

  ⇒ `c_eval C` is trace-preserving and positivity-preserving.  Nothing about what the program
  COMPUTES is claimed or required.

  ⚠⚠ **NOT "CPTP".**  COMPLETE positivity is proved NOWHERE in this repo — `Core/DensitySem.lean:23`
  says the `Superoperator` type deliberately does not enforce it, and a repo-wide grep for
  `CompletelyPositive` hits only Mathlib.  Say "positivity-preserving and trace-preserving"; do not
  upgrade positive to completely positive, which is what the term CPTP asserts.

  ## ⚠ ABSTRACTION BOUNDARY

  Only `BaseCom`, `c_eval`, `uc_eval` and `Matrix`.  No `Circ`, no lowering, no wires-of-a-gadget, no
  paper.  Both papers' columns, and any future one, consume it unchanged.

  ## ⚠ SCOPE

  * This is CPTP-ness, **not** correctness.  It says the image is a channel; it says nothing about
    which channel.
  * `ComOK` is a Prop-valued inductive, not a decidable `Bool`.  A caller must build it, and for a
    lowered `Circ` that means discharging the wire conditions — which is exactly where a layout
    hypothesis is spent, and it is not free.
  * Over `ℂ` the positivity statements need `open scoped ComplexOrder`; without it `PartialOrder ℂ`
    does not synthesise.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Core.DensitySem
import FormalRV.Core.UComUnitary
import Mathlib.LinearAlgebra.Matrix.PosDef
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.BaseComCPTP

open FormalRV.Framework
open FormalRV.Framework.BaseCom

set_option autoImplicit false

noncomputable section

open scoped ComplexOrder

/-! ## §1. THE PROJECTORS ARE SELF-ADJOINT

Needed by both halves.  The repo had this only as a `have` inside two unrelated proofs
(`DensityPtrace:274`, `UComUnitary:99`); it is named here so neither has to be re-derived. -/

/-- The computational-basis projectors are self-adjoint. -/
theorem proj_conjTranspose (q dim : Nat) (b : Bool) :
    (BaseUCom.proj q dim b).conjTranspose = BaseUCom.proj q dim b := by
  show (pad_u dim q (BaseUCom.bool_to_matrix b)).conjTranspose = _
  rw [pad_u_conjTranspose]
  congr 1
  cases b
  · show (proj0 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = proj0
    ext a c; fin_cases a <;> fin_cases c <;> simp [proj0, Matrix.conjTranspose_apply]
  · show (proj1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = proj1
    ext a c; fin_cases a <;> fin_cases c <;> simp [proj1, Matrix.conjTranspose_apply]

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComCPTP.proj_conjTranspose

/-! ## §2. WELL-FORMEDNESS -/

/-- **`ComOK C`** — every embedded unitary is well-typed and every measured wire is on the device.
    Exactly the two side conditions `c_eval` needs to be a channel, and nothing more. -/
inductive ComOK {dim : Nat} : BaseCom dim → Prop
  | cskip : ComOK Com.cskip
  | embedU {u : BaseUCom dim} (h : UCom.WellTyped dim u) : ComOK (Com.embedU u)
  | useq {c₁ c₂ : BaseCom dim} (h₁ : ComOK c₁) (h₂ : ComOK c₂) : ComOK (Com.useq c₁ c₂)
  | meas {n : Nat} {c₁ c₂ : BaseCom dim} (hn : n < dim) (h₁ : ComOK c₁) (h₂ : ComOK c₂) :
      ComOK (Com.meas n c₁ c₂)

/-! ## §3. ★★★★★★ TRACE PRESERVATION, FOR EVERY WELL-FORMED PROGRAM

The `meas` case is where `n < dim` is spent: `tr (P₁ρP₁) + tr (P₀ρP₀) = tr ((P₁ + P₀) ρ)` and the
projectors sum to `1` only on the device. -/

/-- **★★★★★★ EVERY WELL-FORMED `BaseCom` PRESERVES TRACE.**  Total probability is conserved by the
    whole program, measurements included — because `Com.meas` sums BOTH branches. -/
theorem c_eval_trace_preserving {dim : Nat} :
    ∀ {C : BaseCom dim}, ComOK C → ∀ ρ : DensityMat dim,
      Matrix.trace (c_eval C ρ) = Matrix.trace ρ := by
  intro C h
  induction h with
  | cskip => intro ρ; rfl
  | @embedU u hu =>
      intro ρ
      show Matrix.trace (uc_eval u * ρ * (uc_eval u).conjTranspose) = Matrix.trace ρ
      rw [Matrix.trace_mul_comm (uc_eval u * ρ) (uc_eval u).conjTranspose,
        ← Matrix.mul_assoc, uc_eval_unitary_of_wellTyped u hu, Matrix.one_mul]
  | @useq c₁ c₂ _ _ ih₁ ih₂ =>
      intro ρ
      show Matrix.trace (c_eval c₂ (c_eval c₁ ρ)) = Matrix.trace ρ
      rw [ih₂ (c_eval c₁ ρ), ih₁ ρ]
  | @meas n c₁ c₂ hn _ _ ih₁ ih₂ =>
      intro ρ
      show Matrix.trace (c_eval c₁ (BaseUCom.proj n dim true * ρ
              * (BaseUCom.proj n dim true).conjTranspose)
            + c_eval c₂ (BaseUCom.proj n dim false * ρ
              * (BaseUCom.proj n dim false).conjTranspose)) = Matrix.trace ρ
      rw [Matrix.trace_add, ih₁ _, ih₂ _]
      -- tr (P ρ Pᴴ) = tr (Pᴴ P ρ) = tr (P ρ), then P₁ + P₀ = 1
      have e : ∀ b : Bool, Matrix.trace (BaseUCom.proj n dim b * ρ
            * (BaseUCom.proj n dim b).conjTranspose)
          = Matrix.trace (BaseUCom.proj n dim b * ρ) := by
        intro b
        rw [Matrix.trace_mul_comm (BaseUCom.proj n dim b * ρ)
            (BaseUCom.proj n dim b).conjTranspose,
          ← Matrix.mul_assoc, proj_conjTranspose n dim b, BaseUCom.proj_mul_proj n dim b]
      rw [e true, e false, ← Matrix.trace_add, ← Matrix.add_mul,
        BaseUCom.proj_true_add_proj_false n dim hn, Matrix.one_mul]

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_trace_preserving

/-! ## §4. ★★★★★★ POSITIVITY, FOR EVERY WELL-FORMED PROGRAM

⚠ Note positivity does NOT need `n < dim` or well-typedness: `A ρ Aᴴ` is PSD for ANY `A`.  The two
halves are independent, and only trace preservation spends the device bound.  The predicate is shared
because a caller wants both. -/

/-- **★★★★★★ EVERY `BaseCom` PRESERVES POSITIVE-SEMIDEFINITENESS** — no side condition at all. -/
theorem c_eval_psd_preserving {dim : Nat} :
    ∀ (C : BaseCom dim) (ρ : DensityMat dim), ρ.PosSemidef → (c_eval C ρ).PosSemidef := by
  intro C
  induction C with
  | cskip => intro ρ hρ; exact hρ
  | embedU u =>
      intro ρ hρ
      show ((uc_eval u) * ρ * (uc_eval u).conjTranspose).PosSemidef
      simpa [Matrix.conjTranspose_conjTranspose] using
        hρ.conjTranspose_mul_mul_same (uc_eval u).conjTranspose
  | useq c₁ c₂ ih₁ ih₂ => intro ρ hρ; exact ih₂ _ (ih₁ ρ hρ)
  | meas n c₁ c₂ ih₁ ih₂ =>
      intro ρ hρ
      refine Matrix.PosSemidef.add (ih₁ _ ?_) (ih₂ _ ?_) <;>
        · simpa [Matrix.conjTranspose_conjTranspose] using
            hρ.conjTranspose_mul_mul_same (BaseUCom.proj n dim _).conjTranspose

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving

/-! ## §4b. `ComOK` COMPOSES OVER A `useq`-FOLD

Every loop lowering emits a `useq`-fold, so this is the form a caller needs.  Premise BOUNDED to the
indices the fold visits, for the same reason as `BaseComFold` §3/§4: cells are indexed by wires. -/

/-- **★★★★ A `useq`-FOLD OF WELL-FORMED CELLS IS WELL-FORMED.** -/
theorem comOK_foldl {dim : Nat} (cells : Nat → BaseCom dim) :
    ∀ (ks : List Nat) (c0 : BaseCom dim), ComOK c0 →
      (∀ k ∈ ks, ComOK (cells k)) →
      ComOK (ks.foldl (fun acc k => Com.useq acc (cells k)) c0) := by
  intro ks
  induction ks with
  | nil => intro c0 h0 _; exact h0
  | cons k ks ih =>
      intro c0 h0 h
      exact ih (Com.useq c0 (cells k)) (ComOK.useq h0 (h k (List.mem_cons_self ..)))
        (fun j hj => h j (List.mem_cons_of_mem k hj))

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComCPTP.comOK_foldl

/-- …and the `foldr` companion, which `forRangeH` emits (head-first association). -/
theorem comOK_foldr {dim : Nat} (cells : Nat → BaseCom dim) :
    ∀ (ks : List Nat), (∀ k ∈ ks, ComOK (cells k)) →
      ComOK (ks.foldr (fun k acc => Com.useq (cells k) acc) Com.cskip) := by
  intro ks
  induction ks with
  | nil => intro _; exact .cskip
  | cons k ks ih =>
      intro h
      exact ComOK.useq (h k (List.mem_cons_self ..))
        (ih (fun j hj => h j (List.mem_cons_of_mem k hj)))

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComCPTP.comOK_foldr

/-! ## §5. ⚠ CONTROLS — the well-formedness premise is load-bearing -/

/-- ⚠★★★★★ **THE DEVICE BOUND IS LOAD-BEARING FOR TRACE.**  At `dim = 1` measuring wire `1` — one
    past the device — the projectors do not sum to the identity: `proj 1 1 true + proj 1 1 false`
    is not `1`.  So `c_eval_trace_preserving`'s `n < dim` premise is not decoration, and a caller who
    drops it is not proving a channel property. -/
theorem meas_off_device_breaks_completeness :
    BaseUCom.proj 1 1 true + BaseUCom.proj 1 1 false ≠ (1 : Square 1) := by
  intro h
  have h0 : (BaseUCom.proj 1 1 true + BaseUCom.proj 1 1 false) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
      = (1 : Square 1) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ := by rw [h]
  simp [BaseUCom.proj, pad_u, Matrix.one_apply_eq] at h0

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComCPTP.meas_off_device_breaks_completeness

/-- ⚠★★★★ **AND POSITIVITY REALLY IS THE CHEAPER HALF** — `c_eval_psd_preserving` takes NO `ComOK`
    at all, which is why it is stated on a bare `C`.  Recorded so nobody adds a spurious hypothesis
    to it "for symmetry" with §3. -/
theorem psd_needs_no_wellformedness {dim : Nat} (C : BaseCom dim) (ρ : DensityMat dim)
    (hρ : ρ.PosSemidef) : (c_eval C ρ).PosSemidef :=
  c_eval_psd_preserving C ρ hρ

#verify_clean FormalRV.Shor.ProgramAdapters.BaseComCPTP.psd_needs_no_wellformedness

end

end FormalRV.Shor.ProgramAdapters.BaseComCPTP
