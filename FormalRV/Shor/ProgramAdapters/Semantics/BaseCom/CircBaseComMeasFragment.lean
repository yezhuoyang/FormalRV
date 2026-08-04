/-
  FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment
  ═════════════════════════════════════════════════════
  ★★★★★ **THE MEASURED-FRAGMENT COLLAPSE — STEP 1: the unitary half, on the `BaseCom` side.**

  ## Why the existing collapse cannot reach the frozen program

  `CircBaseComGateFragment.straightLine_collapses` (`:708`) names a lowered `Circ`'s channel as
  `Com.embedU (Gate.toUCom dim (gateShift off g))`.  Its target is a `Gate`, and `Gate` is five
  constructors — `I | X | CX | CCX | seq` (`Core/Gate.lean:28-34`).  There is no `H` and no `Rz`, so
  the RIGHT-HAND SIDE cannot NAME the operator the frozen program emits.  That is a rail limitation,
  not a semantic gap: `toBaseCom (.H q)` is already a single `Com.embedU` (`GateLangLower.lean:73`).

  ⇒ Move the target from `Gate` to `BaseUCom` and the whole unitary fragment — `H`, `Rz`, both `ctrl`
  arms — collapses with no new mathematics.  That is §1–§2.

  ## …and why measurement needs a genuinely different target

  `Com.meas` is not unitary.  `c_eval (Com.meas n c₁ c₂) ρ = c_eval c₁ (P₁ρP₁†) + c_eval c₂ (P₀ρP₀†)`
  (`DensitySem.lean:40-43`), which annihilates the `n`-off-diagonal block, whereas `c_eval (embedU u)`
  is `ρ ↦ UρU†` — injective whenever `uc_eval u` is invertible (`uc_eval_unitary_of_wellTyped`).
  ⚠ §3 records this as the definitional UNFOLDING (`meas_c_eval_is_a_branch_sum`), not as an
  impossibility proof — no theorem here proves "no `embedU` can equal a `meas` channel".  The unfolding
  is what the normal form is designed against; so the next increment (the alternating normal form `AltNF`, right-nested
  *unitary block ; measurement with unitary branches ; …*) starts from a stated fact rather than a
  guess.

  ## Scope, stated exactly

  §1 defines `measFree` / `flattenU` and proves the collapse for the measurement-free fragment.
  §2 gives the decidable mirror.  §3 is the boundary + the non-vacuity controls.  This module does NOT
  yet handle `Com.meas`; that is the next step and it is named, not hidden.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Core.DensitySem
import FormalRV.Core.UnitarySem.SkipIdEquivalences
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_equiv c_useq_congr c_equiv_useq_embedU_embedU)
open FormalRV.Framework.BaseUCom (proj)

set_option autoImplicit false

/-! ## §1. THE MEASUREMENT-FREE FRAGMENT COLLAPSES TO ONE `BaseUCom` -/

/-- No `Com.meas` node anywhere in the command. -/
def measFree {dim : Nat} : BaseCom dim → Prop
  | Com.cskip => True
  | Com.embedU _ => True
  | Com.useq a b => measFree a ∧ measFree b
  | Com.meas _ _ _ => False

/-- **The TOTAL flattener.**  On a measurement-free command it names the single unitary the command
    implements; on a `Com.meas` it returns a placeholder, which is exactly why §1's theorem carries
    `measFree` as a hypothesis (§3 shows what the unguarded statement would assert). -/
def flattenU {dim : Nat} : BaseCom dim → BaseUCom dim
  | Com.cskip => BaseUCom.ID 0
  | Com.embedU u => u
  | Com.useq a b => UCom.seq (flattenU a) (flattenU b)
  | Com.meas _ _ _ => BaseUCom.ID 0

/-- **★★★★★ THE COLLAPSE.**  Every measurement-free `BaseCom` is `c_equiv` to a SINGLE embedded
    unitary — and the target is `BaseUCom`, so `H`, `Rz` and both `ctrl` lowering arms are covered,
    which `Gate` could not express.

    Induction on the command: `cskip` is the identity by `uc_eval_ID_eq_one`, `embedU` is `rfl`, and
    `useq` is the congruence `c_useq_congr` followed by the merge identity
    `c_equiv_useq_embedU_embedU` (`DensitySem.lean:170`). -/
theorem measFree_collapses {dim : Nat} (hd : 0 < dim) :
    ∀ c : BaseCom dim, measFree c → c_equiv c (Com.embedU (flattenU c)) := by
  intro c
  induction c with
  | cskip =>
      intro _
      funext ρ
      show ρ = uc_eval (BaseUCom.ID 0 : BaseUCom dim) * ρ
        * (uc_eval (BaseUCom.ID 0 : BaseUCom dim)).conjTranspose
      rw [uc_eval_ID_eq_one hd]
      simp
  | embedU u => intro _; rfl
  | useq a b iha ihb =>
      intro h
      exact (c_useq_congr a (Com.embedU (flattenU a)) b (Com.embedU (flattenU b))
        (iha h.1) (ihb h.2)).trans (c_equiv_useq_embedU_embedU _ _)
  | meas n c₁ c₂ _ _ =>
      intro h
      exact absurd h (by simp [measFree])

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment.measFree_collapses

/-! ## §2. THE DECIDABLE MIRROR — so callers can DISCHARGE `measFree`, not just assume it -/

/-- Boolean mirror of `measFree`. -/
def measFreeB {dim : Nat} : BaseCom dim → Bool
  | Com.cskip => true
  | Com.embedU _ => true
  | Com.useq a b => measFreeB a && measFreeB b
  | Com.meas _ _ _ => false

/-- **`measFreeB` is SOUND for `measFree`.**  A caller checks the Boolean and gets the `Prop`, so
    §1 can be applied without hand-proving the predicate at every site. -/
theorem measFree_of_measFreeB {dim : Nat} :
    ∀ c : BaseCom dim, measFreeB c = true → measFree c := by
  intro c
  induction c with
  | cskip => intro _; trivial
  | embedU u => intro _; trivial
  | useq a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true_iff.mp h
      exact ⟨iha h'.1, ihb h'.2⟩
  | meas n c₁ c₂ _ _ => intro h; simp [measFreeB] at h

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment.measFree_of_measFreeB

/-- **★★★★ THE USABLE FORM.**  Boolean side condition in, named unitary out. -/
theorem collapses_of_measFreeB {dim : Nat} (hd : 0 < dim) (c : BaseCom dim)
    (h : measFreeB c = true) : c_equiv c (Com.embedU (flattenU c)) :=
  measFree_collapses hd c (measFree_of_measFreeB c h)

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment.collapses_of_measFreeB

/-! ## §3. THE BOUNDARY, AND THE CONTROLS

§3a records exactly what the unguarded statement would assert, so `measFree` is visibly load-bearing.
§3b confirms the fragment is a proper subset. §3c states the structural reason no `embedU` target can
ever cover measurement — the fact the NEXT increment (`AltNF`) has to start from. -/

/-- ⚠★★★ **WHAT THE STATEMENT WOULD SAY WITHOUT `measFree`.**  `flattenU` sends every `Com.meas` to
    `ID 0`, so dropping the hypothesis would assert that measurement is the identity channel.

    ⚠ ATTRIBUTABILITY, STATED HONESTLY: this is a `rfl` restatement of `flattenU`'s own defining
    equation.  It documents what the unguarded claim would be; it does NOT refute that claim, and it
    would still elaborate if `measFree` were weakened to accept `Com.meas`.  The load-bearing control
    is `flattenU_forgets_every_measurement` below. -/
theorem without_measFree_the_target_is_the_identity {dim : Nat} (n : Nat) (c₁ c₂ : BaseCom dim) :
    Com.embedU (flattenU (Com.meas n c₁ c₂)) = Com.embedU (BaseUCom.ID 0 : BaseUCom dim) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment.without_measFree_the_target_is_the_identity

/-- ⚠★★★★★ **THE ATTRIBUTABLE CONTROL: `flattenU` FORGETS EVERY MEASUREMENT.**

Any two measurements — different wires, different branches — get the SAME target.  So if `measFree`
were dropped, §1 would force all measurement channels to be equal to each other, and in particular a
`meas` that flips its true-branch would have to equal one that does nothing.

Unlike the restatement above, this one has content: it exhibits the information `flattenU` destroys,
which is exactly why the hypothesis cannot be weakened. -/
theorem flattenU_forgets_every_measurement {dim : Nat} (n m : Nat) (a b c d : BaseCom dim) :
    flattenU (Com.meas n a b) = flattenU (Com.meas m c d) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment.flattenU_forgets_every_measurement

/-- ⚠★★★ **THE FRAGMENT IS PROPER** — `Com.meas` is outside it, so §1 is not vacuously about
    everything. -/
theorem meas_is_outside_the_fragment {dim : Nat} (n : Nat) (c₁ c₂ : BaseCom dim) :
    ¬ measFree (Com.meas n c₁ c₂) := by simp [measFree]

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment.meas_is_outside_the_fragment

/-- ⚠★★★ …and `measFreeB` agrees, so the decidable gate really does exclude it. -/
theorem measFreeB_rejects_meas {dim : Nat} (n : Nat) (c₁ c₂ : BaseCom dim) :
    measFreeB (Com.meas n c₁ c₂) = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment.measFreeB_rejects_meas

/-- ★★★★ **THE STRUCTURAL REASON MEASUREMENT NEEDS A DIFFERENT TARGET.**  `c_eval` of a measurement is
    a SUM of two conjugated branches (`DensitySem.lean:40-43`), whereas `c_eval` of an `embedU` is a
    single conjugation.  Stated as the definitional unfolding, so the next increment's normal form
    (`AltNF`: right-nested *unitary ; meas-with-unitary-branches ; …*) is designed against a fact.

    ⇒ This is why extending §1 to the measured fragment is a NEW normal-form theorem and not a bigger
    `flattenU`. -/
theorem meas_c_eval_is_a_branch_sum {dim : Nat} (n : Nat) (c₁ c₂ : BaseCom dim)
    (ρ : DensityMat dim) :
    c_eval (Com.meas n c₁ c₂) ρ
      = c_eval c₁ (proj n dim true * ρ * (proj n dim true).conjTranspose)
        + c_eval c₂ (proj n dim false * ρ * (proj n dim false).conjTranspose) := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment.meas_c_eval_is_a_branch_sum

end FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment
