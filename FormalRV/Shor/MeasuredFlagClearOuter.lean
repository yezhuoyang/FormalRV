/-
  FormalRV.Shor.MeasuredFlagClearOuter —
  ★★★★★★ **THE OFF-DIAGONAL, FAMILY-RESTRICTED ONE-BIT UNCOMPUTE — the shape the LAST residual
  of the measured Gidney modular adder actually needs.**

  ## §0 WHERE THIS SITS

  `GidneyModAddRegPhys` reduces the controlled measured modular adder's off-diagonal channel to
  TWO residual hypotheses.  One of them — the read-word `mzList` — is already DISCHARGED in that
  file (`modAdd_seam_S2_read_AND` shows each read bit is a plain AND of two LIVE wires, and
  `MeasuredANDWordPhys.measANDWordClearPhys_outer` realizes it), leaving
  `cGidneyModAddRegMeasuredPhysFlagOnly_outer` / `cGcStepPhysFlagOnly` with **exactly one**
  residual: the final flag `EGate.mz (adder_n_qubits (bits+1))`.

  That flag is NOT an AND of live wires — it holds the data-dependent underflow/carry bit — so the
  AND cascade cannot reach it.  The pattern that CAN is the one the Gidney2025 lane already uses
  for its own borrow flag:

      contigReduceGateCoh = reducePreGate ; measBitUncompute flagPos (borrowPhaseU … cmpBase cadBase …)

  i.e. an X-basis measurement whose diagonal fixup RECOMPUTES the flag predicate with a
  comparator (`borrowPhaseU = borrowCompare ; Z ; reverse borrowCompare`).  ⚠ Note what that
  means for the artifact: a bare `EGate.mz` on such a wire is NOT coherence-preserving; the
  coherent circuit needs the phase oracle, and the Gidney2025 lane pays for it with the
  `cmp`/`cad` scratch registers that `gidneyModAddRegMeasured` does not have.

  ## §1 THE MISSING RUNG

  Feeding a comparator phase oracle into the uncompute needs `hP` **only on the states actually
  consumed** — a comparator is diagonal only on scratch-clean inputs, never on all `f`.  The
  Gidney2025 lane has that restriction for the DIAGONAL (`ψψᴴ`) atom
  (`BorrowPhaseCircuit.measBitUncompute_perfect_restricted`).  The measured-adder skeletons are
  all phrased OFF-DIAGONALLY on `|f₁⟩⟨f₂|`, and no off-diagonal restricted atom existed.

  `measBitUncompute_outer_restricted` is that atom: two INDEPENDENT branches, `hP` demanded only
  at `update f₁ q true` and `update f₂ q true`.  It is the join of two things that were already
  in the tree but had never met — this file's `measBitUncompute_pure_step₂` sibling
  (`MeasuredWordUncomputeOuter`) and `BorrowPhaseCircuit.measBit_branch1_basis_restricted`.

  ⚠ This file supplies the ATOM only.  Instantiating it for `gidneyModAddRegMeasured` additionally
  requires a comparator phase oracle at that layout — which the artifact does not currently
  contain.  That is a statement about the circuit, not about the proof effort.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Shor.MeasuredWordUncomputeOuter
import FormalRV.Audit.Gidney2025.Modexp.Loop4Coh.BorrowPhaseCircuit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Shor.MeasuredFlagClearOuter

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.MeasuredANDUncompute
open FormalRV.Shor.MeasuredLookupUncompute
open FormalRV.Shor.MeasuredWordUncomputeOuter
open FormalRV.Audit.Gidney2025.BorrowPhaseCircuit (measBit_branch1_basis_restricted)
open Matrix

/-! ## §2 THE ATOM -/

/-- ★★★★★★ **OFF-DIAGONAL + FAMILY-RESTRICTED ONE-BIT UNCOMPUTE.**

`|f₁⟩⟨f₂| ↦ |f₁ with q cleared⟩⟨f₂ with q cleared|`, where

* each branch independently re-derives bit `q` as its own phase predicate (`hf₁`/`hf₂` — NO
  cross-branch agreement: `f₁ q` and `f₂ q` may differ), and
* the diagonal fixup `P` is required to act as `(-1)^φ` **only at the two states the channel
  actually consumes**, `update f₁ q true` and `update f₂ q true`.

That second point is what makes a COMPARATOR usable as the fixup: `borrowPhaseU`-style oracles
are diagonal only where their scratch is clean, so an `hP`-on-all-`f` atom cannot consume them. -/
theorem measBitUncompute_outer_restricted {dim : Nat} (q : Nat) (hq : q < dim)
    (P : BaseUCom dim) (φ : (Nat → Bool) → Bool)
    (hφ : ∀ f v, φ (update f q v) = φ f)
    (f₁ f₂ : Nat → Bool) (hf₁ : f₁ q = φ f₁) (hf₂ : f₂ q = φ f₂)
    (hP₁ : uc_eval P * f_to_vec dim (update f₁ q true)
            = (if φ (update f₁ q true) then (-1 : ℂ) else 1) • f_to_vec dim (update f₁ q true))
    (hP₂ : uc_eval P * f_to_vec dim (update f₂ q true)
            = (if φ (update f₂ q true) then (-1 : ℂ) else 1) • f_to_vec dim (update f₂ q true)) :
    c_eval (measBitUncompute dim q P) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (update f₁ q false) * (f_to_vec dim (update f₂ q false))ᴴ :=
  measBitUncompute_pure_step₂ q P (f_to_vec dim f₁) (f_to_vec dim f₂)
    (f_to_vec dim (update f₁ q false)) (f_to_vec dim (update f₂ q false))
    (measAND_branch0_basis q hq f₁)
    (measBit_branch1_basis_restricted q hq P φ hφ f₁ hf₁ hP₁)
    (measAND_branch0_basis q hq f₂)
    (measBit_branch1_basis_restricted q hq P φ hφ f₂ hf₂ hP₂)

/-! ## §3 CONTROLS -/

/-- **CONTROL (1) — THE RESTRICTED ATOM SUBSUMES THE UNRESTRICTED ONE.**  Supplying the global
`hP` at the two consumed points recovers `measBitUncompute_outer` exactly.  A mismatch between
which state each branch's fixup is evaluated at would break this. -/
theorem restricted_subsumes_unrestricted {dim : Nat} (q : Nat) (hq : q < dim)
    (P : BaseUCom dim) (φ : (Nat → Bool) → Bool)
    (hP : ∀ f, uc_eval P * f_to_vec dim f
            = (if φ f then (-1 : ℂ) else 1) • f_to_vec dim f)
    (hφ : ∀ f v, φ (update f q v) = φ f)
    (f₁ f₂ : Nat → Bool) (hf₁ : f₁ q = φ f₁) (hf₂ : f₂ q = φ f₂) :
    c_eval (measBitUncompute dim q P) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (update f₁ q false) * (f_to_vec dim (update f₂ q false))ᴴ :=
  measBitUncompute_outer_restricted q hq P φ hφ f₁ f₂ hf₁ hf₂
    (hP (update f₁ q true)) (hP (update f₂ q true))

/-- **CONTROL (2) — THE FIXUP IS LOAD-BEARING.**  With `P := I` (no phase fixup — the bare
`mz`-style release the artifact currently spells) the atom's `hP` obligations become
`f_to_vec … = (if φ … then -1 else 1) • f_to_vec …`, which FORCES `φ` to be false at both
consumed states.  So the atom cannot be applied to a bare release on a wire whose predicate ever
fires: a `1`-valued flag has no coherent bare clear.  Stated as the contrapositive at a concrete
point so it cannot be read as a generality claim. -/
theorem a_bare_release_forces_a_false_predicate {dim : Nat} (q : Nat)
    (φ : (Nat → Bool) → Bool) (f : Nat → Bool)
    (hnz : f_to_vec dim (update f q true) ≠ 0)
    (hP : uc_eval (BaseUCom.SKIP : BaseUCom dim) * f_to_vec dim (update f q true)
            = (if φ (update f q true) then (-1 : ℂ) else 1) • f_to_vec dim (update f q true))
    (hd : 0 < dim) :
    φ (update f q true) = false := by
  rw [uc_eval_SKIP_eq_one hd, Matrix.one_mul] at hP
  by_contra hcon
  rw [Bool.not_eq_false] at hcon
  rw [hcon, if_pos rfl, neg_one_smul] at hP
  -- `hP : v = -v`, so `(2:ℂ) • v = 0`; scale by `2⁻¹` to get `v = 0`, contradicting `hnz`.
  have h2 : (2 : ℂ) • f_to_vec dim (update f q true) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hP
  refine hnz ?_
  have h3 := congrArg (fun M => ((2 : ℂ)⁻¹) • M) h2
  simpa [smul_smul] using h3

end FormalRV.Shor.MeasuredFlagClearOuter
