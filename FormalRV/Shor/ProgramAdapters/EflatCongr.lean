/-
  FormalRV.Shor.ProgramAdapters.EflatCongr
  ════════════════════════════════════════
  ★★★★★ **SAME FLATTENED ATOM LIST ⟹ SAME BIT-VALUE DENOTATION.**

  ## The technique this packages

  A recurring situation: two `Circ` terms are STRUCTURALLY different — one is a gadget, the other the
  same gadget split across an `embed`, or reassociated, or with a call inlined — and one of them
  already carries certificates.  Transporting the certificates does not need a semantic argument; it
  needs only that the two flatten to the SAME atom list, which is a `rfl` on a closed term.

  That chain was written out by hand in `Gidney2025/Shipped.lean` to move `shipped_correct` onto the
  split keystone trio.  It is not a Gidney-2025 fact, so it is factored out here:

      denote env aenv c            -- the program's own semantics
        = denote env aenv (eraseH c)                 -- `denote_eraseH`: H is identity on bit values
        = EGate.applyNat (toEGate env aenv (eraseH c))   -- `denote_eq_toEGate_of_mzFragment`
        = eapply (eflat …)                               -- `applyNat_eq_eapply_eflat`

  and the same three steps run backwards on the other term.

  ## ⚠ ABSTRACTION BOUNDARY

  Everything here is about `Circ`, `eraseH`, `toEGate`, `eflat` and `Circ.denote`.  No paper, no
  layout, no wire condition, no density matrix.  Both papers' adapters can consume it unchanged.

  ## ⚠ SCOPE — what "same denotation" means here

  **BIT VALUES ONLY**, and that is a real restriction, not a formality:
  * `eraseH` deletes Hadamards.  The conclusion is therefore blind to every basis-changing gate — it
    is a statement about the measurement-free-in-superposition *bit-value* rail, not about the
    quantum channel.  Two circuits can agree here and differ as channels.
  * It says nothing about CLASSICAL SLOTS.  Two circuits with equal atom lists can still differ in
    which slot a `cif` reads — that is exactly the `Circ.toBaseCom` defect analysed in
    `CircBaseComFF`.  A caller who needs feed-forward faithfulness must argue it separately.
  * The `mzFragment` side conditions are decidable but NOT free: they reject `call`, `inv` and
    non-`Rz` `ctrl`, so a caller must inline first.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` each deliverable.
-/
import FormalRV.Shor.ProgramAdapters.EraseH
import FormalRV.Shor.ProgramAdapters.EGateFlatten
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.EflatCongr

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.ProgramAdapters.CircEGateBridge (mzFragment toEGate denote_eq_toEGate_of_mzFragment)
open FormalRV.Shor.ProgramAdapters.EGateFlatten (eflat eapply applyNat_eq_eapply_eflat)
open FormalRV.Shor.ProgramAdapters.EraseH (eraseH denote_eraseH)

set_option autoImplicit false

/-! ## §1. THE ONE-SIDED FORM — a circuit's denotation IS its flattening

Factored out on its own because most callers already have one side as an `eapply` on a named list
(the `decide`-certified atom list), and want only this direction. -/

/-- **★★★★ A CIRCUIT'S BIT-VALUE DENOTATION IS `eapply` OF ITS FLATTENING.**  The three-step chain,
    once, under the single decidable guard. -/
theorem denote_eq_eapply_eflat (env : VarEnv) (aenv : ArrEnv) (c : Circ)
    (h : mzFragment (eraseH c) = true) (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv c s).1 = eapply (eflat (toEGate env aenv (eraseH c))) s.1 := by
  rw [← denote_eraseH c env aenv s,
      denote_eq_toEGate_of_mzFragment (eraseH c) h env aenv s,
      applyNat_eq_eapply_eflat]

#verify_clean FormalRV.Shor.ProgramAdapters.EflatCongr.denote_eq_eapply_eflat

/-! ## §2. ★★★★★ THE CONGRUENCE — the reusable transport -/

/-- **★★★★★ SAME ATOM LIST ⟹ SAME BIT-VALUE DENOTATION.**

    The transport lemma.  Given two circuits that both inline into the measured fragment and whose
    flattenings are EQUAL — a `rfl` at closed parameters — every bit-value certificate about one
    holds of the other, with no semantic argument.

    ⇒ This is how a certificate proved about a reference gadget reaches the structurally-different
    gadget a frozen program actually invokes. -/
theorem denote_congr_of_eflat_eq (env : VarEnv) (aenv : ArrEnv) (c₁ c₂ : Circ)
    (h₁ : mzFragment (eraseH c₁) = true) (h₂ : mzFragment (eraseH c₂) = true)
    (heq : eflat (toEGate env aenv (eraseH c₁)) = eflat (toEGate env aenv (eraseH c₂)))
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv c₁ s).1 = (Circ.denote env aenv c₂ s).1 := by
  rw [denote_eq_eapply_eflat env aenv c₁ h₁ s, denote_eq_eapply_eflat env aenv c₂ h₂ s, heq]

#verify_clean FormalRV.Shor.ProgramAdapters.EflatCongr.denote_congr_of_eflat_eq

/-- ★★★★ …and the form a caller with a NAMED certified atom list actually wants: if `c₂`'s flattening
    is the list `L` that carries the certificates, then `c₁`'s denotation is `eapply L`. -/
theorem denote_eq_eapply_of_eflat_eq (env : VarEnv) (aenv : ArrEnv) (c : Circ)
    (L : List (FormalRV.Framework.Gate ⊕ Nat)) (h : mzFragment (eraseH c) = true)
    (heq : eflat (toEGate env aenv (eraseH c)) = L) (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv c s).1 = eapply L s.1 := by
  rw [denote_eq_eapply_eflat env aenv c h s, heq]

#verify_clean FormalRV.Shor.ProgramAdapters.EflatCongr.denote_eq_eapply_of_eflat_eq

/-! ## §3. ⚠ CONTROLS — the side conditions are not decoration -/

/-- ⚠★★★★ **THE FRAGMENT GUARD IS LOAD-BEARING.**  `mzFragment` REJECTS an un-inlined `Circ.call`,
    so a caller cannot skip the inlining step and apply §2 to a gadget-level term.  Without this the
    transport would appear to apply to programs whose atom list is not their behaviour. -/
theorem fragment_guard_rejects_call (name : String) (args : List GExpr) :
    mzFragment (eraseH (Circ.call name args MapExpr.idM)) = false := rfl

#verify_clean FormalRV.Shor.ProgramAdapters.EflatCongr.fragment_guard_rejects_call

/-- ⚠★★★★★ **AND THE CONCLUSION IS BIT-VALUES ONLY — `eraseH` DELETES HADAMARDS.**

    `eraseH (H q) = skip`, so §2 identifies a Hadamard with a no-op.  Two circuits can therefore have
    equal flattenings and be completely different quantum channels.  Stated so nobody reads
    `denote_congr_of_eflat_eq` as a semantic equivalence: it is one on the BIT-VALUE rail and on no
    other. -/
theorem eflat_congr_is_blind_to_H (q : GExpr) :
    eraseH (Circ.H q) = Circ.skip ∧ eraseH Circ.skip = Circ.skip :=
  ⟨rfl, rfl⟩

#verify_clean FormalRV.Shor.ProgramAdapters.EflatCongr.eflat_congr_is_blind_to_H

end FormalRV.Shor.ProgramAdapters.EflatCongr
