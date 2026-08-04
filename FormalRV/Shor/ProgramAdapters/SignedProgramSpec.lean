import FormalRV.Shor.ProgramAdapters.SignedCertInstances

/-!
# ★★★★★★ THE CONSOLIDATED SPECIFICATION — one structure, and producing it closes the circuit half

## Thinking the chain through before proving anything

Laid end to end, the circuit half is:

    maskedInit                                    -- uniform over (e, s)
      --[ the program, per outcome branch ]-->    -- a chain of GadgetCerts
      s • maskedFinal                             -- |ψ̃₁⟩, main.tex:478-484
      --[ regroup by measured value ]-->
      s • ∑_v ∑_{e ∈ R(v)} c • |enc e v⟩          -- |ψ₂⟩, main.tex:532-538

and walking it backwards, every step already exists EXCEPT one:

⚠ **THE GAP.**  `GadgetCert.Rel` is a RELATION — deliberately, so a gadget may under-specify — but
`preparesMaskedStateUpTo_of_branch` needs `hval` as an EQUATION `m.pm (enc e a) = enc e (…)`.  A
relation does not give an equation unless it is FUNCTIONAL on the accepted states.  Nothing in the
development bridged the two, so a chain of certificates could not actually be fed to the weld.

§1 is that bridge (`cert_pm_eq`), and it is three lines: `C.value` says `C.map.pm f` satisfies
`C.Rel`, so if `C.Rel` determines its second argument, `C.map.pm f` IS the determined value.

## The consolidation

`ProgramSpec` bundles every remaining obligation.  **Producing one closes the circuit half**, and
`programSpec_closes` is the proof of that.  Nothing else is outstanding on this path.

The fields are exactly four kinds:
* PARAMETERS — the operator, its branch amplitude, the encodings, the paper's `E W M V`;
* the paper's own SIDE CONDITIONS — `0 < M`, `W ≤ M` (the mask fits);
* MACHINERY, already proved elsewhere — `BranchAction` for the composite;
* the two INTERFACE conditions — the initial states are accepted (`hpre`), and the certificate's
  guarantee determines the masked sum (`hrel`).

There is no field for `hclean`: it is discharged inside `GadgetCert.phase`, which is why the
certificate had to carry it.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix

set_option autoImplicit false

/-! ## §1. ⚠ THE MISSING BRIDGE — a functional relation gives an equation -/

/-- **From `Rel` to an equation.**  `C.value` says the actual output satisfies the guarantee; if the
guarantee pins its second argument, the actual output IS that value.

Without this a chain of certificates could not be fed to `preparesMaskedStateUpTo_of_branch` at
all — the gap found by walking the chain backwards. -/
theorem cert_pm_eq (C : GadgetCert) (f : Nat → Bool) (hf : C.Pre f) (g₀ : Nat → Bool)
    (hfun : ∀ g, C.Rel f g → g = g₀) : C.map.pm f = g₀ :=
  hfun _ (C.value f hf)

/-- …and the phase half, restated at the same shape so the two are used together. -/
theorem cert_sg_false (C : GadgetCert) (f : Nat → Bool) (hf : C.Pre f) :
    C.map.sg f = false := C.phase f hf

/-! ## §2. THE CONSOLIDATED SPECIFICATION -/

/-- **★★★★★★ EVERYTHING THE CIRCUIT HALF STILL NEEDS, IN ONE PLACE.**

Producing a `ProgramSpec` closes the circuit half — see `programSpec_closes`. -/
structure ProgramSpec (dim : Nat) where
  /-- The program's operator on one measurement-outcome branch. -/
  A : Square dim
  /-- That branch's amplitude.  Branch-uniform, so never a relative phase. -/
  s : ℂ
  /-- The machine encoding: exponent, output register. -/
  enc : Nat → Nat → (Nat → Bool)
  /-- Number of exponents. -/
  E : Nat
  /-- Mask width. -/
  W : Nat
  /-- Output modulus (`N ≫ t`). -/
  M : Nat
  /-- The paper's `Ṽ`. -/
  V : Nat → Nat
  /-- The uniform amplitude of the initial state. -/
  amp : ℂ
  /-- Paper side condition: the modulus is positive. -/
  hM : 0 < M
  /-- Paper side condition: the mask fits (`main.tex:455`).  Also what `output_fibre_inj` needs. -/
  hWM : W ≤ M
  /-- ★ The program's certificate — a chain of gadget certificates. -/
  cert : GadgetCert
  /-- MACHINERY: the certificate's map is the operator's branch action. -/
  hbranch : BranchAction A s cert.map
  /-- INTERFACE: every initial state is accepted by the certificate. -/
  hpre : ∀ p ∈ Finset.range E ×ˢ Finset.range W, cert.Pre (enc p.1 p.2)
  /-- INTERFACE: the certificate's guarantee determines the masked sum. -/
  hrel : ∀ p ∈ Finset.range E ×ˢ Finset.range W, ∀ g,
    cert.Rel (enc p.1 p.2) g → g = enc p.1 ((p.2 + V p.1) % M)

/-! ## §3. ★★★★★★ PRODUCING ONE CLOSES THE CIRCUIT HALF -/

/-- **★★★★★★ THE CIRCUIT HALF, CLOSED, GIVEN A `ProgramSpec`.**

From the uniform initial state to the paper's `|ψ₂⟩` fibres: at every measured value `v` the
surviving exponents are exactly `R(v)`, all with the same coefficient.

`hclean` does not appear — it was discharged inside the certificate. -/
theorem programSpec_closes {dim : Nat} (P : ProgramSpec dim) :
    P.A * maskedInit dim P.enc P.E P.W P.amp
      = P.s • ∑ v ∈ Finset.range P.M,
          ∑ q ∈ consistentSet P.E P.W P.M P.V v, P.amp • f_to_vec dim (P.enc q v) := by
  refine branch_reaches_psi2 P.hbranch P.enc P.E P.W P.M P.V P.amp P.hM P.hWM ?_ ?_
  · intro p hp
    exact cert_pm_eq P.cert (P.enc p.1 p.2) (P.hpre p hp) _ (P.hrel p hp)
  · exact fun p hp => cert_sg_false P.cert (P.enc p.1 p.2) (P.hpre p hp)

/-! ## §4. NON-VACUITY — a `ProgramSpec` is producible

The degenerate instance: the identity certificate on a one-element index set, `V ≡ 0`.  Small, but it
proves the structure is inhabited, so §3 is not a statement about nothing. -/

/-- The identity certificate accepts everything and determines the identity, so it produces a
`ProgramSpec` at `V ≡ 0` and `W = M = 1`. -/
def trivialProgramSpec (dim : Nat) (enc : Nat → Nat → (Nat → Bool)) (E : Nat) (amp : ℂ) :
    ProgramSpec dim where
  A := 1
  s := 1
  enc := enc
  E := E
  W := 1
  M := 1
  V := fun _ => 0
  amp := amp
  hM := Nat.one_pos
  hWM := le_refl 1
  cert := GadgetCert.id
  hbranch := by
    intro f
    simp [GadgetCert.id, SMap.id, sgn]
  hpre := fun _ _ => trivial
  hrel := by
    intro p hp g hrel
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have hp2 : p.2 = 0 := Nat.lt_one_iff.mp hp.2
    show g = enc p.1 ((p.2 + 0) % 1)
    rw [show ((p.2 + 0) % 1) = 0 from by omega, ← hp2]
    exact hrel

/-- **★ THE `hrel` FIELD IS LOAD-BEARING** — a certificate whose guarantee does NOT determine the
output cannot produce a `ProgramSpec`, because §1's bridge fails.  Here the always-true relation
admits two different outputs, so no `F` is determined. -/
theorem hrel_must_determine (enc : Nat → Nat → (Nat → Bool)) (F : (Nat → Bool) → (Nat → Bool))
    (f : Nat → Bool) (g₁ g₂ : Nat → Bool) (hne : g₁ ≠ g₂) :
    ¬ (∀ g, (fun (_ : Nat → Bool) (_ : Nat → Bool) => True) f g → g = F f) := by
  intro h
  exact hne ((h g₁ trivial).trans (h g₂ trivial).symm)

#verify_clean cert_pm_eq
#verify_clean cert_sg_false
#verify_clean programSpec_closes
#verify_clean hrel_must_determine

end FormalRV.Shor.ProgramAdapters.SignedBasis
