import FormalRV.Shor.ProgramAdapters.SignedSpecChain

/-!
# ★★★★★★ THE CHAIN REACHES THE END-TO-END CLAIM — on a circuit proved to be the frozen program's

## What was still missing

`SignedProgramSpec.programSpec_closes` derives the paper's `|ψ₂⟩` fibres from a `ProgramSpec`.  But
`ProgramSpec` is built on `GadgetCert`, which has **no circuit**: its `A : Square dim` is an arbitrary
matrix and `hbranch : BranchAction A s cert.map` relates it to an arbitrary map.  So the end-to-end
theorem was true of an operator that nothing tied to `envD`.

`CircuitProgramSpec` replaces the arbitrary operator with a `CertChain`-certified `CircuitCert`.  The
operator is then not a parameter at all — it is EXTRACTED from the chain's lowering — and the
conclusion carries the frozen-body guarantee alongside the state equation.

## The composite statement

`circuitProgramSpec_closes` gives, in one theorem:

    FrozenComposite cert.body                               -- every leaf is an `envD` gadget body
  ∧ ∃ u, LowersToUnitary [] dim cert.body cert.env 0 u      -- and that circuit lowers to `u`
       ∧ uc_eval u * maskedInit … = 1 • ∑_v ∑_{e ∈ R(v)} …  -- and `u` prepares the paper's |ψ₂⟩

There is no `A` to choose.  That is the difference: under `ProgramSpec` one supplied an operator and
asserted it matched; here the operator is produced by the circuit.

## ⚠ WHAT THIS STILL DOES NOT CLAIM — the honest residue

1. **The ORDER of the leaves is unpinned.**  `FrozenComposite` says every leaf is some frozen gadget;
   it does not say they are `approx_modexp`'s gadgets in `approx_modexp`'s order.  Pinning that means
   exhibiting `gApproxModexp`'s own body as the chain's body, which is not done here.
2. **No chain over the real program exists yet.**  `CertChain` is inhabited only by a SINGLE-ATOM
   witness (`SignedSpecChain.cxCascadeAtom_chains`) — ⚠ an earlier draft of this line claimed a
   "two-gadget instance"; there is none, and no `CertChain.step` has been applied to real gadgets.
   The frozen program's chain needs all 41, and 29 of them are measured, for which `RealizedBy` has no
   constructor at all.  So this module supplies the ROUTE, and the route is currently walked one step.
3. `s = 1` because `RealizedBy` is unitary-only.  A measured chain will carry a branch amplitude, and
   `BranchAction`'s `s` is already there to receive it.

Stating these is the point: the theorem below is exactly as strong as its hypotheses, and its
hypotheses are not yet met by the frozen program.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open Matrix

set_option autoImplicit false

/-! ## §1. THE BRIDGE — already proved, REUSED

⚠ `branchAction_of_signed` (`SignedBranch.lean:73`) already says `SignedBy u m → BranchAction
(uc_eval u) 1 m`.  I wrote a second copy of it here before grepping for the STATEMENT SHAPE rather
than the name; it is deleted and the existing lemma is used below.

The measured extension of this rail also already exists and is NOT rebuilt here:
`branchAction_release` (`SignedReleaseLoop.lean:61`) gives `BranchAction (releaseOp dim j b) relAmp
(releaseMap j b)`, and `branchAction_comp` (`SignedBranch.lean:97`) composes at the branch level.  See
§4 for what is still missing before those can enter a `CertChain`. -/

/-! ## §2. THE PROGRAM SPECIFICATION, WITH THE CIRCUIT MANDATORY -/

/-- **★★★★★★ AN END-TO-END SPECIFICATION WHOSE OPERATOR IS THE CIRCUIT'S.**

Compare `ProgramSpec`, which takes `A : Square dim` as a FIELD and merely asserts a relationship to a
map.  Here there is no operator field: the chain determines it. -/
structure CircuitProgramSpec (dim : Nat) where
  /-- ★ The certified composite — circuit and all. -/
  cert : CircuitCert dim
  /-- ★ …and the proof it was built from frozen, non-inert atoms. -/
  chained : CertChain dim cert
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
  /-- Paper side condition: the mask fits (`main.tex:455`). -/
  hWM : W ≤ M
  /-- INTERFACE: every initial state is accepted. -/
  hpre : ∀ p ∈ Finset.range E ×ˢ Finset.range W, cert.Pre (enc p.1 p.2)
  /-- INTERFACE: the guarantee determines the masked sum. -/
  hrel : ∀ p ∈ Finset.range E ×ˢ Finset.range W, ∀ g,
    cert.Rel (enc p.1 p.2) g → g = enc p.1 ((p.2 + V p.1) % M)

/-! ## §3. ★★★★★★ THE END-TO-END THEOREM, ON THE FROZEN CIRCUIT -/

/-- **★★★★★★ THE CHAIN CLOSES THE CIRCUIT HALF — and the operator is the circuit's own.**

Three things at once: the body is built from frozen gadget bodies, it lowers to a unitary, and that
unitary carries the uniform initial state to the paper's `|ψ₂⟩` fibres.

`hclean` does not appear — it was discharged inside each certificate's `phase`, which is why the
certificate had to carry it. -/
theorem circuitProgramSpec_closes {dim : Nat} (P : CircuitProgramSpec dim) :
    FrozenComposite P.cert.body
      ∧ ∃ u : BaseUCom dim,
          LowersToUnitary [] dim P.cert.body P.cert.env 0 u
            ∧ uc_eval u * maskedInit dim P.enc P.E P.W P.amp
                = (1 : ℂ) • ∑ v ∈ Finset.range P.M,
                    ∑ q ∈ consistentSet P.E P.W P.M P.V v, P.amp • f_to_vec dim (P.enc q v) := by
  obtain ⟨u, hlow, hsb⟩ := realizedBy_signedGadget P.cert.realizes
  refine ⟨certChain_body_is_frozen P.chained, u, hlow, ?_⟩
  exact programSpec_closes
    { A := uc_eval u
      s := 1
      enc := P.enc
      E := P.E
      W := P.W
      M := P.M
      V := P.V
      amp := P.amp
      hM := P.hM
      hWM := P.hWM
      cert := P.cert.toGadgetCert
      hbranch := branchAction_of_signed hsb
      hpre := P.hpre
      hrel := P.hrel }

/-- **★ THE OPERATOR IS NOT A PARAMETER** — it is the lowering of `cert.body`, so it cannot be chosen
to make the conclusion true.  This is the structural difference from `ProgramSpec`, stated as a
theorem rather than left to the reader. -/
theorem circuitProgramSpec_operator_comes_from_the_body {dim : Nat} (P : CircuitProgramSpec dim) :
    ∃ u : BaseUCom dim, (P.cert.body.toBaseCom [] dim P.cert.env 0).bind comUnitary = some u := by
  obtain ⟨u, hlow, _⟩ := realizedBy_signedGadget P.cert.realizes
  exact ⟨u, hlow⟩

/-- …and the chain's anti-vacuity guards transfer: the accepted set is non-empty and the guarantee
determines its output, so `circuitProgramSpec_closes` is not a statement about nothing. -/
theorem circuitProgramSpec_is_not_vacuous {dim : Nat} (P : CircuitProgramSpec dim) :
    (∃ f, P.cert.Pre f)
      ∧ (∀ f g g', P.cert.Pre f → P.cert.Rel f g → P.cert.Rel f g' → g = g') :=
  ⟨certChain_pre_inhabited P.chained, certChain_rel_determines P.chained⟩

/-! ## §4. ⚠ THE HYPOTHESES ARE NOT YET MET BY THE FROZEN PROGRAM

Recorded as theorems so the gap cannot be misread as closed. -/

/-- **⚠★★★★★ NO MEASURED GADGET CAN ENTER A CHAIN TODAY.**

`RealizedBy` has exactly two constructors and neither admits a measured body, so the 29 measured
gadgets cannot appear in any `CertChain`.  Since `approx_modexp` contains measured gadgets, no chain
over the real program exists yet — `circuitProgramSpec_closes` supplies the route, not the result.

This is proved by case analysis on the inductive: any `RealizedBy` is a `SignedGadget`, which requires
a lowering to a UNITARY, and `comUnitary` is `none` on `Com.meas`. -/
theorem realizedBy_requires_a_unitary_lowering {dim : Nat} {env : VarEnv} {body : Circ} {m : SMap}
    (h : RealizedBy dim env body m) :
    ∃ u : BaseUCom dim, (body.toBaseCom [] dim env 0).bind comUnitary = some u := by
  obtain ⟨u, hlow, _⟩ := realizedBy_signedGadget h
  exact ⟨u, hlow⟩

/-- **★ AND `comUnitary` REALLY REFUSES A MEASUREMENT** — the leaf fact behind the exclusion, so the
claim rests on the definition rather than on an appeal to it. -/
theorem comUnitary_rejects_meas {dim : Nat} (a : Nat) (c₁ c₂ : BaseCom dim) :
    comUnitary (Com.meas a c₁ c₂) = none := rfl

#verify_clean circuitProgramSpec_closes
#verify_clean circuitProgramSpec_operator_comes_from_the_body
#verify_clean circuitProgramSpec_is_not_vacuous
#verify_clean realizedBy_requires_a_unitary_lowering
#verify_clean comUnitary_rejects_meas

end FormalRV.Shor.ProgramAdapters.SignedBasis
