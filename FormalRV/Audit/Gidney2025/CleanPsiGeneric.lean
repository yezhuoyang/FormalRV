/-
  FormalRV.Audit.Gidney2025.CleanPsiGeneric — **PHASE A OF THE REFACTOR: DECOUPLING THE CLEAN
  END-TO-END CHAIN FROM ITS `RealModexp` ORACLE.**

  ## Why this file exists

  The project's design separates SPEC, PROGRAM and PROOF, with the program a fixed parametric AST
  (`Circ`, `Gidney2025Direct.envD`).  The Clean/REBUILD-SHOR chain
  (`Capstone/CleanEndToEndFinal.ourEH_end_to_end_clean_final`) already proves the end-to-end
  τ-success-mass bound plus the RSA factoring identity — but against a DIFFERENT circuit: the
  `Gate`-level `RealModexp` oracle `CleanUpperChain.ourSelectEHModexpFullRevFoldOf`.

  ★ The good news, established by reading it: **the chain is already generic in the output state.**
  `CleanPeakLaw.ourEH_end_to_end_clean_via_pin_hev_of_marginalIdentity` (`CleanPeakLaw.lean:324`)
  binds

      psiOut : Nat → Nat → Nat → (Nat → Bool)

  as a VARIABLE, and `hphi` (`:339`), `hid` (`:342`), `hnorm` (`:343`) are already stated on it.

  ## ⚠ THE COUPLING THIS FILE REMOVES

  Counted directly in the source, the oracle occurs 7 times across the statement's 24 hypotheses,
  in exactly SIX of them:

    | hypothesis | line    | shape of the oracle occurrence                                  |
    |------------|---------|-----------------------------------------------------------------|
    | `hbwt`     | 351-352 | `Gate.WellTyped dim (perPrimeBodyFullRevFold …)`                  |
    | `hbe`      | 357-358 | `∀ k, Avoids (eBase + k) (perPrimeBodyFullRevFold …)`             |
    | `hbs`      | 363-364 | `∀ k, Avoids (scratch + k) (perPrimeBodyFullRevFold …)`           |
    | `hpsiOut`  | 369-376 | `psiOut x y s = Gate.applyNat (…FullRevFoldOf …) (seedIn …)`      |
    | `hQpsi`    | 387-395 | `(Gate.applyNat (…FullRevFoldOf …) (seedIn …)) (accBase4 + i) = …` |
    | `hExpAgree`| 404,411 | `(fun x y s => Gate.applyNat (…FullRevFoldOf …) (seedIn …))`       |

  ★ The last two are NOT real couplings.  In both, the oracle appears only inside the composite
  `fun x y s => Gate.applyNat O (seedIn (x + 2 ^ nx * y) s)` — and `hpsiOut` says that composite IS
  `psiOut`.  §1's `psiFun_eq_oracle_comp` is that statement as a `funext` equation, so a single
  rewrite discharges the oracle from `hQpsi` and `hExpAgree` together.  §2 spells out the `hQpsi`
  case in the exact binder shape the chain demands, in both directions, so the restatement is an
  INTERCHANGE and not a weakening.

  ⇒ After §1-§2 the irreducible oracle surface is `hbwt`/`hbe`/`hbs`/`hpsiOut`: three properties of
  a `Gate`, plus the definition that produced `psiOut`.  §3 records why those four cannot simply be
  instantiated at the frozen parametric program, which is what forces Phase B to introduce a
  channel-level interface rather than reuse this one.

  ⚠ NOT claimed here: that the frozen program satisfies anything, or that any gap is closed.  §1-§2
  are transport lemmas about an ARBITRARY `Gate`; they remove a coupling.  §3 is a statement about
  the fragment boundary, with its witness cited to a machine-checked theorem elsewhere.
-/
import FormalRV.Audit.Gidney2025.Capstone.CleanPeakLaw
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.CleanPsiGeneric

open FormalRV.Framework FormalRV.BQAlgo

/-! ## §1. THE DECOUPLER

One `funext` equation.  Everything the Clean chain states about the oracle-composed lambda is
thereby a statement about `psiOut`. -/

/-- ★★★★★★ **THE ORACLE-COMPOSED LAMBDA *IS* `psiOut`.**

    `hpsi` is verbatim the chain's own `hpsiOut` (`CleanPeakLaw.lean:369`), pointwise.  Reading it
    as a function equation is what lets `hQpsi` (`:387`) and `hExpAgree` (`:404`, `:411`) — whose
    only oracle occurrences are inside exactly this lambda — be restated on `psiOut`.

    Generic in the gate `O`: no `RealModexp` object appears in the statement. -/
theorem psiFun_eq_oracle_comp
    (nx : Nat) (O : Gate)
    (seedIn : Nat → Nat → (Nat → Bool))
    (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (hpsi : ∀ x y s, psiOut x y s = Gate.applyNat O (seedIn (x + 2 ^ nx * y) s)) :
    (fun x y s => Gate.applyNat O (seedIn (x + 2 ^ nx * y) s)) = psiOut := by
  funext x y s
  exact (hpsi x y s).symm

/-- ⚠ **REFUTING CONTROL for §1: `hpsi` is load-bearing.**

    Drop the hypothesis and the conclusion is FALSE — here at `O = Gate.I` with an all-`false` seed
    against an all-`true` `psiOut`.  So `psiFun_eq_oracle_comp` is not a tautology about the shape
    of the lambda; it genuinely consumes `hpsiOut`. -/
theorem oracle_comp_can_differ_from_psi :
    ∃ (nx : Nat) (O : Gate) (seedIn : Nat → Nat → (Nat → Bool))
      (psiOut : Nat → Nat → Nat → (Nat → Bool)),
      (fun x y s => Gate.applyNat O (seedIn (x + 2 ^ nx * y) s)) ≠ psiOut := by
  refine ⟨0, Gate.I, fun _ _ _ => false, fun _ _ _ _ => true, ?_⟩
  intro h
  have h0 := congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 0
  simp at h0

/-! ## §2. `hQpsi`, IN THE CHAIN'S OWN BINDER SHAPE

The accumulator-readout obligation.  Binders match `CleanPeakLaw.lean:387` exactly — all four
guards `x < 2 ^ nx`, `y < 2 ^ ny`, `s < W`, `i < nn + 1` — so these are drop-in. -/

/-- ★★★★★ **THE READOUT OBLIGATION IS ORACLE-AGNOSTIC.**  State it on `psiOut`, get the gate form
    the Clean chain currently demands.

    ⇒ `hQpsi` never needed to mention `ourSelectEHModexpFullRevFoldOf`.  Any circuit model that can
    exhibit its own `psiOut` and prove this readout supplies it. -/
theorem hQpsi_of_psi
    (nx ny accBase4 nn W : Nat) (O : Gate)
    (seedIn : Nat → Nat → (Nat → Bool))
    (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (acc : Nat → Nat → Nat)
    (hpsi : ∀ x y s, psiOut x y s = Gate.applyNat O (seedIn (x + 2 ^ nx * y) s))
    (hQ : ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < nn + 1 →
      psiOut x y s (accBase4 + i) = (s + acc x y).testBit i) :
    ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < nn + 1 →
      (Gate.applyNat O (seedIn (x + 2 ^ nx * y) s)) (accBase4 + i)
        = (s + acc x y).testBit i := by
  intro x y s i hx hy hs hi
  rw [← hpsi x y s]
  exact hQ x y s i hx hy hs hi

/-- ★★★ …and back, so the two forms are INTERCHANGEABLE rather than one being weaker.  This is what
    makes §2 a refactoring step and not a loss of strength. -/
theorem psi_of_hQpsi
    (nx ny accBase4 nn W : Nat) (O : Gate)
    (seedIn : Nat → Nat → (Nat → Bool))
    (psiOut : Nat → Nat → Nat → (Nat → Bool))
    (acc : Nat → Nat → Nat)
    (hpsi : ∀ x y s, psiOut x y s = Gate.applyNat O (seedIn (x + 2 ^ nx * y) s))
    (hQ : ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < nn + 1 →
      (Gate.applyNat O (seedIn (x + 2 ^ nx * y) s)) (accBase4 + i)
        = (s + acc x y).testBit i) :
    ∀ x y s i, x < 2 ^ nx → y < 2 ^ ny → s < W → i < nn + 1 →
      psiOut x y s (accBase4 + i) = (s + acc x y).testBit i := by
  intro x y s i hx hy hs hi
  rw [hpsi x y s]
  exact hQ x y s i hx hy hs hi

/-! ## §3. ⚠ THE REMAINING SURFACE IS **NOT** IRREDUCIBLE — IT IS ONE `psiOut`-LEVEL OBLIGATION

An earlier draft of this file recorded `hbwt`/`hbe`/`hbs`/`hpsiOut` as an irreducible `Gate`-level
residue.  ⚠ **That was wrong, and the refutation is by construction.**  Reading
`ourClean_hdef_from_pin`'s proof body (`CleanEndToEndViaPin.lean`) shows every use of the ELEVEN
oracle-facing binders

    hbodySwap  hbwt  hbe  hbs  hdisj  hdim  e0Of  hseed_scratch  he0lt  hseed_dec  hseed_agree

sits inside a single block, the one that calls `ourCleanP_psiSeedSwap_offQBand` to produce

    hswap : RealFullOverlapDischarge.OurPsiSeedSwapOffQBand accBase4 nn psiOut nx ny W

— which is a statement about `psiOut` ALONE.  Everything downstream (the pin
`our_realFullOverlap_pin_holds_clean`, its consumer `ourRealOverlap_hov_deficit_of_pin`, and the
`ourRealFullOverlap` bridge) reads only `psiOut`-level facts.

⇒ Taking `hswap` as a hypothesis retires all eleven at once.  That factorisation is now landed as

    CleanEndToEndViaPin.ourClean_hdef_from_pin_of_psi

in which **no `Gate` occurs at all** — not in a binder, not in the conclusion — and the original
`ourClean_hdef_from_pin` is re-derived from it, so nothing downstream moves.

★ **THE INTERFACE, NAMED.**  To reach the Clean end-to-end overlap-deficit bound a circuit must
exhibit an output family `psiOut` and prove exactly: `hswap`, `hQpsi`, `hExpAgree`, `hfitPhi`,
`hfitPsi`, `hdist`, `hdistN` (plus the numeric `hW`/`hband`/`hmask`/`hNq`/`hS`).  None of these
mentions how `psiOut` was produced.

⚠ What this does NOT settle: whether the frozen parametric program can DISCHARGE that interface.
`Gate` (`Core/Gate.lean:28`) has five constructors — `I`, `X`, `CX`, `CCX`, `seq` — a reversible
classical permutation language with no measurement, no feed-forward and no Hadamard-then-measure
release, whereas the frozen modexp stage has all three; the adapter column checks the consequence
rather than asserting it:

    DensityParametric.gApproxModexp_not_in_fragment
      : dFrag (Circ.expand envD 7 gApproxModexp) = false          -- DensityParametric.lean:4382

So the frozen program cannot supply a `psiOut` by BEING a `Gate`.  It must supply one from its own
channel column, and the obligations above must be proved there.  That is Phase B, and §3 now states
a genuine interface for it instead of a false impossibility. -/

/-! ## §4. Verifier gate -/

#verify_clean psiFun_eq_oracle_comp
#verify_clean oracle_comp_can_differ_from_psi
#verify_clean hQpsi_of_psi
#verify_clean psi_of_hQpsi

end FormalRV.Audit.Gidney2025.CleanPsiGeneric
