/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.ShippedGadgetSuperposition — **WHICH SHIPPED GADGETS THE
  SUPERPOSITION THEOREM ACTUALLY REACHES.**

  `CircPairRail.dRev_superposition` transports an arbitrary superposition through any `dRev` circuit.
  A theorem with no consumer on the frozen program would be worth nothing here, so this file MEASURES
  the boundary on the shipped objects rather than describing it: every claim below is `rfl` or
  `#guard` against `envD`.

  ⚠ The measurement is the point.  I did not assume which gadgets are reversible — `dRev` is a
  decidable predicate on the expanded syntax, so the census either passes or fails the build.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairRail
import FormalRV.Shor.ProgramAdapters.Semantics.Pair.CircPairFragment
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.DensityParametric
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.ShippedGadgetSuperposition

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD)
open FormalRV.Shor.ProgramAdapters.CircMzFragment (dRev dSem dSafe)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircPairFragment (PairChan dFrag_pair_channel dFrag_superposition)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric

/-! ## §1. The census, by `#guard` on the shipped syntax -/

-- ★ reversible: the copy fan-out is CX only.
#guard dRev (cxCascadeOn (GExpr.lit 4) (GExpr.lit 0) (GExpr.lit 1) (GExpr.lit 8) (GExpr.lit 1))
-- ★ reversible: the power-product table build is CCX/CX only.
#guard dRev (ppBuildOn (GExpr.lit 3) (GExpr.lit 0) (GExpr.lit 8))
-- ⚠ NOT reversible: the X-basis release sweep contains the measured cells.
#guard ! dRev (mxSweepOn (GExpr.lit 4) (GExpr.lit 0) (GExpr.lit 1))
-- ⚠ NOT reversible: the whole per-prime body.
#guard ! dRev (gOnePrimeOn (GExpr.lit 0))

/-! ## §2. ★★★★★ THE SHIPPED REVERSIBLE GADGETS, AT SUPERPOSITION STRENGTH -/

/-- **★★★★★★ `cxCascade` TRANSPORTS AN ARBITRARY SUPERPOSITION.**

    Not a lookalike: `cxCascadeOn` is `Circ.expand envD …` of the frozen `cxCascade` call, and
    `cxCascadeOn_dRev` below pins its reversibility by `rfl` against `envD`.

    ⇒ Input `∑ x ∈ S, α x • |F x⟩` leaves as `∑ x ∈ S, (α x · ω (F x)) • |dSem (F x)⟩`: every branch
    survives, relabelled by `dSem`, with a unit phase. -/
theorem cxCascadeOn_superposition (dim : Nat) (hd : 0 < dim) (nE csE cbE tsE tbE : GExpr)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hsafe : dSafe dim off (cxCascadeOn nE csE cbE tsE tbE) env aenv)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    ∃ (C : BaseCom dim) (ω : (Nat → Bool) → ℂ),
      (cxCascadeOn nE csE cbE tsE tbE).toBaseCom aenv dim env off = some C
      ∧ (∀ f, ω f * star (ω f) = 1)
      ∧ c_eval C (superOf dim S α F)
          = superOf dim S (fun x => α x * ω (F x))
              (fun x => dSem aenv off (cxCascadeOn nE csE cbE tsE tbE) env (F x)) :=
  dRev_superposition dim hd _ rfl aenv env off hsafe S α F

/-- ★★★★★ **`ppBuild` — the power-product table — likewise.**  This is the gadget the QROM read
    consumes, so superposition strength here is what lets an addressed read see a superposed
    address. -/
theorem ppBuildOn_superposition (dim : Nat) (hd : 0 < dim) (kE aE pE : GExpr)
    (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hsafe : dSafe dim off (ppBuildOn kE aE pE) env aenv)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    ∃ (C : BaseCom dim) (ω : (Nat → Bool) → ℂ),
      (ppBuildOn kE aE pE).toBaseCom aenv dim env off = some C
      ∧ (∀ f, ω f * star (ω f) = 1)
      ∧ c_eval C (superOf dim S α F)
          = superOf dim S (fun x => α x * ω (F x))
              (fun x => dSem aenv off (ppBuildOn kE aE pE) env (F x)) :=
  dRev_superposition dim hd _ rfl aenv env off hsafe S α F

/-! ## §3. ★★ THE BOUNDARY, AS THEOREMS RATHER THAN PROSE -/

/-- ★★★★ **IT IS THE SHIPPED `cxCascade`** — `dRev` holds of the expansion of the `envD` call, by
    `rfl`, so §2's first theorem cannot be about some other circuit. -/
theorem cxCascadeOn_dRev (nE csE cbE tsE tbE : GExpr) :
    dRev (cxCascadeOn nE csE cbE tsE tbE) = true := rfl

/-- ★★★★ …and the same for `ppBuild`. -/
theorem ppBuildOn_dRev (kE aE pE : GExpr) : dRev (ppBuildOn kE aE pE) = true := rfl

/-- ⚠★★★★ **AND THE RELEASE SWEEP IS OUTSIDE.**  `mxSweep` is not `dRev`, so §2's method provably
    does not extend to it — the residue is the measured cells and nothing else.

    ⇒ This is the negative control: without it, "the pair rail covers the program" would be an
    unfalsifiable claim. -/
theorem mxSweepOn_not_dRev (WE bE sE : GExpr) : dRev (mxSweepOn WE bE sE) = false := rfl

/-- ⚠★★★★ …and so is the whole per-prime body, for the same reason. -/
theorem gOnePrimeOn_not_dRev (iE : GExpr) : dRev (gOnePrimeOn iE) = false := rfl

/-! ## §4. ⚠ THE HONEST READING

  * **Reached with a PURE-PHASE coefficient** — no coherence lost at all: the reversible gadgets
    (`cxCascade`, `ppBuild`, §2), because `dRev_superposition`'s `ω` has modulus one.
  * **Reached with a GENERAL coefficient** — some coherence provably destroyed, and the theorem says
    which: every `dFrag` gadget, i.e. all six loops, the release sweep and the whole per-prime body
    (§5, via `CircPairFragment.dFrag_pair_channel`).  `κ f f = 1` keeps every branch's own weight.
  * **Not reached at all**: `gApproxModexp`'s Hadamard mask, which is not even `dFrag`
    (`DensityParametric` §22) — that is the algorithm's superposition SOURCE, and it sits one level
    above this fragment by construction.

⇒ So the frontier moved from "the diagonal, everywhere" to "arbitrary superpositions, through the
whole per-prime body, with the decohering blocks named".  §3's negative controls (`mxSweepOn` and
`gOnePrimeOn` are NOT `dRev`) are what stop §2 being overstated, and §5's `mxSweepOn_pair_channel` is
the concrete measure of what the induction added over §2. -/

/-! ## §5. ★★★★★★ THE WHOLE SHIPPED BODY, AT SUPERPOSITION STRENGTH

`CircPairFragment.dFrag_pair_channel` closed the induction, so the `…_dFrag` certificates
`DensityParametric` already proves now buy the pair statement for the shipped gadgets — one line
each, exactly as `GadgetTriples` buys the Hoare triples.

⚠ Read `κ` honestly.  It is **not** a pure phase here: a release cell sets `κ = 0` on the blocks it
dephases, and `mx_rz` sets it to a weighted phase.  `κ f f = 1` is what guarantees no branch's own
weight is lost.  That is a sharper statement than "coherence is preserved", and it is the true one. -/

/-- **★★★★★★ THE SHIPPED PER-PRIME BODY TRANSPORTS AN ARBITRARY SUPERPOSITION.**

    `gOnePrimeOn iE` is `Circ.expand envD 7 (gOnePrime iE)` — all six loops, as the frozen program
    produces them.  On input `∑ x ∈ S, α x • |F x⟩` its lowered channel is the corresponding sum over
    `dSem`-relabelled branches, each PAIR weighted by `κ`, with `κ f f = 1`.

    ★ This is the statement the diagonal rail structurally could not make
    (`SuperpositionLift.diagonal_does_not_determine_the_channel`), on the object that matters. -/
theorem gOnePrimeOn_superposition (dim off : Nat) (hd : 0 < dim) (iE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (gOnePrimeOn iE) env aenv)
    {ι : Type} (S : Finset ι) (α : ι → ℂ) (F : ι → (Nat → Bool)) :
    ∃ (C : BaseCom dim) (κ : (Nat → Bool) → (Nat → Bool) → ℂ),
      (gOnePrimeOn iE).toBaseCom aenv dim env off = some C
      ∧ (∀ f, κ f f = 1)
      ∧ c_eval C (∑ x ∈ S, ∑ y ∈ S, (α x * star (α y)) • outerOf dim (F x) (F y))
          = ∑ x ∈ S, ∑ y ∈ S, ((α x * star (α y)) * κ (F x) (F y))
              • outerOf dim (dSem aenv off (gOnePrimeOn iE) env (F x))
                            (dSem aenv off (gOnePrimeOn iE) env (F y)) :=
  dFrag_superposition dim hd _ (gOnePrimeOn_dFrag iE) aenv env off hsafe S α F

/-- ★★★★★ …and its pair channel, in the form a caller composes with. -/
theorem gOnePrimeOn_pair_channel (dim off : Nat) (hd : 0 < dim) (iE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (gOnePrimeOn iE) env aenv) :
    PairChan dim aenv env off (gOnePrimeOn iE) :=
  dFrag_pair_channel dim hd _ (gOnePrimeOn_dFrag iE) aenv env off hsafe

/-- ★★★★★ **`gLoop1`** — the exponent-window loop, at pair strength. -/
theorem gLoop1On_pair_channel (dim off : Nat) (hd : 0 < dim)
    (bigW1E w1E dE expE dlogE addrE ppE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gLoop1On bigW1E w1E dE expE dlogE addrE ppE tOffE cbE) env aenv) :
    PairChan dim aenv env off (gLoop1On bigW1E w1E dE expE dlogE addrE ppE tOffE cbE) :=
  dFrag_pair_channel dim hd _ (gLoop1On_dFrag _ _ _ _ _ _ _ _ _) aenv env off hsafe

/-- ★★★★★ **`gLoop2`** and its uncompute. -/
theorem gLoop2On_pair_channel (dim off : Nat) (hd : 0 < dim) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (gLoop2On dE clE modE dlogE cbE) env aenv) :
    PairChan dim aenv env off (gLoop2On dE clE modE dlogE cbE) :=
  dFrag_pair_channel dim hd _ (gLoop2On_dFrag _ _ _ _ _) aenv env off hsafe

theorem gUnloop2On_pair_channel (dim off : Nat) (hd : 0 < dim) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gUnloop2On dE clE modE dlogE cbE) env aenv) :
    PairChan dim aenv env off (gUnloop2On dE clE modE dlogE cbE) :=
  dFrag_pair_channel dim hd _ (gUnloop2On_dFrag _ _ _ _ _) aenv env off hsafe

/-- ★★★★★ **`gLoop3`** and its uncompute — the two H-bearing loops the release cells live in. -/
theorem gLoop3On_pair_channel (dim off : Nat) (hd : 0 < dim)
    (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gLoop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE) env aenv) :
    PairChan dim aenv env off (gLoop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE cbE) :=
  dFrag_pair_channel dim hd _ (gLoop3On_dFrag _ _ _ _ _ _ _ _ _ _ _ _) aenv env off hsafe

theorem gUnloop3On_pair_channel (dim off : Nat) (hd : 0 < dim)
    (w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gUnloop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE)
      env aenv) :
    PairChan dim aenv env off
      (gUnloop3On w3E aE bE ellE modE dlogE resE addrE ppE helpE tOffE ventCE ventAE cbE) :=
  dFrag_pair_channel dim hd _ (gUnloop3On_dFrag _ _ _ _ _ _ _ _ _ _ _ _ _ _) aenv env off hsafe

/-- ★★★★★ **`gLoop4`** — the accumulator loop. -/
theorem gLoop4On_pair_channel (dim off : Nat) (hd : 0 < dim)
    (w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) env aenv) :
    PairChan dim aenv env off (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) :=
  dFrag_pair_channel dim hd _ (gLoop4On_dFrag _ _ _ _ _ _ _ _ _ _) aenv env off hsafe

/-- ★★★★★ **THE X-BASIS RELEASE SWEEP** — the gadget §3 proved is OUTSIDE `dRev`.  It is inside
    `dFrag`, so the induction reaches it where §2's method could not.

    ⇒ This is the concrete measure of what §5 added over §2. -/
theorem mxSweepOn_pair_channel (dim off : Nat) (hd : 0 < dim) (WE bE sE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (mxSweepOn WE bE sE) env aenv) :
    PairChan dim aenv env off (mxSweepOn WE bE sE) :=
  dFrag_pair_channel dim hd _ (mxSweepOn_dFrag _ _ _) aenv env off hsafe

/-! ## §6. Verifier gate -/

#verify_clean cxCascadeOn_superposition
#verify_clean ppBuildOn_superposition
#verify_clean cxCascadeOn_dRev
#verify_clean ppBuildOn_dRev
#verify_clean mxSweepOn_not_dRev
#verify_clean gOnePrimeOn_not_dRev
#verify_clean gOnePrimeOn_superposition
#verify_clean gOnePrimeOn_pair_channel
#verify_clean gLoop1On_pair_channel
#verify_clean gLoop2On_pair_channel
#verify_clean gUnloop2On_pair_channel
#verify_clean gLoop3On_pair_channel
#verify_clean gUnloop3On_pair_channel
#verify_clean gLoop4On_pair_channel
#verify_clean mxSweepOn_pair_channel

end FormalRV.Shor.ProgramAdapters.Gidney2025.ShippedGadgetSuperposition
