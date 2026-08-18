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
open FormalRV.Shor.Program.Gidney2025Direct (envD gApproxModexp smallD rsaD)
open FormalRV.Shor.ProgramAdapters.CircMzFragment
  (dRev dSem dSafe dFrag dSafe_seq_of dSafe_forRange_of AvoidsVar)
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircPairFragment
  (PairChan dFrag_pair_channel dFrag_superposition forRange_H_then_dFrag)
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
    which: every `dFrag` gadget — ⚠ RESTATED, that is now `gLoop1`, `gLoop2`, `gUnloop2`, `gLoop4`
    and the release sweep, **NOT** `gLoop3`/`gUnloop3` and **NOT** the per-prime body (§5, via
    `CircPairFragment.dFrag_pair_channel`).  `κ f f = 1` keeps every branch's own weight.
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

/-! ⚠⚠★★★★★★ **RETRACTED — `gOnePrimeOn_superposition` AND `gOnePrimeOn_pair_channel`.**

Both concluded `dFrag_superposition` / `dFrag_pair_channel` from `DensityParametric.gOnePrimeOn_dFrag`,
which is itself RETRACTED because it is FALSE: the frozen `gLoop3Step` gained limb 6
`gidneyModAddBackRec`, whose X-basis release records to a CLASSICAL slot `rslot ≠ q`.
`Circ.toBaseCom` drops the measure slot and lowers `cif c` as a measurement of the QUANTUM wire `c`,
so the `H ; measure` mixture never recombines and the channel output is RANK 2 while
`dFrag_channel_dSem` concludes `pureOf → pureOf` (rank 1).

★ MEASURED, not inferred: `dFrag (gOnePrimeOn (GExpr.lit 0)) = false`, and
`gOnePrimeOn_not_dRev` below is the older, still-true negative control.
★ AND `dSafe` GOES TOO: `DensityParametric` §10b records that `dSafe` on `gLoop3Step` reduces to
`False` (no recogniser matches `H q ⨾ measure q rslot ⨾ cif rslot (X q)` once `rslot ≠ q`), so the
hypothesis `hsafe` these two took is itself unsatisfiable at any layout where the loop3 body runs.
★ THE NAMED REPAIR (not attempted here): `CircBaseComFF.toBaseComFF`, whose `.measure q c` writes
and whose `.cif c` reads the SAME index `recBase + c`. -/

/-- ★★★★★ **`gLoop1`** — the exponent-window loop, at pair strength. -/
theorem gLoop1On_pair_channel (dim off : Nat) (hd : 0 < dim)
    (bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gLoop1On bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE) env aenv) :
    PairChan dim aenv env off (gLoop1On bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE) :=
  dFrag_pair_channel dim hd _ (gLoop1On_dFrag _ _ _ _ _ _ _ _ _ _) aenv env off hsafe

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

/-! ⚠⚠★★★★★★ **RETRACTED — `gLoop3On_pair_channel` AND `gUnloop3On_pair_channel`.**
Same cause and same authority as the per-prime pair above: `gLoop3On_dFrag` / `gUnloop3On_dFrag` are
gone from `DensityParametric` because they are FALSE (`gLoop3StepOn_not_dFrag_at_lit`,
`gUnloop3StepOn` §16/§17).  ⚠ Their signatures ALSO no longer typecheck — the frozen gadgets grew a
`recBaseE` argument (`gLoop3On` 12 → 13 args, `gUnloop3On` 14 → 15) precisely to carry the record
slot.  Both facts are recorded so nobody re-adds these by argument-count repair alone.
★ `gLoop3_factors` / `gUnloop3_factors` are UNTOUCHED, so the assembly re-closes the moment limb 6
has a feed-forward rail. -/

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

/-! ## §6. ★★★★★★ THE SUPERPOSITION **SOURCE**, JOINED — the frozen TOP LEVEL

⚠ §4 above says `gApproxModexp`'s Hadamard mask is *"not reached at all … it sits one level above
this fragment by construction"*.  That is accurate about the **fragment** and misleading about the
**rail**: `CircPairFragment.forRange_H_then_dFrag` was built for exactly the shape
`forRange (H …) ⨾ <dFrag gadget>`, and `DensityParametric.gApproxModexp_splits` already proves the
frozen top level HAS that shape by `rfl`.  Nothing new is proved here — §6 is the instantiation the
two halves were waiting for, and it retires `MainTheorem.lean:20`'s claim that the Hadamard band is
already "stated on the frozen syntax".

★ What this buys: the algorithm's superposition SOURCE is now inside a theorem about the shipped
program, not outside every theorem.

⚠ What it does NOT buy, stated so §6 cannot be over-quoted: `κ` is still existentially quantified
off the diagonal (`CircPairFragment.IsPair`), so this pins the channel's SUPPORT and its
populations, not the interference.  `κ ≡ 0` off-diagonal satisfies it.  Making `κ` a spec means
naming it and saying what it equals — a change of statement, not of language. -/

/-- The scatter band's wire: `accBase + 3b + 1`, the accumulator's low VALUE wires.

    ⚠ Spelled with raw `GExpr` constructors on purpose — `Gidney2025Direct`'s `v`, `n0`, `n3` and
    `valAt` are `private`, so this is the only way to name the frozen band from outside that file.
    `scatter_band_is_the_frozen_one` below pins that this spelling IS the shipped one, by `rfl`. -/
def scatterWire : GExpr :=
  GExpr.add (GExpr.var "accBase")
    (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "b")) (GExpr.lit 1))

/-- The `scatter=True` allocation of `Q_result` (py:23-27): a Hadamard band on the accumulator's
    low `maskBits` value wires. -/
def scatterBand : Circ :=
  Circ.forRange "b" (GExpr.lit 0) (GExpr.var "maskBits") (Circ.H scatterWire)

/-- Everything after the scatter band: the prime loop, the `|P|+1`-th `gLoop1` uncompute, the
    `Q_dlog` deallocation and the closing vent. -/
def gApproxModexpTail : Circ :=
  match Circ.expand envD 7 gApproxModexp with
  | Circ.seq _ t => t
  | c           => c

/-- ★★★★★ **THE SPELLING IS THE SHIPPED ONE.**  Not a lookalike band: this is `Circ.expand envD 7`
    of the frozen `gApproxModexp`, split at its own head. -/
theorem scatter_band_is_the_frozen_one :
    Circ.expand envD 7 gApproxModexp = Circ.seq scatterBand gApproxModexpTail := rfl

/-- ⚠⚠★★★★★★ **RESTATED — WAS `gApproxModexpTail_dFrag : dFrag gApproxModexpTail = true`.**

    The old form said "everything after the scatter band is in the fragment", and it was the
    load-bearing hypothesis of §6.  It is now FALSE, and the name changed with the value so that no
    caller can pick it up unnoticed.  Cause: the tail's FIRST limb is the prime loop, whose body
    contains `gLoop3`/`gUnloop3`, hence limb 6's recorded X-basis release.

    ★ §6a below localises the failure: limbs B, C and D are all still `dFrag`; limb A alone is not.
    That is the strongest true replacement and it is proved, not asserted. -/
theorem gApproxModexpTail_not_dFrag : dFrag gApproxModexpTail = false := rfl

/-- ⚠★★★★ **THE BAND IS NOT, ITSELF, IN THE FRAGMENT** — which is why §6 needs the joined lemma and
    not another `dFrag` certificate. -/
theorem scatterBand_not_dFrag : dFrag scatterBand = false := rfl

/-! ⚠⚠ **THE FROZEN TOP LEVEL, ON THE MACHINE'S BASIS START STATE, IS A SUPERPOSITION — RETRACTED.**

    `Circ.expand envD 7 gApproxModexp` lowers, and its channel sends `|f⟩⟨f|` to a genuine
    double sum over `dSem`-relabelled branches with pair weights `κ`, `κ h h = 1`.

    ★ The input is a BASIS state and the output is not: the Hadamard band is what creates the
    branches, and it is inside the subject term rather than assumed away.

    ⚠ `hs` (the tail's wire safety) and `hw` (the band's wire bound) are genuine hypotheses, not
    conveniences — an out-of-range Hadamard makes `uc_eval` degenerate and the statement says
    nothing.  Discharging `hs` at the shipped layouts is the next step and is NOT done here.

    ⚠⚠★★★★★★ **RETRACTED — `gApproxModexpOn_superposition` IS REMOVED, NOT WEAKENED.**

    It applied `CircPairFragment.forRange_H_then_dFrag` to `scatterBand ⨾ gApproxModexpTail`, and
    that lemma's `dFrag tail = true` premise is exactly `gApproxModexpTail_dFrag`, now refuted by
    `gApproxModexpTail_not_dFrag`.  ⚠ Its OTHER hypothesis died too and independently:
    `hs : dSafe dim off gApproxModexpTail env aenv` is UNSATISFIABLE at every layout whose prime
    loop actually runs, because `dSafe` on `gLoop3Step` reduces to `False`
    (`DensityParametric` §10b).  So this could not be rescued by supplying `hs` differently, and
    keeping it under a weaker hypothesis would have been a vacuity, not a result.

    ★ THE HONEST REPLACEMENT is §6a: the top level splits into the band, the prime loop and
    `tailAfterPrimes`, and the LAST of those three is still in the fragment and still transports an
    arbitrary superposition — unconditionally, at a concrete instance (§6f). -/

/-! ### ⚠ NON-VACUITY — the band must not be zero-trip

At `maskBits = 0` the `forRange` runs zero times, `hw` is vacuously true, and §6 degenerates to the
diagonal statement `dFrag_channel_dSem` already gives.  That is this repo's recorded zero-trip
vacuity class, so the shipped values are pinned rather than assumed. -/

-- ★ neither shipped environment is degenerate.
#guard (GExpr.var "maskBits").eval rsaD [] == 26
#guard (GExpr.var "maskBits").eval smallD [] == 3

/-- ★★★ **THE SHIPPED BAND WIDTHS, PINNED.** -/
theorem scatter_band_widths :
    (GExpr.var "maskBits").eval rsaD [] = 26 ∧ (GExpr.var "maskBits").eval smallD [] = 3 :=
  ⟨rfl, rfl⟩

/-- ★★★ **THE BAND IS NON-EMPTY AT BOTH SHIPPED LAYOUTS**, so §6 is not the diagonal statement in
    disguise at either of them. -/
theorem scatter_band_is_not_zero_trip :
    0 < (GExpr.var "maskBits").eval rsaD [] ∧ 0 < (GExpr.var "maskBits").eval smallD [] := by
  refine ⟨?_, ?_⟩
  · rw [scatter_band_widths.1]; omega
  · rw [scatter_band_widths.2]; omega

/-! ## §6b. ★★★★★ THE TAIL'S `dSafe`, REDUCED TO ITS FOUR LIMBS

§6 ships `hs : dSafe dim off gApproxModexpTail env aenv` as an UNDISCHARGED hypothesis, and nothing
in the repo inhabits a tail-level `dSafe`.  §6b reduces it to the four limbs, each of which already
has a ∀-layout lemma in `DensityParametric`: `gOnePrimeOn_dSafe`, `gLoop1On_dSafe`,
`mzSweepOn_dSafe`, and `cxCascadeOn_dSafe`/`ventOn_dSafe` for the closing loop's body.

★ The limbs are PROJECTED out of the tail rather than spelled.  `Gidney2025Direct`'s
`ePrimeStride`, `eOffL1`, `valAt`, `v` and `n0`–`n3` are `private`, so a spelled-out limb B could
not name the `gLoop1` uncompute's table-offset argument at all.  Projection sidesteps that and
keeps every structural identity `rfl` against `envD`. -/

private def sHead : Circ → Circ | Circ.seq a _ => a | c => c
private def sTail : Circ → Circ | Circ.seq _ b => b | c => c

/-- Limb A — the prime loop, `for i in range(len(conf.periods)): one_prime(i)` (py:35-81). -/
def tailPrimeLoop : Circ := sHead gApproxModexpTail

/-- Limb B — the `|P|+1`-th `gLoop1` call, i.e. the exponent-register uncompute (py:84-90). -/
def tailLoop1 : Circ := sHead (sTail gApproxModexpTail)

/-- Limb C — `Q_dlog.del_by_equal_to(0)` (py:91). -/
def tailMz : Circ := sHead (sTail (sTail gApproxModexpTail))

/-- Limb D — the closing vent loop, run ONCE outside the prime loop (py:94-96). -/
def tailVentLoop : Circ := sTail (sTail (sTail gApproxModexpTail))

/-- ★★★★ **THE TAIL IS EXACTLY ITS FOUR LIMBS**, by `rfl` against the frozen `envD` expansion —
    so §6b is about the shipped object, not a re-transcription of it. -/
theorem gApproxModexpTail_split :
    gApproxModexpTail
      = Circ.seq tailPrimeLoop (Circ.seq tailLoop1 (Circ.seq tailMz tailVentLoop)) := rfl

/-- **★★★★★ `dSafe` FOR THE WHOLE TAIL, FROM THE FOUR LIMBS.**

    The three recogniser side conditions of `dSafe_seq_of` are `rfl` at every node: the peephole
    (`isMz`/`isMx`/`isMxRz`) fires only on a `.measure` or `.H` head, and every limb head here is a
    `forRange` or a `seq`.

    ⇒ This is the composition step.  Discharging the four premises from `DensityParametric`'s
    ∀-layout lemmas is separate, and is NOT done here.

    ⚠⚠ KEPT BUT FLAGGED: premise `hA` (`dSafe … tailPrimeLoop`) is now UNSATISFIABLE at any layout
    whose prime loop and loop-3 rounds actually run — `dSafe` on `gLoop3Step` reduces to `False`.
    The implication is still true and still the right composition rule; it is simply not usable to
    inhabit `dSafe … gApproxModexpTail` until limb 6 has a feed-forward rail.  Use
    `tailAfterPrimes_dSafe_of` (§6a) for the part that IS inhabited. -/
theorem gApproxModexpTail_dSafe_of {dim off : Nat} {env : VarEnv} {aenv : ArrEnv}
    (hA : dSafe dim off tailPrimeLoop env aenv)
    (hB : dSafe dim off tailLoop1 env aenv)
    (hC : dSafe dim off tailMz env aenv)
    (hD : dSafe dim off tailVentLoop env aenv) :
    dSafe dim off gApproxModexpTail env aenv := by
  rw [gApproxModexpTail_split]
  exact dSafe_seq_of rfl rfl rfl hA
    (dSafe_seq_of rfl rfl rfl hB (dSafe_seq_of rfl rfl rfl hC hD))

/-! ⚠⚠★★★★★★ **RETRACTED — `gApproxModexpOn_superposition_of_limbs`.**  It was one application of
`gApproxModexpOn_superposition`, retracted in §6.  Its own contribution — the limb-by-limb reduction
of the tail's `dSafe` — is `gApproxModexpTail_dSafe_of` above, which is KEPT. -/

/-! ### §6a. ★★★★★★ WHAT SURVIVES, LOCALISED — the tail's LAST THREE LIMBS ARE STILL IN THE FRAGMENT

⚠ This section is the whole value of the retraction: the loss is ATTRIBUTABLE to limb A, and the
other three limbs are unaffected.  Measured (`rfl` against `envD`), not argued. -/

/-- Everything after the prime loop: the `|P|+1`-th `gLoop1` uncompute, the `Q_dlog` deallocation
    and the closing vent.  ★ Spelled from the §6b projections, so it is the shipped object. -/
def tailAfterPrimes : Circ := Circ.seq tailLoop1 (Circ.seq tailMz tailVentLoop)

/-- ★★★★ **THE TAIL IS THE PRIME LOOP FOLLOWED BY `tailAfterPrimes`**, by `rfl`. -/
theorem gApproxModexpTail_split_at_primes :
    gApproxModexpTail = Circ.seq tailPrimeLoop tailAfterPrimes := rfl

/-- ⚠★★★★★ **LIMB A IS THE ONE THAT LEFT THE FRAGMENT** — the negative control that makes the
    retraction a diagnosis. -/
theorem tailPrimeLoop_not_dFrag : dFrag tailPrimeLoop = false := rfl

/-- ★★★★★ …and each of the other three limbs is still in it. -/
theorem tailLoop1_dFrag : dFrag tailLoop1 = true := rfl

theorem tailMz_dFrag : dFrag tailMz = true := rfl

theorem tailVentLoop_dFrag : dFrag tailVentLoop = true := rfl

/-- ★★★★★★ **AND SO IS THEIR COMPOSITE.**  This is what replaces `gApproxModexpTail_dFrag`: not the
    whole tail, but the whole tail AFTER the prime loop. -/
theorem tailAfterPrimes_dFrag : dFrag tailAfterPrimes = true := rfl

/-- ★★★★★ `dSafe` for `tailAfterPrimes` from limbs B, C, D — the composition rule whose premises are
    all still INHABITED (§6f discharges all three at a concrete instance). -/
theorem tailAfterPrimes_dSafe_of {dim off : Nat} {env : VarEnv} {aenv : ArrEnv}
    (hB : dSafe dim off tailLoop1 env aenv)
    (hC : dSafe dim off tailMz env aenv)
    (hD : dSafe dim off tailVentLoop env aenv) :
    dSafe dim off tailAfterPrimes env aenv :=
  dSafe_seq_of rfl rfl rfl hB (dSafe_seq_of rfl rfl rfl hC hD)

/-- ★★★★★★ **THE SURVIVING SUPERPOSITION RESULT, ON A SHIPPED SUB-OBJECT.**  `tailAfterPrimes` is
    `dFrag`, so `CircPairFragment.dFrag_pair_channel` transports an arbitrary superposition through
    it with `κ h h = 1`.

    ⚠ The NAME says what it is about: this is NOT the top level and NOT the whole tail.  It is the
    portion of the frozen program after the prime loop. -/
theorem tailAfterPrimes_pair_channel (dim off : Nat) (hd : 0 < dim)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off tailAfterPrimes env aenv) :
    PairChan dim aenv env off tailAfterPrimes :=
  dFrag_pair_channel dim hd _ tailAfterPrimes_dFrag aenv env off hsafe

/-! ### §6c. ★★★★★ THE LIMBS, IDENTIFIED AGAINST THE `…On` FORMS

Each projection is definitionally the `DensityParametric` wrapper its `dSafe` lemma is stated about.
These are the bridges that let §6b's four premises be discharged by existing lemmas rather than
re-proved.  ⚠ Limb B's table offset is `add (mul (v "P") ePrimeStride) eOffL1` with both constants
`private`, so it is bound existentially — the `gOnePrime_factors` precedent. -/

theorem tailPrimeLoop_eq :
    tailPrimeLoop
      = Circ.forRange "i" (GExpr.lit 0) (GExpr.var "P") (gOnePrimeOn (GExpr.var "i")) := rfl

theorem tailLoop1_eq :
    ∃ tOffE : GExpr,
      tailLoop1 = gLoop1On (GExpr.var "W1") (GExpr.var "w1") (GExpr.var "m") (GExpr.var "D")
        (GExpr.var "expBase")
        (GExpr.var "dlogBase") (GExpr.var "addrBase") (GExpr.var "ppBase") tOffE
        (GExpr.var "cb") := ⟨_, rfl⟩

theorem tailMz_eq :
    tailMz = mzSweepOn (GExpr.var "D") (GExpr.add (GExpr.var "dlogBase") (GExpr.lit 1))
      (GExpr.lit 3) (GExpr.var "cb") := rfl

/-- Limb D's body — `cxCascade ⨾ ventPhaseup ⨾ cxCascade`, the deferred loop1 phase debt paid once.

    ★ `ventOn` wraps `Circ.call "ventPhaseup"` (`DensityParametric.lean:1791`); the name differs
    from the gadget's but the object is the shipped one.  The fuel mismatch (the tail is expanded at
    7, `cxCascadeOn` at 1 and `ventOn` at 2) is harmless — all are fixpoints past their rank, which
    is why this closes by `rfl`. -/
theorem tailVentLoop_eq :
    tailVentLoop = Circ.forRange "j" (GExpr.lit 0) (GExpr.var "W1")
      (Circ.seq
        (cxCascadeOn (GExpr.var "w1") (GExpr.lit 1)
          (GExpr.add (GExpr.var "expBase") (GExpr.mul (GExpr.var "j") (GExpr.var "w1")))
          (GExpr.lit 1) (GExpr.var "addrBase"))
        (Circ.seq
          (ventOn (GExpr.var "w1") (GExpr.var "D") (GExpr.var "addrBase") (GExpr.var "ppBase")
            (GExpr.add (GExpr.var "ppBase")
              (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2))))
            (GExpr.mul (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.var "w1")))
              (GExpr.lit 4096))
            (GExpr.var "dlogBase") (GExpr.lit 3))
          (cxCascadeOn (GExpr.var "w1") (GExpr.lit 1)
            (GExpr.add (GExpr.var "expBase") (GExpr.mul (GExpr.var "j") (GExpr.var "w1")))
            (GExpr.lit 1) (GExpr.var "addrBase")))) := rfl

/-! ### §6d. ★★★★ LIMB C's `dSafe`, DISCHARGED

The smallest of the four, and the pattern the others follow: rewrite by the §6c identity, then apply
the `DensityParametric` lemma.  Everything reduces to ONE band condition on `Q_dlog`. -/

theorem tailMz_dSafe {dim off : Nat} {env : VarEnv} {aenv : ArrEnv} {D DL : Nat}
    (hDv : (GExpr.var "D").eval env aenv = D)
    (hDLv : (GExpr.var "dlogBase").eval env aenv = DL)
    (hd : 0 < dim)
    (hband : ∀ m, m < D → off + ((DL + 1) + 3 * m) < dim) :
    dSafe dim off tailMz env aenv := by
  rw [tailMz_eq]
  exact mzSweepOn_dSafe dim off D (DL + 1) 3 _ _ _ _ env aenv hDv
    (by rw [show GExpr.eval env aenv (GExpr.add (GExpr.var "dlogBase") (GExpr.lit 1))
              = GExpr.eval env aenv (GExpr.var "dlogBase") + 1 from rfl, hDLv]) rfl
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) hd hband

/-- Limb D's loop body, projected so the loop rule has something to name. -/
def tailVentBody : Circ :=
  match tailVentLoop with
  | Circ.forRange _ _ _ b => b
  | c                     => c

theorem tailVentLoop_forRange :
    tailVentLoop = Circ.forRange "j" (GExpr.lit 0) (GExpr.var "W1") tailVentBody := rfl

theorem tailVentBody_eq :
    tailVentBody
      = Circ.seq
          (cxCascadeOn (GExpr.var "w1") (GExpr.lit 1)
            (GExpr.add (GExpr.var "expBase") (GExpr.mul (GExpr.var "j") (GExpr.var "w1")))
            (GExpr.lit 1) (GExpr.var "addrBase"))
          (Circ.seq
            (ventOn (GExpr.var "w1") (GExpr.var "D") (GExpr.var "addrBase") (GExpr.var "ppBase")
              (GExpr.add (GExpr.var "ppBase")
                (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2))))
              (GExpr.mul (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.var "w1")))
                (GExpr.lit 4096))
              (GExpr.var "dlogBase") (GExpr.lit 3))
            (cxCascadeOn (GExpr.var "w1") (GExpr.lit 1)
              (GExpr.add (GExpr.var "expBase") (GExpr.mul (GExpr.var "j") (GExpr.var "w1")))
              (GExpr.lit 1) (GExpr.var "addrBase"))) := rfl

/-! ### §6e. ★★★★★ THE TWO LOOP LIMBS, REDUCED TO THEIR BODIES

`dSafe_forRange_of` is BOUNDED by the loop's own trip count by construction, so these reductions
cannot smuggle in an unbounded `∀ k`.  ⚠ The binder value is `lo.eval env aenv + k`, i.e. literally
`0 + k` — do NOT normalise it to `k`, or the goal and the callee's transports become different
atoms (`DensityParametric.lean:3879-3882` records that trap in a shipped proof). -/

/-- Limb A: the prime loop is `dSafe` when the shipped per-prime body is, at every index. -/
theorem tailPrimeLoop_dSafe {dim off : Nat} {env : VarEnv} {aenv : ArrEnv} (hd : 0 < dim)
    (hbody : ∀ k, k < (GExpr.var "P").eval env aenv - (GExpr.lit 0).eval env aenv →
      dSafe dim off (gOnePrimeOn (GExpr.var "i"))
        (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv) :
    dSafe dim off tailPrimeLoop env aenv := by
  rw [tailPrimeLoop_eq]; exact dSafe_forRange_of hd hbody

/-- Limb D: the closing vent loop, likewise. -/
theorem tailVentLoop_dSafe {dim off : Nat} {env : VarEnv} {aenv : ArrEnv} (hd : 0 < dim)
    (hbody : ∀ k, k < (GExpr.var "W1").eval env aenv - (GExpr.lit 0).eval env aenv →
      dSafe dim off tailVentBody (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv) :
    dSafe dim off tailVentLoop env aenv := by
  rw [tailVentLoop_forRange]; exact dSafe_forRange_of hd hbody

/-- …and limb D's body splits into its three gadgets, recogniser conditions `rfl`. -/
theorem tailVentBody_dSafe_of {dim off : Nat} {env : VarEnv} {aenv : ArrEnv}
    (hc1 : dSafe dim off (cxCascadeOn (GExpr.var "w1") (GExpr.lit 1)
            (GExpr.add (GExpr.var "expBase") (GExpr.mul (GExpr.var "j") (GExpr.var "w1")))
            (GExpr.lit 1) (GExpr.var "addrBase")) env aenv)
    (hv : dSafe dim off (ventOn (GExpr.var "w1") (GExpr.var "D") (GExpr.var "addrBase")
            (GExpr.var "ppBase")
            (GExpr.add (GExpr.var "ppBase")
              (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2))))
            (GExpr.mul (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.var "w1")))
              (GExpr.lit 4096))
            (GExpr.var "dlogBase") (GExpr.lit 3)) env aenv) :
    dSafe dim off tailVentBody env aenv := by
  rw [tailVentBody_eq]
  exact dSafe_seq_of rfl rfl rfl hc1 (dSafe_seq_of rfl rfl rfl hv hc1)

/-! ### §6f. ★★★★★★ THE HYPOTHESIS IS SATISFIABLE — A WITNESS AT THE SHIPPED `smallD` LAYOUT

§6 and §6b both carry `dSafe … gApproxModexpTail` as a hypothesis, and nothing in the repo inhabited
a tail-level `dSafe`.  Until something does, §6 cannot be distinguished from a theorem about an
empty hypothesis — the exact failure this project exists to catch.  §6f closes that.

★ `dSafe` is discharged by REFLECTION (`dSafeB_iff`), NOT by `decide`: the bridge is an ordinary
induction and only a `Bool` evaluation is left to the kernel.  Template:
`GE2021/IdealQFT/PairChannelColumn.lean:628`.

`smallD`'s device width is `top = 329`. -/

-- ★ the computable shadow, before the theorem — repo discipline.
-- ⚠ RESTATED from `gApproxModexpTail` to `tailAfterPrimes`: the WHOLE-tail guard is now FALSE at
--   every dim (measured at 329, 400, 512, 1024), because `dSafe` on `gLoop3Step` reduces to `False`
--   rather than to a wire condition — raising the device width cannot repair it.
#guard FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafeB 329 0 tailAfterPrimes
        FormalRV.Shor.Program.Gidney2025Direct.smallD
        FormalRV.Shor.Program.Gidney2025Direct.arrsD
#guard ! FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafeB 329 0 gApproxModexpTail
        FormalRV.Shor.Program.Gidney2025Direct.smallD
        FormalRV.Shor.Program.Gidney2025Direct.arrsD

/-! ⚠⚠ **MEASURED: THE COST IS THE TRIP COUNTS, NOT THE SYNTAX — AND `smallD` IS TOO BIG.**

At `smallD` the `#guard` above passes but elaborating `rfl : dSafeB 329 0 … = true` exhausts
`maxRecDepth` identically at 4 000 / 20 000 / 40 000 / 50 000, and raising it to 100 000 crashes the
elaborator outright.

The reason is `dSafeB`'s loop arm (`CircMzFragment.lean:850-852`):

    | off, .forRange v lo hi b, env, aenv =>
        (0 < dim) && (List.range (hi.eval env aenv - lo.eval env aenv)).all
          (fun k => dSafeB dim off b ((v, lo.eval env aenv + k) :: env) aenv)

⇒ the unfolding is the PRODUCT OF THE LOOP TRIP COUNTS, and those come from the **environment**, not
from the syntax.  `Circ.expand envD 7 gApproxModexp` is one fixed term; what changes with the
instance is how many times each body is unrolled.  `smallD` has `P=2, W1=4, D=20, cl=16, ell=16,
W3a=4, W4=3`.  ★ So the fix is a SMALLER INSTANCE, not a bigger recursion budget — and §6g does it
in one line at `P=1, W1=1, D=2, cl=1, ell=1, W4=1`. -/

/-- Limb C at `smallD` — the smallest limb, reflected. -/
theorem tailMz_dSafe_at_smallD :
    dSafe 329 0 tailMz FormalRV.Shor.Program.Gidney2025Direct.smallD
      FormalRV.Shor.Program.Gidney2025Direct.arrsD :=
  (FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafeB_iff 329 tailMz 0 _ _).mp rfl

/-! ⚠⚠ **AND THE PER-LIMB ROUTE ONLY REACHES LIMB C.  MEASURED, NOT ASSUMED.**

`tailLoop1` (limb B) was attempted the same way and FAILS: `maxRecDepth` is exhausted at 4 000,
20 000, 40 000 and 50 000 alike — raising the bound does not move it — while the whole tail crashes
the elaborator outright at 100 000.  Only limb C, the `mzDescending` sweep, is small enough.

⇒ **The concrete-layout reflection route does not scale**, and the two ∀-layout routes are the ones
that must carry limbs A, B and D: instantiate `gOnePrimeOn_dSafe` / `gLoop1On_dSafe` /
`cxCascadeOn_dSafe` / `ventOn_dSafe` through §6b and §6e, where no `rfl` ever unfolds a circuit.

⇒ That is a fact about `smallD`'s TRIP COUNTS, not about the route.  §6g runs the same reflection at
a small instance and the WHOLE tail goes through, with no recursion-budget change at all. -/

/-! ### §6g. ★★★★ THE TRANSPORT LIMB A NEEDS

`gOnePrimeOn_dSafe` carries 70 hypotheses, of which **18 are `(GExpr.var NAME).eval env aenv = _`
value facts** and the other 52 are env-free `Nat` arithmetic that passes through a binder unchanged.
Under `dSafe_forRange_of` the goal sits at `(("i", 0 + k) :: env)`, so exactly those 18 must be
transported.  ★ And no hypothesis of `gOnePrimeOn_dSafe` mentions the prime index, so the obligation
is UNIFORM in `k` — the loop rule's `k < …` premise is never consumed.

⚠ `gOnePrimeOn_dSafe` is the NON-parametric wrapper: every argument is a hard-coded
`GExpr.var "…"`, so it takes no `AvoidsVar` side conditions and the caller must supply the
transported forms itself. -/

/-- ★★★ **A TOP-LEVEL PARAMETER'S VALUE SURVIVES THE PRIME LOOP'S BINDER.**  One lemma covers all
    eighteen: `W1`, `w1`, `D`, `expBase`, `dlogBase`, `addrBase`, `ppBase`, `cl`, `w3`, `W3a`,
    `W3b`, `ell`, `resBase`, `helpBase`, `w4`, `W4`, `f`, `accBase` — none of which is `"i"`. -/
theorem eval_var_under_i {env : VarEnv} {aenv : ArrEnv} {s : String} (hs : ¬ ("i" = s)) (k : Nat) :
    (GExpr.var s).eval (("i", k) :: env) aenv = (GExpr.var s).eval env aenv :=
  FormalRV.Shor.ProgramAdapters.CircMzFragment.eval_cons_of_avoids (GExpr.var s)
    (by simpa [AvoidsVar, GExpr.freeVars] using hs) env aenv k

/-- ★ …and the same for the vent loop's `"j"` binder, which limb D needs. -/
theorem eval_var_under_j {env : VarEnv} {aenv : ArrEnv} {s : String} (hs : ¬ ("j" = s)) (k : Nat) :
    (GExpr.var s).eval (("j", k) :: env) aenv = (GExpr.var s).eval env aenv :=
  FormalRV.Shor.ProgramAdapters.CircMzFragment.eval_cons_of_avoids (GExpr.var s)
    (by simpa [AvoidsVar, GExpr.freeVars] using hs) env aenv k

/-! ### §6g. ★★★★★★ THE HYPOTHESIS **IS** INHABITED — the witness, at a small instance

`witnessEnv` is `DensityStepChannels.demoEnv` (`:711`, the env that already witnesses
`gOnePrimeOn`'s `dSafe` at `dim = 109`) plus the two top-level names the tail needs and
`gOnePrime` alone does not: `P` (the prime-loop bound) and `maskBits` (the scatter band's width).

★ Nothing about the recursion budget changes.  The whole tail reflects at the DEFAULT `maxRecDepth`
here, where `smallD` could not manage even limb B at 50 000 — because the cost is the trip-count
product and this instance's are 1, 1, 2, 1, 1 instead of 2, 4, 20, 16, 16. -/

def witnessEnv : VarEnv :=
  [("P", 1), ("maskBits", 1), ("W1", 1), ("w1", 1), ("D", 2), ("expBase", 0), ("dlogBase", 40),
   ("addrBase", 10), ("ppBase", 20), ("cl", 1), ("w3", 1), ("W3a", 3), ("W3b", 1), ("ell", 1),
   ("resBase", 60), ("helpBase", 80), ("w4", 2), ("W4", 1), ("f", 1), ("accBase", 100),
   ("trunc", 13), ("cb", 0)]

-- ★ the computable shadow first, then the theorem.
-- ⚠ RESTATED from `gApproxModexpTail` to `tailAfterPrimes`, and the negative half is pinned so the
--   restatement cannot be read as a convenience: the whole tail is NOT `dSafe` here either.
#guard FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafeB 109 0 tailAfterPrimes witnessEnv []
#guard ! FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafeB 109 0 gApproxModexpTail witnessEnv []

/-- ⚠⚠★★★★★★ **RESTATED — WAS `tailDSafe_at_witnessEnv : dSafe 109 0 gApproxModexpTail witnessEnv []`.**

    That statement is now FALSE, and not because of a layout constant: `dSafe` on `gLoop3Step`
    reduces to `False`, so no `witnessEnv` and no device width inhabits the WHOLE tail's `dSafe`
    while the prime loop runs.  ⚠ Adding a `recBase` binding and enlarging `dim` was tried and
    measured — still `false` at 120 / 130 / 200, and at `smallD` at 400 / 512 / 1024.

    ★ What is inhabited, and is proved here by the same reflection route, is
    `tailAfterPrimes` — limbs B, C and D of the tail. -/
theorem tailAfterPrimes_dSafe_at_witnessEnv : dSafe 109 0 tailAfterPrimes witnessEnv [] :=
  (FormalRV.Shor.ProgramAdapters.CircMzFragment.dSafeB_iff 109 tailAfterPrimes 0 _ _).mp rfl

/-- …and the scatter band's wire bound at the same instance: `maskBits = 1`, so the only wire is
    `accBase + 3·0 + 1 = 101 < 109`. -/
theorem scatterBand_hw_at_witnessEnv :
    ∀ k, k < (GExpr.var "maskBits").eval witnessEnv [] - (GExpr.lit 0).eval witnessEnv [] →
      0 + scatterWire.eval (("b", (GExpr.lit 0).eval witnessEnv [] + k) :: witnessEnv) [] < 109 := by
  intro k hk
  have : k = 0 := by
    have : k < 1 := hk
    omega
  subst this
  exact (by norm_num : (101 : Nat) < 109)

/-- ⚠⚠★★★★★★ **RESTATED — WAS `gApproxModexpOn_superposition_at_witnessEnv`**, which claimed the
    FROZEN TOP LEVEL's superposition channel unconditionally at this instance.  It applied
    `gApproxModexpOn_superposition`, retracted in §6, and both of its inputs are gone: the tail is
    not `dFrag` and the tail's `dSafe` is uninhabited.

    ★ THE SURVIVING UNCONDITIONAL CLAIM, on the shipped sub-object the name now states: the portion
    of the frozen program AFTER the prime loop transports an arbitrary superposition, with
    `κ h h = 1`, at a concrete instance and with no hypothesis at all.

    ⚠ What this does NOT say, so it cannot be over-quoted: it is not about the Hadamard band, not
    about the prime loop, and therefore not about the algorithm's superposition SOURCE. -/
theorem tailAfterPrimes_pair_channel_at_witnessEnv :
    PairChan 109 [] witnessEnv 0 tailAfterPrimes :=
  tailAfterPrimes_pair_channel 109 0 (by norm_num) witnessEnv []
    tailAfterPrimes_dSafe_at_witnessEnv

/-- ⚠ **AND THE BAND IS NOT ZERO-TRIP HERE EITHER** — `maskBits = 1`, so the Hadamard band emits one
    gate and the channel's input branches, rather than collapsing to the diagonal statement. -/
theorem witnessEnv_band_is_nonempty : 0 < (GExpr.var "maskBits").eval witnessEnv [] := by
  rw [show (GExpr.var "maskBits").eval witnessEnv [] = 1 from rfl]; omega

/-! ### §6h. ⚠⚠★★★★★★ RETRACTED — `tailPrimeLoop_dSafe_forall`, LIMB A's ∀-LAYOUT `dSafe`

This theorem took 18 value facts + 52 `Nat` conditions and concluded
`dSafe dim off tailPrimeLoop env aenv` by transporting `DensityParametric.gOnePrimeOn_dSafe` past
the `"i"` binder.  It is REMOVED, and it is FALSE, not merely unprovable:

* `gOnePrimeOn_dSafe` is itself retracted (`DensityParametric` §21), because `gLoop3StepOn_dSafe` is;
* and `dSafe` on `gLoop3Step` reduces to `False` — `H q ⨾ measure q rslot ⨾ cif rslot (X q)` matches
  NO recogniser once `rslot ≠ q`, and `dSafe`'s catch-all on a bare `.H` is `False`.
  ⇒ so at any `env` with `P ≥ 1` and `W3a ≥ 3` the CONCLUSION is `False` while every hypothesis is
  satisfiable.  Measured: `dSafeB` is `false` for limb A at the §6f witness instance.

★ WHAT SURVIVES: `tailPrimeLoop_dSafe` (§6e) — the loop rule itself — is untouched and still true;
it now simply has an uninhabited body premise.  `eval_var_under_i` is untouched and is the reusable
half of what this proof contributed. -/

/-! ### §6i. ★★★★★ LIMB B, ∀-LAYOUT — the `|P|+1`-th `gLoop1` uncompute

★ The table offset `add (mul (v "P") ePrimeStride) eOffL1` is `private` and cannot be named from
here — and it does not have to be: `tOffE` occurs in `gLoop1On_dSafe` only as a binder and in the
conclusion, **never in a hypothesis**, so `tailLoop1_eq`'s existential witness is passed straight
through.  (The in-repo statement of that fact for the sibling loop is
`DensityParametric.loop4_dSafe_ignores_the_table_offset`.)

⚠ Unlike `gOnePrimeOn_dSafe`, this one IS the parametric lemma, so it carries 18 `AvoidsVar`
side conditions — all discharged by `simp [AvoidsVar, GExpr.freeVars]` because every argument here
is a distinct `GExpr.var`. -/
theorem tailLoop1_dSafe_forall
    (dim off NW WW D EXP DL AD PP : Nat) (env : VarEnv) (aenv : ArrEnv)
    (hbw : (GExpr.var "W1").eval env aenv = NW)
    (hw1 : (GExpr.var "w1").eval env aenv = WW)
    (hdv : (GExpr.var "D").eval env aenv = D)
    (hexp : (GExpr.var "expBase").eval env aenv = EXP)
    (hdlog : (GExpr.var "dlogBase").eval env aenv = DL)
    (hadr : (GExpr.var "addrBase").eval env aenv = AD)
    (hpp : (GExpr.var "ppBase").eval env aenv = PP)
    (hd : 0 < dim) (hWW : 0 < WW) (hD : 1 ≤ D)
    (hppcap : off + PP + 2 ^ WW ≤ dim) (hadcap : off + AD + WW ≤ dim)
    (hdisj : PP + 2 ^ WW ≤ AD ∨ AD + WW ≤ PP)
    (hout : ∀ j, j < D → off + (DL + 3 * j) < dim)
    (hsep : ∀ S j, S < 2 ^ WW → j < D → PP + S ≠ DL + 3 * j)
    (hdlband : ∀ i, i ≤ D → off + DL + (3 * i + 2) < dim)
    (hcas : ∀ jj, jj < NW → ∀ i, i < WW →
      off + (EXP + jj * WW + 1 * i) < dim ∧ off + (AD + 1 * i) < dim
      ∧ EXP + jj * WW + 1 * i ≠ AD + 1 * i) :
    dSafe dim off tailLoop1 env aenv := by
  obtain ⟨tOffE, htl⟩ := tailLoop1_eq
  rw [htl]
  -- ★ `M` is read from the ENVIRONMENT (`hm` is `rfl`), so this statement keeps its signature and
  --   its callers are untouched by the window-truncation repair.
  exact gLoop1On_dSafe dim off NW WW ((GExpr.var "m").eval env aenv) D EXP DL AD PP
    (GExpr.var "W1") (GExpr.var "w1") (GExpr.var "m") (GExpr.var "D") (GExpr.var "expBase")
    (GExpr.var "dlogBase") (GExpr.var "addrBase") (GExpr.var "ppBase") tOffE (GExpr.var "cb")
    env aenv hbw hw1 rfl hdv hexp hdlog hadr hpp
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    hd hWW hD hppcap hadcap hdisj hout hsep hdlband hcas

/-! ### §6j. ★★★★★ LIMB D's CASCADE HALF, ∀-LAYOUT — and the `w1`-width vent conditions it exposes

⚠⚠ **A FINDING, not just a step.**  Limb D's `ventPhaseup` runs at window width `w1`, while every
per-prime vent runs at `w3` or `w4/2`.  So `ventOn_dSafe`'s block — `0 < w1/2` (i.e. `w1 ≥ 2`, where
`gOnePrimeOn_dSafe` supplies only `0 < w1`), plus `hplcap`/`hphcap`/`hdlo`/`hdhi`/`hflip` at width
`w1` — is **supplied by no per-prime obligation anywhere in the column**.  The closing vent imposes
layout conditions the per-prime body never needed, and any ∀-layout limb D must carry them fresh.

★ The CASCADE half needs nothing new: its band is exactly `gOnePrimeOn_dSafe`'s `hcasE` at one `j`,
which §6h already takes.  That half is proved here; the vent half is the hypothesis `hvent`. -/
theorem tailVentBody_dSafe_forall
    (dim off NW1 WW1 EXP AD : Nat) (env : VarEnv) (aenv : ArrEnv) (jv : Nat)
    (vw1 : (GExpr.var "w1").eval env aenv = WW1)
    (vexp : (GExpr.var "expBase").eval env aenv = EXP)
    (vaddr : (GExpr.var "addrBase").eval env aenv = AD)
    (hd : 0 < dim) (hjv : jv < NW1)
    (hcasE : ∀ jj, jj < NW1 → ∀ i, i < WW1 →
      off + (EXP + jj * WW1 + 1 * i) < dim ∧ off + (AD + 1 * i) < dim
      ∧ EXP + jj * WW1 + 1 * i ≠ AD + 1 * i)
    (hvent : dSafe dim off
      (ventOn (GExpr.var "w1") (GExpr.var "D") (GExpr.var "addrBase") (GExpr.var "ppBase")
        (GExpr.add (GExpr.var "ppBase")
          (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2))))
        (GExpr.mul (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.var "w1")))
          (GExpr.lit 4096))
        (GExpr.var "dlogBase") (GExpr.lit 3)) (("j", jv) :: env) aenv) :
    dSafe dim off tailVentBody (("j", jv) :: env) aenv := by
  refine tailVentBody_dSafe_of ?_ hvent
  refine cxCascadeOn_dSafe dim off WW1 1 (EXP + jv * WW1) 1 AD
    (GExpr.var "w1") (GExpr.lit 1)
    (GExpr.add (GExpr.var "expBase") (GExpr.mul (GExpr.var "j") (GExpr.var "w1")))
    (GExpr.lit 1) (GExpr.var "addrBase") (("j", jv) :: env) aenv
    ((eval_var_under_j (by simp) _).trans vw1) rfl ?_ rfl
    ((eval_var_under_j (by simp) _).trans vaddr)
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    hd (fun i hi => hcasE jv hjv i hi)
  · show (GExpr.var "expBase").eval (("j", jv) :: env) aenv
          + (GExpr.var "j").eval (("j", jv) :: env) aenv
            * (GExpr.var "w1").eval (("j", jv) :: env) aenv = EXP + jv * WW1
    rw [(eval_var_under_j (by simp) _).trans vexp, (eval_var_under_j (by simp) _).trans vw1,
      show (GExpr.var "j").eval (("j", jv) :: env) aenv = jv from rfl]

/-- ★★★★★ **AND THE VENT HALF** — every hypothesis below at width `w1` is one the per-prime column
    never states.  The `tOffE` argument (`j·2^w1·4096`) is again unconstrained, so the `j`-dependence
    costs nothing. -/
theorem tailVentBody_vent_dSafe_forall
    (dim off WW1 D AD PP DL : Nat) (env : VarEnv) (aenv : ArrEnv) (jv : Nat)
    (vw1 : (GExpr.var "w1").eval env aenv = WW1)
    (vD : (GExpr.var "D").eval env aenv = D)
    (vaddr : (GExpr.var "addrBase").eval env aenv = AD)
    (vpp : (GExpr.var "ppBase").eval env aenv = PP)
    (vdlog : (GExpr.var "dlogBase").eval env aenv = DL)
    (hd : 0 < dim) (hNlo : 0 < WW1 / 2) (hNhi : 0 < WW1 - WW1 / 2)
    (hplcap : off + PP + 2 ^ (WW1 / 2) ≤ dim)
    (hphcap : off + (PP + 2 ^ (WW1 / 2)) + 2 ^ (WW1 - WW1 / 2) ≤ dim)
    (hadrlo : off + AD + WW1 / 2 ≤ dim)
    (hadrhi : off + (AD + WW1 / 2) + (WW1 - WW1 / 2) ≤ dim)
    (hdlo : PP + 2 ^ (WW1 / 2) ≤ AD ∨ AD + WW1 / 2 ≤ PP)
    (hdhi : (PP + 2 ^ (WW1 / 2)) + 2 ^ (WW1 - WW1 / 2) ≤ AD + WW1 / 2
      ∨ (AD + WW1 / 2) + (WW1 - WW1 / 2) ≤ PP + 2 ^ (WW1 / 2))
    (hguard : ∀ b, b < D → off + (DL + 3 * b) < dim)
    (hflip : ∀ mL mH, mL < 2 ^ (WW1 / 2) → mH < 2 ^ (WW1 - WW1 / 2) →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ (WW1 / 2)) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ (WW1 / 2)) + mH) :
    dSafe dim off
      (ventOn (GExpr.var "w1") (GExpr.var "D") (GExpr.var "addrBase") (GExpr.var "ppBase")
        (GExpr.add (GExpr.var "ppBase")
          (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2))))
        (GExpr.mul (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.var "w1")))
          (GExpr.lit 4096))
        (GExpr.var "dlogBase") (GExpr.lit 3)) (("j", jv) :: env) aenv := by
  refine ventOn_dSafe dim off WW1 D AD PP (PP + 2 ^ (WW1 / 2)) DL 3
    (GExpr.var "w1") (GExpr.var "D") (GExpr.var "addrBase") (GExpr.var "ppBase")
    (GExpr.add (GExpr.var "ppBase")
      (GExpr.pow (GExpr.lit 2) (GExpr.div (GExpr.var "w1") (GExpr.lit 2))))
    (GExpr.mul (GExpr.mul (GExpr.var "j") (GExpr.pow (GExpr.lit 2) (GExpr.var "w1")))
      (GExpr.lit 4096))
    (GExpr.var "dlogBase") (GExpr.lit 3) (("j", jv) :: env) aenv
    ((eval_var_under_j (by simp) _).trans vw1) ((eval_var_under_j (by simp) _).trans vD)
    ((eval_var_under_j (by simp) _).trans vaddr) ((eval_var_under_j (by simp) _).trans vpp)
    ?_ ((eval_var_under_j (by simp) _).trans vdlog) rfl
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    hd hNlo hNhi hplcap hphcap hadrlo hadrhi hdlo hdhi hguard hflip
  · show (GExpr.var "ppBase").eval (("j", jv) :: env) aenv
          + 2 ^ ((GExpr.var "w1").eval (("j", jv) :: env) aenv / 2)
        = PP + 2 ^ (WW1 / 2)
    rw [(eval_var_under_j (by simp) _).trans vpp, (eval_var_under_j (by simp) _).trans vw1]

/-- ★★★★★★ **LIMB D, ∀-LAYOUT, WHOLE.**  Cascade half from `hcasE` (shared with §6h), vent half from
    the `w1`-width block the per-prime column does not state. -/
theorem tailVentLoop_dSafe_forall
    (dim off NW1 WW1 EXP AD PP DL D : Nat) (env : VarEnv) (aenv : ArrEnv)
    (vW1 : (GExpr.var "W1").eval env aenv = NW1)
    (vw1 : (GExpr.var "w1").eval env aenv = WW1)
    (vexp : (GExpr.var "expBase").eval env aenv = EXP)
    (vaddr : (GExpr.var "addrBase").eval env aenv = AD)
    (vpp : (GExpr.var "ppBase").eval env aenv = PP)
    (vdlog : (GExpr.var "dlogBase").eval env aenv = DL)
    (vD : (GExpr.var "D").eval env aenv = D)
    (hd : 0 < dim)
    (hcasE : ∀ jj, jj < NW1 → ∀ i, i < WW1 →
      off + (EXP + jj * WW1 + 1 * i) < dim ∧ off + (AD + 1 * i) < dim
      ∧ EXP + jj * WW1 + 1 * i ≠ AD + 1 * i)
    (hNlo : 0 < WW1 / 2) (hNhi : 0 < WW1 - WW1 / 2)
    (hplcap : off + PP + 2 ^ (WW1 / 2) ≤ dim)
    (hphcap : off + (PP + 2 ^ (WW1 / 2)) + 2 ^ (WW1 - WW1 / 2) ≤ dim)
    (hadrlo : off + AD + WW1 / 2 ≤ dim)
    (hadrhi : off + (AD + WW1 / 2) + (WW1 - WW1 / 2) ≤ dim)
    (hdlo : PP + 2 ^ (WW1 / 2) ≤ AD ∨ AD + WW1 / 2 ≤ PP)
    (hdhi : (PP + 2 ^ (WW1 / 2)) + 2 ^ (WW1 - WW1 / 2) ≤ AD + WW1 / 2
      ∨ (AD + WW1 / 2) + (WW1 - WW1 / 2) ≤ PP + 2 ^ (WW1 / 2))
    (hguard : ∀ b, b < D → off + (DL + 3 * b) < dim)
    (hflip : ∀ mL mH, mL < 2 ^ (WW1 / 2) → mH < 2 ^ (WW1 - WW1 / 2) →
      off + (PP + mL) < dim ∧ off + ((PP + 2 ^ (WW1 / 2)) + mH) < dim
      ∧ PP + mL ≠ (PP + 2 ^ (WW1 / 2)) + mH) :
    dSafe dim off tailVentLoop env aenv := by
  rw [tailVentLoop_forRange]
  refine dSafe_forRange_of hd (fun k hk => ?_)
  have h0 : (GExpr.lit 0).eval env aenv = 0 := rfl
  rw [vW1, h0] at hk
  have hjv : (GExpr.lit 0).eval env aenv + k < NW1 := by rw [h0]; omega
  exact tailVentBody_dSafe_forall dim off NW1 WW1 EXP AD env aenv _ vw1 vexp vaddr hd hjv hcasE
    (tailVentBody_vent_dSafe_forall dim off WW1 D AD PP DL env aenv _ vw1 vD vaddr vpp vdlog
      hd hNlo hNhi hplcap hphcap hadrlo hadrhi hdlo hdhi hguard hflip)

/-! ## §7. Verifier gate -/

#verify_clean scatter_band_is_the_frozen_one
#verify_clean gApproxModexpTail_not_dFrag
#verify_clean scatterBand_not_dFrag
#verify_clean scatter_band_widths
#verify_clean scatter_band_is_not_zero_trip
#verify_clean gApproxModexpTail_split
#verify_clean gApproxModexpTail_dSafe_of
#verify_clean gApproxModexpTail_split_at_primes
#verify_clean tailPrimeLoop_not_dFrag
#verify_clean tailLoop1_dFrag
#verify_clean tailMz_dFrag
#verify_clean tailVentLoop_dFrag
#verify_clean tailAfterPrimes_dFrag
#verify_clean tailAfterPrimes_dSafe_of
#verify_clean tailAfterPrimes_pair_channel
#verify_clean tailPrimeLoop_eq
#verify_clean tailLoop1_eq
#verify_clean tailMz_eq
#verify_clean tailVentLoop_eq
#verify_clean tailVentLoop_forRange
#verify_clean tailVentBody_eq
#verify_clean tailMz_dSafe
#verify_clean tailPrimeLoop_dSafe
#verify_clean tailVentLoop_dSafe
#verify_clean tailVentBody_dSafe_of
#verify_clean tailMz_dSafe_at_smallD
#verify_clean eval_var_under_i
#verify_clean eval_var_under_j
#verify_clean tailAfterPrimes_dSafe_at_witnessEnv
#verify_clean scatterBand_hw_at_witnessEnv
#verify_clean tailAfterPrimes_pair_channel_at_witnessEnv
#verify_clean witnessEnv_band_is_nonempty
#verify_clean tailLoop1_dSafe_forall
#verify_clean tailVentBody_dSafe_forall
#verify_clean tailVentBody_vent_dSafe_forall
#verify_clean tailVentLoop_dSafe_forall

#verify_clean cxCascadeOn_superposition
#verify_clean ppBuildOn_superposition
#verify_clean cxCascadeOn_dRev
#verify_clean ppBuildOn_dRev
#verify_clean mxSweepOn_not_dRev
#verify_clean gOnePrimeOn_not_dRev
#verify_clean gLoop1On_pair_channel
#verify_clean gLoop2On_pair_channel
#verify_clean gUnloop2On_pair_channel
#verify_clean gLoop4On_pair_channel
#verify_clean mxSweepOn_pair_channel

/-! ## ★★★★★★ §N. `ventCorrectAt` — THE PHASE COLUMN, ANCHORED TO THE QUOTED GADGET

`CircPairRail`'s vent column (`embedU_Rz_pair` → `ventCell_pair` → `ventChain_pair` →
`ventLoop_pair`) is stated over the SYNTACTIC SHAPE `forRange v 0 hi (cif m (Z t))` for arbitrary
guard/target expressions.  That module is in `Semantics/` and must not import the G25 program, so
the shape is where it has to stop.

This section supplies the missing half: the shipped `ventCorrectAt` body, QUOTED FROM `envD`, IS
that shape.  Without this anchor the phase theorem is about a lookalike — the exact failure
`g25-self-audit-findings` records ("if I deleted the module, would this compile?"). -/

/-- The frozen `ventCorrectAt` body, quoted from the environment (same idiom as
    `Release.gidneyModAddBackBody`). -/
def ventCorrectAtBody : Circ :=
  ((envD.filter (·.name == "ventCorrectAt")).map (·.body)).headD Circ.skip

/-- ★★★★★ **THE SHIPPED GADGET IS THE SHAPE THE PHASE THEOREM COVERS**, by `rfl`.
    `Gidney2025Vocab.lean:293-295`. -/
theorem ventCorrectAtBody_is_the_vent_loop :
    ventCorrectAtBody
      = Circ.forRange "b" (GExpr.lit 0) (GExpr.var "width")
          (ventCellCirc
            (GExpr.add (GExpr.var "mBase") (GExpr.mul (GExpr.var "stride") (GExpr.var "b")))
            (GExpr.add (GExpr.var "tgtBase")
              (GExpr.mul (GExpr.var "tgtStride") (GExpr.var "b")))) := rfl

/-- ⚠★★★ **ANTI-VACUITY: the quoted body is not `Circ.skip`.**  `headD Circ.skip` would silently
    return `skip` if the gadget name were ever misspelled or removed, and every theorem above would
    still compile — about the empty circuit. -/
theorem ventCorrectAtBody_is_not_skip : ventCorrectAtBody ≠ Circ.skip := by
  rw [ventCorrectAtBody_is_the_vent_loop]; exact fun h => Circ.noConfusion h

/-- ★★★★★★ **`ventCorrectAt` AT PAIR STRENGTH, ON THE QUOTED SHIPPED BODY.**  The vent's action on
    `|f⟩⟨g|` is the PRODUCT of its per-cell coefficients — an equation with a NAMED κ.

    ⇒ py:297-298 `qpu.cz(Q_helper, phase_mask)`, the paper's optimization #4, now has a phase
    postcondition rather than a structural one.  ★ Contrast the `PairChan` column above, whose `κ`
    is existential and admits total dephasing. -/
theorem ventCorrectAtBody_pair (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (hwire : ∀ k, k < (GExpr.var "width").eval env aenv →
      off + (GExpr.add (GExpr.var "mBase")
              (GExpr.mul (GExpr.var "stride") (GExpr.var "b"))).eval
              (("b", 0 + k) :: env) aenv < dim
      ∧ off + (GExpr.add (GExpr.var "tgtBase")
              (GExpr.mul (GExpr.var "tgtStride") (GExpr.var "b"))).eval
              (("b", 0 + k) :: env) aenv < dim)
    (C : BaseCom dim)
    (hC : ventCorrectAtBody.toBaseCom aenv dim env off = some C)
    (f g : Nat → Bool) :
    c_eval C (outerOf dim f g)
      = ((List.range ((GExpr.var "width").eval env aenv)).map (fun k =>
           ventCellKappa
             (off + (GExpr.add (GExpr.var "mBase")
               (GExpr.mul (GExpr.var "stride") (GExpr.var "b"))).eval (("b", 0 + k) :: env) aenv)
             (off + (GExpr.add (GExpr.var "tgtBase")
               (GExpr.mul (GExpr.var "tgtStride") (GExpr.var "b"))).eval (("b", 0 + k) :: env) aenv)
             f g)).prod
        • outerOf dim f g := by
  rw [ventCorrectAtBody_is_the_vent_loop] at hC
  exact ventLoop_pair dim aenv env off "b" (GExpr.var "width") _ _ hwire C hC f g

#verify_clean ventCorrectAtBody_is_the_vent_loop
#verify_clean ventCorrectAtBody_is_not_skip
#verify_clean ventCorrectAtBody_pair

end FormalRV.Shor.ProgramAdapters.Gidney2025.ShippedGadgetSuperposition
