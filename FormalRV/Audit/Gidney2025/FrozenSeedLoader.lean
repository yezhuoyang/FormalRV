/-
  FormalRV.Audit.Gidney2025.FrozenSeedLoader — **THE MISSING LOADER: giving the frozen parametric
  program a seed-indexed input family.**

  ## Why this file exists

  Phase A reduced the Clean end-to-end chain to a `psiOut`-level interface
  (`CleanEndToEndViaPin.ourClean_hdef_from_pin_of_psi`).  Its central binder is

      psiOut : Nat → Nat → Nat → (Nat → Bool)          -- (exponent x, exponent y, seed s) ↦ output

  and on the Gate side it is built as `fun x y s => Gate.applyNat O (seedIn (x + 2^nx*y) s)` — a
  semantics COMPOSED WITH AN INPUT LOADER `seedIn`.  ⚠ The frozen column has the first half and
  **not the second**: exhaustive grep finds nothing of type `Nat → Nat → Nat → (Nat → Bool)` in
  `FormalRV/Shor/`, and the frozen program does not RECEIVE a seed — it MANUFACTURES one, because
  `gApproxModexp`'s first statement is a Hadamard scatter band
  (`Gidney2025Direct.lean:1365`, py:23-27 `scatter=True`).

  ★ But the band is separable, and that is already proved:

      ShippedGadgetSuperposition.scatter_band_is_the_frozen_one
        : Circ.expand envD 7 gApproxModexp = Circ.seq scatterBand gApproxModexpTail   -- rfl
      ⚠ RETRACTED: `gApproxModexpTail_dFrag` and `tailDSafe_at_witnessEnv` are GONE — the tail is
      NOT in the fragment and its `dSafe` is uninhabited (limb 6 of `gLoop3Step` records its X-basis
      release to a classical slot).  What survives, and is all this loader needs:
      ShippedGadgetSuperposition.gApproxModexpTail_not_dFrag : dFrag gApproxModexpTail = false
      ShippedGadgetSuperposition.tailAfterPrimes_dFrag : dFrag tailAfterPrimes = true       -- rfl
      ShippedGadgetSuperposition.tailAfterPrimes_dSafe_at_witnessEnv : dSafe 109 0 … -- reflected

  so `dSem aenv off gApproxModexpTail env : (Nat → Bool) → (Nat → Bool)` is a total, named,
  one-argument readout for **everything in the modexp except the H seed band** — and the band's job
  is exactly to place a seed.  Supplying the seed EXPLICITLY as a loader therefore recovers the
  missing argument without changing the program.

  ## What is here

  §1 the seed band's wire arithmetic, taken from the frozen program's own `valAt`, which is
  **STRIDE-3** (`valAt b k = b + 3k + 1`, `Gidney2025Direct.lean:777`) — NOT the contiguous band the
  Clean interface assumes.  §2 the loader `seedLoad`, §3 its read-back laws, §4 **injectivity in the
  seed** with a refuting control showing the width hypothesis is load-bearing.

  ## ⚠ What this does NOT do

  It does not discharge any Clean obligation.  In particular it does NOT bridge the stride-3 band to
  the contiguous `accBase4 + i` band that `hQpsi` and `OurPsiSeedSwapOffQBand` are phrased over —
  §1 makes that mismatch explicit and machine-checked rather than papering over it.  Nor does it
  touch `hQpsi`'s separate and independent blocker, the prime-blindness of `ourReadout`
  (`ReadoutPrimeBlindness.lean`).
-/
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.FrozenSeedLoader

/-! ## §1. THE SEED BAND IS STRIDE-3

`gApproxModexp`'s scatter band is `forRange "b" 0 maskBits (H (valAt accBase b))`
(`Gidney2025Direct.lean:1365`), and the frozen program's own value-wire function is
`valAt b k = b + (3k + 1)` (`:777`).  So the seed occupies wires `accBase + 3b + 1`, with the
carry/flag wires of the stride-3 register interleaved between them. -/

/-- Value wire `b` of the frozen stride-3 accumulator — the wire the scatter band Hadamards. -/
def seedWire (accBase b : Nat) : Nat := accBase + (3 * b + 1)

/-- ⚠ **THE BAND IS NOT CONTIGUOUS.**  Consecutive seed wires are three apart, so the two wires
    between them belong to the register's carry/flag positions and are NOT seed bits.

    This is the machine-checked form of the layout mismatch with the Clean interface, whose
    `hQpsi` reads `psiOut … (accBase4 + i)` and whose `OurPsiSeedSwapOffQBand` complements the
    CONTIGUOUS interval `[accBase, accBase + (n+1))`. -/
theorem seedWire_stride_three (accBase b : Nat) :
    seedWire accBase (b + 1) = seedWire accBase b + 3 := by
  unfold seedWire; omega

/-- …and so the band skips wires: `accBase + 2` lies strictly between seed wires `0` and `1`, and
    is not a seed wire at all.  A refuting control for any "the band is contiguous" reading. -/
theorem seedWire_skips (accBase : Nat) :
    seedWire accBase 0 < accBase + 2 ∧ accBase + 2 < seedWire accBase 1 := by
  unfold seedWire; omega

/-- The band is injective in the bit index, which is what makes the loader below well defined. -/
theorem seedWire_injective (accBase b b' : Nat) (h : seedWire accBase b = seedWire accBase b') :
    b = b' := by
  unfold seedWire at h; omega

/-! ## §2. THE LOADER

`seedLoad base accBase maskBits s` writes bit `b` of `s` onto wire `seedWire accBase b` for every
`b < maskBits`, and leaves every other wire at `base`. -/

/-- Recover the seed-bit index of a wire, if it is one of the band's wires. -/
def seedIdx? (accBase maskBits p : Nat) : Option Nat :=
  if accBase + 1 ≤ p ∧ (p - accBase - 1) % 3 = 0 ∧ (p - accBase - 1) / 3 < maskBits then
    some ((p - accBase - 1) / 3)
  else
    none

/-- ★★★★★ **THE MISSING OBJECT.**  A seed-indexed input family for the frozen program: the
    accumulator band carries `s`, everything else carries `base`.

    Composing this with the tail's `dSem` gives a function of the shape the Clean interface's
    `psiOut` binder demands — see `frozenPsiShape` below. -/
def seedLoad (base : Nat → Bool) (accBase maskBits s : Nat) : Nat → Bool :=
  fun p =>
    match seedIdx? accBase maskBits p with
    | some b => s.testBit b
    | none   => base p

/-! ## §3. READ-BACK LAWS -/

/-- On the band, the loader reads back exactly the seed's bits. -/
theorem seedLoad_on_band
    (base : Nat → Bool) (accBase maskBits s b : Nat) (hb : b < maskBits) :
    seedLoad base accBase maskBits s (seedWire accBase b) = s.testBit b := by
  unfold seedLoad seedIdx? seedWire
  have h1 : accBase + (3 * b + 1) - accBase - 1 = 3 * b := by omega
  rw [h1]
  have h2 : 3 * b % 3 = 0 := by omega
  have h3 : 3 * b / 3 = b := by omega
  simp [h2, h3, hb]

/-- Off the band the loader is the base state — in particular on the interleaved carry/flag wires
    the stride-3 layout leaves between seed bits. -/
theorem seedLoad_off_band
    (base : Nat → Bool) (accBase maskBits s p : Nat) (hp : seedIdx? accBase maskBits p = none) :
    seedLoad base accBase maskBits s p = base p := by
  unfold seedLoad; rw [hp]

/-- ★★ The wire `accBase + 2` — between seed bits `0` and `1` — is NOT loaded. This is the read-back
    form of `seedWire_skips`, and it is what a contiguous-band reading would get wrong. -/
theorem seedLoad_skips_the_gap
    (base : Nat → Bool) (accBase maskBits s : Nat) :
    seedLoad base accBase maskBits s (accBase + 2) = base (accBase + 2) := by
  apply seedLoad_off_band
  unfold seedIdx?
  have h1 : accBase + 2 - accBase - 1 = 1 := by omega
  simp [h1]

/-! ## §4. INJECTIVITY IN THE SEED

The Clean chain sweeps `s < W` and treats distinct seeds as distinct branches.  For that sweep to
be faithful the loader must be injective on `s < 2 ^ maskBits`. -/

/-- ★★★★★ **DISTINCT SEEDS LOAD DISTINCT STATES**, provided the seed fits the band.

    ⇒ the branch label of the frozen H band determines the seed value, which is the fact no
    existing theorem supplied (the superposition family's index was only ever `∃`-bound). -/
theorem seedLoad_injective
    (base : Nat → Bool) (accBase maskBits s s' : Nat)
    (hs : s < 2 ^ maskBits) (hs' : s' < 2 ^ maskBits)
    (h : seedLoad base accBase maskBits s = seedLoad base accBase maskBits s') :
    s = s' := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < maskBits
  · have := congrFun h (seedWire accBase b)
    rwa [seedLoad_on_band base accBase maskBits s b hb,
         seedLoad_on_band base accBase maskBits s' b hb] at this
  · push_neg at hb
    have hpow : (2 : Nat) ^ maskBits ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs' hpow)]

/-- ⚠ **REFUTING CONTROL — the width hypothesis is LOAD-BEARING.**  Without `s < 2 ^ maskBits` the
    loader is NOT injective: at `maskBits = 1` the seeds `0` and `2` agree on bit `0`, hence load
    identical states, yet differ.

    ⇒ any use of the seed sweep must carry `W ≤ 2 ^ maskBits`, or distinct branches collapse. -/
theorem seedLoad_not_injective_without_width (base : Nat → Bool) (accBase : Nat) :
    seedLoad base accBase 1 0 = seedLoad base accBase 1 2 ∧ (0 : Nat) ≠ 2 := by
  constructor
  · funext p
    unfold seedLoad
    cases hidx : seedIdx? accBase 1 p with
    | none => rfl
    | some b =>
      have hb : b = 0 := by
        unfold seedIdx? at hidx
        split at hidx
        · next hcond => simp only [Option.some.injEq] at hidx; omega
        · exact absurd hidx (by simp)
      subst hb; rfl
  · omega

/-! ## §5. THE SHAPE THE INTERFACE WANTS

Composing the loader with any one-argument output map gives a `psiOut`-shaped family.  Stated
generically in the map, so this file commits to no particular semantics. -/

/-- ★★★ `psiOut`, assembled: exponents `x`, `y` fix the base state, the seed `s` is loaded onto the
    band, and `out` is the program's output map (intended: `dSem aenv off gApproxModexpTail env`).

    This has EXACTLY the type of the Clean interface's `psiOut` binder. -/
def frozenPsiShape
    (out : (Nat → Bool) → (Nat → Bool)) (baseOf : Nat → Nat → (Nat → Bool))
    (accBase maskBits : Nat) : Nat → Nat → Nat → (Nat → Bool) :=
  fun x y s => out (seedLoad (baseOf x y) accBase maskBits s)

/-- ★★ **AND IT INHERITS SEED-INJECTIVITY WHEN `out` IS INJECTIVE.**  So the branch-to-seed
    correspondence survives the program, for any injective output map.

    ⚠ Whether the frozen program's actual output map IS injective is NOT settled here — it is one of
    the obligations Phase B still owes. -/
theorem frozenPsiShape_injective_of_injective
    (out : (Nat → Bool) → (Nat → Bool)) (baseOf : Nat → Nat → (Nat → Bool))
    (accBase maskBits : Nat) (hout : Function.Injective out)
    (x y s s' : Nat) (hs : s < 2 ^ maskBits) (hs' : s' < 2 ^ maskBits)
    (h : frozenPsiShape out baseOf accBase maskBits x y s
       = frozenPsiShape out baseOf accBase maskBits x y s') :
    s = s' :=
  seedLoad_injective (baseOf x y) accBase maskBits s s' hs hs' (hout h)

/-! ## §6. Verifier gate -/

#verify_clean seedWire_stride_three
#verify_clean seedWire_skips
#verify_clean seedWire_injective
#verify_clean seedLoad_on_band
#verify_clean seedLoad_off_band
#verify_clean seedLoad_skips_the_gap
#verify_clean seedLoad_injective
#verify_clean seedLoad_not_injective_without_width
#verify_clean frozenPsiShape_injective_of_injective

end FormalRV.Audit.Gidney2025.FrozenSeedLoader
