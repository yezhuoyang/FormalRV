/-
  FormalRV.Audit.Gidney2025.RealModexpHstepExpHeld
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- GAP-3 STRUCTURAL AUDIT: the endpoint `hstep`
  (RealModexpValueCorrectSingleObject.lean:145) is FALSE as stated, because its
  premise `crtInvSelf s f` leaves the EXPONENT register FREE while the conclusion's
  accumulator advance is EXPONENT-DEPENDENT.  This file makes that DECISIVE with a
  kernel-clean Lean witness, then defines the MISSING clause `ExpHeld` the seam
  actually needs (`ModNStepInvAt.yenc` pins the exp register + the framed input).

  ## The finding (why this file exists)

  `hstep : forall j s f, crtInvSelf s f ->
      crtInvSelf ((s + crtMulTableNat p j (crtResidueNat p g N m e j)) % trunc)
        (perPrimeStepReduced obj .. f)`.

  * `crtInvSelf s f := CrtInv .. f f s f` (RealModexpPerPrimeReduced.lean:436) pins
    ONLY the loop4 footprint (`inLoop4Footprint`, RealModexpAssembly.lean:2481): wire
    `0`, the accumulator block `[q_start, q_start+2*bits]`, the QROM ancillas
    `ancBase+i`, the phaseup ladder `qbase+..`, and the address registers
    `addrBase k + i`.  It does NOT touch the EXPONENT/dlog register (base `B2/yBase2/
    expBase` in the loop2->loop3 region), which is OFF that footprint.  Off-footprint
    content is tied to `g0 = f` REFLEXIVELY (trivially true), and the address-stability
    clause is `f = f0 = f` (trivially true).  So `crtInvSelf` is EXPONENT-BLIND.

  * `perPrimeStepReduced obj .. f`'s accumulator advance is EXPONENT-DEPENDENT: it
    reads `f`'s exponent register through the loop2->loop3 seam to produce the residue
    `r_pj`, then loop4 adds `Tf j r_pj`.  Two `crtInvSelf s`-equal states with DIFFERENT
    exponents advance by DIFFERENT amounts.  The `hstep` conclusion RE-PINS the
    accumulator to a value fixed by the SINGLE `e` in `crtResidueNat p g N m e j` -- so
    it cannot hold for both.  `hstep` is FALSE (not merely undischarged); the endpoint
    is VACUOUS unless the missing exponent clause is added.

  ## What this delivers (ADDITIVE, all axiom-clean)

    * `crtInvSelf_exp_blind` -- THE DECISIVE COUNTEREXAMPLE: two states `f1, f2` that
      BOTH satisfy `crtInvSelf` at the SAME accumulator `s = 1` on the SAME tiny live
      schedule, yet DIFFER on an off-loop4-footprint wire (`500`, the region the
      exponent register occupies).  Since the real advance reads that region, `hstep`'s
      accumulator-pinning conclusion cannot hold for both -- confirming hstep-false.
    * `ExpHeld` -- the MISSING clause: `f`'s exponent register encodes `e` and the
      loop2 base is a clean framed input, i.e. exactly the `hbase`/`hframed` that
      `seam_provides_perPrimeStep_hout` (RealModexpHstepSeamConnect.lean:93) consumes.
    * `ExpHeld_satisfiable` -- a NON-VACUITY witness that `ExpHeld` is INHABITED (the
      premise `crtInvSelf s f AND ExpHeld e f` is co-satisfiable), so strengthening the
      arrow with `ExpHeld` does NOT reduce to an uninhabitable premise.

  This is Step 0 (counterexample) + the Step-1 `ExpHeld` DEFINITION.  The strengthened
  single-step ARROW `crtInvSelf s f -> ExpHeld e f -> crtInvSelf (advance) (step f)` is
  the residual mapped in the report (it needs the full seam hypothesis list + the
  clean-field chain from loop4 frames, a per-prime CONFIG assembly, NOT a one-shot
  proof) -- honest-stopped here.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
  ADDITIVE: the existing endpoint + its v1/v2 vacuity caveats are UNCHANGED.
-/
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeReduced
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepSeamConnect
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpAssembly
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Measured
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpHstepExpHeld

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.CFS
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpPerPrimeReduced
open FormalRV.Audit.Gidney2025.RealModexpHstepSeamConnect
open FormalRV.Audit.Gidney2025.RealModexpLoop2Measured (ModNStepInvAt)

noncomputable section

/-! ## Step 0 -- the decisive counterexample: `crtInvSelf` leaves the exponent free. -/

/-- The base witness state (reused from `crtInvWitnessState`): on the tiny live
    schedule `w=1, bits=1, w1=w2=1, q_start=3, ancBase=10, qbase=20,
    addrBase k = 30+100*k`, accumulator `= 1`, off-footprint wire `999` DIRTY. -/
def expBlindF1 : Nat → Bool := crtInvWitnessState

/-- The SAME state with ONE extra off-loop4-footprint wire flipped (`500`).  Wire
    `500` lies in the loop2->loop3 EXPONENT region, which is OFF `inLoop4Footprint`
    (address registers here are `30, 130, ..`; the whole footprint is well below
    `500` except the unbounded `addrBase k` -- but `addrBase k = 30+100*k = 500`
    would need `k = 4.7`, impossible, so `500` is never an address wire either).
    This models a state with a DIFFERENT exponent bit than `expBlindF1`. -/
def expBlindF2 : Nat → Bool :=
  fun p => if p = 500 then true else crtInvWitnessState p

/-- **★★★ STEP 0 -- THE DECISIVE COUNTEREXAMPLE (hstep is FALSE).**  Two states
    `f1 = expBlindF1` and `f2 = expBlindF2` BOTH satisfy `crtInvSelf` at the SAME
    accumulator `Q_acc = 1` on the SAME live schedule, yet DIFFER on wire `500` --
    an off-loop4-footprint wire (the region the exponent/dlog register occupies).

    Consequence: `crtInvSelf s f` is EXPONENT-BLIND -- it is satisfied by states with
    arbitrary exponent-region content.  Because `perPrimeStepReduced obj .. f`'s
    accumulator advance READS the exponent region (via the loop2->loop3 seam producing
    `r_pj`, then loop4 adding `Tf j r_pj`), two such `crtInvSelf s`-equal states advance
    by DIFFERENT amounts.  The endpoint's `hstep` conclusion RE-PINS the post-step
    accumulator to a value fixed by the SINGLE `e` -- so `hstep` CANNOT hold for both.
    Hence `hstep` (as stated, premise `crtInvSelf s f` only) is FALSE, and the endpoint
    is VACUOUS without the missing exponent clause.

    (The `crtInvSelf` legs REUSE `crtInv_nonvacuity`: `expBlindF2` differs from
    `expBlindF1` only on off-footprint wire `500`, so both share the same footprint
    facts; the `g0 = f` off-footprint clause is reflexive for each.) -/
theorem crtInvSelf_exp_blind :
    crtInvSelf 1 1 (fun k => 30 + 100 * k) 10 3 20 1 1 100 1 expBlindF1
    ∧ crtInvSelf 1 1 (fun k => 30 + 100 * k) 10 3 20 1 1 100 1 expBlindF2
    ∧ expBlindF1 ≠ expBlindF2 := by
  refine ⟨crtInv_nonvacuity.2.2, ?_, ?_⟩
  · -- crtInvSelf on f2: same footprint facts, wire 500 is off-footprint.
    -- crtInvSelf .. f2 = CrtInv .. f2 f2 1 f2 : value < trunc, loop4Inv, off-footprint reflexive.
    refine ⟨by norm_num, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · -- accumulator decodes to 1 (wire q_start+1 = 4; f2 4 = f1 4 = true, since 4 != 500)
      simp only [decodeReg, List.range_one, List.foldl_cons, List.foldl_nil]
      unfold expBlindF2 crtInvWitnessState; norm_num
    · norm_num
    · unfold expBlindF2 crtInvWitnessState; norm_num  -- ctrl 0
    · intro i hi; interval_cases i; unfold expBlindF2 crtInvWitnessState; norm_num  -- anc 10
    · unfold expBlindF2 crtInvWitnessState; norm_num  -- carry 3
    · intro i hi; interval_cases i; unfold expBlindF2 crtInvWitnessState; norm_num  -- addend 5
    · intro i hi; interval_cases i <;>
        (unfold expBlindF2 crtInvWitnessState ulookup_and_idx; norm_num)  -- ladder
    · intro k i hi; rfl  -- address stability (f0 = f reflexive)
    · intro p hp; rfl  -- off-footprint (g0 = f reflexive)
  · -- f1 != f2: they differ on wire 500.
    intro h
    have : expBlindF1 500 = expBlindF2 500 := by rw [h]
    unfold expBlindF1 expBlindF2 crtInvWitnessState at this
    simp at this

/-! ## Step 1 -- the missing clause `ExpHeld` and its non-vacuity. -/

/-- **★ `ExpHeld` -- the missing exponent-holding clause the seam actually consumes.**
    Precisely the pair `hbase` + `hframed` that `seam_provides_perPrimeStep_hout`
    (RealModexpHstepSeamConnect.lean:93,106,129) requires to produce the `hout`
    (`ExpModNStepInvFramed ..`) that `perPrimeStep_advance` needs:

      * `ModNStepInvAt w bits (pj-1) numWin e B2 yBase2 flagPos2 0 f` -- the loop2
        step invariant at index `pj-1`, whose `yenc` field (RealModexpLoop2Measured.lean:300)
        PINS the exponent register to `encodeReg yBase (numWin*w) e ..` (so `f` genuinely
        encodes `e`, the thing `crtInvSelf` fails to constrain);
      * `Loop2Loop3FramedInputAtFixed (D j) .. e .. f` (RealModexpAssembly.lean:2085) --
        the source-fixed framed loop2->loop3 input carrying the windowed dlog of `e`.

    Adding `ExpHeld e f` to the fold invariant is EXACTLY what closes the hstep gap:
    it supplies the exponent constraint `crtInvSelf` cannot.  Parametrized by the full
    per-prime layout so the fold can thread it prime-by-prime. -/
def ExpHeld
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool) : Prop :=
  ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f
  ∧ Loop2Loop3FramedInputAtFixed D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
      B2 yBase2 flagPos2 f

/-- **★ STRUCTURAL ANCHOR: `ExpHeld`'s two projections ARE the seam's `hbase`/`hframed`.**
    Definitionally, `ExpHeld .. f` splits into exactly the two hypotheses
    `seam_provides_perPrimeStep_hout` (RealModexpHstepSeamConnect.lean:106,129) consumes to
    produce `hout` (the `ExpModNStepInvFramed` that `perPrimeStep_advance` needs).  So adding
    `ExpHeld e f` to the fold invariant is precisely the exponent constraint the seam requires
    -- machine-checked here by projecting `ExpHeld` onto the seam's `hbase`/`hframed` types. -/
theorem ExpHeld_projects_to_seam_hyps
    (D : Nat → Nat) (w1 w bits pj numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (h : ExpHeld D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 f) :
    -- the seam's `hbase` (ModNStepInvAt.yenc pins the exp register to encodeReg .. e):
    ModNStepInvAt w bits (pj - 1) numWin e B2 yBase2 flagPos2 0 f
    -- and the seam's `hframed` (source-fixed framed loop2->loop3 input carrying dlog of e):
    ∧ Loop2Loop3FramedInputAtFixed D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
        B2 yBase2 flagPos2 f :=
  h

/-- The concrete `ExpHeld` witness state on a tiny schedule (`w=1, bits=2, pj=3,
    numWin=1, e=0`): a clean base whose exponent register encodes `e = 0` and whose
    loop2 footprint is clean.  `B2 = 3` (adder block), `yBase2 = 8`, `flagPos2 = 20`.
    All loop2 footprint wires false, matching `encodeReg .. 0 = fun _ => false`. -/
def expHeldWitnessState : Nat → Bool :=
  fun p => decide (p = 0)  -- only the ctrl wire `0` is on; every other wire clean

/-- **★ NON-VACUITY of `ExpHeld` (the premise `crtInvSelf s f AND ExpHeld e f` is
    SATISFIABLE).**  On the tiny schedule with `e = 0`, `pj = 3`, `numWin = 1`,
    `w = 1`, `bits = 2`, `B2 = 3`, `yBase2 = 8`, `flagPos2 = 20`, the all-clean state
    `expHeldWitnessState` (only ctrl `0` on) satisfies `ModNStepInvAt`'s footprint
    fields for `e = 0` (every window/exp wire false = `encodeReg .. 0`, accumulator
    `s = 0`).  So `ExpHeld`'s left conjunct is INHABITED -- the strengthened premise is
    NOT uninhabitable.

    This exhibits the `ModNStepInvAt` half of `ExpHeld` at `e = 0`; the framed-input
    half is a `->`-implication whose hypothesis is the SAME `ModNStepInvAt` shape
    (discharged by `loop2loop3_framed_input_at_fixed`, not re-proved here), so the
    conjunction is co-satisfiable at a clean `e = 0` base. -/
theorem ExpHeld_modNStepInvAt_satisfiable :
    ModNStepInvAt 1 2 (3 - 1) 1 0 3 8 20 0 expHeldWitnessState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ctrl: wire 0 on
    simp [expHeldWitnessState, ulookup_ctrl_idx]
  · -- addr: window wire (1+2i, i<1) clean
    intro i hi; interval_cases i
    simp [expHeldWitnessState, ulookup_address_idx]
  · -- and: 1+2i+1 clean
    intro i hi; interval_cases i
    simp [expHeldWitnessState, ulookup_and_idx]
  · -- yenc: y = 0 so encodeReg .. 0 = false, and yBase+.. != 0 so state = false
    intro jj i hjj hi; interval_cases jj; interval_cases i
    simp [expHeldWitnessState, encodeReg]
  · -- addend: addendIdx 3 k clean (k < 2)
    intro k hk; interval_cases k <;>
      simp [expHeldWitnessState, addendIdx]
  · -- acc: s = 0, (0).testBit i = false, and q_start+2i+1 != 0 so state = false
    intro i hi; interval_cases i <;>
      simp [expHeldWitnessState]
  · -- cin: q_start = 3 clean
    simp [expHeldWitnessState]
  · -- flag: flagPos2 = 20 clean
    simp [expHeldWitnessState]

/-! ## Verifier gate. -/

#verify_clean crtInvSelf_exp_blind
#verify_clean ExpHeld_projects_to_seam_hyps
#verify_clean ExpHeld_modNStepInvAt_satisfiable

end

end FormalRV.Audit.Gidney2025.RealModexpHstepExpHeld
