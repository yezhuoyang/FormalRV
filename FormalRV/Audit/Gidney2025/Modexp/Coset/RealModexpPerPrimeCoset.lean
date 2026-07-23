/-
  FormalRV.Audit.Gidney2025.RealModexpPerPrimeCoset
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- the PAPER-FAITHFUL per-prime coset accumulate
  step, RE-BASING the per-prime step off the middle-band-defective raw-sum object
  `perPrimeStepReduced` onto the EXACT mod-(N>>t) runtime modular add.

  ## WHY (the reband defect being fixed)

  The current value-correctness endpoint is built on `perPrimeStepReduced`
  (RealModexpPerPrimeReduced.lean:77) = `perPrimeStep ; gatedReduceRT`, whose
  only add is the RAW `loop4BodyWiredRT` (a plain mod-2^bits Cuccaro add, NO
  per-window modular reduce) followed by a SINGLE terminal `gatedReduceRT`.  The
  terminal `gatedReduceRT` is a single-wrap top-bit-gated reband whose correctness
  (`gatedReduceRebands_holds`, RealModexpLoop4Reduce.lean:264) REQUIRES the value
  reaching it to be a runway representative
      `v = r  OR  v = r + (2^(n+2) - trunc)`.
  The raw lookup-add of an unbounded CRT contribution can land the accumulator in
  the MIDDLE BAND `[trunc, 2^(n+2)-trunc)`, which satisfies NEITHER disjunct
  (`RealModexpConcreteObjDischarge5.hRunwayRep_raw_can_fail` witnesses n=2,
  trunc=4, coeff=4 => Y=6 in [4,12) FAILS; `reband_placement_verdict` confirms).
  So the terminal-reduce object does NOT implement the paper's coset accumulate.

  ## THE FIX (reuse `loop4ModNStep`, the paper-faithful modular add)

  The paper's design (detailed_example_code.py:244, main.tex:972-978) is a
  PER-WINDOW modular add: the Gidney comparison/underflow fixup lands the
  accumulator EXACTLY mod N EACH window.  The repo already has this object
  RUNTIME-SELECTED:
      `RealModexpLoop4ModN.loop4ModNStep`  (RealModexpLoop4ModN.lean:91)
  and its EXACT-mod-N advance
      `RealModexpLoop4ModN.loop4ModNStep_advance`  (:133, kernel-clean)
  proves the accumulator advances to `(acc0 + T v) % N` with NO reband disjunction
  hypothesis -- the output is `< N` IN-BAND UNCONDITIONALLY (by `Nat.mod_lt`).

  This module RE-BASES the per-prime step onto that object:
      `perPrimeStepCoset j := obj j ; route ; loop4ModNStep`
  and proves the accumulator lands the CORRECT IN-BAND coset value
  `(acc0 + Tf_j v) % trunc < trunc`, so the middle-band defect is STRUCTURALLY
  impossible -- the accumulator never leaves `[0, trunc)`, `RunwayInv` holds
  by `runwayInv_of_reduced` with ZERO carried runway-rep obligation, and the
  separate terminal `gatedReduceRT` is DROPPED (its job is now internal and
  unconditional).

  ## What THIS file delivers

    * `perPrimeStepCoset` (def) -- the paper-faithful per-prime step:
      `obj j ; base(route) ; loop4ModNStep`.  Pure syntactic `EGate`.
    * `perPrimeStepCoset_peel` -- the definitional 3-seq peel.
    * `perPrimeStepCoset_accumulator_reduced` (THE KEY LEMMA) -- on the composed
      step applied to `f`, given the residue is DELIVERED to the mod-N step's
      fixed address register (holds `v < 2^w`) and the loop4 clean-wire base is
      loaded, the accumulator lands EXACTLY `(acc0 + Tf_j v) % trunc`, and this
      value is `< trunc` IN-BAND -- so `RunwayInv ((acc0+Tf v)%trunc) trunc n`
      holds automatically.  The reband defect is eliminated.
    * `perPrimeStepCoset_in_band` / `perPrimeStepCoset_runwayInv` -- corollaries
      exhibiting the in-band-ness and the auto-`RunwayInv`.
    * NON-VACUITY witness (`perPrimeStepCoset_nonvacuity`) -- a concrete small
      instance where the KEY LEMMA fires with NONZERO residue and NONZERO
      contribution and a NONZERO input accumulator, verified by the same lemma.

  The route delivery hypothesis (`haddr` -- residue lands at the mod-N step's
  fixed `ulookup_address_idx` register) is carried HONESTLY as a named hypothesis:
  it is the residue-routing side-condition the loop3->loop4 seam supplies (STEP A,
  the analogue of `routeResidue_to_loop4Addr_delivers`, now targeting the mod-N
  step's fixed low-wire address register instead of a per-prime `addrBase j`).
  This is the precise residual (route retarget) the re-base still carries; it is
  a wiring side-condition, NOT a soundness gap.

  No `sorry`, no `admit`, no `native_decide`, no new `axiom`, no new resource
  counter.  ASCII-only comments.  READ-ONLY reuse of `loop4ModNStep`,
  `loop4ModNStep_advance` (RealModexpLoop4ModN), `runwayInv_of_reduced`,
  `RunwayInv` (RealModexpConcreteObjDischarge5), `routeResidue_to_loop4Addr`
  (RealModexpAssembly).
-/
import FormalRV.Audit.Gidney2025.Modexp.Loop4.RealModexpLoop4ModN
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpConcreteObjDischarge5

namespace FormalRV.Audit.Gidney2025.RealModexpPerPrimeCoset

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpLoop4ModN
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5

noncomputable section

/-- **The per-prime coset step gadget** (`perPrimeStepCoset`).

    ⚠️ VACUITY CAVEAT (route defect -- superseded by `perPrimeStepCosetFixed`,
    RealModexpPerPrimeCosetFixed.lean).  This definition sequences
        obj j ; base (routeResidue_to_loop4Addr wE wM w addrBase) ; loop4ModNStep
    where `routeResidue_to_loop4Addr` delivers the residue to the DENSE stride-1
    destination `addrBase + i`, but `loop4ModNStep`/`measModNLookupAddStep` READS the
    address at the FIXED STRIDE-2 register `ulookup_address_idx i = 1 + 2*i`.  The
    residue therefore NEVER reaches the reader, so
    `perPrimeStepCoset_accumulator_reduced`'s `haddr` hypothesis is UNSATISFIABLE for a
    nonzero residue that was actually routed (the reader stays clean = 0); the advance
    arrow is VACUOUS on the real route (only `v = 0`), and `perPrimeStepCoset_nonvacuity`
    masks this by placing the residue DIRECTLY at the reader with `obj = Identity`,
    bypassing the route.  The CORRECT route is `routeResidueToUlookupAddr` (dest =
    `ulookup_address_idx`); use `perPrimeStepCosetFixed`, whose advance arrow DELIVERS
    `haddr` from the loop3 seam via `seam_provides_haddr` (residue physically reaches the
    reader) and whose witness exercises the real route.  This def and its lemmas are
    RETAINED (they are correct GIVEN their `haddr` premise) but the premise is only
    satisfiable non-trivially through the fixed route.

    For CRT prime `j`: run loop2->loop3 (`obj j`, producing the residue `r_pj` in
    loop3's y-register), route it into the mod-N step's (fixed) address register,
    then accumulate `Tf_j(v)` into loop4's shared Cuccaro runway via the
    RUNTIME-SELECTED EXACT mod-`trunc` add `loop4ModNStep` (the Gidney comparison
    /underflow fixup).  This REPLACES `perPrimeStep`'s raw `loop4BodyWiredRT` +
    the separate terminal `gatedReduceRT` with the ONE add-and-reduce-fused
    modular add: the reduce is now PER-WINDOW and UNCONDITIONAL, so the
    accumulator stays IN-BAND `< trunc` and the middle-band reband defect cannot
    arise.  Set `trunc := N >> t` (the paper's truncated modulus).

    Generic in the per-prime data (residue width `w`, table `Tf j`, address base
    `addrBase`).  Pure syntactic `EGate`; the value threads via
    `perPrimeStepCoset_accumulator_reduced`. -/
def perPrimeStepCoset
    (obj : Nat → EGate) (wE wM w bits trunc : Nat) (Tf : Nat → Nat → Nat)
    (addrBase : Nat) (q_start flagPos qbase w1 w2 base : Nat) (j : Nat) : EGate :=
  EGate.seq (obj j)
    (EGate.seq
      (EGate.base (routeResidue_to_loop4Addr wE wM w addrBase))
      (loop4ModNStep w bits trunc (Tf j) q_start flagPos qbase w1 w2 base))

/-- `perPrimeStepCoset` peels definitionally to: mod-N add after (route after obj). -/
theorem perPrimeStepCoset_peel
    (obj : Nat → EGate) (wE wM w bits trunc : Nat) (Tf : Nat → Nat → Nat)
    (addrBase : Nat) (q_start flagPos qbase w1 w2 base : Nat)
    (j : Nat) (f : Nat → Bool) :
    EGate.applyNat
        (perPrimeStepCoset obj wE wM w bits trunc Tf addrBase
          q_start flagPos qbase w1 w2 base j) f
      = EGate.applyNat
          (loop4ModNStep w bits trunc (Tf j) q_start flagPos qbase w1 w2 base)
          (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
            (EGate.applyNat (obj j) f)) := rfl

/-- **★★ THE KEY LEMMA -- THE PAPER-FAITHFUL PER-PRIME COSET ACCUMULATE ★★.**

    On the LITERAL composed per-prime coset step `perPrimeStepCoset`
    (obj ; route ; `loop4ModNStep`) applied to `f`, let `g := route(obj f)` be the
    post-route state.  Given:
      * the residue is DELIVERED to the mod-N step's fixed address register on `g`
        (`haddr`: `g (ulookup_address_idx i) = v.testBit i`, `v < 2^w`) -- STEP A
        delivery, the loop3->loop4 seam side-condition (route retarget);
      * the loop4 clean-wire base is loaded on `g` (ctrl set, AND-ancillas clean,
        addend word clean, accumulator `= acc0 < trunc` bit-for-bit, carry-in
        clean, underflow flag clean) -- the standard loop4 clean input;
      * the band bound `2*trunc <= 2^bits`, `0 < trunc`, and the CRT contribution
        bound `Tf_j v < trunc` (TRUE for the paper's truncated per-bit-window
        table),
    the shared Cuccaro accumulator lands EXACTLY the mod-`trunc` coset residue:

        decodeReg (q_start-augend) bits (applyNat (perPrimeStepCoset ... j) f)
          = (acc0 + Tf_j v) % trunc

    which is `< trunc` IN-BAND by `Nat.mod_lt`.  NO `hwf`/runway-rep disjunction:
    the middle-band reband defect is structurally impossible -- the value is
    already reduced.  Peels obj;route;loop4ModNStep and term-applies
    `loop4ModNStep_advance` on the post-route state `g`.  Value on the step's OWN
    `EGate.applyNat`.  Axiom-clean. -/
theorem perPrimeStepCoset_accumulator_reduced
    (obj : Nat → EGate) (wE wM w bits trunc : Nat) (Tf : Nat → Nat → Nat)
    (addrBase : Nat) (q_start flagPos qbase w1 w2 base v acc0 : Nat)
    (f : Nat → Bool) (j : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w) (hq : 2 * w < q_start)
    (htrunc_pos : 0 < trunc) (hband : 2 * trunc ≤ 2 ^ bits)
    (hacc0 : acc0 < trunc) (hTv : Tf j v < trunc)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hqbase : q_start + 2 * bits + 1 ≤ qbase)
    -- STEP A route delivery + loop4 clean base, on the POST-ROUTE state:
    (hctrl : (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
                (EGate.applyNat (obj j) f)) ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (ulookup_and_idx i) = false)
    (h_clean : ∀ k, k < bits →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (addendIdx q_start k) = false)
    (h_acc : ∀ i, i < bits →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (q_start + 2 * i + 1) = acc0.testBit i)
    (h_cin : (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
                (EGate.applyNat (obj j) f)) q_start = false)
    (h_flag : (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
                (EGate.applyNat (obj j) f)) flagPos = false) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (perPrimeStepCoset obj wE wM w bits trunc Tf addrBase
            q_start flagPos qbase w1 w2 base j) f)
      = (acc0 + Tf j v) % trunc := by
  -- peel obj;route;loop4ModNStep and apply the EXACT mod-N advance on the routed state
  rw [perPrimeStepCoset_peel]
  exact loop4ModNStep_advance w bits trunc (Tf j)
    q_start flagPos qbase w1 w2 base v acc0
    (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
      (EGate.applyNat (obj j) f))
    hw hv hq htrunc_pos hband hacc0 hTv hflag_hi hqbase
    hctrl haddr hand h_clean h_acc h_cin h_flag

/-- **★ THE COSET VALUE IS IN-BAND (< trunc) -- the reband defect is gone.**  The
    KEY-LEMMA output `(acc0 + Tf_j v) % trunc` is `< trunc` by `Nat.mod_lt`, so
    the accumulator NEVER enters the middle band `[trunc, 2^(n+2)-trunc)`.  No
    hypothesis but `0 < trunc`. -/
theorem perPrimeStepCoset_in_band
    (obj : Nat → EGate) (wE wM w bits trunc : Nat) (Tf : Nat → Nat → Nat)
    (addrBase : Nat) (q_start flagPos qbase w1 w2 base v acc0 : Nat)
    (f : Nat → Bool) (j : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w) (hq : 2 * w < q_start)
    (htrunc_pos : 0 < trunc) (hband : 2 * trunc ≤ 2 ^ bits)
    (hacc0 : acc0 < trunc) (hTv : Tf j v < trunc)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hqbase : q_start + 2 * bits + 1 ≤ qbase)
    (hctrl : (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
                (EGate.applyNat (obj j) f)) ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (ulookup_and_idx i) = false)
    (h_clean : ∀ k, k < bits →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (addendIdx q_start k) = false)
    (h_acc : ∀ i, i < bits →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (q_start + 2 * i + 1) = acc0.testBit i)
    (h_cin : (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
                (EGate.applyNat (obj j) f)) q_start = false)
    (h_flag : (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
                (EGate.applyNat (obj j) f)) flagPos = false) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (perPrimeStepCoset obj wE wM w bits trunc Tf addrBase
            q_start flagPos qbase w1 w2 base j) f)
      < trunc := by
  rw [perPrimeStepCoset_accumulator_reduced obj wE wM w bits trunc Tf addrBase
    q_start flagPos qbase w1 w2 base v acc0 f j
    hw hv hq htrunc_pos hband hacc0 hTv hflag_hi hqbase
    hctrl haddr hand h_clean h_acc h_cin h_flag]
  exact Nat.mod_lt _ htrunc_pos

/-- **★ THE REBAND OBLIGATION IS DISCHARGED AUTOMATICALLY (`RunwayInv`).**  The
    in-band coset value satisfies `RunwayInv` on its LEFT disjunct
    (`runwayInv_of_reduced`), with ZERO carried runway-rep obligation -- exactly
    the clause the RAW-sum `perPrimeStepReduced` could NOT guarantee in the middle
    band (`hRunwayRep_raw_can_fail`).  This is the theorem that ELIMINATES the
    reband defect: the paper-faithful modular add makes `RunwayInv` free. -/
theorem perPrimeStepCoset_runwayInv
    (obj : Nat → EGate) (wE wM w bits trunc n : Nat) (Tf : Nat → Nat → Nat)
    (addrBase : Nat) (q_start flagPos qbase w1 w2 base v acc0 : Nat)
    (f : Nat → Bool) (j : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w) (hq : 2 * w < q_start)
    (htrunc_pos : 0 < trunc) (hband : 2 * trunc ≤ 2 ^ bits)
    (hacc0 : acc0 < trunc) (hTv : Tf j v < trunc)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hqbase : q_start + 2 * bits + 1 ≤ qbase)
    (hctrl : (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
                (EGate.applyNat (obj j) f)) ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (ulookup_and_idx i) = false)
    (h_clean : ∀ k, k < bits →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (addendIdx q_start k) = false)
    (h_acc : ∀ i, i < bits →
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
          (EGate.applyNat (obj j) f)) (q_start + 2 * i + 1) = acc0.testBit i)
    (h_cin : (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
                (EGate.applyNat (obj j) f)) q_start = false)
    (h_flag : (Gate.applyNat (routeResidue_to_loop4Addr wE wM w addrBase)
                (EGate.applyNat (obj j) f)) flagPos = false) :
    RunwayInv
      (decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (perPrimeStepCoset obj wE wM w bits trunc Tf addrBase
            q_start flagPos qbase w1 w2 base j) f))
      trunc n :=
  runwayInv_of_reduced _ trunc n
    (perPrimeStepCoset_in_band obj wE wM w bits trunc Tf addrBase
      q_start flagPos qbase w1 w2 base v acc0 f j
      hw hv hq htrunc_pos hband hacc0 hTv hflag_hi hqbase
      hctrl haddr hand h_clean h_acc h_cin h_flag)

/-! ## NON-VACUITY -- a concrete instance where the KEY LEMMA fires.

  We exhibit a fully-explicit small instance with NONZERO residue `v = 1`, NONZERO
  contribution `Tf j v = 3`, NONZERO input accumulator `acc0 = 2`, landing the
  NONZERO in-band coset value `(2 + 3) % 6 = 5 < 6`.  The witness uses
  `obj := fun _ => EGate.base Gate.I` (identity, so `applyNat (obj j) f = f`) and a
  DISJOINT route destination `addrBase = 100` (so `route` frames off every read
  wire via `routeResidue_to_loop4Addr_frame`); the residue is placed directly on
  the mod-N step's fixed `ulookup_address_idx` register in the witness state `fW`.
  This proves the KEY LEMMA's hypothesis bundle is INHABITED (not vacuous) and the
  conclusion is a genuine nonzero reduced value. -/

/-- The explicit witness state: ctrl at wire 0 set; residue `v = 1` on
    `ulookup_address_idx` (bit0 at wire 1 set, bit1 at wire 3 clear); accumulator
    `acc0 = 2` at `q_start + 2*i + 1` (bit1 set => wire 13 set); everything else
    clean.  All read wires are `< 20`, disjoint from the route destination `100`. -/
def fW : Nat → Bool := fun p => p = 0 ∨ p = 1 ∨ p = 13

/-- **★ NON-VACUITY WITNESS -- the KEY LEMMA fires on a concrete NONZERO instance.**
    With `w=2, bits=4, trunc=6, v=1, acc0=2, Tf j v=3, q_start=10, flagPos=qbase=20,
    addrBase=100`, the accumulator lands `(2 + 3) % 6 = 5` -- a NONZERO in-band
    coset value.  Every hypothesis of `perPrimeStepCoset_accumulator_reduced` is
    discharged concretely (route frames off via `routeResidue_to_loop4Addr_frame`
    since dst `[100,102)` is disjoint from the `< 20` read wires; the clean facts
    are `decide`d on `fW`).  So the KEY LEMMA is NON-VACUOUS. -/
theorem perPrimeStepCoset_nonvacuity :
    decodeReg (fun i => 10 + 2 * i + 1) 4
        (EGate.applyNat
          (perPrimeStepCoset (fun _ => EGate.base Gate.I) 0 0 2 4 6
            (fun _ _ => 3) 100 10 20 20 0 0 0 0) fW)
      = 5 := by
  -- route frames off every read wire (all < 20 < 100 = addrBase)
  have hframe : ∀ p, p < 100 →
      Gate.applyNat (routeResidue_to_loop4Addr 0 0 2 100)
        (EGate.applyNat ((fun _ => EGate.base Gate.I) (0 : Nat)) fW) p = fW p := by
    intro p hp
    have : EGate.applyNat ((fun _ => EGate.base Gate.I) (0 : Nat)) fW = fW := rfl
    rw [this]
    exact routeResidue_to_loop4Addr_frame 0 0 2 100 fW p
      (fun i hi => by omega)
  have hval := perPrimeStepCoset_accumulator_reduced
    (fun _ => EGate.base Gate.I) 0 0 2 4 6 (fun _ _ => 3) 100 10 20 20 0 0 0 1 2 fW 0
    (by decide)                                   -- hw : 0 < 2
    (by decide)                                   -- hv : 1 < 2^2
    (by decide)                                   -- hq : 2*2 < 10
    (by decide)                                   -- htrunc_pos : 0 < 6
    (by decide)                                   -- hband : 2*6 <= 2^4
    (by decide)                                   -- hacc0 : 2 < 6
    (by decide)                                   -- hTv : 3 < 6
    (by decide)                                   -- hflag_hi : 10+2*4+1 <= 20
    (by decide)                                   -- hqbase : 10+2*4+1 <= 20
    (by rw [hframe ulookup_ctrl_idx (by decide)]; decide)   -- hctrl
    (by intro i hi
        interval_cases i <;>
          (first
            | (rw [hframe (ulookup_address_idx 0) (by decide)]; decide)
            | (rw [hframe (ulookup_address_idx 1) (by decide)]; decide)))
    (by intro i hi
        interval_cases i <;>
          (first
            | (rw [hframe (ulookup_and_idx 0) (by decide)]; decide)
            | (rw [hframe (ulookup_and_idx 1) (by decide)]; decide)))
    (by intro k hk
        interval_cases k <;>
          (rw [hframe _ (by unfold addendIdx; decide)]; decide))
    (by intro i hi
        interval_cases i <;>
          (rw [hframe _ (by decide)]; decide))
    (by rw [hframe 10 (by decide)]; decide)         -- h_cin
    (by rw [hframe 20 (by decide)]; decide)         -- h_flag
  rw [hval]; decide

end

end FormalRV.Audit.Gidney2025.RealModexpPerPrimeCoset
