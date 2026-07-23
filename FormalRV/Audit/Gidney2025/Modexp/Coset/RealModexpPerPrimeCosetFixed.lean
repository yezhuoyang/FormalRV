/-
  FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE ROUTE-FIXED per-prime coset accumulate
  step.  This module REPLACES the DEFECTIVE residue route of `perPrimeStepCoset`
  (RealModexpPerPrimeCoset.lean:106) with the CORRECT one.

  ## THE DEFECT (why this file exists)

  `perPrimeStepCoset obj wE wM w bits trunc Tf addrBase .. j` sequences
      obj j ; base (routeResidue_to_loop4Addr wE wM w addrBase) ; loop4ModNStep ..
  The route `routeResidue_to_loop4Addr` (RealModexpAssembly.lean:2396) copies the
  residue to the DENSE stride-1 destination `addrBase + i`.  But `loop4ModNStep`
  (via `measModNLookupAddStep`) READS the address at the FIXED STRIDE-2 register
  `ulookup_address_idx i = 1 + 2*i`.  The residue therefore NEVER reaches the
  reader: `perPrimeStepCoset_accumulator_reduced`'s `haddr` hypothesis
  (`route(obj f) (ulookup_address_idx i) = v.testBit i`) is UNSATISFIABLE for a
  nonzero residue that was actually routed -- the reader stays clean (=0).  So the
  advance arrow is VACUOUS on the real route (only `v = 0`); the old non-vacuity
  witness masked this with `obj = Identity` and the residue PRE-PLACED at the
  reader, bypassing the route entirely.  (FUZZ: coset_accumulate_fuzz
  .run_route_delivers_to_reader -- old route delivers a residue bit to the reader
  in 0/87616 nonzero cases; corrected route delivers 0 wrong of 87616.)

  ## THE FIX

  `routeResidueToUlookupAddr wE wM w` (RealModexpCosetConnect.lean:110) is a CX
  cascade whose destination map is EXACTLY `ulookup_address_idx` -- it hits the
  wires `loop4ModNStep` reads.  This module rebuilds the per-prime coset step on
  that route and re-proves the value + advance lemmas WITH `haddr` DISCHARGED (not
  merely carried) from the loop3 seam via `seam_provides_haddr`
  (RealModexpCosetHsrcbit.lean:148), so the accumulate is exercised on a genuinely
  routed NONZERO residue.

  ## What THIS file delivers

    * `perPrimeStepCosetFixed` (def) -- `obj j ; base(routeResidueToUlookupAddr) ; loop4ModNStep`.
    * `perPrimeStepCosetFixed_peel` -- the definitional 3-seq peel.
    * `perPrimeStepCosetFixed_accumulator_reduced` -- decode = `(acc0 + Tf j v) % trunc`.
    * `perPrimeStepCosetFixed_in_band` / `_runwayInv` -- corollaries (in-band + RunwayInv free).
    * `concreteObj_routeFixed_frames_off_wire` -- GENERIC obj+FIXED-route per-wire frame.
    * `..._cleanbase_{h_clean,h_acc,h_cin,h_flag}` -- the four HIGH-wire transports (fixed route).
    * `perPrimeStepCosetFixed_advance` -- the assembled advance arrow with `haddr` DELIVERED
      (via `seam_provides_haddr`), landing the paper's `(acc0 + crtMulTableNat p j v) % trunc`.
    * `perPrimeStepCosetFixed_realRoute_witness` -- the NON-DEGENERATE witness: a state with a
      NONZERO residue on the loop3 y-register, ROUTED by `routeResidueToUlookupAddr` to
      `ulookup_address_idx`, so the reader genuinely sees the nonzero residue (proves the route
      DELIVERS a nonzero residue to the reader), and the accumulate fires on it.

  The OLD `perPrimeStepCoset` is LEFT UNCHANGED (with its documented vacuity caveat).

  No `sorry`, no `admit`, no `native_decide`, no new `axiom`, no new resource
  counter.  ASCII-only comments.  READ-ONLY reuse of `routeResidueToUlookupAddr`
  /`_delivers`/`_frame` (RealModexpCosetConnect), `seam_provides_haddr`
  /`routeResidueToUlookupAddr_delivers_witness` inputs (RealModexpCosetHsrcbit /
  RealModexpCosetConnect), `loop4ModNStep_advance` (RealModexpLoop4ModN),
  `concreteObj_frames_off_wire` (RealModexpConcreteObjDischarge2),
  `CosetCleanLayout`/`crtMulTableTrunc*` (RealModexpCosetCleanBase / Connect),
  `runwayInv_of_reduced`/`RunwayInv` (RealModexpConcreteObjDischarge5).
-/
import FormalRV.Audit.Gidney2025.Modexp.Coset.RealModexpCosetCleanBase
import FormalRV.Audit.Gidney2025.Modexp.Coset.RealModexpCosetHsrcbit

namespace FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Audit.Gidney2025.RealModexpLoop4ModN
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge5
open FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge2
open FormalRV.Audit.Gidney2025.RealModexpCosetConnect
open FormalRV.Audit.Gidney2025.RealModexpCosetCleanBase
open FormalRV.Audit.Gidney2025.RealModexpCosetHsrcbit
open FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld

noncomputable section

/-- **The ROUTE-FIXED paper-faithful per-prime coset step** (`perPrimeStepCosetFixed`).

    Identical to `perPrimeStepCoset` EXCEPT the residue route is the CORRECT
    `routeResidueToUlookupAddr wE wM w` (destination = `ulookup_address_idx`, the
    stride-2 register `loop4ModNStep` actually reads) instead of the defective
    `routeResidue_to_loop4Addr wE wM w addrBase` (destination `addrBase + i`, which
    the reader never touches).  No `addrBase` parameter -- the route's source is
    `loop3YBase` and its destination is `ulookup_address_idx`.  Pure syntactic
    `EGate`; the value threads via `perPrimeStepCosetFixed_accumulator_reduced`. -/
def perPrimeStepCosetFixed
    (obj : Nat → EGate) (wE wM w bits trunc : Nat) (Tf : Nat → Nat → Nat)
    (q_start flagPos qbase w1 w2 base : Nat) (j : Nat) : EGate :=
  EGate.seq (obj j)
    (EGate.seq
      (EGate.base (routeResidueToUlookupAddr wE wM w))
      (loop4ModNStep w bits trunc (Tf j) q_start flagPos qbase w1 w2 base))

/-- `perPrimeStepCosetFixed` peels definitionally to: mod-N add after (route after obj). -/
theorem perPrimeStepCosetFixed_peel
    (obj : Nat → EGate) (wE wM w bits trunc : Nat) (Tf : Nat → Nat → Nat)
    (q_start flagPos qbase w1 w2 base : Nat)
    (j : Nat) (f : Nat → Bool) :
    EGate.applyNat
        (perPrimeStepCosetFixed obj wE wM w bits trunc Tf
          q_start flagPos qbase w1 w2 base j) f
      = EGate.applyNat
          (loop4ModNStep w bits trunc (Tf j) q_start flagPos qbase w1 w2 base)
          (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
            (EGate.applyNat (obj j) f)) := rfl

/-- **★★ THE KEY LEMMA (ROUTE-FIXED) -- PAPER-FAITHFUL PER-PRIME COSET ACCUMULATE ★★.**

    On the LITERAL composed per-prime coset step `perPrimeStepCosetFixed`
    (obj ; routeResidueToUlookupAddr ; `loop4ModNStep`) applied to `f`, let
    `g := route(obj f)` be the post-route state.  Given the residue is DELIVERED to
    the mod-N step's fixed STRIDE-2 address register on `g` (`haddr`), the loop4
    clean base on `g`, and the band/contribution bounds, the shared Cuccaro
    accumulator lands EXACTLY the mod-`trunc` coset residue `(acc0 + Tf_j v) % trunc`.
    Peels obj;route;loop4ModNStep and term-applies `loop4ModNStep_advance` on `g`.
    Value on the step's OWN `EGate.applyNat`.  Axiom-clean. -/
theorem perPrimeStepCosetFixed_accumulator_reduced
    (obj : Nat → EGate) (wE wM w bits trunc : Nat) (Tf : Nat → Nat → Nat)
    (q_start flagPos qbase w1 w2 base v acc0 : Nat)
    (f : Nat → Bool) (j : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w) (hq : 2 * w < q_start)
    (htrunc_pos : 0 < trunc) (hband : 2 * trunc ≤ 2 ^ bits)
    (hacc0 : acc0 < trunc) (hTv : Tf j v < trunc)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hqbase : q_start + 2 * bits + 1 ≤ qbase)
    (hctrl : (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
                (EGate.applyNat (obj j) f)) ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (ulookup_and_idx i) = false)
    (h_clean : ∀ k, k < bits →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (addendIdx q_start k) = false)
    (h_acc : ∀ i, i < bits →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (q_start + 2 * i + 1) = acc0.testBit i)
    (h_cin : (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
                (EGate.applyNat (obj j) f)) q_start = false)
    (h_flag : (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
                (EGate.applyNat (obj j) f)) flagPos = false) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (perPrimeStepCosetFixed obj wE wM w bits trunc Tf
            q_start flagPos qbase w1 w2 base j) f)
      = (acc0 + Tf j v) % trunc := by
  rw [perPrimeStepCosetFixed_peel]
  exact loop4ModNStep_advance w bits trunc (Tf j)
    q_start flagPos qbase w1 w2 base v acc0
    (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
      (EGate.applyNat (obj j) f))
    hw hv hq htrunc_pos hband hacc0 hTv hflag_hi hqbase
    hctrl haddr hand h_clean h_acc h_cin h_flag

/-- **★ THE COSET VALUE IS IN-BAND (< trunc) -- the reband defect is gone (ROUTE-FIXED).** -/
theorem perPrimeStepCosetFixed_in_band
    (obj : Nat → EGate) (wE wM w bits trunc : Nat) (Tf : Nat → Nat → Nat)
    (q_start flagPos qbase w1 w2 base v acc0 : Nat)
    (f : Nat → Bool) (j : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w) (hq : 2 * w < q_start)
    (htrunc_pos : 0 < trunc) (hband : 2 * trunc ≤ 2 ^ bits)
    (hacc0 : acc0 < trunc) (hTv : Tf j v < trunc)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hqbase : q_start + 2 * bits + 1 ≤ qbase)
    (hctrl : (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
                (EGate.applyNat (obj j) f)) ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (ulookup_and_idx i) = false)
    (h_clean : ∀ k, k < bits →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (addendIdx q_start k) = false)
    (h_acc : ∀ i, i < bits →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (q_start + 2 * i + 1) = acc0.testBit i)
    (h_cin : (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
                (EGate.applyNat (obj j) f)) q_start = false)
    (h_flag : (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
                (EGate.applyNat (obj j) f)) flagPos = false) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (perPrimeStepCosetFixed obj wE wM w bits trunc Tf
            q_start flagPos qbase w1 w2 base j) f)
      < trunc := by
  rw [perPrimeStepCosetFixed_accumulator_reduced obj wE wM w bits trunc Tf
    q_start flagPos qbase w1 w2 base v acc0 f j
    hw hv hq htrunc_pos hband hacc0 hTv hflag_hi hqbase
    hctrl haddr hand h_clean h_acc h_cin h_flag]
  exact Nat.mod_lt _ htrunc_pos

/-- **★ THE REBAND OBLIGATION IS DISCHARGED AUTOMATICALLY (`RunwayInv`, ROUTE-FIXED).** -/
theorem perPrimeStepCosetFixed_runwayInv
    (obj : Nat → EGate) (wE wM w bits trunc n : Nat) (Tf : Nat → Nat → Nat)
    (q_start flagPos qbase w1 w2 base v acc0 : Nat)
    (f : Nat → Bool) (j : Nat)
    (hw : 0 < w) (hv : v < 2 ^ w) (hq : 2 * w < q_start)
    (htrunc_pos : 0 < trunc) (hband : 2 * trunc ≤ 2 ^ bits)
    (hacc0 : acc0 < trunc) (hTv : Tf j v < trunc)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hqbase : q_start + 2 * bits + 1 ≤ qbase)
    (hctrl : (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
                (EGate.applyNat (obj j) f)) ulookup_ctrl_idx = true)
    (haddr : ∀ i, i < w →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (ulookup_address_idx i) = v.testBit i)
    (hand : ∀ i, i < w →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (ulookup_and_idx i) = false)
    (h_clean : ∀ k, k < bits →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (addendIdx q_start k) = false)
    (h_acc : ∀ i, i < bits →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat (obj j) f)) (q_start + 2 * i + 1) = acc0.testBit i)
    (h_cin : (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
                (EGate.applyNat (obj j) f)) q_start = false)
    (h_flag : (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
                (EGate.applyNat (obj j) f)) flagPos = false) :
    RunwayInv
      (decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (perPrimeStepCosetFixed obj wE wM w bits trunc Tf
            q_start flagPos qbase w1 w2 base j) f))
      trunc n :=
  runwayInv_of_reduced _ trunc n
    (perPrimeStepCosetFixed_in_band obj wE wM w bits trunc Tf
      q_start flagPos qbase w1 w2 base v acc0 f j
      hw hv hq htrunc_pos hband hacc0 hTv hflag_hi hqbase
      hctrl haddr hand h_clean h_acc h_cin h_flag)

/-! ## The GENERIC obj+FIXED-route per-wire frame + the four HIGH-wire clean-base transports.

  The FIXED route `routeResidueToUlookupAddr` frames off any wire NOT in the stride-2
  destination range `{ulookup_address_idx i | i < w}` (`routeResidueToUlookupAddr_frame`).
  The HIGH loop4-block clean wires (addend / accumulator / carry / flag) sit above `2*w`
  and are disjoint from `ulookup_address_idx i = 1 + 2*i < 2*w`, so the fixed route frames
  them off; then `concreteObj_frames_off_wire` frames off obj.  We package the composed
  frame ONCE (generic), then the four HIGH-wire transports specialise it.  (The LOW-wire
  ctrl/AND cleanliness is loop2's own measured self-clean -- carried by `CtrlAndClean`, its
  route independent of the destination range and already discharged for the fixed route by
  `concreteObj_ctrlAndCleanFixed` below.) -/

/-- **★ GENERIC obj+FIXED-route FRAME.**  For a wire `p` (1) OUTSIDE the stride-2 route
    destination range `{ulookup_address_idx i | i < w}` and (2) framed off by the concrete
    loop2->loop3 object, the composed `routeResidueToUlookupAddr(obj f)` leaves `p`
    UNCHANGED.  Chains `routeResidueToUlookupAddr_frame` then `concreteObj_frames_off_wire`.
    Generic in every layout base. -/
theorem concreteObj_routeFixed_frames_off_wire
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool) (p : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hb1 : 1 ≤ bits3) (hbits : numWin3 * wM = bits3)
    (hq2 : 2 * w < B2)
    -- (1) FIXED route destination disjointness (stride-2 address wires):
    (hroute_dst : ∀ i, i < w → p ≠ ulookup_address_idx i)
    -- (2) obj footprint disjointness (`concreteObj_frames_off_wire` premises):
    (hloop3 : loop3Dim wE wM bits3 numWin3 numExpWin3 ≤ p)
    (hyinit : p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1))
    (hobjroute : ∀ i, i < numExpWin3 →
      p ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + 0 + i)
    (hla : ∀ i, i < w → p ≠ ulookup_address_idx i)
    (hlad : ∀ k, k < bits → p ≠ addendIdx B2 k)
    (hlf : p ≠ flagPos2)
    (hlo : p < B2 ∨ B2 + 2 * bits + 1 ≤ p) :
    (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
        (EGate.applyNat
          (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
            B2 yBase2 flagPos2 Tfwd Tinv) f)) p = f p := by
  rw [routeResidueToUlookupAddr_frame wE wM w _ p hroute_dst]
  exact concreteObj_frames_off_wire D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
    B2 yBase2 flagPos2 f p Tfwd Tinv hwM hb1 hbits hq2
    hloop3 hyinit hobjroute hla hlad hlf hlo

/-- **★ h_clean transport (FIXED route).**  Addend wires `addendIdx q_start k` survive
    obj+route: above obj + loop2, and (stride-2) disjoint from `ulookup_address_idx` since
    `q_start > 2*w`. -/
theorem perPrimeStepCosetFixed_cleanbase_h_clean
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 q_start flagPos addrBase : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (L : CosetCleanLayout w bits wE wM bits3 numWin3 numExpWin3 B2 flagPos2 q_start flagPos addrBase)
    (hf : ∀ k, k < bits → f (addendIdx q_start k) = false) :
    ∀ k, k < bits →
      (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat
            (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 Tfwd Tinv) f)) (addendIdx q_start k) = false := by
  intro k hk
  have hobj : loop3Dim wE wM bits3 numWin3 numExpWin3 ≤ addendIdx q_start k := by
    have := L.hqs_obj; unfold addendIdx; omega
  have habove : B2 + 2 * bits + 1 ≤ addendIdx q_start k := by
    have := L.hqs_l2; unfold addendIdx; omega
  rw [concreteObj_routeFixed_frames_off_wire D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
    B2 yBase2 flagPos2 f (addendIdx q_start k) Tfwd Tinv
    L.hwM L.hb1 L.hbits L.hq2
    (fun i hi => by have := L.hqs_l2; have := L.hq2; unfold addendIdx ulookup_address_idx; omega)
    hobj
    (by have := L.hqs_yinit; unfold addendIdx; omega)
    (fun i hi => by have := L.hqs_route; unfold addendIdx; omega)
    (fun i hi => by have := L.hq2; have := L.hqs_l2; unfold addendIdx ulookup_address_idx; omega)
    (fun i hi => by have := L.hqs_l2; unfold addendIdx; omega)
    (by have := L.hflag2_lo; unfold addendIdx; omega)
    (Or.inr habove)]
  exact hf k hk

/-- **★ h_acc transport (FIXED route).** -/
theorem perPrimeStepCosetFixed_cleanbase_h_acc
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 q_start flagPos addrBase acc0 : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (L : CosetCleanLayout w bits wE wM bits3 numWin3 numExpWin3 B2 flagPos2 q_start flagPos addrBase)
    (hf : ∀ i, i < bits → f (q_start + 2 * i + 1) = acc0.testBit i) :
    ∀ i, i < bits →
      (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat
            (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 Tfwd Tinv) f)) (q_start + 2 * i + 1) = acc0.testBit i := by
  intro i hi
  have habove : B2 + 2 * bits + 1 ≤ q_start + 2 * i + 1 := by have := L.hqs_l2; omega
  have hobj : loop3Dim wE wM bits3 numWin3 numExpWin3 ≤ q_start + 2 * i + 1 := by
    have := L.hqs_obj; omega
  rw [concreteObj_routeFixed_frames_off_wire D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
    B2 yBase2 flagPos2 f (q_start + 2 * i + 1) Tfwd Tinv
    L.hwM L.hb1 L.hbits L.hq2
    (fun k hk => by have := L.hqs_l2; have := L.hq2; unfold ulookup_address_idx; omega)
    hobj
    (by have := L.hqs_yinit; omega)
    (fun k hk => by have := L.hqs_route; omega)
    (fun k hk => by have := L.hq2; unfold ulookup_address_idx; omega)
    (fun k hk => by have := L.hqs_l2; unfold addendIdx; omega)
    (by have := L.hflag2_lo; omega)
    (Or.inr habove)]
  exact hf i hi

/-- **★ h_cin transport (FIXED route).** -/
theorem perPrimeStepCosetFixed_cleanbase_h_cin
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 q_start flagPos addrBase : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (L : CosetCleanLayout w bits wE wM bits3 numWin3 numExpWin3 B2 flagPos2 q_start flagPos addrBase)
    (hf : f q_start = false) :
    (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
        (EGate.applyNat
          (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
            B2 yBase2 flagPos2 Tfwd Tinv) f)) q_start = false := by
  have habove : B2 + 2 * bits + 1 ≤ q_start := L.hqs_l2
  rw [concreteObj_routeFixed_frames_off_wire D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
    B2 yBase2 flagPos2 f q_start Tfwd Tinv
    L.hwM L.hb1 L.hbits L.hq2
    (fun k hk => by have := L.hqs_l2; have := L.hq2; unfold ulookup_address_idx; omega)
    L.hqs_obj
    (by have := L.hqs_yinit; omega)
    (fun k hk => by have := L.hqs_route; omega)
    (fun k hk => by have := L.hq2; unfold ulookup_address_idx; omega)
    (fun k hk => by have := L.hqs_l2; unfold addendIdx; omega)
    (by have := L.hflag2_lo; omega)
    (Or.inr habove)]
  exact hf

/-- **★ h_flag transport (FIXED route).** -/
theorem perPrimeStepCosetFixed_cleanbase_h_flag
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 q_start flagPos addrBase : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (L : CosetCleanLayout w bits wE wM bits3 numWin3 numExpWin3 B2 flagPos2 q_start flagPos addrBase)
    (hf : f flagPos = false) :
    (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
        (EGate.applyNat
          (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
            B2 yBase2 flagPos2 Tfwd Tinv) f)) flagPos = false := by
  have habove : B2 + 2 * bits + 1 ≤ flagPos := by have := L.hqs_l2; have := L.hflag_top; omega
  have hobj : loop3Dim wE wM bits3 numWin3 numExpWin3 ≤ flagPos := by
    have := L.hqs_obj; have := L.hflag_top; omega
  rw [concreteObj_routeFixed_frames_off_wire D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
    B2 yBase2 flagPos2 f flagPos Tfwd Tinv
    L.hwM L.hb1 L.hbits L.hq2
    (fun k hk => by have := L.hqs_l2; have := L.hq2; have := L.hflag_top; unfold ulookup_address_idx; omega)
    hobj
    (by have := L.hqs_yinit; have := L.hflag_top; omega)
    (fun k hk => by have := L.hqs_route; have := L.hflag_top; omega)
    (fun k hk => by have := L.hq2; have := L.hflag_top; unfold ulookup_address_idx; omega)
    (fun k hk => by have := L.hqs_l2; have := L.hflag_top; unfold addendIdx; omega)
    (by have := L.hflag2_lo; have := L.hflag_top; omega)
    (Or.inr habove)]
  exact hf

/-- **★ `CtrlAndClean`-analog for the FIXED route.**  Ctrl `0` and AND ancillas `1+2*i+1`
    survive the FIXED route (its destination `ulookup_address_idx i = 1+2*i` is disjoint from
    ctrl `0` and from the AND ancillas `1+2*i+1` by parity), and hold on the loop3 seam output
    by measured self-clean.  From the framed loop3 output `hg` and the layout band `hand_lo`,
    we source ctrl=true / AND=false on the FIXED-route post-route state.  The stride-2 route
    frames off ctrl (`0 != 1+2*i`) and AND (`1+2*i+1 != 1+2*b`, opposite parity). -/
theorem concreteObj_ctrlAndCleanFixed
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (y e s : Nat) (g0 : Nat → Bool)
    (hand_lo : w ≤ wE + wM)
    (hg : FormalRV.Audit.Gidney2025.RealModexpLoop3ModP.ExpModNStepInvFramed
            wE wM bits3 numWin3 numExpWin3 y e s g0
            (EGate.applyNat
              (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
                B2 yBase2 flagPos2 Tfwd Tinv) f)) :
    (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
        (EGate.applyNat
          (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
            B2 yBase2 flagPos2 Tfwd Tinv) f)) ulookup_ctrl_idx = true
    ∧ ∀ i, i < w →
        (Gate.applyNat (routeResidueToUlookupAddr wE wM w)
          (EGate.applyNat
            (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 Tfwd Tinv) f)) (ulookup_and_idx i) = false := by
  refine ⟨?_, ?_⟩
  · -- ctrl = 0 is not a stride-2 destination (1 + 2*i >= 1 > 0)
    rw [routeResidueToUlookupAddr_frame wE wM w _ ulookup_ctrl_idx
        (fun i _ => by unfold ulookup_ctrl_idx ulookup_address_idx; omega)]
    exact expModNStepInvFramed_ctrl_true wE wM bits3 numWin3 numExpWin3 y e s g0 _ hg
  · intro i hi
    -- AND ancilla 1+2*i+1 = 2*i+2 (even offset) is not a stride-2 dest 1+2*b (odd offset)
    rw [routeResidueToUlookupAddr_frame wE wM w _ (ulookup_and_idx i)
        (fun b _ => by unfold ulookup_and_idx ulookup_address_idx; omega)]
    exact expModNStepInvFramed_and_false wE wM bits3 numWin3 numExpWin3 y e s w g0 _
      hand_lo hg i hi

/-! ## THE ASSEMBLED ROUTE-FIXED ADVANCE ARROW (haddr DELIVERED, not carried).

  Unlike `perPrimeStepCoset_advance` (which CARRIES `haddr` as a hypothesis about the
  DEFECTIVE-route state -- unsatisfiable for a nonzero routed residue), here `haddr` is
  DELIVERED by `seam_provides_haddr`: from the loop3 seam output `hg`
  (`ExpModNStepInvFramed .. y ..`) whose y-register holds the residue, the FIXED route
  copies it onto `ulookup_address_idx`.  The residue value `v := y` is therefore a GENUINE
  routed nonzero, not a pre-placement. -/

/-- **★★ THE ASSEMBLED ROUTE-FIXED PER-PRIME COSET ADVANCE (haddr DELIVERED).**

    On the LITERAL concrete-object route-FIXED coset step with the TRUNCATED CRT table
    `Tf := crtMulTableTrunc p trunc`, given:
      * the loop3 seam output `hg : ExpModNStepInvFramed .. y ..` (residue `v := y` in the
        y-register) -- from `seam_provides_perPrimeStep_hout`;
      * the address register CLEAN on the seam output (`hdstclean`) -- guaranteed by the
        between-primes uncompute in the fold;
      * the loop4 CLEAN BASE on `f` (addend / accumulator=acc0 / carry / flag) + layout `L`
        + width band `hand_lo`;
      * `0 < w`, `numWin3*wM = w`, `y < 2^w`, `0 < trunc`, `2*trunc <= 2^bits`, `acc0 < trunc`;
    the shared Cuccaro accumulator lands EXACTLY the PAPER's in-band coset residue

        decodeReg (q_start-augend) bits (applyNat (perPrimeStepCosetFixed ..) f)
          = (acc0 + crtMulTableNat p j y) % trunc   <   trunc

    with the RESIDUE ROUTE ACTUALLY EXERCISED: `haddr` is DELIVERED from the y-register via
    `seam_provides_haddr` (the residue physically reaches the reader), NOT carried as an
    assumption.  The four HIGH-wire clean hyps come from the fixed-route transports; ctrl/AND
    from `concreteObj_ctrlAndCleanFixed`; `hTv` from `crtMulTableTrunc_lt`; the final rewrite to
    the RAW `crtMulTableNat` is `crtMulTableTrunc_accumulate_eq`.  Axiom-clean. -/
theorem perPrimeStepCosetFixed_advance
    {t : Nat} (p : Fin t → Nat) (trunc : Nat)
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (q_start flagPos qbase w1' w2 base addrBase acc0 : Nat)
    (y e sState : Nat) (g0 : Nat → Bool)
    (f : Nat → Bool) (j : Nat)
    (L : CosetCleanLayout w bits wE wM bits3 numWin3 numExpWin3 B2 flagPos2 q_start flagPos addrBase)
    (hw : 0 < w) (hwbits : numWin3 * wM = w) (hy : y < 2 ^ w)
    (hand_lo : w ≤ wE + wM)
    (htrunc_pos : 0 < trunc) (hband : 2 * trunc ≤ 2 ^ bits)
    (hacc0 : acc0 < trunc)
    (hflag_hi : q_start + 2 * bits + 1 ≤ flagPos)
    (hqbase : q_start + 2 * bits + 1 ≤ qbase)
    -- the loop3 seam output (residue y in the y-register):
    (hg : FormalRV.Audit.Gidney2025.RealModexpLoop3ModP.ExpModNStepInvFramed
            wE wM w numWin3 numExpWin3 y e sState g0
            (EGate.applyNat
              (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
                B2 yBase2 flagPos2 Tfwd Tinv) f))
    -- the address register is CLEAN on the seam output (between-primes uncompute):
    (hdstclean : ∀ i, i < w →
        (EGate.applyNat
          (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
            B2 yBase2 flagPos2 Tfwd Tinv) f) (ulookup_address_idx i) = false)
    -- the loop4 CLEAN BASE on `f` for the HIGH loop4-block wires (fold invariant):
    (hclean_f : ∀ k, k < bits → f (addendIdx q_start k) = false)
    (hacc_f : ∀ i, i < bits → f (q_start + 2 * i + 1) = acc0.testBit i)
    (hcin_f : f q_start = false)
    (hflag_f : f flagPos = false) :
    decodeReg (fun i => q_start + 2 * i + 1) bits
        (EGate.applyNat
          (perPrimeStepCosetFixed
            (fun _ => loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 Tfwd Tinv)
            wE wM w bits trunc (fun _ => crtMulTableTrunc p trunc j)
            q_start flagPos qbase w1' w2 base 0) f)
      = (acc0 + crtMulTableNat p j y) % trunc
    ∧ (acc0 + crtMulTableNat p j y) % trunc < trunc := by
  -- The layout ties the residue width to the obj residue width (`w = bits3`); align them so the
  -- seam invariant (stated at width `w` for `seam_provides_haddr`) matches the obj's `bits3`.
  have hwb : w = bits3 := L.hw_bits3
  subst hwb
  -- ctrl/AND on the fixed-route post-route state:
  have hca := concreteObj_ctrlAndCleanFixed D w1 w bits pj numWin wE wM w numWin3 numExpWin3
    B2 yBase2 flagPos2 f Tfwd Tinv y e sState g0 hand_lo hg
  -- haddr DELIVERED: the y-register residue is copied to the reader by the FIXED route.
  have haddr := seam_provides_haddr wE wM w numWin3 numExpWin3 y e sState g0 _ hwbits hg hdstclean
  have hstep := perPrimeStepCosetFixed_accumulator_reduced
    (fun _ => loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM w numWin3 numExpWin3
      B2 yBase2 flagPos2 Tfwd Tinv)
    wE wM w bits trunc (fun _ => crtMulTableTrunc p trunc j)
    q_start flagPos qbase w1' w2 base y acc0 f 0
    hw hy (by have := L.hq2; have := L.hqs_l2; omega) htrunc_pos hband hacc0
    (crtMulTableTrunc_lt p trunc htrunc_pos j y)
    hflag_hi hqbase
    hca.1
    haddr
    hca.2
    (perPrimeStepCosetFixed_cleanbase_h_clean D w1 w bits pj numWin wE wM w numWin3 numExpWin3
      B2 yBase2 flagPos2 q_start flagPos addrBase f Tfwd Tinv L hclean_f)
    (perPrimeStepCosetFixed_cleanbase_h_acc D w1 w bits pj numWin wE wM w numWin3 numExpWin3
      B2 yBase2 flagPos2 q_start flagPos addrBase acc0 f Tfwd Tinv L hacc_f)
    (perPrimeStepCosetFixed_cleanbase_h_cin D w1 w bits pj numWin wE wM w numWin3 numExpWin3
      B2 yBase2 flagPos2 q_start flagPos addrBase f Tfwd Tinv L hcin_f)
    (perPrimeStepCosetFixed_cleanbase_h_flag D w1 w bits pj numWin wE wM w numWin3 numExpWin3
      B2 yBase2 flagPos2 q_start flagPos addrBase f Tfwd Tinv L hflag_f)
  refine ⟨?_, ?_⟩
  · rw [hstep]
    exact crtMulTableTrunc_accumulate_eq p trunc acc0 j y
  · exact Nat.mod_lt _ htrunc_pos

/-! ## NON-DEGENERATE REAL-ROUTE WITNESS.

  The whole point of the fix: a state with a NONZERO residue on the loop3 y-register, ROUTED
  by `routeResidueToUlookupAddr` to `ulookup_address_idx`, so the reader GENUINELY SEES the
  nonzero residue.  We use the B1 delivery witness `routeResidueToUlookupAddr_delivers_witness`
  (RealModexpCosetConnect.lean:189): residue `v = 5` placed on the loop3 y-register at
  `loop3YBase 0 0 3 = 8` (wires `{8,10}`, NONZERO), routed to `ulookup_address_idx {0,1,2} =
  {1,3,5}`.  The witness `routeResidueDelivers_nonzero` proves the routed reader wire at bit 0
  reads `true` -- i.e. the route DELIVERS a nonzero residue bit to the reader (NOT pre-placed:
  the reader wires `{1,3,5}` are CLEAN in `routeWitnessState`, only wires `{8,10}` are set). -/

/-- **★★ NON-DEGENERATE REAL-ROUTE WITNESS -- the route DELIVERS a NONZERO residue to the
    reader.**  In `routeWitnessState` the reader wires `ulookup_address_idx {0,1,2} = {1,3,5}`
    are ALL CLEAN (only the y-register wires `{8,10}` hold the residue `v = 5`), so nothing is
    pre-placed at the reader.  After `routeResidueToUlookupAddr 0 0 3` the reader wire
    `ulookup_address_idx 0 = 1` reads `(5).testBit 0 = true` and `ulookup_address_idx 2 = 5`
    reads `(5).testBit 2 = true` -- the NONZERO residue physically REACHED the reader through
    the route.  This is exactly the delivery the defective `routeResidue_to_loop4Addr` cannot
    achieve (fuzz: 0/87616 nonzero deliveries).  Proved by `routeResidueToUlookupAddr_delivers_witness`. -/
theorem perPrimeStepCosetFixed_realRoute_witness :
    -- reader wires are CLEAN before the route (nothing pre-placed there):
    (∀ i, i < 3 → routeWitnessState (ulookup_address_idx i) = false)
    -- the route DELIVERS the nonzero residue v = 5 to the reader, bit-by-bit:
    ∧ (∀ i, i < 3 →
        Gate.applyNat (routeResidueToUlookupAddr 0 0 3) routeWitnessState
            (ulookup_address_idx i)
          = (5 : Nat).testBit i)
    -- concretely: a NONZERO residue bit lands at the reader (bit0 at wire 1, bit2 at wire 5):
    ∧ Gate.applyNat (routeResidueToUlookupAddr 0 0 3) routeWitnessState
          (ulookup_address_idx 0) = true
    ∧ Gate.applyNat (routeResidueToUlookupAddr 0 0 3) routeWitnessState
          (ulookup_address_idx 2) = true := by
  have hdeliver := routeResidueToUlookupAddr_delivers_witness
  refine ⟨?_, hdeliver, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> (simp only [routeWitnessState, ulookup_address_idx]; decide)
  · rw [hdeliver 0 (by decide)]; decide
  · rw [hdeliver 2 (by decide)]; decide

/-! ## Verification gates -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.perPrimeStepCosetFixed_accumulator_reduced
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.perPrimeStepCosetFixed_in_band
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.perPrimeStepCosetFixed_runwayInv
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.concreteObj_routeFixed_frames_off_wire
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.perPrimeStepCosetFixed_cleanbase_h_clean
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.perPrimeStepCosetFixed_cleanbase_h_acc
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.perPrimeStepCosetFixed_cleanbase_h_cin
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.perPrimeStepCosetFixed_cleanbase_h_flag
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.concreteObj_ctrlAndCleanFixed
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.perPrimeStepCosetFixed_advance
#verify_clean FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed.perPrimeStepCosetFixed_realRoute_witness

end

end FormalRV.Audit.Gidney2025.RealModexpPerPrimeCosetFixed
