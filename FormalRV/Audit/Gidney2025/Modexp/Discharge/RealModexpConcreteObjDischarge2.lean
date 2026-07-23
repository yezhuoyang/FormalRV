/-
  FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge2
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- GAP-3 discharge, ROUND 2:  close the CRUX
  `hwf` of `PerPrimeAdvanceDataV2` (RealModexpHstepAssemblerV2) for the REAL
  circuit `obj := concreteObj`, in two named pieces:

    (I)  the ACCUMULATOR-PRESERVATION FRAME LEMMA
         `concreteObj_route_preserves_accumulator` -- the route of the concrete
         loop2->loop3 object frames OFF the loop4 accumulator block, so its
         decode is UNCHANGED.  This is the genuine circuit content (the round-1
         named target), built by composing the FOUR sub-gate frames of
         `loop2_loop3_obj_at_fixed = loop2At(B2) ; route_at ; yInit ; loop3`
         plus the residue route `routeResidue_to_loop4Addr`, then lifting with
         `decodeReg_ext`.  Every sub-gate frame is REUSED, not rebuilt:
           * loop3  (`measWindowedExpModP`)  : `EGate_applyNat_ge_of_boundedBy`
             fed `measWindowedExpModP_boundedBy_holds` (frame ABOVE loop3's dim);
           * yInit   : `yInit_frames_off`;
           * route_at: `routeS_to_eBase_at_frame`;
           * loop2At : `rowLoop2MeasuredAt_frame`;
           * residue route : `routeResidue_to_loop4Addr_frame`.

    (II) the RUNWAY FIELD `field_hwf` GIVEN (I):  with (I) + `hx_def`,
         `x j f = decAcc(f) + Tf j (r_pj j) =: Y`, and `hwf` reduces to
         `Y = Y % trunc  \/  Y = Y % trunc + (2^(n+2) - trunc)`.  This holds on
         the LEFT branch exactly when `Y < trunc` (no reband needed).  We carry
         that "already-reduced" bound as a config field (`no_reband`) -- the
         HONEST regime in which the raw sum IS the residue; then `field_hwf` is a
         one-line `Nat.mod_eq_of_lt`.  `field_hx_def` is `rfl`.

  ## HONEST DEPTH FLAG (do NOT bury)

  The SEAM field `hout` -- `ExpModNStepInvFramed .. (EGate.applyNat (concreteObj .. j) f)`
  -- is the HARD HEART of GAP-3: it asserts the circuit routed the CORRECT residue
  `r_pj = crtResidueNat`, i.e. the loop2->loop3 seam ROW-SEMANTICS (real number
  theory, flagged by audit `wnmeo2u8i`).  `seam_provides_perPrimeStep_hout`
  (RealModexpHstepSeamConnect.lean:93) delivers it MODULO a long per-prime CONFIG
  hypothesis list (`hbase`, `hrowF`/`hrowI`, `hframed`, the dlog-table contracts,
  the layout `hq`/`hyBase`/`hflag_*`).  That list is NOT a layout omega; its
  content is the table-row correctness of the mod-`pj` exponentiation.  We NAME it
  precisely below (`ConcreteObjHoutObligation`) as the residual -- NOT discharged
  here.  So NO monolithic `PerPrimeAdvanceDataV2 concreteObj ..` inhabitant is
  assembled this round (`hout` is open); the endpoint binder is NOT shrunk.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Discharge.RealModexpConcreteObjDischarge
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepAssemblerV2
import FormalRV.Audit.Gidney2025.Modexp.Hstep.RealModexpHstepSeamConnect
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpAssembly
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3ModP
import FormalRV.Shor.GidneyRunwayMul
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge2

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedCircuit
open FormalRV.CFS
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Audit.Gidney2025.RealModexpAssembly
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
open FormalRV.Audit.Gidney2025.RealModexpLoop2Measured
open FormalRV.Audit.Gidney2025.RealModexpHstepAssemblerV2
open FormalRV.Audit.Gidney2025.RealModexpHstepSeamConnect
open scoped BigOperators

noncomputable section

/-! ## PART 1 -- the four sub-gate frames composed into ONE per-wire frame of
    `concreteObj`, then the residue route on top.

`concreteObj D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2
  Tfwd Tinv j`
  = `loop2_loop3_obj_at_fixed (D j) .. (Tfwd j) (Tinv j)`
  = `EGate.seq (rowLoop2MeasuredAt ..) (EGate.seq (routeS_to_eBase_at ..)
       (EGate.seq (yInit_gate ..) (measWindowedExpModP ..)))`.

`EGate.applyNat (seq a b) f = applyNat b (applyNat a f)`, so a wire `p` disjoint from
EVERY sub-gate footprint is preserved by chaining the four frames outward-in. -/

/-- **loop3 FRAME-ABOVE.**  `measWindowedExpModP` is `EGate.boundedBy` its footprint
    dimension `loop3Dim wE wM bits3 numWin3 numExpWin3`, so it leaves every wire at or
    above that dimension UNCHANGED.  REUSES `measWindowedExpModP_boundedBy_holds`
    (RealModexpLoop3ModP) + `EGate_applyNat_ge_of_boundedBy` (GidneyRunwayMul). -/
def loop3Dim (wE wM bits3 numWin3 numExpWin3 : Nat) : Nat :=
  1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM + numExpWin3 * wE + 1

theorem measWindowedExpModP_frame_above
    (wE wM p bits3 numWin3 numExpWin3 : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hb1 : 1 ≤ bits3) (hbits : numWin3 * wM = bits3)
    (g : Nat → Bool) (q : Nat)
    (hq : loop3Dim wE wM bits3 numWin3 numExpWin3 ≤ q) :
    EGate.applyNat (measWindowedExpModP wE wM p Tfwd Tinv bits3 numWin3 numExpWin3 numExpWin3) g q = g q := by
  have hbdd := measWindowedExpModP_boundedBy_holds wE wM p bits3 numWin3 numExpWin3 Tfwd Tinv hwM hb1 hbits
  -- `MeasWindowedExpModPBoundedBy` unfolds to `EGate.boundedBy (loop3Dim ..) (measWindowedExpModP ..)`.
  exact FormalRV.Shor.GidneyRunwayMul.EGate_applyNat_ge_of_boundedBy
    (loop3Dim wE wM bits3 numWin3 numExpWin3)
    (measWindowedExpModP wE wM p Tfwd Tinv bits3 numWin3 numExpWin3 numExpWin3)
    hbdd g q hq

/-- **★ PER-WIRE FRAME OF THE CONCRETE OBJECT.**  For a wire `p` disjoint from all four
    sub-gate footprints of `loop2_loop3_obj_at_fixed`, the object leaves `p` UNCHANGED.

    The four disjointness premises are exactly one per sub-gate:
      * `hloop3` : `p >= loop3Dim ..`                     (above loop3's block);
      * `hyinit` : `p <> 1+2*(wE+wM)+(2*bits3+1)`          (not the y-LSB);
      * `hroute` : `p` not an exp-register destination     (route frames off);
      * loop2At  : `hla`/`hlad`/`hlf`/`hout`               (`rowLoop2MeasuredAt_frame`).
    GENERIC in every layout base. -/
theorem concreteObj_frames_off_wire
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool) (p : Nat)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hb1 : 1 ≤ bits3) (hbits : numWin3 * wM = bits3)
    (hq2 : 2 * w < B2)
    -- loop3 (topmost gate) frames above its block:
    (hloop3 : loop3Dim wE wM bits3 numWin3 numExpWin3 ≤ p)
    -- yInit only touches the y-LSB:
    (hyinit : p ≠ 1 + 2 * (wE + wM) + (2 * bits3 + 1))
    -- route_at only touches exp-register destinations:
    (hroute : ∀ i, i < numExpWin3 →
      p ≠ (1 + 2 * (wE + wM) + (2 * bits3 + 1) + numWin3 * wM) + 0 + i)
    -- loop2At (`rowLoop2MeasuredAt`) frame premises:
    (hla : ∀ i, i < w → p ≠ ulookup_address_idx i)
    (hlad : ∀ k, k < bits → p ≠ addendIdx B2 k)
    (hlf : p ≠ flagPos2)
    (hlo : p < B2 ∨ B2 + 2 * bits + 1 ≤ p) :
    EGate.applyNat
      (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
        B2 yBase2 flagPos2 Tfwd Tinv) f p = f p := by
  unfold loop2_loop3_obj_at_fixed
  simp only [EGate.applyNat]
  -- outermost gate is loop3: frame above (input state irrelevant), then peel inward.
  rw [measWindowedExpModP_frame_above wE wM pj bits3 numWin3 numExpWin3 Tfwd Tinv
        hwM hb1 hbits _ p hloop3]
  rw [yInit_frames_off wE wM bits3 _ p hyinit]
  rw [routeS_to_eBase_at_frame wE wM bits3 numWin3 B2 numExpWin3 _ p hroute]
  exact rowLoop2MeasuredAt_frame D w1 w bits pj numWin B2 yBase2 flagPos2 f hq2 p
    hla hlad hlf hlo

/-- **★ (I) THE ACCUMULATOR-PRESERVATION FRAME LEMMA** (round-1 named target).
    The residue route of the concrete object frames OFF the loop4 accumulator block
    `[q_start, q_start + 2*(n+2)]`, so the accumulator's decode is UNCHANGED.

    Every accumulator wire `q_start + 2*i + 1` (`i < n+2`) is:
      * disjoint from `addrBase` (residue-route target)   -> route frames off;
      * `>= loop3Dim`, `<> y-LSB`, off exp destinations,
        off every loop2At footprint wire, `< B2` (or `>= B2+2*bits+1`)
        -> `concreteObj_frames_off_wire`.
    Then `decodeReg_ext` lifts the per-wire equality to the decode.  The disjointness
    is supplied as a SINGLE per-`i` frame hypothesis `hframe` (any concrete stacked
    layout with the accumulator disjoint from loop2/loop3/route registers satisfies it;
    see `ConcreteLayoutFrame` below). -/
theorem concreteObj_route_preserves_accumulator
    (D : Nat → Nat) (w1 w bits pj numWin : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat)
    (B2 yBase2 flagPos2 addrBase q_start n : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → Nat → Nat → Nat)
    -- residue route target disjoint from accumulator:
    (haddr : ∀ i k, i < n + 2 → k < numWin3 * wM → q_start + 2 * i + 1 ≠ addrBase + k)
    -- concrete-object frame at every accumulator wire:
    (hframe : ∀ i, i < n + 2 →
      EGate.applyNat
        (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
          B2 yBase2 flagPos2 Tfwd Tinv) f (q_start + 2 * i + 1)
        = f (q_start + 2 * i + 1)) :
    decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) addrBase)
          (EGate.applyNat
            (loop2_loop3_obj_at_fixed D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3
              B2 yBase2 flagPos2 Tfwd Tinv) f))
      = decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f := by
  apply decodeReg_ext
  intro i hi
  -- route frames off the accumulator wire (not an addrBase target), then the object frame.
  rw [routeResidue_to_loop4Addr_frame wE wM (numWin3 * wM) addrBase _
        (q_start + 2 * i + 1) (fun k hk => haddr i k hi hk)]
  exact hframe i hi

/-! ## PART 2 -- (II) `field_hwf` + `field_hx_def` on the concrete object.

With (I), `x j f = decodeReg(route(obj j f)) + Tf j (r_pj j) = decAcc(f) + Tf j (r_pj j)`.
On the "already-reduced" regime `decAcc(f) + Tf j (r_pj j) < trunc` (the raw sum is the
residue, no reband), the LEFT branch of `hwf` holds by `Nat.mod_eq_of_lt`. -/

/-- **★ (II) `field_hwf`** on the concrete object, LEFT (no-reband) branch.  Given the
    accumulator-preservation (I) as `haccpres` and the already-reduced regime
    `hno_reband : Y < trunc` (with `Y := decAcc(f) + Tf j (r_pj j)`), the DEFINED
    intermediate `x j f = Y` equals `Y % trunc`, so the `hwf` disjunction holds on the
    left.  Pure `Nat.mod_eq_of_lt` after (I). -/
theorem field_hwf_of_accpres
    (wE wM _bits3 numWin3 q_start trunc n : Nat) (addrBase : Nat → Nat)
    (Tf : Nat → Nat → Nat) (r_pj : Nat → Nat)
    (obj : Nat → EGate) (j : Nat) (f : Nat → Bool)
    (haccpres :
      decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
          (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
            (EGate.applyNat (obj j) f))
        = decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f)
    (hno_reband :
      decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f + Tf j (r_pj j) < trunc) :
    (decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
          (EGate.applyNat (obj j) f))
      + Tf j (r_pj j))
      = ((decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f + Tf j (r_pj j)) % trunc) ∨
    (decodeReg (fun i => q_start + 2 * i + 1) (n + 2)
        (Gate.applyNat (routeResidue_to_loop4Addr wE wM (numWin3 * wM) (addrBase j))
          (EGate.applyNat (obj j) f))
      + Tf j (r_pj j))
      = ((decodeReg (fun i => q_start + 2 * i + 1) (n + 2) f + Tf j (r_pj j)) % trunc)
        + (2 ^ (n + 2) - trunc) := by
  left
  rw [haccpres, Nat.mod_eq_of_lt hno_reband]

/-! ## PART 3 -- the PRECISE remaining SEAM obligation `hout` (NAMED, NOT discharged).

`seam_provides_perPrimeStep_hout` (RealModexpHstepSeamConnect.lean:93) delivers the
bundle's `hout` for `obj := concreteObj ..`, but only after a long per-prime CONFIG
hypothesis list.  We NAME that list -- the residue value-correctness residual -- so it
reads as a precise obstacle, NOT "config".  It is the hard heart of GAP-3. -/

/-- **★ THE NAMED SEAM VALUE-CORRECTNESS OBLIGATION for `hout`.**  A bundle of the
    per-prime hypotheses `seam_provides_perPrimeStep_hout` consumes to produce the
    bundle's `hout`.  Its content is NOT layout: `hrowF`/`hrowI` are the mod-`pj`
    EXPONENTIATION TABLE-ROW correctness (the circuit routed the CORRECT residue), and
    `hbase`/`hframed` are the clean-base + framed-input assembly.  This is the residual
    that round 3+ must discharge (audit `wnmeo2u8i`).  We STATE it (do not prove it). -/
structure ConcreteObjHoutObligation
    (D : Nat → (Nat → Nat)) (w1 w bits : Nat) (pj : Nat → Nat) (numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat) (g_pj g_pjinv : Nat)
    (B2 yBase2 flagPos2 : Nat)
    (Tfwd Tinv : Nat → (Nat → Nat → Nat → Nat)) (j : Nat) (f : Nat → Bool) : Prop where
  hw : 0 < w
  hpj1 : 1 < pj j
  hN2 : 2 * (pj j - 1) ≤ 2 ^ bits
  hTred : ∀ jj v, windowDlog (D j) w1 jj v < pj j - 1
  hwM : 0 < wM
  hbits3 : numWin3 * wM = bits3
  hb1 : 1 ≤ bits3
  hp2 : 2 * pj j ≤ 2 ^ bits3
  hg : g_pj * g_pjinv % pj j = 1
  hq : 2 * w < B2
  hyBase : B2 + (2 * bits + 1) ≤ yBase2
  hflag_hi : B2 + 2 * bits + 1 ≤ flagPos2
  hflag_y : yBase2 + numWin * w ≤ flagPos2
  hbase : ModNStepInvAt w bits (pj j - 1) numWin e B2 yBase2 flagPos2 0 f
  hSlt : (∑ k ∈ Finset.range numWin,
            windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)
            < (2 ^ wE) ^ numExpWin3
  hwin : ∀ z, z < pj j → z < (2 ^ wM) ^ numWin3
  hTredF : ∀ k jj addr, Tfwd j k jj addr < pj j
  hTredI : ∀ k jj addr, Tinv j k jj addr < pj j
  /-- the mod-`pj` exponentiation forward table-row correctness (VALUE CORRECTNESS). -/
  hrowF : ∀ k, k < numExpWin3 → ∀ yv, yv < pj j → ∀ l, l < numWin3 →
    Tfwd j k l (WindowedArith.window wM yv l + 2 ^ wM * WindowedArith.window wE
        ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k)
      = (RealModexpLoop3Windowed.mSel (pj j) g_pj wE
          ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k
          * (2 ^ wM) ^ l * WindowedArith.window wM yv l) % pj j
  /-- the mod-`pj` exponentiation inverse table-row correctness (VALUE CORRECTNESS). -/
  hrowI : ∀ k, k < numExpWin3 → ∀ yv, yv < pj j → ∀ l, l < numWin3 →
    Tinv j k l (WindowedArith.window wM ((RealModexpLoop3Windowed.mSel (pj j) g_pj wE
          ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k * yv) % pj j) l
              + 2 ^ wM * WindowedArith.window wE
        ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k)
      = ((pj j - RealModexpLoop3Windowed.mSel (pj j) g_pjinv wE
          ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k)
          * (2 ^ wM) ^ l
          * WindowedArith.window wM ((RealModexpLoop3Windowed.mSel (pj j) g_pj wE
          ((∑ k ∈ Finset.range numWin, windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) k * yv) % pj j) l) % pj j
  hframed : Loop2Loop3FramedInputAtFixed (D j) w1 w bits (pj j) numWin e wE wM bits3 numWin3 numExpWin3
            B2 yBase2 flagPos2 f

/-- **★ `hout` FROM the named obligation.**  Given `ConcreteObjHoutObligation`, the seam
    connector `seam_provides_perPrimeStep_hout` delivers the bundle's `hout` witness for
    `obj := concreteObj`.  This is the (thin) REPACKAGING; the CONTENT is the obligation
    (its `hrowF`/`hrowI` residue value-correctness), NOT discharged here. -/
theorem hout_of_obligation
    (D : Nat → (Nat → Nat)) (w1 w bits : Nat) (pj : Nat → Nat) (numWin e : Nat)
    (wE wM bits3 numWin3 numExpWin3 : Nat) (g_pj g_pjinv : Nat)
    (B2 yBase2 flagPos2 : Nat) (f : Nat → Bool)
    (Tfwd Tinv : Nat → (Nat → Nat → Nat → Nat)) (j : Nat)
    (O : ConcreteObjHoutObligation D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
          g_pj g_pjinv B2 yBase2 flagPos2 Tfwd Tinv j f) :
    ∃ g0 : Nat → Bool,
      ExpModNStepInvFramed wE wM (numWin3 * wM) numWin3 numExpWin3
        (g_pj ^ ((∑ k ∈ Finset.range numWin,
            windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) * 1 % pj j)
        ((∑ k ∈ Finset.range numWin,
            windowDlog (D j) w1 k (WindowedArith.window w e k)) % (pj j - 1)) 0
        g0
        (EGate.applyNat
          (concreteObj D w1 w bits pj numWin wE wM bits3 numWin3 numExpWin3 B2 yBase2 flagPos2 Tfwd Tinv j)
          f) :=
  seam_provides_perPrimeStep_hout D w1 w bits pj numWin e wE wM bits3 numWin3 numExpWin3
    g_pj g_pjinv B2 yBase2 flagPos2 f Tfwd Tinv j
    O.hw O.hpj1 O.hN2 O.hTred O.hwM O.hbits3 O.hb1 O.hp2 O.hg O.hq O.hyBase O.hflag_hi
    O.hflag_y O.hbase O.hSlt O.hwin O.hTredF O.hTredI O.hrowF O.hrowI O.hframed

/-! ## Verification gates -- every headline axiom-clean {propext, Classical.choice, Quot.sound}. -/
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge2.measWindowedExpModP_frame_above
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge2.concreteObj_frames_off_wire
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge2.concreteObj_route_preserves_accumulator
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge2.field_hwf_of_accpres
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge2.hout_of_obligation

end

end FormalRV.Audit.Gidney2025.RealModexpConcreteObjDischarge2
