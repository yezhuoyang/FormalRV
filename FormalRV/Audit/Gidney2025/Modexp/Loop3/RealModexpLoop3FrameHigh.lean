/-
  FormalRV.Audit.Gidney2025.RealModexpLoop3FrameHigh
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- THE MISSING loop3 HIGH-SIDE FRAME.

  The MEASURED loop3 `rowLoop3QuantumModPE` is the IDENTITY on every wire AT/ABOVE
  its footprint top `dimRev = eBase + numExpWin*wE + 1`.  This is the HIGH-side
  analogue of `RealModexpPerPrimeDisjoint.rowLoop4Contig_frame_low` (loop4's measured
  low-side frame): a PURE structural identity on ARBITRARY inputs `f` (no
  clean-input / invariant assumption).

  ## Why a pure structural frame (ROUTE A), not the value-invariant frames

  The value chain in `RealModexpLoop3EBase` (the `(F0)`/`(E)` conjuncts of
  `ExpModNStepInvE`) threads a frame, but it carries STATE SEMANTICS
  (`expMulInputOf`, `encodeReg`) and holds only on invariant states -- not the pure
  `f`-agnostic identity the carried hypothesis needs.  The twin agreement
  `rowLoop3Rev_agrees` likewise holds only on clean `ExpModNStepInvE` inputs, so the
  twin's frame cannot be lifted to arbitrary `f` directly.

  So we prove the frame STRUCTURALLY, exactly as loop4's measured frame is proved:
  the measured loop3 EGate is BOUNDED by `dimRev` -- every `EGate.base h` leaf is a
  `Gate.WellTyped dimRev` gate and every measurement-clear `EGate.mz q` targets a wire
  `q < dimRev` -- so `EGate.applyNat` leaves every wire `>= dimRev` untouched.

  The bound is the SAME wire structure the twin's `rowLoop3Rev_wellTyped` already
  proves: the measured step `measExpWindowModNStepOf` differs from the reversible twin
  step `measExpWindowModNStepOfRev` ONLY in that the reversible mod-`p` re-reads are
  replaced by measurement-clears `mzList` of the SAME addend wires
  (`addendIdx q_start l = q_start + 2*l + 2`), which sit strictly inside loop3's
  block, `< dimRev` by `EBaseOK`.  So we REUSE the twin's well-typedness leaf lemmas
  (`copyWindowAt_wellTyped`, `lookupReadAt_wellTyped`, `cuccaro_n_bit_adder_full_wellTyped`,
  `modNReduceFlag_wellTyped`, `regCompareXor_wellTyped`, `accYSwap_cuccaro_wellTyped`)
  for the `base` leaves, and add the `mz`-target bound for the two `mzList` clears.

  ## What THIS file delivers

    * `EGate.HighFramed dim` -- a local structural predicate: `base h` -> `WellTyped dim h`,
      `mz q` -> `q < dim`, `seq a b` -> both.  (A measured-IR analogue of `Gate.WellTyped`.)
    * `egate_applyNat_frame_high` -- a `HighFramed dim` EGate leaves every `p >= dim`
      unchanged (structural induction; `applyNat_frame` for `base`, `update_neq` for `mz`).
    * `mzList_highFramed` -- an `mzList L` is `HighFramed dim` when every `q in L` is `< dim`.
    * `measModNLookupAddStep_highFramed` / `measExpWindowModNStepOf_highFramed` /
      `measWindowedExpModPPass_highFramed` / `measExpWindowModPInPlaceOfE_highFramed` /
      `measWindowedExpModPE_highFramed` -- the bottom-up bound, MIRRORING the twin's
      `rowLoop3Rev_wellTyped` fold, at `dimRev`.
    * `rowLoop3QuantumModPE_highFramed` -- the measured loop3 headline is `HighFramed dimRev`.
    * `rowLoop3QuantumModPE_frame_high` -- **THE FRAME**: for ARBITRARY `f`, the measured
      loop3 is the identity on every `q >= dimRev`.
    * `rowLoop3QuantumModPE_frame_high_of_dimBody` -- **THE HAND-OFF**: packages the frame
      in the exact shape of the carried `hLoop3FramesHigh` hypothesis of
      `RealModexpPerPrimeDisjointBody.rowPerPrimeBody_disjoint_val`, given the single
      layout side-condition `dimRev w3 w3 bits3 numWin3 numExpWin3 dlogBase <= dimBody`
      (loop3's whole footprint below `dimBody`).

  ## The hand-off to `hLoop3FramesHigh`

  The carried hypothesis demands loop3 be the identity on every wire `q >= dimBody`,
  APPLIED to the state `loop12 f0` (loop1;loop2 run first).  The frame here holds for
  every input, so `rowLoop3QuantumModPE_frame_high_of_dimBody` discharges it for the
  specific input `loop12 f0` given the layout constraint

      dimRev w3 w3 bits3 numWin3 numExpWin3 dlogBase <= dimBody               (HAND-OFF)

  i.e. `dimBody` sits at/above the TOP of loop3's whole footprint.  Since
  `bodyDimRev = dimRev w3 w3 ...` and the body carries
  `hdimLoop2_le_dimRev : dimLoop2 <= bodyDimRev`, this is a pure `omega`-checkable
  layout side-condition on the body's offsets.

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.  ASCII-only
  comments.  NOT wired into any aggregate root.  #verify_clean, fresh #print axioms
  subset {propext, Classical.choice, Quot.sound}.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Loop3.RealModexpLoop3EBase
import FormalRV.Shor.GidneyInPlace.Gate.Def.GatePerm

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.RealModexpLoop3FrameHigh

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.BQAlgo.WindowedModNShor (accYSwap_cuccaro_wellTyped)
open FormalRV.Shor.GidneyInPlace.GatePerm (applyNat_frame)

/-============================================================================
  PART 1 -- The structural EGate HIGH-FRAME predicate + its frame lemma.

  `EGate.HighFramed dim` is the measured-IR analogue of `Gate.WellTyped dim`: every
  `base h` leaf is `Gate.WellTyped dim h` (so its writes are `< dim`) and every
  measurement-clear `mz q` targets `q < dim`.  Such an EGate leaves every wire
  `p >= dim` unchanged.
============================================================================-/

/-- **The structural EGate high-frame predicate.**  `base h` -> `h` well-typed at `dim`;
    `mz q` -> `q < dim`; `seq a b` -> both.  All writes (`base` updates and `mz` clears)
    land strictly below `dim`. -/
def EGateHighFramed (dim : Nat) : EGate → Prop
  | .base h => Gate.WellTyped dim h
  | .mz q => q < dim
  | .seq a b => EGateHighFramed dim a ∧ EGateHighFramed dim b

/-- **THE FRAME.**  A `HighFramed dim` measured EGate is the IDENTITY on every wire
    `p >= dim`.  Structural induction: `base` frames via `applyNat_frame`; `mz q`
    frames via `update_neq` (`p != q` since `q < dim <= p`); `seq` composes. -/
theorem egate_applyNat_frame_high :
    ∀ (e : EGate) (dim : Nat), EGateHighFramed dim e →
      ∀ (f : Nat → Bool) (p : Nat), dim ≤ p → EGate.applyNat e f p = f p := by
  intro e
  induction e with
  | base h =>
    intro dim hb f p hp
    exact applyNat_frame h dim hb f p hp
  | mz q =>
    intro dim hb f p hp
    -- hb : EGateHighFramed dim (mz q) is DEFEQ q < dim; extract it for omega
    have hqd : q < dim := hb
    -- EGate.applyNat (mz q) f = Function.update f q false
    show Function.update f q false p = f p
    exact Function.update_of_ne (by omega : p ≠ q) false f
  | seq a b iha ihb =>
    intro dim hb f p hp
    obtain ⟨ha, hbnd⟩ := hb
    -- EGate.applyNat (seq a b) f = EGate.applyNat b (EGate.applyNat a f)
    show EGate.applyNat b (EGate.applyNat a f) p = f p
    rw [ihb dim hbnd (EGate.applyNat a f) p hp, iha dim ha f p hp]

/-- An `mzList L` is `HighFramed dim` when every wire `q in L` is `< dim` (`0 < dim`
    covers the `nil` base case, `mzList [] = EGate.base Gate.I`, `WellTyped dim I = 0 < dim`).
    `mzList (q::qs) = EGate.seq (mzList qs) (EGate.mz q)`. -/
theorem mzList_highFramed (dim : Nat) (hdim : 0 < dim) :
    ∀ (L : List Nat), (∀ q ∈ L, q < dim) → EGateHighFramed dim (mzList L) := by
  intro L
  induction L with
  | nil =>
    intro _
    -- mzList [] = EGate.base Gate.I; HighFramed = WellTyped dim I = 0 < dim
    show Gate.WellTyped dim Gate.I
    exact hdim
  | cons q qs ih =>
    intro h
    -- mzList (q :: qs) = EGate.seq (mzList qs) (EGate.mz q)
    refine ⟨ih (fun q' hq' => h q' (List.mem_cons.mpr (Or.inr hq'))), ?_⟩
    exact h q (List.mem_cons.mpr (Or.inl rfl))

/-============================================================================
  PART 2 -- The measured mod-`p` lookup-add step is HighFramed at `dimRev`.

  `measModNLookupAddStep` is the 7-`seq` `read . add . mz-clear . reduce . read .
  compare . mz-clear`.  The five `base` leaves are well-typed at `dimRev` (SAME leaf
  lemmas the twin's `modNLookupAddStep_wellTyped_local` uses); the two `mzList` clears
  target `addendIdx q_start l = q_start + 2*l + 2 < dimRev` for `l < bits`.
============================================================================-/

/-- **The measured mod-`p` lookup-add step is `HighFramed dim`** at the loop3 layout,
    when the adder block + flag fit below `dim` (`q_start + 2*bits + 1 <= dim`, `flagPos
    < dim`) with the usual placement side-conditions.  MIRRORS the twin's
    `modNLookupAddStep_wellTyped_local`: same five `base` leaves, plus the two
    `mzList` clears (targets `addendIdx q_start l < dim`). -/
theorem measModNLookupAddStep_highFramed (w bits N : Nat) (T : Nat → Nat)
    (q_start flagPos dim : Nat) (hw : 0 < w)
    (hq : 2 * w + 1 ≤ q_start) (h_ws : q_start + 2 * bits + 1 ≤ dim)
    (h_flag : flagPos < dim) (h_ne : flagPos ≠ q_start + 2 * bits)
    (h_add : ∀ i, i < bits → flagPos ≠ q_start + 2 * i + 2) :
    EGateHighFramed dim (measModNLookupAddStep w bits N T q_start flagPos) := by
  -- lookupReadAt is well-typed (same as the twin's local lemma)
  have h_look : Gate.WellTyped dim
      (lookupReadAt w (addendIdx q_start) bits T) := by
    apply FormalRV.BQAlgo.WindowedModNShor.lookupReadAt_wellTyped w bits
      (addendIdx q_start) T dim hw (by omega)
    intro j hj
    unfold addendIdx ulookup_and_idx
    constructor <;> omega
  -- the two mzList clears target addendIdx q_start l = q_start + 2*l + 2 < dim
  have hdim : 0 < dim := by omega
  have h_mz : ∀ q ∈ (List.range bits).map (addendIdx q_start), q < dim := by
    intro q hq'
    rw [List.mem_map] at hq'
    obtain ⟨l, hl, hqeq⟩ := hq'
    rw [List.mem_range] at hl
    have hval : addendIdx q_start l = q_start + 2 * l + 2 := rfl
    rw [hval] at hqeq
    omega
  -- assemble the 7-seq: read ; add ; mz ; reduce ; read ; compare ; mz
  refine ⟨h_look, ?_, mzList_highFramed dim hdim _ h_mz, ?_, h_look, ?_,
    mzList_highFramed dim hdim _ h_mz⟩
  · exact cuccaro_n_bit_adder_full_wellTyped bits q_start dim h_ws
  · exact FormalRV.BQAlgo.WindowedModNShor.modNReduceFlag_wellTyped bits q_start N flagPos dim
      h_ws h_flag h_ne h_add
  · exact FormalRV.BQAlgo.WindowedModNShor.regCompareXor_wellTyped bits q_start flagPos dim
      h_ws h_flag h_ne

/-============================================================================
  PART 3 -- Bottom-up HighFramed at `dimRev`, MIRRORING the twin fold.

  `dimRev wE wM bits numWin numExpWin eBase = eBase + numExpWin*wE + 1`.  We reuse
  `dimRev` from `RealModexpUnloop3Contig` structurally by re-deriving the same wire
  bounds (all leaf lemmas identical to the twin's well-typedness proof).
============================================================================-/

/-- The covering dimension = loop3's footprint top (identical to the twin's
    `RealModexpUnloop3Contig.dimRev`). -/
def dimRev (wE wM bits numWin numExpWin eBase : Nat) : Nat :=
  eBase + numExpWin * wE + 1

/-- **The measured step twin is `HighFramed`** at `dimRev`, for `k < numExpWin`,
    `j < numWin`, under `EBaseOK` and width positivity.  Same wire bounds as the twin's
    `measExpWindowModNStepOfRev_wellTyped`. -/
theorem measExpWindowModNStepOf_highFramed
    (wE wM bits N numWin numExpWin eBase k j : Nat)
    (T : Nat → Nat) (hwM : 0 < wM) (hwE : 0 < wE) (hb1 : 1 ≤ bits)
    (hk : k < numExpWin) (hj : j < numWin)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase) :
    EGateHighFramed (dimRev wE wM bits numWin numExpWin eBase)
      (measExpWindowModNStepOf wE wM bits N T (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k j) := by
  obtain ⟨hEB_hi, hEB_lo⟩ := hEB
  set dim := dimRev wE wM bits numWin numExpWin eBase with hdimdef
  have hdim_val : dim = eBase + numExpWin * wE + 1 := rfl
  have hjm : j * wM + wM ≤ numWin * wM := by
    have h1 : (j + 1) * wM ≤ numWin * wM := Nat.mul_le_mul_right wM (by omega)
    have h2 : (j + 1) * wM = j * wM + wM := by ring
    omega
  have hkm : k * wE + wE ≤ numExpWin * wE := by
    have h1 : (k + 1) * wE ≤ numExpWin * wE := Nat.mul_le_mul_right wE (by omega)
    have h2 : (k + 1) * wE = k * wE + wE := by ring
    omega
  -- copyWindowAt wM yBase j 0 (well-typed, same as twin)
  have hMul : Gate.WellTyped dim
      (copyWindowAt wM (1 + 2 * (wE + wM) + (2 * bits + 1)) j 0) :=
    copyWindowAt_wellTyped wM _ j 0 dim (by rw [hdim_val]; omega)
      (fun i hi => by rw [hdim_val]; omega) (fun i hi => by omega)
  -- copyWindowAt wE eBase k wM (well-typed, same as twin)
  have hExp : Gate.WellTyped dim (copyWindowAt wE eBase k wM) :=
    copyWindowAt_wellTyped wE eBase k wM dim (by rw [hdim_val]; omega)
      (fun i hi => by rw [hdim_val]; omega) (fun i hi => by omega)
  -- measModNLookupAddStep (HighFramed, via PART 2)
  have hMid : EGateHighFramed dim
      (measModNLookupAddStep (wE + wM) bits N T (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE)) :=
    measModNLookupAddStep_highFramed (wE + wM) bits N T (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) dim
      (by omega) (by omega)
      (by rw [hdim_val]; omega)
      (by rw [hdim_val]; omega)
      (by omega)
      (fun i hi => by omega)
  -- the measured step = seq (seq (seq (seq (base cpM) (base cpE)) MID) (base cpE)) (base cpM)
  exact ⟨⟨⟨⟨hMul, hExp⟩, hMid⟩, hExp⟩, hMul⟩

/-- Local foldl-`seq` HighFramed lifter (matches the measured pass/fold shape:
    `EGate.seq g (G i)` over a `List Nat`, init `EGate.base Gate.I`). -/
theorem highFramed_foldl_seq_local (G : Nat → EGate) (dim : Nat) :
    ∀ (l : List Nat) (init : EGate), EGateHighFramed dim init →
      (∀ i ∈ l, EGateHighFramed dim (G i)) →
      EGateHighFramed dim (l.foldl (fun g i => EGate.seq g (G i)) init) := by
  intro l
  induction l with
  | nil => intro init hinit _; exact hinit
  | cons a t ih =>
    intro init hinit h
    simp only [List.foldl_cons]
    exact ih (EGate.seq init (G a))
      ⟨hinit, h a (List.mem_cons.mpr (Or.inl rfl))⟩
      (fun i hi => h i (List.mem_cons.mpr (Or.inr hi)))

/-- The measured mul-window pass is `HighFramed` at `dimRev` (fold over `j`). -/
theorem measWindowedExpModPPass_highFramed
    (wE wM p bits numWin numExpWin eBase k : Nat) (Tfam : Nat → Nat → Nat)
    (hwM : 0 < wM) (hwE : 0 < wE) (hb1 : 1 ≤ bits) (hk : k < numExpWin)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase) :
    EGateHighFramed (dimRev wE wM bits numWin numExpWin eBase)
      (measWindowedExpModPPass wE wM p Tfam bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin) := by
  unfold measWindowedExpModPPass
  apply highFramed_foldl_seq_local _ (dimRev wE wM bits numWin numExpWin eBase)
    (List.range numWin) (EGate.base Gate.I)
    (show (0 : Nat) < dimRev wE wM bits numWin numExpWin eBase by unfold dimRev; omega)
  intro j hj
  have hjW : j < numWin := List.mem_range.mp hj
  -- measExpWindowModPStepOf = measExpWindowModNStepOf at N := p
  exact measExpWindowModNStepOf_highFramed wE wM bits p numWin numExpWin eBase k j
    (Tfam j) hwM hwE hb1 hk hjW hEB

/-- The measured in-place round is `HighFramed` at `dimRev` (fwd pass ; swap ; inv pass).
    `hbits : numWin*wM = bits` is needed for the accY-swap block to fit `< dimRev`
    (the swap borrows the `bits`-wide y-register, at/below `numWin*wM` inside the block). -/
theorem measExpWindowModPInPlaceOfE_highFramed
    (wE wM p bits numWin numExpWin eBase k : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (hwM : 0 < wM) (hwE : 0 < wE) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hk : k < numExpWin)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase) :
    EGateHighFramed (dimRev wE wM bits numWin numExpWin eBase)
      (measExpWindowModPInPlaceOfE wE wM p Tfwd Tinv bits numWin numExpWin eBase k) := by
  obtain ⟨hEB_hi, hEB_lo⟩ := hEB
  unfold measExpWindowModPInPlaceOfE
  -- seq (seq (fwd pass) (base accYSwap)) (inv pass)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact measWindowedExpModPPass_highFramed wE wM p bits numWin numExpWin eBase k Tfwd
      hwM hwE hb1 hk ⟨hEB_hi, hEB_lo⟩
  · -- base accYSwap: well-typed at dimRev (same as twin); block fits via EBaseOK + hbits
    refine accYSwap_cuccaro_wellTyped (wE + wM) bits
      (dimRev wE wM bits numWin numExpWin eBase) ?_
    unfold dimRev
    -- 1 + 2*(wE+wM) + (2*bits+1) + bits <= eBase + numExpWin*wE + 1, via hEB_hi + hbits
    omega
  · exact measWindowedExpModPPass_highFramed wE wM p bits numWin numExpWin eBase k Tinv
      hwM hwE hb1 hk ⟨hEB_hi, hEB_lo⟩

/-- The measured outer exponentiation fold is `HighFramed` at `dimRev`. -/
theorem measWindowedExpModPE_highFramed
    (wE wM p bits numWin numExpWin eBase : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (hwM : 0 < wM) (hwE : 0 < wE) (hb1 : 1 ≤ bits) (hbits : numWin * wM = bits)
    (hEB : EBaseOK wE wM bits numWin numExpWin eBase) :
    EGateHighFramed (dimRev wE wM bits numWin numExpWin eBase)
      (measWindowedExpModPE wE wM p Tfwd Tinv bits numWin numExpWin eBase numExpWin) := by
  unfold measWindowedExpModPE
  apply highFramed_foldl_seq_local _ (dimRev wE wM bits numWin numExpWin eBase)
    (List.range numExpWin) (EGate.base Gate.I)
    (show (0 : Nat) < dimRev wE wM bits numWin numExpWin eBase by unfold dimRev; omega)
  intro k hk
  have hkE : k < numExpWin := List.mem_range.mp hk
  exact measExpWindowModPInPlaceOfE_highFramed wE wM p bits numWin numExpWin eBase k
    (Tfwd k) (Tinv k) hwM hwE hb1 hbits hkE hEB

/-- **`rowLoop3QuantumModPE` is `HighFramed`** at `dimRev` (`wE = wM = w3`).
    `hbits : numWin*w3 = bits` (lossless windowing) fits the accY-swap block below `dimRev`. -/
theorem rowLoop3QuantumModPE_highFramed
    (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits) (hbits : numWin * w3 = bits)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase) :
    EGateHighFramed (dimRev w3 w3 bits numWin numExpWin eBase)
      (rowLoop3QuantumModPE w3 p g_p g_pinv bits numWin numExpWin eBase) := by
  unfold rowLoop3QuantumModPE
  exact measWindowedExpModPE_highFramed w3 w3 p bits numWin numExpWin eBase
    (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3) hw3 hw3 hb1 hbits hEB

/-============================================================================
  PART 4 -- THE FRAME + THE HAND-OFF.
============================================================================-/

/-- **THE MEASURED loop3 HIGH-SIDE FRAME.**  For ARBITRARY `f`, the MEASURED loop3
    `rowLoop3QuantumModPE` is the IDENTITY on every wire `q >= dimRev` (its footprint
    top `eBase + numExpWin*w3 + 1`).  A pure structural identity -- no clean-input /
    invariant assumption.  This is the fact that (once `dimRev <= dimBody`) discharges
    the carried `hLoop3FramesHigh` of `rowPerPrimeBody_disjoint_val`. -/
theorem rowLoop3QuantumModPE_frame_high
    (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits) (hbits : numWin * w3 = bits)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase)
    (f : Nat → Bool)
    (q : Nat) (hq : dimRev w3 w3 bits numWin numExpWin eBase ≤ q) :
    EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits numWin numExpWin eBase) f q = f q :=
  egate_applyNat_frame_high (rowLoop3QuantumModPE w3 p g_p g_pinv bits numWin numExpWin eBase)
    (dimRev w3 w3 bits numWin numExpWin eBase)
    (rowLoop3QuantumModPE_highFramed w3 p g_p g_pinv bits numWin numExpWin eBase hw3 hb1 hbits hEB)
    f q hq

/-- **THE HAND-OFF -- loop3 frames every wire `>= dimBody`, given `dimRev <= dimBody`.**
    Packages `rowLoop3QuantumModPE_frame_high` in the EXACT shape of the carried
    `hLoop3FramesHigh` hypothesis of
    `RealModexpPerPrimeDisjointBody.rowPerPrimeBody_disjoint_val`: for the specific input
    `g := loop12 f0` (loop1 ; loop2 run first), loop3 is the identity on every wire
    `q >= dimBody`, discharged from the single layout side-condition
    `dimRev w3 w3 bits numWin numExpWin eBase <= dimBody` (loop3's whole footprint below
    `dimBody`).  Since `bodyDimRev = dimRev w3 w3 ...`, the caller supplies this by
    `omega` from `hdimLoop2_le_dimRev` + `hdimBody_loop2`. -/
theorem rowLoop3QuantumModPE_frame_high_of_dimBody
    (w3 p g_p g_pinv bits numWin numExpWin eBase dimBody : Nat)
    (hw3 : 0 < w3) (hb1 : 1 ≤ bits) (hbits : numWin * w3 = bits)
    (hEB : EBaseOK w3 w3 bits numWin numExpWin eBase)
    (hfoot : dimRev w3 w3 bits numWin numExpWin eBase ≤ dimBody)
    (g : Nat → Bool) :
    ∀ q, dimBody ≤ q →
      EGate.applyNat (rowLoop3QuantumModPE w3 p g_p g_pinv bits numWin numExpWin eBase) g q = g q := by
  intro q hq
  exact rowLoop3QuantumModPE_frame_high w3 p g_p g_pinv bits numWin numExpWin eBase hw3 hb1 hbits hEB
    g q (by omega)

/-! ## Verification gate -- the frame + the hand-off axiom-clean
    {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3FrameHigh.egate_applyNat_frame_high
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3FrameHigh.rowLoop3QuantumModPE_highFramed
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3FrameHigh.rowLoop3QuantumModPE_frame_high
#verify_clean FormalRV.Audit.Gidney2025.RealModexpLoop3FrameHigh.rowLoop3QuantumModPE_frame_high_of_dimBody

end FormalRV.Audit.Gidney2025.RealModexpLoop3FrameHigh
