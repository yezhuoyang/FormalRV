/-
  FormalRV.Audit.Gidney2025.GrayLoop3Stage
  ==============================================================================
  GAP-1 (paper-faithful lookup cost) -- the loop3 / unloop3 STAGE gates with the
  EFFICIENT Gray-code read, and their exact T-counts.

  This forks the loop3 measured fold (`rowLoop3QuantumModPE`) and the unloop3
  reversible fold (`unloop3Contig` = `reverse rowLoop3Rev`) so that every mod-`p`
  lookup-add step uses the Gray twin from `GrayLoop3Step` (`measModNLookupAddStepGray`
  / `modNLookupAddStepGray`) instead of the faithful `lookupReadAt`-based step.  Every
  def is byte-identical to its faithful original except the single inner leaf, and every
  count proof is the faithful proof with `tcount_measModNLookupAddStep` /
  `tcount_modNLookupAddStep` swapped for the Gray counts.

  Result (the per-stage Toffoli, at the loop3 merged `2*w3`-bit address `wE=wM=w3`):
    loop3  stage: numExpWin * (2 * (numWin * (4*(2^(2*w3) - 1) + 8*bits)))   [Toffoli]
    unloop3 stage: numExpWin * (2 * (numWin * (8*(2^(2*w3) - 1) + 8*bits)))  [Toffoli]
  vs the faithful stages' `... * (4*(2*w3)*2^(2*w3) + 8*bits)` / `... 8*(2*w3)*2^(2*w3)`.

  No sorry / native_decide / new axiom.  Counts reuse `EGate.tcount` / `Gate.tcount`.
  ASCII-only comments.
-/
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Modexp.Unloop.RealModexpUnloop3Contig
import FormalRV.Audit.Gidney2025.Resource.GrayLoop3Step
import FormalRV.Shor.GidneyInPlace.Gate.Def.GateReversible

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.GrayLoop3Stage

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Shor
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasuredWindowedModN
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP
open FormalRV.Audit.Gidney2025.RealModexpLoop3EBase
open FormalRV.Audit.Gidney2025.GrayLoop3Step
open FormalRV.Shor.GidneyInPlace.GateReversible (Gate.reverse)

/-- The address copy is Toffoli-free (a CX cascade).  Re-derived locally. -/
private theorem tcount_copyWindowAt_local (w srcBase j aOff : Nat) :
    Gate.tcount (copyWindowAt w srcBase j aOff) = 0 := by
  rw [copyWindowAt,
      FormalRV.Shor.WindowedCircuit.tcount_foldl_seq_const
        (fun i => Gate.CX (srcBase + j * w + i) (ulookup_address_idx (aOff + i))) 0 (fun _ => rfl)]
  simp [Gate.tcount]

/-- `Gate.tcount` is invariant under `Gate.reverse`.  Re-proved locally. -/
private theorem tcount_gate_reverse_local (g : Gate) :
    Gate.tcount (Gate.reverse g) = Gate.tcount g := by
  induction g with
  | I => rfl
  | X q => rfl
  | CX c t => rfl
  | CCX a b c => rfl
  | seq g1 g2 ih1 ih2 =>
      show Gate.tcount (Gate.reverse g2) + Gate.tcount (Gate.reverse g1)
             = Gate.tcount g1 + Gate.tcount g2
      rw [ih1, ih2]; ring

/-============================================================================
  PART 1 -- LOOP3 (measured, EGate) gray fork.
============================================================================-/

/-- Gray twin of `measExpWindowModNStepOf` (inner leaf -> `measModNLookupAddStepGray`). -/
def measExpWindowModNStepOfGray (wE wM bits N : Nat) (T : Nat → Nat)
    (q_start yBase eBase flagPos k j : Nat) : EGate :=
  EGate.seq (EGate.seq (EGate.seq (EGate.seq
    (EGate.base (copyWindowAt wM yBase j 0))
    (EGate.base (copyWindowAt wE eBase k wM)))
    (measModNLookupAddStepGray (wE + wM) bits N T q_start flagPos))
    (EGate.base (copyWindowAt wE eBase k wM)))
    (EGate.base (copyWindowAt wM yBase j 0))

/-- Gray twin of `measExpWindowModPStepOf` (= mod-`p` step at `N := p`). -/
def measExpWindowModPStepOfGray (wE wM p : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase flagPos k j : Nat) : EGate :=
  measExpWindowModNStepOfGray wE wM bits p T q_start yBase eBase flagPos k j

/-- Gray twin of `measWindowedExpModPPass` (mul-window fold). -/
def measWindowedExpModPPassGray (wE wM p : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase flagPos k numWin : Nat) : EGate :=
  (List.range numWin).foldl
    (fun g j => EGate.seq g
      (measExpWindowModPStepOfGray wE wM p (Tfam j) bits q_start yBase eBase flagPos k j))
    (EGate.base Gate.I)

/-- Gray twin of `measExpWindowModPInPlaceOfE` (fwd pass ; accY swap ; inv pass). -/
def measExpWindowModPInPlaceOfEGray (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin eBase k : Nat) : EGate :=
  EGate.seq
    (EGate.seq
      (measWindowedExpModPPassGray wE wM p Tfwd bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
      (EGate.base (accYSwap cuccaroAdder (wE + wM) bits)))
    (measWindowedExpModPPassGray wE wM p Tinv bits (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + (2 * bits + 1))
      eBase
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)

/-- Gray twin of `measWindowedExpModPE` (outer exponentiation fold). -/
def measWindowedExpModPEGray (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (bits numWin numExpWin eBase nE : Nat) : EGate :=
  (List.range nE).foldl
    (fun gate k => EGate.seq gate
      (measExpWindowModPInPlaceOfEGray wE wM p (Tfwd k) (Tinv k) bits numWin numExpWin eBase k))
    (EGate.base Gate.I)

/-- **Gray twin of `rowLoop3QuantumModPE`** -- the loop3 stage with the Gray read. -/
def rowLoop3QuantumModPEGray (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat) : EGate :=
  measWindowedExpModPEGray w3 w3 p (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3)
    bits numWin numExpWin eBase numExpWin

/-- Gray step T-count: `28*(2^(wE+wM) - 1) + 56*bits` (four T-free copies wrap the leaf). -/
theorem tcount_measExpWindowModPStepOfGray (wE wM p : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase flagPos k j : Nat) :
    EGate.tcount (measExpWindowModPStepOfGray wE wM p T bits q_start yBase eBase flagPos k j)
      = 28 * (2 ^ (wE + wM) - 1) + 56 * bits := by
  unfold measExpWindowModPStepOfGray measExpWindowModNStepOfGray
  simp only [EGate.tcount, tcount_copyWindowAt_local]
  rw [tcount_measModNLookupAddStepGray]
  ring

/-- Gray pass T-count: `numWin * (28*(2^(wE+wM) - 1) + 56*bits)` (fold induction). -/
theorem tcount_measWindowedExpModPPassGray (wE wM p : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase flagPos k numWin : Nat) :
    EGate.tcount (measWindowedExpModPPassGray wE wM p Tfam bits q_start yBase eBase flagPos k numWin)
      = numWin * (28 * (2 ^ (wE + wM) - 1) + 56 * bits) := by
  unfold measWindowedExpModPPassGray
  induction numWin with
  | zero => simp [EGate.tcount, Gate.tcount]
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show EGate.tcount ((List.range m).foldl
          (fun g j => EGate.seq g
            (measExpWindowModPStepOfGray wE wM p (Tfam j) bits q_start yBase eBase flagPos k j))
          (EGate.base Gate.I))
          + EGate.tcount (measExpWindowModPStepOfGray wE wM p (Tfam m) bits q_start yBase eBase flagPos k m)
        = (m + 1) * (28 * (2 ^ (wE + wM) - 1) + 56 * bits)
      rw [ih, tcount_measExpWindowModPStepOfGray]; ring

/-- Gray round T-count: `2 * (numWin * step)` (accY swap T-free). -/
theorem tcount_measExpWindowModPInPlaceOfEGray (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin eBase k : Nat) :
    EGate.tcount (measExpWindowModPInPlaceOfEGray wE wM p Tfwd Tinv bits numWin numExpWin eBase k)
      = 2 * (numWin * (28 * (2 ^ (wE + wM) - 1) + 56 * bits)) := by
  unfold measExpWindowModPInPlaceOfEGray
  simp only [EGate.tcount]
  rw [show Gate.tcount (accYSwap cuccaroAdder (wE + wM) bits) = 0 from
        tcount_accYSwap cuccaroAdder (wE + wM) bits,
      tcount_measWindowedExpModPPassGray, tcount_measWindowedExpModPPassGray]
  ring

/-- Gray exp-fold T-count over `nE` exp-windows: `nE * round`. -/
theorem tcount_measWindowedExpModPEGray (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (bits numWin numExpWin eBase nE : Nat) :
    EGate.tcount (measWindowedExpModPEGray wE wM p Tfwd Tinv bits numWin numExpWin eBase nE)
      = nE * (2 * (numWin * (28 * (2 ^ (wE + wM) - 1) + 56 * bits))) := by
  unfold measWindowedExpModPEGray
  induction nE with
  | zero => simp [EGate.tcount, Gate.tcount]
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show EGate.tcount ((List.range m).foldl
          (fun gate k => EGate.seq gate
            (measExpWindowModPInPlaceOfEGray wE wM p (Tfwd k) (Tinv k) bits numWin numExpWin eBase k))
          (EGate.base Gate.I))
          + EGate.tcount (measExpWindowModPInPlaceOfEGray wE wM p (Tfwd m) (Tinv m) bits numWin numExpWin eBase m)
        = (m + 1) * (2 * (numWin * (28 * (2 ^ (wE + wM) - 1) + 56 * bits)))
      rw [ih, tcount_measExpWindowModPInPlaceOfEGray]; ring

/-- **STAGE 3 (gray) -- loop3 total T-count**
    `= numExpWin * (2 * (numWin * (28*(2^(w3+w3) - 1) + 56*bits)))`. -/
theorem tcount_rowLoop3QuantumModPEGray (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat) :
    EGate.tcount (rowLoop3QuantumModPEGray w3 p g_p g_pinv bits numWin numExpWin eBase)
      = numExpWin * (2 * (numWin * (28 * (2 ^ (w3 + w3) - 1) + 56 * bits))) := by
  unfold rowLoop3QuantumModPEGray
  rw [tcount_measWindowedExpModPEGray]

/-============================================================================
  PART 2 -- UNLOOP3 (reversible, Gate) gray fork.
============================================================================-/

/-- Gray twin of `measExpWindowModNStepOfRev` (inner leaf -> `modNLookupAddStepGray`). -/
def measExpWindowModNStepOfRevGray (wE wM bits N : Nat) (T : Nat → Nat)
    (q_start yBase eBase flagPos k j : Nat) : Gate :=
  Gate.seq (Gate.seq (Gate.seq (Gate.seq
    (copyWindowAt wM yBase j 0)
    (copyWindowAt wE eBase k wM))
    (modNLookupAddStepGray (wE + wM) bits N T q_start flagPos))
    (copyWindowAt wE eBase k wM))
    (copyWindowAt wM yBase j 0)

/-- Gray twin of `measExpWindowModPStepOfRev`. -/
def measExpWindowModPStepOfRevGray (wE wM p : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase flagPos k j : Nat) : Gate :=
  measExpWindowModNStepOfRevGray wE wM bits p T q_start yBase eBase flagPos k j

/-- Gray twin of `measWindowedExpModPPassRev`. -/
def measWindowedExpModPPassRevGray (wE wM p : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase flagPos k numWin : Nat) : Gate :=
  (List.range numWin).foldl
    (fun g j => Gate.seq g
      (measExpWindowModPStepOfRevGray wE wM p (Tfam j) bits q_start yBase eBase flagPos k j))
    Gate.I

/-- Gray twin of `measExpWindowModPInPlaceOfERev`. -/
def measExpWindowModPInPlaceOfERevGray (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin eBase k : Nat) : Gate :=
  Gate.seq
    (Gate.seq
      (measWindowedExpModPPassRevGray wE wM p Tfwd bits (1 + 2 * (wE + wM))
        (1 + 2 * (wE + wM) + (2 * bits + 1))
        eBase
        (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)
      (accYSwap cuccaroAdder (wE + wM) bits))
    (measWindowedExpModPPassRevGray wE wM p Tinv bits (1 + 2 * (wE + wM))
      (1 + 2 * (wE + wM) + (2 * bits + 1))
      eBase
      (1 + 2 * (wE + wM) + (2 * bits + 1) + numWin * wM + numExpWin * wE) k numWin)

/-- Gray twin of `measWindowedExpModPERev`. -/
def measWindowedExpModPERevGray (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (bits numWin numExpWin eBase nE : Nat) : Gate :=
  (List.range nE).foldl
    (fun gate k => Gate.seq gate
      (measExpWindowModPInPlaceOfERevGray wE wM p (Tfwd k) (Tinv k) bits numWin numExpWin eBase k))
    Gate.I

/-- Gray twin of `rowLoop3Rev`. -/
def rowLoop3RevGray (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat) : Gate :=
  measWindowedExpModPERevGray w3 w3 p (wTfwd p g_p w3 w3) (wTinv p g_pinv w3 w3)
    bits numWin numExpWin eBase numExpWin

/-- **Gray twin of `unloop3Contig`** = `reverse rowLoop3RevGray`. -/
def unloop3ContigGray (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat) : Gate :=
  Gate.reverse (rowLoop3RevGray w3 p g_p g_pinv bits numWin numExpWin eBase)

/-- Gray reversible step T-count: `56*(2^(wE+wM) - 1) + 56*bits` (4 Gray reads). -/
theorem tcount_measExpWindowModPStepOfRevGray (wE wM p : Nat) (T : Nat → Nat)
    (bits q_start yBase eBase flagPos k j : Nat) :
    Gate.tcount (measExpWindowModPStepOfRevGray wE wM p T bits q_start yBase eBase flagPos k j)
      = 56 * (2 ^ (wE + wM) - 1) + 56 * bits := by
  unfold measExpWindowModPStepOfRevGray measExpWindowModNStepOfRevGray
  simp only [Gate.tcount, tcount_copyWindowAt_local]
  rw [tcount_modNLookupAddStepGray]
  ring

/-- Gray reversible pass T-count: `numWin * step`. -/
theorem tcount_measWindowedExpModPPassRevGray (wE wM p : Nat) (Tfam : Nat → Nat → Nat)
    (bits q_start yBase eBase flagPos k numWin : Nat) :
    Gate.tcount (measWindowedExpModPPassRevGray wE wM p Tfam bits q_start yBase eBase flagPos k numWin)
      = numWin * (56 * (2 ^ (wE + wM) - 1) + 56 * bits) := by
  unfold measWindowedExpModPPassRevGray
  induction numWin with
  | zero => simp [Gate.tcount]
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show Gate.tcount ((List.range m).foldl
          (fun g j => Gate.seq g
            (measExpWindowModPStepOfRevGray wE wM p (Tfam j) bits q_start yBase eBase flagPos k j))
          Gate.I)
          + Gate.tcount (measExpWindowModPStepOfRevGray wE wM p (Tfam m) bits q_start yBase eBase flagPos k m)
        = (m + 1) * (56 * (2 ^ (wE + wM) - 1) + 56 * bits)
      rw [ih, tcount_measExpWindowModPStepOfRevGray]; ring

/-- Gray reversible round T-count: `2 * (numWin * step)`. -/
theorem tcount_measExpWindowModPInPlaceOfERevGray (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat)
    (bits numWin numExpWin eBase k : Nat) :
    Gate.tcount (measExpWindowModPInPlaceOfERevGray wE wM p Tfwd Tinv bits numWin numExpWin eBase k)
      = 2 * (numWin * (56 * (2 ^ (wE + wM) - 1) + 56 * bits)) := by
  unfold measExpWindowModPInPlaceOfERevGray
  simp only [Gate.tcount]
  rw [show Gate.tcount (accYSwap cuccaroAdder (wE + wM) bits) = 0 from
        tcount_accYSwap cuccaroAdder (wE + wM) bits,
      tcount_measWindowedExpModPPassRevGray, tcount_measWindowedExpModPPassRevGray]
  ring

/-- Gray reversible exp-fold T-count over `nE`: `nE * round`. -/
theorem tcount_measWindowedExpModPERevGray (wE wM p : Nat) (Tfwd Tinv : Nat → Nat → Nat → Nat)
    (bits numWin numExpWin eBase nE : Nat) :
    Gate.tcount (measWindowedExpModPERevGray wE wM p Tfwd Tinv bits numWin numExpWin eBase nE)
      = nE * (2 * (numWin * (56 * (2 ^ (wE + wM) - 1) + 56 * bits))) := by
  unfold measWindowedExpModPERevGray
  induction nE with
  | zero => simp [Gate.tcount]
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show Gate.tcount ((List.range m).foldl
          (fun gate k => Gate.seq gate
            (measExpWindowModPInPlaceOfERevGray wE wM p (Tfwd k) (Tinv k) bits numWin numExpWin eBase k))
          Gate.I)
          + Gate.tcount (measExpWindowModPInPlaceOfERevGray wE wM p (Tfwd m) (Tinv m) bits numWin numExpWin eBase m)
        = (m + 1) * (2 * (numWin * (56 * (2 ^ (wE + wM) - 1) + 56 * bits)))
      rw [ih, tcount_measExpWindowModPInPlaceOfERevGray]; ring

/-- `rowLoop3RevGray` T-count: `numExpWin * (2 * (numWin * step))`. -/
theorem tcount_rowLoop3RevGray (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat) :
    Gate.tcount (rowLoop3RevGray w3 p g_p g_pinv bits numWin numExpWin eBase)
      = numExpWin * (2 * (numWin * (56 * (2 ^ (w3 + w3) - 1) + 56 * bits))) := by
  unfold rowLoop3RevGray
  rw [tcount_measWindowedExpModPERevGray]

/-- **STAGE 7 (gray) -- unloop3 total T-count** = `rowLoop3RevGray`'s (reverse preserves T). -/
theorem tcount_unloop3ContigGray (w3 p g_p g_pinv bits numWin numExpWin eBase : Nat) :
    Gate.tcount (unloop3ContigGray w3 p g_p g_pinv bits numWin numExpWin eBase)
      = numExpWin * (2 * (numWin * (56 * (2 ^ (w3 + w3) - 1) + 56 * bits))) := by
  unfold unloop3ContigGray
  rw [tcount_gate_reverse_local, tcount_rowLoop3RevGray]

end FormalRV.Audit.Gidney2025.GrayLoop3Stage

/-! ## Verification gate -- axiom-clean {propext, Classical.choice, Quot.sound}. -/

#verify_clean FormalRV.Audit.Gidney2025.GrayLoop3Stage.tcount_measExpWindowModPStepOfGray
#verify_clean FormalRV.Audit.Gidney2025.GrayLoop3Stage.tcount_rowLoop3QuantumModPEGray
#verify_clean FormalRV.Audit.Gidney2025.GrayLoop3Stage.tcount_measExpWindowModPStepOfRevGray
#verify_clean FormalRV.Audit.Gidney2025.GrayLoop3Stage.tcount_rowLoop3RevGray
#verify_clean FormalRV.Audit.Gidney2025.GrayLoop3Stage.tcount_unloop3ContigGray
