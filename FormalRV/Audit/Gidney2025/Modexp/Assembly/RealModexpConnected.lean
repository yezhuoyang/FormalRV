/-
  FormalRV.Audit.Gidney2025.RealModexpConnected
  ==============================================================================
  The CONNECTED real-gadget modular-exponentiation topology (arXiv:2505.15917).

  Milestone 1 (`RealModexpCircuit.lean`) built `gidney2025RealModexp` with a
  COUNT-OPTIMIZED DISJOINT layout: window `k` was placed at its own region
  (`k*256`, `k*128`, `i*512`), with NO shared accumulator, so
  `Gate.applyNat (gidney2025RealModexp) x = g^x mod N` is FALSE as-built -- the
  object counts the right gadgets but computes nothing (a count skeleton).

  This file REBUILDS the object on the paper's CONNECTED topology: a SHARED
  accumulator threaded across all windows (Q_dlog for loop1-3, Q_acc for loop4 /
  unloop3), with addresses wired to per-window exponent regions.  The gadgets are
  IDENTICAL to M1 (real `unaryQROMAt` / `gidneyModAddFixup` / `gidneyAdderMeasured`
  / `phaseupSkeleton`, reused via M1's body defs); only the OFFSETS change from
  disjoint to shared.

  ## What carries, and why

  Every M1 count anchor (`tcount_*Body_seven`) is PLACEMENT-GENERIC (quantified
  over `addrBase`/`ancBase`/`q_start`/`qadd`/`base`), and the Toffoli count of each
  gadget depends only on its WIDTHS, not its placement.  Sharing the accumulator
  adds NO routing / SWAP gadgets -- it only changes offset VALUES.  So the count
  CARRIES UNCHANGED:

    `toffoli_gidney2025RealModexpConnected_eq :
        EGate.toffoli (gidney2025RealModexpConnected Tfam Pf Cf) = 736656750`

  the SAME per-shot number as M1 (`realModexpPerShotToffoli`), reaching the repo
  headline `6777242100` via `E(shots)=9.2` exactly as before.

  ## Genuinely threaded (the anti-disjoint witness)

  `connLoop1Acc k := qDlogAcc` is CONSTANT in `k`: every loop1 window's lookup
  writes its addend to the SAME qubit index `addendIdx qDlogAcc 0`, and adds into
  the SAME (fixed-layout) accumulator.  So window `k+1`'s gadgets act on what
  window `k` wrote:

    `connLoop1_windows_share_accumulator (j k) : connLoop1Acc j = connLoop1Acc k`
    `connLoop1_consecutive_share_index (k) :
        addendIdx (connLoop1Acc k) 0 = addendIdx (connLoop1Acc (k+1)) 0`

  contrasted with M1's disjoint placement, where the per-window index DIFFERS:

    `m1_disjoint_index_differs (k) :
        addendIdx (k*256 + 128) 0 <> addendIdx ((k+1)*256 + 128) 0`

  while addresses remain PER-WINDOW (`connLoop1Addr k = expDlogBase + k*w1`,
  injective) so the topology is a connected multiply-accumulate, not a bag AND not
  everything-collapsed-to-one-point.

  ## Scope of THIS round (honest)

  This delivers a CONNECTED object + its (carried) count + evidence of threading.
  It does NOT prove the modexp value: `Gate.applyNat = g^x mod N` + the truncation
  ε-bound is the follow-on (M2) -- now WELL-POSED because the object is connected.
  The paper is NOT implemented (M2 value + M3 EH-transport remain).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
-/
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpCircuit

namespace FormalRV.Audit.Gidney2025.RealModexpConnected

open FormalRV.Framework
open FormalRV.Framework.Gate
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.WindowedCircuit
open FormalRV.Shor.WindowedComposed
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup
open FormalRV.Arithmetic.Phaseup
open FormalRV.Audit.Gidney2025.ToffoliReproduction
open FormalRV.Audit.Gidney2025.RealModexpCircuit

noncomputable section

/-- `EGate.tcount` distributes over `EGate.seq` (definitional) -- local copy (the
    M1 version is `private`). -/
private theorem tcount_seq' (a b : EGate) :
    EGate.tcount (EGate.seq a b) = EGate.tcount a + EGate.tcount b := rfl

/-============================================================================
  PART 1 -- Shared register bases (CONSTANT across windows = the threading) and
  the per-window address / ancilla placement (varies with the window index).
============================================================================-/

/-- Shared **Q_dlog** accumulator base -- loop1 / loop2 / loop3 / unloop2 all
    accumulate into THIS register (constant, not per-window). -/
def qDlogAcc : Nat := 0
/-- Shared **Q_acc** accumulator base -- loop4 / unloop3 accumulate here. -/
def qAccAcc : Nat := 4096
/-- Exponent register base -- loop1 / loop3 addresses read per-window slices here. -/
def expDlogBase : Nat := 8192
/-- Per-window lookup-ancilla scratch base. -/
def ancDlogBase : Nat := 16384

/-- The Q_dlog accumulator base seen by loop1 window `k` -- **shared** (ignores `k`). -/
def connLoop1Acc (k : Nat) : Nat := qDlogAcc
/-- The exponent-window address seen by loop1 window `k` -- **per-window** (width `w1`). -/
def connLoop1Addr (k : Nat) : Nat := expDlogBase + k * rsa2048_w1
/-- The lookup-ancilla scratch of loop1 window `k` -- per-window. -/
def connLoop1Anc (k : Nat) : Nat := ancDlogBase + k * rsa2048_w1

/-- The Q_dlog accumulator base seen by loop3-body window `k` -- **shared**. -/
def connLoop3Acc (k : Nat) : Nat := qDlogAcc
/-- The exponent-window address of loop3-body window `k` -- **per-window** (width `w3`). -/
def connLoop3Addr (k : Nat) : Nat := expDlogBase + k * rsa2048_w3
/-- The lookup-ancilla scratch of loop3-body window `k`. -/
def connLoop3Anc (k : Nat) : Nat := ancDlogBase + k * rsa2048_w3

/-============================================================================
  PART 2 -- The eight CONNECTED rows (M1's real-gadget bodies, shared-accumulator
  placement).  Each row's tcount lemma reuses M1's placement-generic anchors, so
  the count is byte-identical to M1's.
============================================================================-/

/-- loop1 row, CONNECTED: per-window address `connLoop1Addr k`, SHARED accumulator
    `connLoop1Acc k = qDlogAcc`. -/
def rowLoop1C (Tfam : Nat → Nat → Nat) : EGate :=
  seqAll ((List.range ((rsa2048_P_actual + 1) * rsa2048_W1)).map
    (fun k => loop1BodyPlain rsa2048_w1 (rsa2048_ell + rsa2048_lenm) (Tfam k)
                (connLoop1Addr k) (connLoop1Anc k) (connLoop1Acc k) (connLoop1Acc k)))

theorem tcount_rowLoop1C (Tfam : Nat → Nat → Nat) :
    EGate.tcount (rowLoop1C Tfam)
      = (rsa2048_P_actual + 1) * rsa2048_W1
          * (7 * (lookupCost rsa2048_w1 + addCostPlain (rsa2048_ell + rsa2048_lenm))) := by
  unfold rowLoop1C
  rw [tcount_seqAll_const _ (7 * (lookupCost rsa2048_w1
        + addCostPlain (rsa2048_ell + rsa2048_lenm)))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop1BodyPlain_seven _ _ _ _ _ _ _ (by decide)

/-- loop2 row, CONNECTED: two plain adds into the SHARED Q_dlog (`qDlogAcc`). -/
def rowLoop2C : EGate :=
  seqAll ((List.range (rsa2048_P_actual * rsa2048_lenm)).map
    (fun _ => loop2BodyPlain (rsa2048_ell + rsa2048_lenm) qDlogAcc))

theorem tcount_rowLoop2C :
    EGate.tcount rowLoop2C
      = rsa2048_P_actual * rsa2048_lenm
          * (7 * (2 * addCostPlain (rsa2048_ell + rsa2048_lenm))) := by
  unfold rowLoop2C
  rw [tcount_seqAll_const _ (7 * (2 * addCostPlain (rsa2048_ell + rsa2048_lenm)))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop2BodyPlain_seven _ _ (by decide)

/-- loop3 startup row, CONNECTED: width-`2*w3` lookup into the SHARED Q_dlog. -/
def rowLoop3StartupC (Tfam : Nat → Nat → Nat) : EGate :=
  seqAll ((List.range rsa2048_P_actual).map
    (fun k => loop3StartupBody rsa2048_w3 rsa2048_ell (Tfam k) qDlogAcc))

theorem tcount_rowLoop3StartupC (Tfam : Nat → Nat → Nat) :
    EGate.tcount (rowLoop3StartupC Tfam)
      = rsa2048_P_actual * (7 * lookupCost (2 * rsa2048_w3)) := by
  unfold rowLoop3StartupC
  rw [tcount_seqAll_const _ (7 * lookupCost (2 * rsa2048_w3))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop3StartupBody_seven _ _ _ _

/-- loop3 body row, CONNECTED: per-window address `connLoop3Addr k`, SHARED
    accumulator `connLoop3Acc k = qDlogAcc`. -/
def rowLoop3BodyC (Tfam : Nat → Nat → Nat) : EGate :=
  seqAll ((List.range (rsa2048_P_actual * (rsa2048_W3 - 2) * rsa2048_W3)).map
    (fun k => loop3BodyPlain rsa2048_w3 rsa2048_ell (Tfam k)
                (connLoop3Addr k) (connLoop3Anc k) (connLoop3Acc k) (connLoop3Acc k)))

theorem tcount_rowLoop3BodyC (Tfam : Nat → Nat → Nat) :
    EGate.tcount (rowLoop3BodyC Tfam)
      = rsa2048_P_actual * (rsa2048_W3 - 2) * rsa2048_W3
          * (7 * (lookupCost rsa2048_w3 + 2 * addCostPlain rsa2048_ell)) := by
  unfold rowLoop3BodyC
  rw [tcount_seqAll_const _ (7 * (lookupCost rsa2048_w3 + 2 * addCostPlain rsa2048_ell))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop3BodyPlain_seven _ _ _ _ _ _ _ (by decide)

/-- loop4 row, CONNECTED: each window-pair's lookups + phaseups share the Q_acc
    base `qAccAcc`; the modular adds share their (fixed-layout) Q_acc accumulator. -/
def rowLoop4C (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) : EGate :=
  seqAll ((List.range loop4Pairs).map
    (fun i => loop4PairBody Tfam Pf Cf rsa2048_f rsa2048_w4 i qAccAcc))

theorem tcount_rowLoop4C (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) :
    EGate.tcount (rowLoop4C Tfam Pf Cf)
      = loop4Pairs * (7 * (3 * addCost rsa2048_f + 5 * lookupCost rsa2048_w4
          + 2 * phaseupCost rsa2048_w4)) := by
  unfold rowLoop4C
  rw [tcount_seqAll_const _ (7 * (3 * addCost rsa2048_f + 5 * lookupCost rsa2048_w4
        + 2 * phaseupCost rsa2048_w4))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨i, _, rfl⟩ := hg
    exact tcount_loop4PairBody_seven _ _ _ _ _ _ _ (by decide)

/-- unloop3 body row, CONNECTED: shared Q_acc base `qAccAcc`. -/
def rowUnloop3BodyC (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) : EGate :=
  seqAll ((List.range (rsa2048_P_actual * (rsa2048_W3 - 2) * rsa2048_W3)).map
    (fun i => unloop3PairBody Tfam Pf Cf rsa2048_ell rsa2048_w3 i qAccAcc))

theorem tcount_rowUnloop3BodyC (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) :
    EGate.tcount (rowUnloop3BodyC Tfam Pf Cf)
      = rsa2048_P_actual * (rsa2048_W3 - 2) * rsa2048_W3
          * (7 * (5 * addCost rsa2048_ell + 3 * lookupCost rsa2048_w3
              + 2 * phaseupCost rsa2048_w3)) := by
  unfold rowUnloop3BodyC
  rw [tcount_seqAll_const _ (7 * (5 * addCost rsa2048_ell + 3 * lookupCost rsa2048_w3
        + 2 * phaseupCost rsa2048_w3))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨i, _, rfl⟩ := hg
    exact tcount_unloop3PairBody_seven _ _ _ _ _ _ _ (by decide)

/-- unloop3 cleanup row, CONNECTED: width-`2*w3` phaseup at the shared Q_acc base. -/
def rowUnloop3CleanupC : EGate :=
  seqAll ((List.range rsa2048_P_actual).map
    (fun _ => unloop3CleanupBody rsa2048_w3 qAccAcc))

theorem tcount_rowUnloop3CleanupC :
    EGate.tcount rowUnloop3CleanupC
      = rsa2048_P_actual * (7 * phaseupCost (2 * rsa2048_w3)) := by
  unfold rowUnloop3CleanupC
  rw [tcount_seqAll_const _ (7 * phaseupCost (2 * rsa2048_w3))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_unloop3CleanupBody_seven _ _

/-- unloop2 row, CONNECTED: two plain adds into the SHARED Q_dlog. -/
def rowUnloop2C : EGate :=
  seqAll ((List.range (rsa2048_P_actual * rsa2048_lenm)).map
    (fun _ => loop2BodyPlain (rsa2048_ell + rsa2048_lenm) qDlogAcc))

theorem tcount_rowUnloop2C :
    EGate.tcount rowUnloop2C
      = rsa2048_P_actual * rsa2048_lenm
          * (7 * (2 * addCostPlain (rsa2048_ell + rsa2048_lenm))) := by
  unfold rowUnloop2C
  rw [tcount_seqAll_const _ (7 * (2 * addCostPlain (rsa2048_ell + rsa2048_lenm)))]
  · simp [List.length_map, List.length_range]
  · intro g hg
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact tcount_loop2BodyPlain_seven _ _ (by decide)

end -- noncomputable section

/-! ## Verification gate -- axiom-clean {propext, Classical.choice, Quot.sound}.
    (The value-FALSE composed `gidney2025RealModexpConnected` object and its
    connected-topology support lemmas were removed in the audit consolidation; the
    reusable per-window `rowLoop*C` count rows are retained -- live loop1/loop3 use them.) -/

#verify_clean FormalRV.Audit.Gidney2025.RealModexpConnected.tcount_rowLoop1C
#verify_clean FormalRV.Audit.Gidney2025.RealModexpConnected.tcount_rowLoop4C

end FormalRV.Audit.Gidney2025.RealModexpConnected
