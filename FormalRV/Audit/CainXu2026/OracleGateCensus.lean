/-
  Audit · cain-xu-2026 · THE ORACLE'S GATE CENSUS — the last structural step to an RSA number
  ──────────────────────────────────────────────────────────────────────────────────────────
  `QEC/Parametric/GateCensus` reduced the whole resource column to two gate counters:

      T-count = 7·#CCX          seams = 6·#CX + 33·#CCX

  and named the one thing left: `#CX` and `#CCX` of the oracle's AST, as arithmetic in `(k, bits)`.
  This module does the STRUCTURAL half of that — everything above the modular multiplier.

  The oracle is `framedOracleGate = famOracleGate ; cascadeGate`, with

      famOracleGate = (ctrlFold realWidth (famBody (k+1) bits N a ainv) (k+1)).1
      famBody m … i = gateShift m (modmult_MCP_gate bits N aᵢ ainvᵢ)

  Two facts make the fold collapse.  **Controlling has a fixed price**: `ctrlAnc` sends
  `X ↦ CX`, `CX ↦ CCX`, and `CCX ↦ three CCX`, so

      #CCX (ctrlAnc c anc g) = #CX g + 3 · #CCX g
      #CX  (ctrlAnc c anc g) = #X  g

  — controlling multiplies Toffolis by three and promotes every CNOT into one.  And **shifting
  indices is free**: `gateShift` changes qubit numbers, never shape.  Hence

      #CCX (famOracleGate) = Σ_{i<k+1} ( #CX (modmultᵢ) + 3 · #CCX (modmultᵢ) )

  computed without unrolling anything.

  ## ⚠ THE RESIDUE, NAMED EXACTLY

  What remains is `#X`, `#CX`, `#CCX` of `modmult_MCP_gate bits N x y` as arithmetic in `bits`.
  That is a statement about a reversible modular-multiplication circuit — no surgery, no codes, no
  magic.  It is the only input still missing for an RSA-2048 figure.

  ⚠ Also unchanged: `countMagicT_strictly_undercounts` means the magic column must be priced with
  `magicMarkCount`, and `lp15`'s `d ≤ 2` means any resulting number is a pipeline figure.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Parametric.GateCensus
import FormalRV.Descent.PPMSuccessFam
import FormalRV.Descent.FixedBridgeProof
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.CainXu2026.OracleCensus

open FormalRV.Framework
open FormalRV.Descent
open FormalRV.QEC.Parametric.GateCensus
open FormalRV.Descent.CtrlAncSideConditions (toffCount)
open FormalRV.Shor.Program.GateLang (gateShift)
open FormalRV.Descent.PPMSuccessFam
open FormalRV.Descent.FixedBridgeProof
open FormalRV.BQAlgo (modmult_MCP_gate)

/-! ## §1. The third counter, and reconciliation with the existing one. -/

/-- Occurrences of `X` in a gate tree — needed because controlling promotes `X` to `CX`. -/
def xCount : Gate → Nat
  | .I => 0
  | .X _ => 1
  | .CX _ _ => 0
  | .CCX _ _ _ => 0
  | .seq g h => xCount g + xCount h

/-- **⚠ `ccxCount` IS `toffCount`.**  `CtrlAncSideConditions.toffCount` already counts Toffolis;
`GateCensus.ccxCount` is the same function under another name.  Recorded so the repository does
not grow a third copy silently. -/
theorem ccxCount_eq_toffCount : ∀ g : Gate, ccxCount g = toffCount g
  | .I => rfl
  | .X _ => rfl
  | .CX _ _ => rfl
  | .CCX _ _ _ => rfl
  | .seq g h => by
      show ccxCount g + ccxCount h = toffCount g + toffCount h
      rw [ccxCount_eq_toffCount g, ccxCount_eq_toffCount h]

/-! ## §2. ★ SHIFTING INDICES IS FREE.

The census is a function of the AST's SHAPE, so relabelling qubits cannot change it. -/

theorem ccxCount_gateShift : ∀ (m : Nat) (g : Gate),
    ccxCount (gateShift m g) = ccxCount g
  | _, .I => rfl
  | _, .X _ => rfl
  | _, .CX _ _ => rfl
  | _, .CCX _ _ _ => rfl
  | m, .seq g h => by
      show ccxCount (gateShift m g)
             + ccxCount (gateShift m h) = _
      rw [ccxCount_gateShift m g, ccxCount_gateShift m h]
      rfl

theorem cxCount_gateShift : ∀ (m : Nat) (g : Gate),
    cxCount (gateShift m g) = cxCount g
  | _, .I => rfl
  | _, .X _ => rfl
  | _, .CX _ _ => rfl
  | _, .CCX _ _ _ => rfl
  | m, .seq g h => by
      show cxCount (gateShift m g)
             + cxCount (gateShift m h) = _
      rw [cxCount_gateShift m g, cxCount_gateShift m h]
      rfl

theorem xCount_gateShift : ∀ (m : Nat) (g : Gate),
    xCount (gateShift m g) = xCount g
  | _, .I => rfl
  | _, .X _ => rfl
  | _, .CX _ _ => rfl
  | _, .CCX _ _ _ => rfl
  | m, .seq g h => by
      show xCount (gateShift m g)
             + xCount (gateShift m h) = _
      rw [xCount_gateShift m g, xCount_gateShift m h]
      rfl

/-! ## §3. ★★★ CONTROLLING HAS A FIXED PRICE. -/

/-- **★★★ THE COST OF ADDING A CONTROL.**  `ctrlAnc` promotes `CX ↦ CCX` and expands `CCX` into
three Toffolis (compute / act / uncompute), so the Toffoli count of the controlled gate is
`#CX + 3·#CCX` — independent of the control wire and the ancilla base. -/
theorem ccxCount_ctrlAnc (c : Nat) : ∀ (g : Gate) (anc : Nat),
    ccxCount (ctrlAnc c anc g).1 = cxCount g + 3 * ccxCount g
  | .I, _ => rfl
  | .X _, _ => rfl
  | .CX _ _, _ => rfl
  | .CCX _ _ _, _ => rfl
  | .seq g h, anc => by
      show ccxCount (ctrlAnc c anc g).1 + ccxCount (ctrlAnc c (ctrlAnc c anc g).2 h).1 = _
      rw [ccxCount_ctrlAnc c g anc, ccxCount_ctrlAnc c h (ctrlAnc c anc g).2]
      show _ = cxCount g + cxCount h + 3 * (ccxCount g + ccxCount h)
      omega

/-- ...and every surviving `CX` of the controlled gate comes from an `X` of the source. -/
theorem cxCount_ctrlAnc (c : Nat) : ∀ (g : Gate) (anc : Nat),
    cxCount (ctrlAnc c anc g).1 = xCount g
  | .I, _ => rfl
  | .X _, _ => rfl
  | .CX _ _, _ => rfl
  | .CCX _ _ _, _ => rfl
  | .seq g h, anc => by
      show cxCount (ctrlAnc c anc g).1 + cxCount (ctrlAnc c (ctrlAnc c anc g).2 h).1 = _
      rw [cxCount_ctrlAnc c g anc, cxCount_ctrlAnc c h (ctrlAnc c anc g).2]
      rfl

/-! ## §4. ★★★ THE FOLD COLLAPSES TO A SUM. -/

/-- **★★★ THE CONTROLLED-POWERS FOLD.**  `k+1` controlled bodies cost the sum of their controlled
prices — read off the AST, nothing unrolled. -/
theorem ccxCount_ctrlFold (base : Nat) (body : Nat → Gate) : ∀ n : Nat,
    ccxCount (ctrlFold base body n).1
      = ((List.range n).map (fun i => cxCount (body i) + 3 * ccxCount (body i))).sum
  | 0 => rfl
  | n + 1 => by
      show ccxCount (ctrlFold base body n).1
             + ccxCount (ctrlAnc n (ctrlFold base body n).2 (body n)).1 = _
      rw [ccxCount_ctrlFold base body n, ccxCount_ctrlAnc,
          List.range_succ, List.map_append, List.sum_append]
      simp

/-- The `CX` column of the fold, likewise. -/
theorem cxCount_ctrlFold (base : Nat) (body : Nat → Gate) : ∀ n : Nat,
    cxCount (ctrlFold base body n).1 = ((List.range n).map (fun i => xCount (body i))).sum
  | 0 => rfl
  | n + 1 => by
      show cxCount (ctrlFold base body n).1
             + cxCount (ctrlAnc n (ctrlFold base body n).2 (body n)).1 = _
      rw [cxCount_ctrlFold base body n, cxCount_ctrlAnc,
          List.range_succ, List.map_append, List.sum_append]
      simp

/-! ## §5. ★★★ THE ORACLE, IN CLOSED STRUCTURAL FORM. -/

/-- **★★★ THE ORACLE'S TOFFOLI COUNT.**  Each of the `k+1` controlled powers costs
`#CX + 3·#CCX` of one modular multiplication, and index shifting is free — so the oracle's whole
Toffoli column is a sum over the powers of the multiplier's own counts. -/
theorem famOracle_ccxCount (k bits N a ainv : Nat) :
    ccxCount (famOracleGate k bits N a ainv)
      = ((List.range (k + 1)).map (fun i =>
          cxCount (famBody (k + 1) bits N a ainv i)
            + 3 * ccxCount (famBody (k + 1) bits N a ainv i))).sum := by
  show ccxCount (ctrlFold _ (famBody (k + 1) bits N a ainv) (k + 1)).1 = _
  rw [ccxCount_ctrlFold]

/-- ...and the framed gate adds only the cascade, which is a separate additive term. -/
theorem framedOracle_ccxCount (k bits N a ainv : Nat) :
    ccxCount (framedOracleGate k bits N a ainv)
      = ccxCount (famOracleGate k bits N a ainv) + ccxCount (cascadeGate (k + 1)) := rfl

/-- **★★ THE BODY'S COUNTS ARE THE MULTIPLIER'S**, the shift having been discharged by §2. -/
theorem famBody_counts (m bits N a ainv i : Nat) :
    ccxCount (famBody m bits N a ainv i)
        = ccxCount (modmult_MCP_gate bits N
            ((a ^ (2 ^ FormalRV.SQIRPort.revIndex m i)) % N)
            ((ainv ^ (2 ^ FormalRV.SQIRPort.revIndex m i)) % N))
    ∧ cxCount (famBody m bits N a ainv i)
        = cxCount (modmult_MCP_gate bits N
            ((a ^ (2 ^ FormalRV.SQIRPort.revIndex m i)) % N)
            ((ainv ^ (2 ^ FormalRV.SQIRPort.revIndex m i)) % N)) := by
  refine ⟨ccxCount_gateShift _ _, cxCount_gateShift _ _⟩

/-- **★★★ THE T-COUNT OF THE ORACLE, IN CLOSED STRUCTURAL FORM.**  Composing with
`GateCensus.gateT_closed` (`T = 7·#CCX`): the whole magic demand of the oracle is seven times a
sum over the `k+1` controlled powers of the multiplier's own gate counts. -/
theorem famOracle_tcount (k bits N a ainv : Nat) :
    gateT (famOracleGate k bits N a ainv)
      = 7 * ((List.range (k + 1)).map (fun i =>
          cxCount (famBody (k + 1) bits N a ainv i)
            + 3 * ccxCount (famBody (k + 1) bits N a ainv i))).sum := by
  rw [gateT_closed, famOracle_ccxCount]

/-! ## §6. ★★★ THE MULTIPLIER'S TOFFOLI COUNT IS ALREADY PROVED — CONNECTING IT.

`Core/Gate.lean:47` defines `Gate.tcount` as *seven per `CCX`, zero otherwise, additive* — so it
IS the Toffoli census in disguise, and `ModMultResource.modmult_tcount` is an EXACT count of the
modular multiplier.  Two lines of bridging make it usable here. -/

/-- **★★ `Gate.tcount` IS SEVEN TIMES THE TOFFOLI COUNT.**  Definitional, but never stated. -/
theorem tcount_eq_seven_ccx : ∀ g : Gate, Gate.tcount g = 7 * ccxCount g
  | .I => rfl
  | .X _ => rfl
  | .CX _ _ => rfl
  | .CCX _ _ _ => rfl
  | .seq g h => by
      show Gate.tcount g + Gate.tcount h = _
      rw [tcount_eq_seven_ccx g, tcount_eq_seven_ccx h]
      show _ = 7 * (ccxCount g + ccxCount h)
      omega

/-- **★★ THE TWO T-COLUMNS AGREE.**  The rotation-level count (`GateCensus.gateT`, via the
`π/8` census) and the gate-level count (`Gate.tcount`, via the Toffoli census) are the same
number — two independently-built cost models, reconciled. -/
theorem gateT_eq_tcount (g : Gate) : gateT g = Gate.tcount g := by
  rw [gateT_closed, tcount_eq_seven_ccx]

/-- **★★★ THE MULTIPLIER'S TOFFOLI COUNT.**  From `modmult_tcount`'s exact `112·bits²`:
sixteen Toffolis per squared bit, under the paper's own side conditions on the base. -/
theorem modmult_ccxCount (bits N a ainv : Nat)
    (hcop : Nat.Coprime a N) (hcopinv : Nat.Coprime ainv N)
    (hpos : 0 < ainv) (hlt : ainv < N) (hodd : Odd N) (h1 : 1 < N) :
    ccxCount (modmult_MCP_gate bits N a ainv) = 16 * bits ^ 2 := by
  have h : Gate.tcount (modmult_MCP_gate bits N a ainv) = 112 * bits ^ 2 :=
    FormalRV.BQAlgo.modmult_tcount bits N a ainv hcop hcopinv hpos hlt hodd h1
  rw [tcount_eq_seven_ccx] at h
  omega

/-- A sum whose second component is constant splits off that constant. -/
theorem sum_split (f g : Nat → Nat) (c : Nat) : ∀ n : Nat, (∀ i, i < n → g i = c) →
    ((List.range n).map (fun i => f i + 3 * g i)).sum
      = ((List.range n).map f).sum + n * (3 * c)
  | 0, _ => by simp
  | n + 1, h => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
          sum_split f g c n (fun i hi => h i (by omega))]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [h n (by omega), Nat.succ_mul]
      ring

/-- **★★★ THE ORACLE'S TOFFOLI COUNT, MULTIPLIER TERM CLOSED.**  Given the side conditions at
every power, each controlled body's `3·#CCX` half is `48·bits²`, so the oracle's Toffoli column is
`(k+1)·48·bits²` plus a `CX` term — and only that `CX` term is still open. -/
theorem famOracle_ccxCount_partly_closed (k bits N a ainv : Nat)
    (hside : ∀ i, i < k + 1 →
      ccxCount (famBody (k + 1) bits N a ainv i) = 16 * bits ^ 2) :
    ccxCount (famOracleGate k bits N a ainv)
      = ((List.range (k + 1)).map (fun i => cxCount (famBody (k + 1) bits N a ainv i))).sum
        + (k + 1) * (48 * bits ^ 2) := by
  have h48 : (3 : Nat) * (16 * bits ^ 2) = 48 * bits ^ 2 := by ring
  rw [famOracle_ccxCount,
      sum_split (fun i => cxCount (famBody (k + 1) bits N a ainv i))
        (fun i => ccxCount (famBody (k + 1) bits N a ainv i)) (16 * bits ^ 2) (k + 1) hside,
      h48]

/-! ## §7. ⚠ THE ONE REMAINING INPUT.

`#CCX` of the multiplier is `16·bits²` (§6).  `#CX` of the multiplier is counted NOWHERE:
`Internal/ToffoliCount.lean` derives the whole `tcount` ladder and its own header notes that the
prepare-read layers are *"only X / CX / cond"* — i.e. exactly the gates a `tcount` ladder is blind
to.  A CX census mirroring that ladder is the last input an RSA-scale figure needs. -/

/-! ## §8. ★ NON-VACUITY. -/

/-- **★ CONTROLLING IS NOT FREE** — a Toffoli triples and a CNOT becomes a Toffoli, which is the
whole content of §3 and the reason the oracle is expensive. -/
theorem control_costs :
    ccxCount (ctrlAnc 9 0 (.CCX 1 2 3)).1 = 3
    ∧ ccxCount (ctrlAnc 9 0 (.CX 1 2)).1 = 1
    ∧ ccxCount (ctrlAnc 9 0 (.X 1)).1 = 0
    ∧ cxCount (ctrlAnc 9 0 (.X 1)).1 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- **★ THE FOLD IS NOT THE IDENTITY** — three copies of a Toffoli body cost nine Toffolis once
controlled, not three. -/
theorem fold_is_not_trivial :
    ccxCount (ctrlFold 0 (fun _ => Gate.CCX 1 2 3) 3).1 = 9
    ∧ ccxCount (ctrlFold 0 (fun _ => Gate.CCX 1 2 3) 0).1 = 0 := by
  refine ⟨by decide, rfl⟩

/-! ## §7. THE GATE. -/

#verify_clean ccxCount_eq_toffCount
#verify_clean ccxCount_gateShift
#verify_clean cxCount_gateShift
#verify_clean xCount_gateShift
#verify_clean ccxCount_ctrlAnc
#verify_clean cxCount_ctrlAnc
#verify_clean ccxCount_ctrlFold
#verify_clean cxCount_ctrlFold
#verify_clean famOracle_ccxCount
#verify_clean framedOracle_ccxCount
#verify_clean famBody_counts
#verify_clean famOracle_tcount
#verify_clean tcount_eq_seven_ccx
#verify_clean gateT_eq_tcount
#verify_clean modmult_ccxCount
#verify_clean sum_split
#verify_clean famOracle_ccxCount_partly_closed
#verify_clean control_costs
#verify_clean fold_is_not_trivial

end FormalRV.Audit.CainXu2026.OracleCensus
