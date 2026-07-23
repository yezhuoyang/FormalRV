/-
  FormalRV.Shor.Resource.PhysLeafCounts
  ─────────────────────────────────────
  THE FIRST DOWN-PAYMENT ON "opening the per-stage `comRVec` resource summand"
  (reviewer task 4) for the physical Cain/Xu Shor circuit.

  WHAT THIS IS.  A per-gadget resource-vector count file: for the smallest
  reusable CLIFFORD leaf gadgets of the physical stage — Gidney's
  measurement-based AND-uncompute `measANDUncompute` and its negated-input
  sibling `measANDNUncompute` — we prove the FULLY CLOSED multi-metric resource
  vector `FormalRV.Resource.comRVec` (t / s / h / x / idc / cnot / oneQ / gates /
  meas / ambientWidth) as an explicit `RVec` literal.

  THE HEADLINE FACT is `.t = 0`: both measured-uncompute channels are PURE
  CLIFFORD — no Toffoli, no T gate.  That is exactly why Gidney's temporary-AND
  trick is cheap, and it is now a COUNTED theorem over the shared vector, not a
  prose remark.  The `.meas = 1` bookkeeping is the single `Com.meas` node; the
  static-sum branch policy `comRVec_meas` charges BOTH branches (the fixup branch
  and the empty `cskip` branch), so the reported gate/cnot/x counts are the full
  static program inventory of the measured channel.

  We ALSO record, as trivial corollaries of the shared `Gate.toUCom` bridge, the
  two reusable single-primitive leaf counts:
    * the routing CNOT leaf `comRVec (embedU (Gate.toUCom dim (CX a b)))`  — 1 CNOT, `.t = 0`;
    * the Toffoli leaf      `comRVec (embedU (Gate.toUCom dim (CCX a b c)))` — 7 T, 6 CNOT.
  These are the "one CNOT" / "one Toffoli = 7 T" atoms every physical stage is
  built from.

  ─────────────────────────────── SCOPE / HONESTY ───────────────────────────────
  This is the FIRST down-payment, demonstrating the METHOD on the Clifford leaves.
  It does NOT count the full physical stage.  The STAGE's remaining
  Toffoli-bearing pieces are the documented bottleneck (≈2–4 weeks), NOT closed
  here:
    * the Babbush lookup depth (unary-QROM reads),
    * the `flagComparePhaseU` Cuccaro comparator,
    * the measured adder `cGidneyModAddRegMeasured`, which lacks a `BaseCom`
      coherence channel to fold `comRVec` over at all.
  No claim is made that the stage is counted; only these leaves are.

  METHOD.  Every field of a `Com.embedU (u)` leaf equals `uRVec u`; `useq` sums;
  a `Com.meas` node sums both branches and charges `.meas := 1 + …`.  The two
  gadgets are built from the `BaseUCom` shorthands `H`, `X`, `CZ` (NOT via
  `Gate.toUCom`), so we first pin their leaf `uRVec` literals (local lemmas
  `uRVec_H` / `uRVec_X` / `uRVec_CZ`, derived from the underlying counters
  `tGateCount` / `hCountU` / `xCountU` / `idCountU` / `sCountU` / `cnotCountU` /
  `oneQCountU` / `gateCountU`), then let the `comRVec` fold simp laws crunch the
  tree.  `CZ m n = H n ; CNOT m n ; H n` contributes 2 H + 1 CNOT (its own
  `.t = 0`).

  No `sorry`, no `admit`, no `axiom`, no `native_decide`, no `unsafe`.  Every
  `comRVec_*` headline is gated with `#verify_clean` (axioms ⊆ {propext,
  Classical.choice, Quot.sound}).  `FormalRV/Shor/Resource/` is NOT R3-restricted,
  so `import FormalRV.Verifier` + `#verify_clean` are permitted here.
-/
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Shor.MeasuredANDNUncompute
import FormalRV.Verifier

namespace FormalRV.Shor.Resource.PhysLeafCounts

open FormalRV.Framework
open FormalRV.Framework.BaseUCom
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.MeasuredANDUncompute (measANDUncompute)
open FormalRV.Shor.MeasuredANDNUncompute (measANDNUncompute)

/-! ## §1. Leaf `uRVec` literals for the `BaseUCom` shorthands the gadgets use.

    The two measured-uncompute channels are built from `BaseUCom.H`, `BaseUCom.X`
    and `BaseUCom.CZ` DIRECTLY (not through `Gate.toUCom`), so the shared bridge
    lemmas `uRVec_toUCom_X` / `_CX` / `_CCX` do not apply.  We pin the three leaf
    vectors here, straight from the field counters. -/

/-- **The Hadamard leaf resource vector.**  `H n = app1 U_H n`: one Hadamard, one
    one-qubit gate, one total gate; `.t = 0` (Clifford). -/
theorem uRVec_H {dim : Nat} (n : Nat) :
    uRVec (BaseUCom.H n : BaseUCom dim)
      = { t := 0, s := 0, h := 1, x := 0, idc := 0, cnot := 0, oneQ := 1,
          gates := 1, meas := 0, ambientWidth := dim } := by
  unfold uRVec
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tGateCount, BaseUCom.H, Ne.symm U_T_ne_U_H, Ne.symm U_TDAG_ne_U_H]
  · exact sCountU_H (dim := dim) n
  · exact hCountU_H (dim := dim) n
  · exact xCountU_H (dim := dim) n
  · exact idCountU_H (dim := dim) n
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- **The Pauli-X leaf resource vector.**  `X n = app1 U_X n`: one X, one
    one-qubit gate, one total gate; `.t = 0` (Clifford). -/
theorem uRVec_X {dim : Nat} (n : Nat) :
    uRVec (BaseUCom.X n : BaseUCom dim)
      = { t := 0, s := 0, h := 0, x := 1, idc := 0, cnot := 0, oneQ := 1,
          gates := 1, meas := 0, ambientWidth := dim } := by
  unfold uRVec
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tGateCount, BaseUCom.X, U_X_ne_U_T, U_X_ne_U_TDAG]
  · exact sCountU_X (dim := dim) n
  · exact hCountU_X (dim := dim) n
  · exact xCountU_X (dim := dim) n
  · exact idCountU_X (dim := dim) n
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- **The controlled-Z leaf resource vector.**  `CZ m n = H n ; CNOT m n ; H n`:
    2 Hadamards, 1 CNOT, 2 one-qubit gates, 3 total gates; `.t = 0` (Clifford). -/
theorem uRVec_CZ {dim : Nat} (m n : Nat) :
    uRVec (BaseUCom.CZ m n : BaseUCom dim)
      = { t := 0, s := 0, h := 2, x := 0, idc := 0, cnot := 1, oneQ := 2,
          gates := 3, meas := 0, ambientWidth := dim } := by
  unfold uRVec
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tGateCount, BaseUCom.CZ, BaseUCom.H, BaseUCom.CNOT,
      Ne.symm U_T_ne_U_H, Ne.symm U_TDAG_ne_U_H]
  · simp [sCountU, BaseUCom.CZ, BaseUCom.H, BaseUCom.CNOT, U_H_ne_U_S, U_H_ne_U_SDAG]
  · simp [hCountU, BaseUCom.CZ, BaseUCom.H, BaseUCom.CNOT]
  · simp [xCountU, BaseUCom.CZ, BaseUCom.H, BaseUCom.CNOT, U_H_ne_U_X]
  · simp [idCountU, BaseUCom.CZ, BaseUCom.H, BaseUCom.CNOT, U_H_ne_U_I]
  · simp [cnotCountU, BaseUCom.CZ, BaseUCom.H, BaseUCom.CNOT]
  · simp [oneQCountU, BaseUCom.CZ, BaseUCom.H, BaseUCom.CNOT]
  · simp [gateCountU, BaseUCom.CZ, BaseUCom.H, BaseUCom.CNOT]
  · rfl
  · rfl

/-! ## §2. ★ The measured AND-uncompute leaf — CLOSED, `.t = 0`.

    `measANDUncompute dim a b c = H c ; meas c (CZ a b ; X c) cskip`.

    The `Com.meas` node's static-sum policy charges BOTH branches: the true
    branch `CZ a b ; X c` (2 H + 1 CNOT + 1 X) and the false branch `cskip`
    (empty).  Adding the leading `H c` (1 H) gives the total below.  There is NO
    surprise in the branch-sum bookkeeping here because the false branch is
    `cskip` = the zero vector: the static sum equals the true-branch cost. -/

/-- **★ THE MEASURED AND-UNCOMPUTE RESOURCE VECTOR (CLOSED).**  Gidney's
    measurement-based AND-uncompute `H c ; meas c (CZ a b ; X c) cskip` costs, as
    a fully explicit `comRVec`:

        t = 0   (‼ PURE CLIFFORD — NO Toffoli, NO T gate)
        s = 0,  h = 3,  x = 1,  idc = 0,  cnot = 1,
        oneQ = 4,  gates = 5,  meas = 1,  ambientWidth = dim.

    Breakdown: leading `H c` (1 H) + [`meas` node over branches] where the true
    branch `CZ a b` (2 H, 1 CNOT) `; X c` (1 X) = 2 H + 1 CNOT + 1 X, the false
    branch `cskip` = 0, and the node charges `meas := 1`.  Total H = 1 + 2 = 3,
    X = 1, CNOT = 1, oneQ = 1 + 2 + 1 = 4, gates = 1 + 3 + 1 = 5. -/
theorem comRVec_measANDUncompute (dim a b c : Nat) :
    comRVec (measANDUncompute dim a b c)
      = { t := 0, s := 0, h := 3, x := 1, idc := 0, cnot := 1, oneQ := 4,
          gates := 5, meas := 1, ambientWidth := dim } := by
  unfold measANDUncompute
  simp only [comRVec_useq, comRVec_meas, comRVec_embedU, comRVec_cskip,
    uRVec_H, uRVec_X, uRVec_CZ]
  rw [RVec.ext_iff']
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact Nat.max_self dim

/-! ## §3. ★ The measured ANDN-uncompute leaf — CLOSED, `.t = 0`.

    `measANDNUncompute dim r t c = H c ; meas c (X t ; CZ r t ; X t ; X c) cskip`.

    Same treatment: pure Clifford (`.t = 0`).  The true fixup branch here is
    longer — `X t ; CZ r t ; X t ; X c` = 3 X + 2 H + 1 CNOT — so the X and gate
    totals grow relative to the plain-AND channel.  The false branch is again
    `cskip` (0). -/

/-- **★ THE MEASURED ANDN-UNCOMPUTE RESOURCE VECTOR (CLOSED).**  The
    negated-second-input measured-AND uncompute
    `H c ; meas c (X t ; CZ r t ; X t ; X c) cskip` costs, as an explicit
    `comRVec`:

        t = 0   (‼ PURE CLIFFORD — NO Toffoli, NO T gate)
        s = 0,  h = 3,  x = 3,  idc = 0,  cnot = 1,
        oneQ = 6,  gates = 7,  meas = 1,  ambientWidth = dim.

    Breakdown: leading `H c` (1 H) + [`meas` node] with true branch
    `X t` (1 X) `; CZ r t` (2 H, 1 CNOT) `; X t` (1 X) `; X c` (1 X)
    = 2 H + 3 X + 1 CNOT, false branch `cskip` = 0, node charges `meas := 1`.
    Total H = 1 + 2 = 3, X = 3, CNOT = 1, oneQ = 1 + 2 + 3 = 6,
    gates = 1 + 3 + 3 = 7. -/
theorem comRVec_measANDNUncompute (dim r t c : Nat) :
    comRVec (measANDNUncompute dim r t c)
      = { t := 0, s := 0, h := 3, x := 3, idc := 0, cnot := 1, oneQ := 6,
          gates := 7, meas := 1, ambientWidth := dim } := by
  unfold measANDNUncompute
  simp only [comRVec_useq, comRVec_meas, comRVec_embedU, comRVec_cskip,
    uRVec_H, uRVec_X, uRVec_CZ]
  rw [RVec.ext_iff']
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact Nat.max_self dim

/-! ## §4. The reusable single-primitive leaf counts (trivial bridge corollaries).

    These are the "one CNOT" / "one Toffoli = 7 T" atoms of the physical stage,
    read straight off the shared `Gate.toUCom` bridge lemmas
    `uRVec_toUCom_CX` / `uRVec_toUCom_CCX`. -/

/-- **The routing CNOT leaf.**  A bare `Com.embedU (Gate.toUCom dim (CX a b))`
    is exactly one CNOT: `.cnot = 1`, `.gates = 1`, `.t = 0`, everything else 0
    (width `dim`). -/
theorem comRVec_embedU_CX (dim a b : Nat) :
    comRVec (Com.embedU (Gate.toUCom dim (Gate.CX a b)))
      = { t := 0, s := 0, h := 0, x := 0, idc := 0, cnot := 1, oneQ := 0,
          gates := 1, meas := 0, ambientWidth := dim } := by
  rw [comRVec_embedU, uRVec_toUCom_CX]

/-- **The Toffoli leaf = 7 T.**  A bare `Com.embedU (Gate.toUCom dim (CCX a b c))`
    is the 7-T H/T/CNOT decomposition: `.t = 7`, `.h = 2`, `.cnot = 6`,
    `.oneQ = 9`, `.gates = 15` (width `dim`).  This is the SINGLE Toffoli atom
    every Toffoli-bearing stage piece multiplies up. -/
theorem comRVec_embedU_CCX (dim a b c : Nat) :
    comRVec (Com.embedU (Gate.toUCom dim (Gate.CCX a b c)))
      = { t := 7, s := 0, h := 2, x := 0, idc := 0, cnot := 6, oneQ := 9,
          gates := 15, meas := 0, ambientWidth := dim } := by
  rw [comRVec_embedU, uRVec_toUCom_CCX]

end FormalRV.Shor.Resource.PhysLeafCounts

/-! ## §5. `#verify_clean` gates — every `comRVec` headline is axiom-clean. -/

-- ★ MEASURED AND-UNCOMPUTE resource vector CLOSED, `.t = 0` (pure Clifford):
#verify_clean FormalRV.Shor.Resource.PhysLeafCounts.comRVec_measANDUncompute
-- ★ MEASURED ANDN-UNCOMPUTE resource vector CLOSED, `.t = 0` (pure Clifford):
#verify_clean FormalRV.Shor.Resource.PhysLeafCounts.comRVec_measANDNUncompute
-- Reusable single-primitive leaf atoms:
#verify_clean FormalRV.Shor.Resource.PhysLeafCounts.comRVec_embedU_CX
#verify_clean FormalRV.Shor.Resource.PhysLeafCounts.comRVec_embedU_CCX
-- Supporting leaf `uRVec` literals:
#verify_clean FormalRV.Shor.Resource.PhysLeafCounts.uRVec_H
#verify_clean FormalRV.Shor.Resource.PhysLeafCounts.uRVec_X
#verify_clean FormalRV.Shor.Resource.PhysLeafCounts.uRVec_CZ
