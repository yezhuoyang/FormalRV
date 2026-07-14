/-
  FormalRV.Resource.UComCount
  ───────────────────────────
  The canonical, INDEPENDENT resource counters for the `BaseUCom` UNITARY IR
  (Hadamards, rotations, CNOT, SWAP, …) — the genuinely-quantum circuits (QFT,
  QPE) that the reversible `Gate` IR cannot express.

  CLOSES THE GAP: before this file, `BaseUCom` had NO gate counter at all — QFT/QPE
  "resource" was only an `IsCliffordT` predicate plus a real-valued approximation
  ERROR budget, neither of which is a gate count.  Here are honest counters.

  Each counter is a structural recursion over the `UCom` syntax tree.  It matches
  ONLY the shape (`app1` = 1-qubit gate, `app2` = CNOT, `seq` = compose) and never
  inspects the rotation angles, so it is a pure, computable tree-walk independent
  of the gate parameters — the same uncheatable discipline as `GateCount.lean`,
  now over the unitary IR.  (`BaseUnitary 1 = {R}`, `BaseUnitary 2 = {CNOT}`,
  `BaseUnitary 3` is empty — so these three shapes cover every `BaseUCom`.)

  Imports ONLY the IR (`Core.QuantumGate`).  The per-gadget count THEOREMS
  (`countCNOT (IQFT n) = …`) live with their gadget (e.g. `QFT/IQFTResource.lean`).
-/
import FormalRV.Core.QuantumGate

namespace FormalRV.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseUCom

/-! ## §1. The BaseUCom counters (honest structural tree-walks). -/

/-- **1-qubit-gate count** of a `BaseUCom` circuit (each `app1`: H, Rz, T, X, …). -/
def oneQCountU {dim : Nat} : BaseUCom dim → Nat
  | UCom.seq a b      => oneQCountU a + oneQCountU b
  | UCom.app1 _ _     => 1
  | UCom.app2 _ _ _   => 0
  | UCom.app3 _ _ _ _ => 0

/-- **CNOT count** of a `BaseUCom` circuit (`app2` is CNOT — the only 2-qubit
primitive in `BaseUnitary`). -/
def cnotCountU {dim : Nat} : BaseUCom dim → Nat
  | UCom.seq a b      => cnotCountU a + cnotCountU b
  | UCom.app1 _ _     => 0
  | UCom.app2 _ _ _   => 1
  | UCom.app3 _ _ _ _ => 0

/-- **Total primitive-gate count** of a `BaseUCom` circuit. -/
def gateCountU {dim : Nat} : BaseUCom dim → Nat
  | UCom.seq a b      => gateCountU a + gateCountU b
  | UCom.app1 _ _     => 1
  | UCom.app2 _ _ _   => 1
  | UCom.app3 _ _ _ _ => 0

/-! ### Space resource: the qubit count.

The gate counters above are TIME resources.  `widthU` is the SPACE resource. -/

/-- **Qubit count (register width)** of a `BaseUCom` circuit: the largest qubit
index touched, plus one — the SPACE resource, dual to the gate counts (TIME). -/
def widthU {dim : Nat} : BaseUCom dim → Nat
  | UCom.seq a b      => max (widthU a) (widthU b)
  | UCom.app1 _ n     => n + 1
  | UCom.app2 _ m n   => max (m + 1) (n + 1)
  | UCom.app3 _ a b c => max (max (a + 1) (b + 1)) (c + 1)

/-- **Support width (touched-wire span)** of a `BaseUCom` circuit: the largest
qubit index actually referenced, plus one.  Structurally IDENTICAL to `widthU`
(both are the max touched wire + 1); provided under the FIX-5 name so downstream
"touched" bounds read `supportWidthU` while the ambient-allocation reading keeps
`widthU`.  (They are definitionally equal; see `supportWidthU_eq_widthU`.) -/
def supportWidthU {dim : Nat} : BaseUCom dim → Nat
  | UCom.seq a b      => max (supportWidthU a) (supportWidthU b)
  | UCom.app1 _ n     => n + 1
  | UCom.app2 _ m n   => max (m + 1) (n + 1)
  | UCom.app3 _ a b c => max (max (a + 1) (b + 1)) (c + 1)

theorem supportWidthU_eq_widthU {dim : Nat} (u : BaseUCom dim) :
    supportWidthU u = widthU u := by
  induction u with
  | seq a b iha ihb => simp only [supportWidthU, widthU, iha, ihb]
  | app1 _ _ => rfl
  | app2 _ _ _ => rfl
  | app3 _ _ _ _ => rfl

@[simp] theorem supportWidthU_seq {dim} (a b : BaseUCom dim) :
    supportWidthU (UCom.seq a b) = max (supportWidthU a) (supportWidthU b) := rfl

/-! ## §2. Compositional laws + the gate-count split. -/

@[simp] theorem oneQCountU_seq {dim} (a b : BaseUCom dim) :
    oneQCountU (UCom.seq a b) = oneQCountU a + oneQCountU b := rfl
@[simp] theorem cnotCountU_seq {dim} (a b : BaseUCom dim) :
    cnotCountU (UCom.seq a b) = cnotCountU a + cnotCountU b := rfl
@[simp] theorem gateCountU_seq {dim} (a b : BaseUCom dim) :
    gateCountU (UCom.seq a b) = gateCountU a + gateCountU b := rfl

/-- The total gate count is exactly the 1-qubit gates plus the CNOTs (two
independent counters, reconciled from the same tree). -/
theorem gateCountU_eq_oneQ_add_cnot {dim} (c : BaseUCom dim) :
    gateCountU c = oneQCountU c + cnotCountU c := by
  induction c with
  | seq a b iha ihb => simp only [gateCountU, oneQCountU, cnotCountU, iha, ihb]; omega
  | app1 _ _ => rfl
  | app2 _ _ _ => rfl
  | app3 _ _ _ _ => rfl

/-! ## §3. Counts of the named shorthands (the building blocks of QFT/QPE).

`H`, `Rz`, `X`, … are `app1` (one 1-qubit gate); `CNOT` is `app2`; `SWAP` is three
CNOTs; the controlled-phase `controlled_Rz` decomposes into 3 `Rz` + 2 CNOT. -/

@[simp] theorem oneQCountU_H {dim} (n : Nat) : oneQCountU (BaseUCom.H n : BaseUCom dim) = 1 := rfl
@[simp] theorem cnotCountU_H {dim} (n : Nat) : cnotCountU (BaseUCom.H n : BaseUCom dim) = 0 := rfl
@[simp] theorem oneQCountU_Rz {dim} (lam : ℝ) (n : Nat) :
    oneQCountU (BaseUCom.Rz lam n : BaseUCom dim) = 1 := rfl
@[simp] theorem cnotCountU_CNOT {dim} (c t : Nat) :
    cnotCountU (BaseUCom.CNOT c t : BaseUCom dim) = 1 := rfl

/-- A `SWAP` is three CNOTs (and no 1-qubit gates). -/
@[simp] theorem cnotCountU_SWAP {dim} (m n : Nat) :
    cnotCountU (BaseUCom.SWAP m n : BaseUCom dim) = 3 := rfl
@[simp] theorem oneQCountU_SWAP {dim} (m n : Nat) :
    oneQCountU (BaseUCom.SWAP m n : BaseUCom dim) = 0 := rfl

/-! ## §3½. Two finer one-qubit sub-counters: Hadamard and Pauli-X.

    `oneQCountU` lumps every `app1` (H, X, T, S, Rz, …) together.  For the
    multi-metric resource vector we split off the two most physically-relevant
    Clifford one-qubit shapes — `U_H` and `U_X` — by an angle-syntactic match on
    the `app1` unitary (the same discipline as `tGateCount`, which matches
    `U_T`/`U_TDAG`).  `app2`/`app3` are not one-qubit and count 0.  We do NOT
    redefine the T-count: `FormalRV.Framework.tGateCount` already counts literal
    `U_T`/`U_TDAG`, and is reused verbatim. -/

open Classical in
/-- **Hadamard count** of a `BaseUCom` circuit: the literal number of `U_H`
(`app1`) nodes.  Matches `U_H = R (π/2) 0 π` syntactically; every other gate is 0. -/
noncomputable def hCountU {dim : Nat} : BaseUCom dim → Nat
  | UCom.seq a b      => hCountU a + hCountU b
  | UCom.app1 u _     => if u = U_H then 1 else 0
  | UCom.app2 _ _ _   => 0
  | UCom.app3 _ _ _ _ => 0

open Classical in
/-- **Pauli-X count** of a `BaseUCom` circuit: the literal number of `U_X`
(`app1`) nodes.  Matches `U_X = R π 0 π` syntactically; every other gate is 0. -/
noncomputable def xCountU {dim : Nat} : BaseUCom dim → Nat
  | UCom.seq a b      => xCountU a + xCountU b
  | UCom.app1 u _     => if u = U_X then 1 else 0
  | UCom.app2 _ _ _   => 0
  | UCom.app3 _ _ _ _ => 0

open Classical in
/-- **Identity count** of a `BaseUCom` circuit: the literal number of `U_I`
(`app1`) nodes.  Matches `U_I = R 0 0 0` syntactically; every other gate is 0.
Identities are structurally present in the IR but are NOT physical gates (see
`RVec.physical`, which subtracts them off). -/
noncomputable def idCountU {dim : Nat} : BaseUCom dim → Nat
  | UCom.seq a b      => idCountU a + idCountU b
  | UCom.app1 u _     => if u = U_I then 1 else 0
  | UCom.app2 _ _ _   => 0
  | UCom.app3 _ _ _ _ => 0

open Classical in
/-- **S/S† count** of a `BaseUCom` circuit: the literal number of `U_S`/`U_SDAG`
(`app1`) nodes — the Clifford phase gates.  Matches `U_S = R 0 0 (π/2)` and
`U_SDAG = R 0 0 (-(π/2))` syntactically; every other gate is 0. -/
noncomputable def sCountU {dim : Nat} : BaseUCom dim → Nat
  | UCom.seq a b      => sCountU a + sCountU b
  | UCom.app1 u _     => if u = U_S ∨ u = U_SDAG then 1 else 0
  | UCom.app2 _ _ _   => 0
  | UCom.app3 _ _ _ _ => 0

@[simp] theorem hCountU_seq {dim} (a b : BaseUCom dim) :
    hCountU (UCom.seq a b) = hCountU a + hCountU b := rfl
@[simp] theorem xCountU_seq {dim} (a b : BaseUCom dim) :
    xCountU (UCom.seq a b) = xCountU a + xCountU b := rfl
@[simp] theorem idCountU_seq {dim} (a b : BaseUCom dim) :
    idCountU (UCom.seq a b) = idCountU a + idCountU b := rfl
@[simp] theorem sCountU_seq {dim} (a b : BaseUCom dim) :
    sCountU (UCom.seq a b) = sCountU a + sCountU b := rfl

/-! ### Angle-distinctness facts needed to discharge the `if` on the leaf nodes.
    Each is a single differing-angle contradiction on `BaseUnitary.R.injEq`
    (`open FormalRV.Framework.BaseUCom` to see `U_H`, `U_X`, `U_T`). -/

theorem U_X_ne_U_H : (U_X : BaseUnitary 1) ≠ U_H := by
  rw [U_X, U_H]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_T_ne_U_H : (U_T : BaseUnitary 1) ≠ U_H := by
  rw [U_T, U_H]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_T_ne_U_X : (U_T : BaseUnitary 1) ≠ U_X := by
  rw [U_T, U_X]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_H_ne_U_X : (U_H : BaseUnitary 1) ≠ U_X := by
  rw [U_H, U_X]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_TDAG_ne_U_H : (U_TDAG : BaseUnitary 1) ≠ U_H := by
  rw [U_TDAG, U_H]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_TDAG_ne_U_X : (U_TDAG : BaseUnitary 1) ≠ U_X := by
  rw [U_TDAG, U_X]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

/-! ### Distinctness for the `U_I` and `U_S`/`U_SDAG` matches (FIX 7 sub-counts).
    `U_I = R 0 0 0`, `U_S = R 0 0 (π/2)`, `U_SDAG = R 0 0 (-(π/2))`.  `U_I` differs
    from H/X in the FIRST angle (0 vs π/2, π) and from S/SDAG/T in the THIRD angle
    (0 vs ±π/2, ±π/4).  `U_S`/`U_SDAG` differ from H/X in the FIRST angle and from
    each other in the THIRD. -/

theorem U_I_ne_U_H : (U_I : BaseUnitary 1) ≠ U_H := by
  rw [U_I, U_H]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_I_ne_U_X : (U_I : BaseUnitary 1) ≠ U_X := by
  rw [U_I, U_X]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_I_ne_U_S : (U_I : BaseUnitary 1) ≠ U_S := by
  rw [U_I, U_S]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.2.2]

theorem U_I_ne_U_SDAG : (U_I : BaseUnitary 1) ≠ U_SDAG := by
  rw [U_I, U_SDAG]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.2.2]

theorem U_S_ne_U_H : (U_S : BaseUnitary 1) ≠ U_H := by
  rw [U_S, U_H]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_S_ne_U_X : (U_S : BaseUnitary 1) ≠ U_X := by
  rw [U_S, U_X]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_SDAG_ne_U_H : (U_SDAG : BaseUnitary 1) ≠ U_H := by
  rw [U_SDAG, U_H]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_SDAG_ne_U_X : (U_SDAG : BaseUnitary 1) ≠ U_X := by
  rw [U_SDAG, U_X]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_S_ne_U_I : (U_S : BaseUnitary 1) ≠ U_I := fun h => U_I_ne_U_S h.symm
theorem U_SDAG_ne_U_I : (U_SDAG : BaseUnitary 1) ≠ U_I := fun h => U_I_ne_U_SDAG h.symm

/-! ### `U_I` / `U_S` / `U_SDAG` vs `U_T` / `U_TDAG` (for the T-vs-{I,S} leaf laws).
    NOTE: `U_I_ne_U_T` / `U_I_ne_U_TDAG` already live downstream in
    `Resource/BaseComTCount.lean` (same namespace); to avoid a duplicate declaration
    we prove the REVERSED forms `U_T_ne_U_I` / `U_TDAG_ne_U_I` directly here. -/

theorem U_T_ne_U_I : (U_T : BaseUnitary 1) ≠ U_I := by
  rw [U_T, U_I]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.2.2]

theorem U_TDAG_ne_U_I : (U_TDAG : BaseUnitary 1) ≠ U_I := by
  rw [U_TDAG, U_I]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.2.2]

theorem U_S_ne_U_T : (U_S : BaseUnitary 1) ≠ U_T := by
  rw [U_S, U_T]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.2.2]

theorem U_S_ne_U_TDAG : (U_S : BaseUnitary 1) ≠ U_TDAG := by
  rw [U_S, U_TDAG]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.2.2]

theorem U_SDAG_ne_U_T : (U_SDAG : BaseUnitary 1) ≠ U_T := by
  rw [U_SDAG, U_T]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.2.2]

theorem U_SDAG_ne_U_TDAG : (U_SDAG : BaseUnitary 1) ≠ U_TDAG := by
  rw [U_SDAG, U_TDAG]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.2.2]

@[simp] theorem hCountU_H {dim} (n : Nat) : hCountU (BaseUCom.H n : BaseUCom dim) = 1 := by
  simp [hCountU, BaseUCom.H]
@[simp] theorem hCountU_X {dim} (n : Nat) : hCountU (BaseUCom.X n : BaseUCom dim) = 0 := by
  simp [hCountU, BaseUCom.X, U_X_ne_U_H]
@[simp] theorem hCountU_CNOT {dim} (c t : Nat) :
    hCountU (BaseUCom.CNOT c t : BaseUCom dim) = 0 := rfl
@[simp] theorem hCountU_T {dim} (n : Nat) : hCountU (BaseUCom.T n : BaseUCom dim) = 0 := by
  simp [hCountU, BaseUCom.T, U_T_ne_U_H]

@[simp] theorem xCountU_X {dim} (n : Nat) : xCountU (BaseUCom.X n : BaseUCom dim) = 1 := by
  simp [xCountU, BaseUCom.X]
@[simp] theorem xCountU_H {dim} (n : Nat) : xCountU (BaseUCom.H n : BaseUCom dim) = 0 := by
  simp [xCountU, BaseUCom.H, U_H_ne_U_X]
@[simp] theorem xCountU_CNOT {dim} (c t : Nat) :
    xCountU (BaseUCom.CNOT c t : BaseUCom dim) = 0 := rfl
@[simp] theorem xCountU_T {dim} (n : Nat) : xCountU (BaseUCom.T n : BaseUCom dim) = 0 := by
  simp [xCountU, BaseUCom.T, U_T_ne_U_X]

/-! ### Reversed distinctness (explicit names so `simp` can discharge the `if`). -/

theorem U_H_ne_U_I : (U_H : BaseUnitary 1) ≠ U_I := fun h => U_I_ne_U_H h.symm
theorem U_X_ne_U_I : (U_X : BaseUnitary 1) ≠ U_I := fun h => U_I_ne_U_X h.symm
theorem U_H_ne_U_S : (U_H : BaseUnitary 1) ≠ U_S := fun h => U_S_ne_U_H h.symm
theorem U_H_ne_U_SDAG : (U_H : BaseUnitary 1) ≠ U_SDAG := fun h => U_SDAG_ne_U_H h.symm
theorem U_X_ne_U_S : (U_X : BaseUnitary 1) ≠ U_S := fun h => U_S_ne_U_X h.symm
theorem U_X_ne_U_SDAG : (U_X : BaseUnitary 1) ≠ U_SDAG := fun h => U_SDAG_ne_U_X h.symm
theorem U_T_ne_U_S : (U_T : BaseUnitary 1) ≠ U_S := fun h => U_S_ne_U_T h.symm
theorem U_T_ne_U_SDAG : (U_T : BaseUnitary 1) ≠ U_SDAG := fun h => U_SDAG_ne_U_T h.symm
theorem U_TDAG_ne_U_S : (U_TDAG : BaseUnitary 1) ≠ U_S := fun h => U_S_ne_U_TDAG h.symm
theorem U_TDAG_ne_U_SDAG : (U_TDAG : BaseUnitary 1) ≠ U_SDAG := fun h => U_SDAG_ne_U_TDAG h.symm

/-! ### Leaf laws for `idCountU`. -/

@[simp] theorem idCountU_ID {dim} (n : Nat) : idCountU (BaseUCom.ID n : BaseUCom dim) = 1 := by
  simp [idCountU, BaseUCom.ID]
@[simp] theorem idCountU_H {dim} (n : Nat) : idCountU (BaseUCom.H n : BaseUCom dim) = 0 := by
  simp [idCountU, BaseUCom.H, U_H_ne_U_I]
@[simp] theorem idCountU_X {dim} (n : Nat) : idCountU (BaseUCom.X n : BaseUCom dim) = 0 := by
  simp [idCountU, BaseUCom.X, U_X_ne_U_I]
@[simp] theorem idCountU_T {dim} (n : Nat) : idCountU (BaseUCom.T n : BaseUCom dim) = 0 := by
  simp [idCountU, BaseUCom.T, U_T_ne_U_I]
@[simp] theorem idCountU_S {dim} (n : Nat) : idCountU (BaseUCom.S n : BaseUCom dim) = 0 := by
  simp [idCountU, BaseUCom.S, U_S_ne_U_I]
@[simp] theorem idCountU_CNOT {dim} (c t : Nat) :
    idCountU (BaseUCom.CNOT c t : BaseUCom dim) = 0 := rfl

/-! ### Leaf laws for `sCountU`. -/

@[simp] theorem sCountU_S {dim} (n : Nat) : sCountU (BaseUCom.S n : BaseUCom dim) = 1 := by
  simp [sCountU, BaseUCom.S]
@[simp] theorem sCountU_SDAG {dim} (n : Nat) : sCountU (BaseUCom.SDAG n : BaseUCom dim) = 1 := by
  simp [sCountU, BaseUCom.SDAG]
@[simp] theorem sCountU_H {dim} (n : Nat) : sCountU (BaseUCom.H n : BaseUCom dim) = 0 := by
  simp [sCountU, BaseUCom.H, U_H_ne_U_S, U_H_ne_U_SDAG]
@[simp] theorem sCountU_X {dim} (n : Nat) : sCountU (BaseUCom.X n : BaseUCom dim) = 0 := by
  simp [sCountU, BaseUCom.X, U_X_ne_U_S, U_X_ne_U_SDAG]
@[simp] theorem sCountU_T {dim} (n : Nat) : sCountU (BaseUCom.T n : BaseUCom dim) = 0 := by
  simp [sCountU, BaseUCom.T, U_T_ne_U_S, U_T_ne_U_SDAG]
@[simp] theorem sCountU_ID {dim} (n : Nat) : sCountU (BaseUCom.ID n : BaseUCom dim) = 0 := by
  simp [sCountU, BaseUCom.ID, U_I_ne_U_S, U_I_ne_U_SDAG]
@[simp] theorem sCountU_CNOT {dim} (c t : Nat) :
    sCountU (BaseUCom.CNOT c t : BaseUCom dim) = 0 := rfl

/-! ## §4. Smoke checks. -/

example {dim} (c t : Nat) : gateCountU (BaseUCom.CNOT c t : BaseUCom dim) = 1 := rfl
example {dim} (m n : Nat) : gateCountU (BaseUCom.SWAP m n : BaseUCom dim) = 3 := rfl
example {dim} (n : Nat) :
    gateCountU (UCom.seq (BaseUCom.H n) (BaseUCom.CNOT 0 1) : BaseUCom dim) = 2 := rfl

end FormalRV.Resource
