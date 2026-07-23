/-
  FormalRV.Resource.BaseComResourceVector
  ───────────────────────────────────────
  The SINGLE shared, multi-metric resource VECTOR over the density-circuit IR
  `BaseCom` (`cskip | embedU (BaseUCom) | useq | meas`).

  WHAT THIS IS.  A record `RVec` bundling every honest per-circuit resource the
  project counts — literal T (`tGateCount`), Clifford phase S/S† (`sCountU`),
  Hadamard (`hCountU`), Pauli-X (`xCountU`), identity (`idCountU`), CNOT
  (`cnotCountU`), all one-qubit gates (`oneQCountU`), total primitive gates
  (`gateCountU`), and measurement operations — folded by ONE structural walk
  `comRVec` over the `BaseCom` tree, plus the ambient allocated width
  `ambientWidth`.  There is no new counter here: every field's leaf is an EXISTING
  shared counter from `Resource/UComCount` (or `tGateCount` from `Core/GidneyAND`),
  reconciled through the `Gate.toUCom` bridge.  This consolidates the
  previously-scattered counters into one vector so a reviewer reads ONE fold.

  ──────────────────────────── REVIEWER INFRASTRUCTURE FIXES ────────────────────────────

  FIX 7 — recognized 1-qubit sub-counts + residual.  The 1-qubit total `oneQ`
    is refined into five RECOGNIZED shapes `t / s / h / x / idc` plus the residual
    `otherOneQ v := v.oneQ - (v.t + v.s + v.h + v.x + v.idc)` (arbitrary rotations,
    Y, Z, …).  The well-formedness invariant
        `uRVec_wf`/`comRVec_wf : t + s + h + x + idc ≤ oneQ`
    is PROVED (each `app1` node fires at most one recognized sub-count, and every
    `app1` is counted by `oneQ`), so `otherOneQ` is a genuine truncated subtraction,
    never an underflow artifact.

  FIX 4 — physical projection.  Identities are structurally present in the IR but
    are NOT emitted physical gates.  `RVec.physical` zeroes `idc` and subtracts the
    identity count off both `oneQ` and `gates`, yielding the physically-emitted
    inventory.

  FIX 5 — ambient vs support width.  The record's `ambientWidth` is the ALLOCATED
    register (the fixed ambient `dim`), a `Nat.max` join.  The genuinely-touched
    span is the COMPANION `comSupportWidth` (built from `supportWidthU`), kept OUT
    of the record so the two readings never get conflated.  `comSupportWidth ≤ dim`
    holds for well-typed circuits (`comSupportWidth_le_ambient_of_wellTyped`); it is
    NOT asserted unconditionally (a raw `embedU (H 999)` at `dim = 1` touches wire
    999 while the ambient is 1 — the honest bound needs well-typedness).

  FIX 6 — branch policy is explicit.  `comRVecP : BranchPolicy → BaseCom dim → RVec`
    is the policy-indexed fold.  A `meas` node combines its two branches by
      • `+`  (`.staticProgram`)          — the static program-size inventory, or
      • componentwise-`max` (`.componentwiseUpper`) — a componentwise UPPER BOUND.
    `comRVecComponentwiseUpper` is the HONEST name for the latter: it is a
    componentwise upper bound, NOT one executable branch's cost.  (`-- weightedRuntime`
    is reserved for a future runtime-weighted policy.)

  FIX 3 — no T-count drift.  `comRVec_t_eq_comTGateCount` proves the standalone
    literal-T fold `FormalRV.Resource.comTGateCount` (BaseComTCount.lean) is EXACTLY
    the vector's `.t` coordinate, so `comTGateCount` is fenced as the legacy `.t`
    projection and cannot drift from the vector.

  THE Gate.toUCom BRIDGE.  `uRVec (Gate.toUCom dim (Gate.CCX a b c))` is charged its
  EXACT physical cost `7 T / 0 S / 2 H / 0 X / 0 idc / 6 CNOT / 9 oneQ / 15 gates`
  — the literal content of the 7-T H/T/CNOT Toffoli decomposition `BaseUCom.CCX`.
  The T and CNOT fields bridge to the reversible `Gate` counters: the T field agrees
  with `Resource.countT` on every translated gate; the CNOT field does NOT agree
  with `Resource.countCNOT` (see §6 — abstract `Gate.CX` vs physical decomposed
  CNOTs; they diverge exactly at CCX, 6 ≠ 0).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (axioms ⊆
  {propext, Classical.choice, Quot.sound}); the `#verify_clean` gates live outside
  this R3-checked file, in `FormalRV/Resource.lean`.
-/
import FormalRV.Resource.UComCount
import FormalRV.Resource.BaseComTCount
import FormalRV.Resource.GateCount
import FormalRV.Resource.Interface
import FormalRV.Core.GidneyAND
import FormalRV.Core.GateToUComDef
import FormalRV.Core.DensitySem

namespace FormalRV.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseUCom
open FormalRV.Framework.BaseCom  -- `c_eval` (density semantics) for the §8 compiler-pass theorems
open FormalRV.BQAlgo

/-! ## §1. The resource vector `RVec` and its additive monoid. -/

/-- **The consolidated multi-metric resource vector.**  Every field is an honest
per-circuit count: `t` literal T/T†, `s` Clifford S/S†, `h` Hadamard, `x` Pauli-X,
`idc` identities, `cnot` CNOT, `oneQ` ALL one-qubit gates (subsumes the recognized
sub-counts plus rotations), `gates` total primitive gates, `meas` measurement
operations, `ambientWidth` allocated register width. -/
structure RVec where
  t            : Nat   -- literal T/T† gates
  s            : Nat   -- Clifford phase S/S†
  h            : Nat   -- Hadamard
  x            : Nat   -- Pauli-X
  idc          : Nat   -- identities (NOT emitted physical gates; see `physical`)
  cnot         : Nat   -- CNOT
  oneQ         : Nat   -- ALL one-qubit gates (subsumes t,s,h,x,idc + rotations)
  gates        : Nat   -- total primitive gates
  meas         : Nat   -- measurement operations
  ambientWidth : Nat   -- allocated register width (ambient `dim`)
deriving Repr, DecidableEq

namespace RVec

/-- The all-zero vector (no gates, no measurements, width 0). -/
instance : Zero RVec :=
  ⟨{ t := 0, s := 0, h := 0, x := 0, idc := 0, cnot := 0, oneQ := 0,
     gates := 0, meas := 0, ambientWidth := 0 }⟩

/-- Componentwise `+` on all TIME fields; `Nat.max` on `ambientWidth` (so composing
fixed-`dim` circuits keeps `ambientWidth = dim` rather than doubling it). -/
instance : Add RVec := ⟨fun a b =>
  { t            := a.t + b.t
    s            := a.s + b.s
    h            := a.h + b.h
    x            := a.x + b.x
    idc          := a.idc + b.idc
    cnot         := a.cnot + b.cnot
    oneQ         := a.oneQ + b.oneQ
    gates        := a.gates + b.gates
    meas         := a.meas + b.meas
    ambientWidth := Nat.max a.ambientWidth b.ambientWidth }⟩

/-- Componentwise `Nat.max` on EVERY field — the join used by the componentwise
upper-bound branch policy `comRVecComponentwiseUpper`. -/
def max (a b : RVec) : RVec :=
  { t            := Nat.max a.t b.t
    s            := Nat.max a.s b.s
    h            := Nat.max a.h b.h
    x            := Nat.max a.x b.x
    idc          := Nat.max a.idc b.idc
    cnot         := Nat.max a.cnot b.cnot
    oneQ         := Nat.max a.oneQ b.oneQ
    gates        := Nat.max a.gates b.gates
    meas         := Nat.max a.meas b.meas
    ambientWidth := Nat.max a.ambientWidth b.ambientWidth }

/-! ### Projection simp laws for `+`, `0`, and `max`. -/

@[simp] theorem add_t (a b : RVec) : (a + b).t = a.t + b.t := rfl
@[simp] theorem add_s (a b : RVec) : (a + b).s = a.s + b.s := rfl
@[simp] theorem add_h (a b : RVec) : (a + b).h = a.h + b.h := rfl
@[simp] theorem add_x (a b : RVec) : (a + b).x = a.x + b.x := rfl
@[simp] theorem add_idc (a b : RVec) : (a + b).idc = a.idc + b.idc := rfl
@[simp] theorem add_cnot (a b : RVec) : (a + b).cnot = a.cnot + b.cnot := rfl
@[simp] theorem add_oneQ (a b : RVec) : (a + b).oneQ = a.oneQ + b.oneQ := rfl
@[simp] theorem add_gates (a b : RVec) : (a + b).gates = a.gates + b.gates := rfl
@[simp] theorem add_meas (a b : RVec) : (a + b).meas = a.meas + b.meas := rfl
@[simp] theorem add_ambientWidth (a b : RVec) :
    (a + b).ambientWidth = Nat.max a.ambientWidth b.ambientWidth := rfl

@[simp] theorem zero_t : (0 : RVec).t = 0 := rfl
@[simp] theorem zero_s : (0 : RVec).s = 0 := rfl
@[simp] theorem zero_h : (0 : RVec).h = 0 := rfl
@[simp] theorem zero_x : (0 : RVec).x = 0 := rfl
@[simp] theorem zero_idc : (0 : RVec).idc = 0 := rfl
@[simp] theorem zero_cnot : (0 : RVec).cnot = 0 := rfl
@[simp] theorem zero_oneQ : (0 : RVec).oneQ = 0 := rfl
@[simp] theorem zero_gates : (0 : RVec).gates = 0 := rfl
@[simp] theorem zero_meas : (0 : RVec).meas = 0 := rfl
@[simp] theorem zero_ambientWidth : (0 : RVec).ambientWidth = 0 := rfl

@[simp] theorem max_t (a b : RVec) : (max a b).t = Nat.max a.t b.t := rfl
@[simp] theorem max_s (a b : RVec) : (max a b).s = Nat.max a.s b.s := rfl
@[simp] theorem max_h (a b : RVec) : (max a b).h = Nat.max a.h b.h := rfl
@[simp] theorem max_x (a b : RVec) : (max a b).x = Nat.max a.x b.x := rfl
@[simp] theorem max_idc (a b : RVec) : (max a b).idc = Nat.max a.idc b.idc := rfl
@[simp] theorem max_cnot (a b : RVec) : (max a b).cnot = Nat.max a.cnot b.cnot := rfl
@[simp] theorem max_oneQ (a b : RVec) : (max a b).oneQ = Nat.max a.oneQ b.oneQ := rfl
@[simp] theorem max_gates (a b : RVec) : (max a b).gates = Nat.max a.gates b.gates := rfl
@[simp] theorem max_meas (a b : RVec) : (max a b).meas = Nat.max a.meas b.meas := rfl
@[simp] theorem max_ambientWidth (a b : RVec) :
    (max a b).ambientWidth = Nat.max a.ambientWidth b.ambientWidth := rfl

/-! ### The additive commutative monoid.

`Nat`'s `+` is a comm monoid with `0`; `Nat.max` is a comm monoid with `0`
(`max_zero`/`zero_max`, associativity, commutativity).  So `RVec` is an
`AddCommMonoid` componentwise. -/

theorem ext_iff' (a b : RVec) :
    a = b ↔ a.t = b.t ∧ a.s = b.s ∧ a.h = b.h ∧ a.x = b.x ∧ a.idc = b.idc ∧
            a.cnot = b.cnot ∧ a.oneQ = b.oneQ ∧ a.gates = b.gates ∧
            a.meas = b.meas ∧ a.ambientWidth = b.ambientWidth := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩; cases a; cases b; simp_all

/-- Standalone associativity of `+` (component-wise `Nat.add`, `Nat.max` on width). -/
theorem add_assoc' (a b c : RVec) : (a + b) + c = a + (b + c) := by
  rw [ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [add_t, add_s, add_h, add_x, add_idc, add_cnot, add_oneQ, add_gates,
      add_meas, add_ambientWidth]
  all_goals first | omega | exact (Nat.max_assoc _ _ _)

/-- Standalone commutativity of `+`. -/
theorem add_comm' (a b : RVec) : a + b = b + a := by
  rw [ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [add_t, add_s, add_h, add_x, add_idc, add_cnot, add_oneQ, add_gates,
      add_meas, add_ambientWidth]
  all_goals first | omega | exact (Nat.max_comm _ _)

/-- `0` is a left unit of `+`. -/
theorem zero_add' (a : RVec) : (0 : RVec) + a = a := by
  rw [ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [add_t, add_s, add_h, add_x, add_idc, add_cnot, add_oneQ, add_gates,
      add_meas, add_ambientWidth,
      zero_t, zero_s, zero_h, zero_x, zero_idc, zero_cnot, zero_oneQ, zero_gates,
      zero_meas, zero_ambientWidth, Nat.zero_add, Nat.zero_max]

/-- `0` is a right unit of `+`. -/
theorem add_zero' (a : RVec) : a + (0 : RVec) = a := by
  rw [ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [add_t, add_s, add_h, add_x, add_idc, add_cnot, add_oneQ, add_gates,
      add_meas, add_ambientWidth,
      zero_t, zero_s, zero_h, zero_x, zero_idc, zero_cnot, zero_oneQ, zero_gates,
      zero_meas, zero_ambientWidth, Nat.add_zero, Nat.max_zero]

/-- `RVec` is an additive commutative monoid: componentwise `Nat`-add is a comm
monoid with `0`, and `Nat.max` on `ambientWidth` is a comm monoid with `0`. -/
instance : AddCommMonoid RVec where
  add := (· + ·)
  zero := 0
  add_assoc := add_assoc'
  add_comm := add_comm'
  zero_add := zero_add'
  add_zero := add_zero'
  nsmul := nsmulRec

/-! ### FIX 7 residual and FIX 4 physical projection. -/

/-- **The unrecognized 1-qubit residual** (FIX 7): all one-qubit gates that are NOT
one of the recognized Clifford/T shapes `t/s/h/x/idc` — i.e. arbitrary rotations,
Pauli-Y, Pauli-Z, …  Truncated subtraction; `wf` (below) guarantees it never
underflows on a real leaf/fold. -/
def otherOneQ (v : RVec) : Nat := v.oneQ - (v.t + v.s + v.h + v.x + v.idc)

/-- **The physically-emitted projection** (FIX 4).  Identities are structurally
present but are NOT emitted physical gates, so `physical` zeroes `idc` and
subtracts the identity count off both the one-qubit total and the grand total. -/
def physical (v : RVec) : RVec :=
  { v with idc := 0, oneQ := v.oneQ - v.idc, gates := v.gates - v.idc }

@[simp] theorem physical_idc (v : RVec) : v.physical.idc = 0 := rfl
@[simp] theorem physical_oneQ (v : RVec) : v.physical.oneQ = v.oneQ - v.idc := rfl
@[simp] theorem physical_gates (v : RVec) : v.physical.gates = v.gates - v.idc := rfl
@[simp] theorem physical_t (v : RVec) : v.physical.t = v.t := rfl
@[simp] theorem physical_s (v : RVec) : v.physical.s = v.s := rfl
@[simp] theorem physical_h (v : RVec) : v.physical.h = v.h := rfl
@[simp] theorem physical_x (v : RVec) : v.physical.x = v.x := rfl
@[simp] theorem physical_cnot (v : RVec) : v.physical.cnot = v.cnot := rfl
@[simp] theorem physical_meas (v : RVec) : v.physical.meas = v.meas := rfl
@[simp] theorem physical_ambientWidth (v : RVec) :
    v.physical.ambientWidth = v.ambientWidth := rfl

/-! ### Reusable `Finset.sum RVec` field-projection lemmas.

    Each of the nine ADDITIVE fields (`t/s/h/x/idc/cnot/oneQ/gates/meas`) is an
    `AddMonoidHom RVec ℕ` — it sends `0 ↦ 0` and `(a + b).field = a.field + b.field`
    (both `rfl`, since `+` on `RVec` is componentwise on these fields).  Hence the
    field projection COMMUTES with any `Finset.sum` by Mathlib's `map_sum`:
    `(∑ i ∈ s, f i).field = ∑ i ∈ s, (f i).field`.  These are the reusable
    building blocks that let ANY `Finset.sum RVec` be projected field-wise
    (reusable across papers), rather than re-proving a local `Finset.induction_on`
    at each use site.

    The `ambientWidth` field is DELIBERATELY EXCLUDED: it folds by `Nat.max`, NOT
    `+` (see the `Add RVec` instance), so it is NOT additive and has no
    `AddMonoidHom`.  A `Finset.sum` of `RVec`s therefore does NOT distribute its
    `ambientWidth` as a sum; the honest bound is
    `RVec.sum_ambientWidth_le` below (a `Nat.max` upper bound, not an equality). -/

/-- `RVec.t` packaged as an `AddMonoidHom RVec ℕ` (`0 ↦ 0`, additive on `+`). -/
def tHom : RVec →+ Nat := { toFun := RVec.t, map_zero' := rfl, map_add' := fun _ _ => rfl }
/-- `RVec.s` packaged as an `AddMonoidHom RVec ℕ`. -/
def sHom : RVec →+ Nat := { toFun := RVec.s, map_zero' := rfl, map_add' := fun _ _ => rfl }
/-- `RVec.h` packaged as an `AddMonoidHom RVec ℕ`. -/
def hHom : RVec →+ Nat := { toFun := RVec.h, map_zero' := rfl, map_add' := fun _ _ => rfl }
/-- `RVec.x` packaged as an `AddMonoidHom RVec ℕ`. -/
def xHom : RVec →+ Nat := { toFun := RVec.x, map_zero' := rfl, map_add' := fun _ _ => rfl }
/-- `RVec.idc` packaged as an `AddMonoidHom RVec ℕ`. -/
def idcHom : RVec →+ Nat := { toFun := RVec.idc, map_zero' := rfl, map_add' := fun _ _ => rfl }
/-- `RVec.cnot` packaged as an `AddMonoidHom RVec ℕ`. -/
def cnotHom : RVec →+ Nat := { toFun := RVec.cnot, map_zero' := rfl, map_add' := fun _ _ => rfl }
/-- `RVec.oneQ` packaged as an `AddMonoidHom RVec ℕ`. -/
def oneQHom : RVec →+ Nat := { toFun := RVec.oneQ, map_zero' := rfl, map_add' := fun _ _ => rfl }
/-- `RVec.gates` packaged as an `AddMonoidHom RVec ℕ`. -/
def gatesHom : RVec →+ Nat := { toFun := RVec.gates, map_zero' := rfl, map_add' := fun _ _ => rfl }
/-- `RVec.meas` packaged as an `AddMonoidHom RVec ℕ`. -/
def measHom : RVec →+ Nat := { toFun := RVec.meas, map_zero' := rfl, map_add' := fun _ _ => rfl }

/-- **`.t` commutes with `Finset.sum`.**  `map_sum` for the additive field `t`. -/
theorem sum_t {ι} (s : Finset ι) (f : ι → RVec) :
    (∑ i ∈ s, f i).t = ∑ i ∈ s, (f i).t := map_sum tHom f s
/-- **`.s` commutes with `Finset.sum`.** -/
theorem sum_s {ι} (s : Finset ι) (f : ι → RVec) :
    (∑ i ∈ s, f i).s = ∑ i ∈ s, (f i).s := map_sum sHom f s
/-- **`.h` commutes with `Finset.sum`.** -/
theorem sum_h {ι} (s : Finset ι) (f : ι → RVec) :
    (∑ i ∈ s, f i).h = ∑ i ∈ s, (f i).h := map_sum hHom f s
/-- **`.x` commutes with `Finset.sum`.** -/
theorem sum_x {ι} (s : Finset ι) (f : ι → RVec) :
    (∑ i ∈ s, f i).x = ∑ i ∈ s, (f i).x := map_sum xHom f s
/-- **`.idc` commutes with `Finset.sum`.** -/
theorem sum_idc {ι} (s : Finset ι) (f : ι → RVec) :
    (∑ i ∈ s, f i).idc = ∑ i ∈ s, (f i).idc := map_sum idcHom f s
/-- **`.cnot` commutes with `Finset.sum`.** -/
theorem sum_cnot {ι} (s : Finset ι) (f : ι → RVec) :
    (∑ i ∈ s, f i).cnot = ∑ i ∈ s, (f i).cnot := map_sum cnotHom f s
/-- **`.oneQ` commutes with `Finset.sum`.** -/
theorem sum_oneQ {ι} (s : Finset ι) (f : ι → RVec) :
    (∑ i ∈ s, f i).oneQ = ∑ i ∈ s, (f i).oneQ := map_sum oneQHom f s
/-- **`.gates` commutes with `Finset.sum`.** -/
theorem sum_gates {ι} (s : Finset ι) (f : ι → RVec) :
    (∑ i ∈ s, f i).gates = ∑ i ∈ s, (f i).gates := map_sum gatesHom f s
/-- **`.meas` commutes with `Finset.sum`.** -/
theorem sum_meas {ι} (s : Finset ι) (f : ι → RVec) :
    (∑ i ∈ s, f i).meas = ∑ i ∈ s, (f i).meas := map_sum measHom f s

/-- **`ambientWidth` is NOT a sum-field — the honest `Nat.max` bound.**  `ambientWidth`
folds by `Nat.max` (not `+`), so it does NOT distribute over a `Finset.sum`.  What
holds instead is an upper bound: if every summand's `ambientWidth` is `≤ d`, then so
is the sum's.  Proved by `Finset.induction_on`: the empty sum has `ambientWidth = 0`
(via `zero_ambientWidth`) and an `insert` folds by `Nat.max`, whose bound follows from
the head bound and the IH. -/
theorem sum_ambientWidth_le {ι} (s : Finset ι) (f : ι → RVec) (d : Nat)
    (h : ∀ i ∈ s, (f i).ambientWidth ≤ d) :
    (∑ i ∈ s, f i).ambientWidth ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, add_ambientWidth]
      exact Nat.max_le.mpr
        ⟨h a (Finset.mem_insert_self a t),
         ih (fun i hi => h i (Finset.mem_insert_of_mem hi))⟩

end RVec

/-! ## §2. The leaf (`uRVec`) and the two folds. -/

/-- **The leaf resource vector of a `BaseUCom`.**  Every field is an existing shared
counter: `t = tGateCount`, `s = sCountU`, `h = hCountU`, `x = xCountU`,
`idc = idCountU`, `cnot = cnotCountU`, `oneQ = oneQCountU`, `gates = gateCountU`; a
bare unitary has no measurement (`meas = 0`); the ambient width is `dim`. -/
noncomputable def uRVec {dim : Nat} (u : BaseUCom dim) : RVec :=
  { t := tGateCount u, s := sCountU u, h := hCountU u, x := xCountU u,
    idc := idCountU u, cnot := cnotCountU u, oneQ := oneQCountU u,
    gates := gateCountU u, meas := 0, ambientWidth := dim }

/-! ### FIX 7 well-formedness: the recognized sub-counts are ≤ the 1-qubit total. -/

/-- **The leaf 1-qubit-count invariant** (FIX 7).  At every `app1` node AT MOST ONE
of the recognized sub-counts `{t,s,h,x,idc}` fires (the gates are pairwise
syntactically distinct), while `oneQCountU` counts EVERY `app1`; `app2`/`app3`
contribute 0 to all five.  Hence the sum of the recognized sub-counts never exceeds
the total. -/
theorem uRVec_wf {dim : Nat} (u : BaseUCom dim) :
    (uRVec u).t + (uRVec u).s + (uRVec u).h + (uRVec u).x + (uRVec u).idc
      ≤ (uRVec u).oneQ := by
  show tGateCount u + sCountU u + hCountU u + xCountU u + idCountU u ≤ oneQCountU u
  induction u with
  | seq a b iha ihb =>
      simp only [tGateCount, sCountU, hCountU, xCountU, idCountU, oneQCountU]
      omega
  | app1 g n =>
      -- `oneQCountU (app1 …) = 1`; each sub-count is `if … then 1 else 0`.  At most
      -- one recognized guard fires, by pairwise distinctness of the gates.
      simp only [tGateCount, sCountU, hCountU, xCountU, idCountU, oneQCountU]
      by_cases hT : g = U_T ∨ g = U_TDAG
      · rcases hT with rfl | rfl <;>
          simp [U_T_ne_U_S, U_T_ne_U_SDAG, U_T_ne_U_H, U_T_ne_U_X, U_T_ne_U_I,
            U_TDAG_ne_U_S, U_TDAG_ne_U_SDAG, U_TDAG_ne_U_H, U_TDAG_ne_U_X, U_TDAG_ne_U_I]
      · rw [if_neg hT, Nat.zero_add]
        by_cases hS : g = U_S ∨ g = U_SDAG
        · rcases hS with rfl | rfl <;>
            simp [U_S_ne_U_H, U_S_ne_U_X, U_S_ne_U_I,
              U_SDAG_ne_U_H, U_SDAG_ne_U_X, U_SDAG_ne_U_I]
        · rw [if_neg hS, Nat.zero_add]
          by_cases hH : g = U_H
          · subst hH; simp [U_H_ne_U_X, U_H_ne_U_I]
          · rw [if_neg hH, Nat.zero_add]
            by_cases hX : g = U_X
            · subst hX; simp [U_X_ne_U_I]
            · rw [if_neg hX, Nat.zero_add]
              split <;> simp
  | app2 g m n =>
      simp [tGateCount, sCountU, hCountU, xCountU, idCountU, oneQCountU]
  | app3 g a b c =>
      simp [tGateCount, sCountU, hCountU, xCountU, idCountU, oneQCountU]

/-- **The static-sum resource fold over `BaseCom`.**  `cskip` carries the ambient
width; `embedU` is the leaf; `useq` sums; a `meas` node charges 1 measurement plus
BOTH continuation branches (static program-size policy) and pins the ambient width. -/
noncomputable def comRVec {dim : Nat} : BaseCom dim → RVec
  | Com.cskip       => { (0 : RVec) with ambientWidth := dim }
  | Com.embedU u    => uRVec u
  | Com.useq a b    => comRVec a + comRVec b
  | Com.meas _ a b  =>
      { (comRVec a + comRVec b) with
        meas := 1 + (comRVec a).meas + (comRVec b).meas, ambientWidth := dim }

@[simp] theorem comRVec_cskip {dim : Nat} :
    comRVec (Com.cskip : BaseCom dim) = { (0 : RVec) with ambientWidth := dim } := rfl

@[simp] theorem comRVec_embedU {dim : Nat} (u : BaseUCom dim) :
    comRVec (Com.embedU u) = uRVec u := rfl

@[simp] theorem comRVec_useq {dim : Nat} (a b : BaseCom dim) :
    comRVec (Com.useq a b) = comRVec a + comRVec b := rfl

@[simp] theorem comRVec_meas {dim : Nat} (q : Nat) (a b : BaseCom dim) :
    comRVec (Com.meas q a b) =
      { (comRVec a + comRVec b) with
        meas := 1 + (comRVec a).meas + (comRVec b).meas, ambientWidth := dim } := rfl

/-- **The whole-circuit 1-qubit-count invariant** (FIX 7).  Lifts `uRVec_wf` across
the fold by monotonicity of `+` (the `meas`/`cskip` nodes only add `0`s to the
recognized fields and the residual — they contribute no one-qubit gate). -/
theorem comRVec_wf {dim : Nat} (C : BaseCom dim) :
    (comRVec C).t + (comRVec C).s + (comRVec C).h + (comRVec C).x + (comRVec C).idc
      ≤ (comRVec C).oneQ := by
  induction C with
  | cskip => simp
  | embedU u => exact uRVec_wf u
  | useq a b iha ihb =>
      simp only [comRVec_useq, RVec.add_t, RVec.add_s, RVec.add_h, RVec.add_x,
        RVec.add_idc, RVec.add_oneQ]
      omega
  | meas q a b iha ihb =>
      simp only [comRVec_meas]
      -- the `with … meas := …` update leaves t/s/h/x/idc/oneQ = (a+b).* ; use IH on each
      show (comRVec a + comRVec b).t + (comRVec a + comRVec b).s
             + (comRVec a + comRVec b).h + (comRVec a + comRVec b).x
             + (comRVec a + comRVec b).idc ≤ (comRVec a + comRVec b).oneQ
      simp only [RVec.add_t, RVec.add_s, RVec.add_h, RVec.add_x, RVec.add_idc,
        RVec.add_oneQ]
      omega

/-- **The componentwise-upper-bound resource fold over `BaseCom`** (FIX 6, honest
name).  Identical to `comRVec` EXCEPT at a `meas` node, where the two branches
contribute their COMPONENTWISE MAX plus 1 measurement.  This is a componentwise
UPPER BOUND on the executing branch, NOT one branch's exact cost, and is NOT
claimed equal to `comRVec`. -/
noncomputable def comRVecComponentwiseUpper {dim : Nat} : BaseCom dim → RVec
  | Com.cskip       => { (0 : RVec) with ambientWidth := dim }
  | Com.embedU u    => uRVec u
  | Com.useq a b    => comRVecComponentwiseUpper a + comRVecComponentwiseUpper b
  | Com.meas _ a b  =>
      { (RVec.max (comRVecComponentwiseUpper a) (comRVecComponentwiseUpper b)) with
        meas := 1 + Nat.max (comRVecComponentwiseUpper a).meas
                            (comRVecComponentwiseUpper b).meas,
        ambientWidth := dim }

@[simp] theorem comRVecComponentwiseUpper_cskip {dim : Nat} :
    comRVecComponentwiseUpper (Com.cskip : BaseCom dim)
      = { (0 : RVec) with ambientWidth := dim } := rfl

@[simp] theorem comRVecComponentwiseUpper_embedU {dim : Nat} (u : BaseUCom dim) :
    comRVecComponentwiseUpper (Com.embedU u) = uRVec u := rfl

@[simp] theorem comRVecComponentwiseUpper_useq {dim : Nat} (a b : BaseCom dim) :
    comRVecComponentwiseUpper (Com.useq a b)
      = comRVecComponentwiseUpper a + comRVecComponentwiseUpper b := rfl

@[simp] theorem comRVecComponentwiseUpper_meas {dim : Nat} (q : Nat) (a b : BaseCom dim) :
    comRVecComponentwiseUpper (Com.meas q a b)
      = { (RVec.max (comRVecComponentwiseUpper a) (comRVecComponentwiseUpper b)) with
          meas := 1 + Nat.max (comRVecComponentwiseUpper a).meas
                              (comRVecComponentwiseUpper b).meas,
          ambientWidth := dim } := rfl

/-! ## §2½. FIX 6 — the policy-indexed fold. -/

/-- The two honest branch-combination policies for a `meas` node.  (A future
runtime-weighted policy is reserved.) -/
inductive BranchPolicy
  | staticProgram        -- sum of both branches (static program inventory)
  | componentwiseUpper   -- componentwise max of both branches (upper bound)
  -- weightedRuntime     -- reserved: probability-weighted expected runtime
deriving Repr, DecidableEq

/-- **The policy-indexed resource fold** (FIX 6).  Identical to `comRVec`/
`comRVecComponentwiseUpper` at `cskip`/`embedU`/`useq`; at a `meas` node it combines
the two branches by `+` (`.staticProgram`) or componentwise-`max`
(`.componentwiseUpper`). -/
noncomputable def comRVecP {dim : Nat} (p : BranchPolicy) : BaseCom dim → RVec
  | Com.cskip       => { (0 : RVec) with ambientWidth := dim }
  | Com.embedU u    => uRVec u
  | Com.useq a b    => comRVecP p a + comRVecP p b
  | Com.meas _ a b  =>
      match p with
      | .staticProgram =>
          { (comRVecP p a + comRVecP p b) with
            meas := 1 + (comRVecP p a).meas + (comRVecP p b).meas, ambientWidth := dim }
      | .componentwiseUpper =>
          { (RVec.max (comRVecP p a) (comRVecP p b)) with
            meas := 1 + Nat.max (comRVecP p a).meas (comRVecP p b).meas,
            ambientWidth := dim }

/-- The `.staticProgram` policy recovers the static-sum fold `comRVec`. -/
theorem comRVecP_staticProgram {dim : Nat} (C : BaseCom dim) :
    comRVecP .staticProgram C = comRVec C := by
  induction C with
  | cskip => rfl
  | embedU u => rfl
  | useq a b iha ihb => simp only [comRVecP, comRVec_useq, iha, ihb]
  | meas q a b iha ihb => simp only [comRVecP, comRVec_meas, iha, ihb]

/-- The `.componentwiseUpper` policy recovers the componentwise-upper fold. -/
theorem comRVecP_componentwiseUpper {dim : Nat} (C : BaseCom dim) :
    comRVecP .componentwiseUpper C = comRVecComponentwiseUpper C := by
  induction C with
  | cskip => rfl
  | embedU u => rfl
  | useq a b iha ihb =>
      simp only [comRVecP, comRVecComponentwiseUpper_useq, iha, ihb]
  | meas q a b iha ihb =>
      simp only [comRVecP, comRVecComponentwiseUpper_meas, iha, ihb]

/-! ## §2¾. FIX 5 — the companion support width. -/

/-- **The touched-wire span of a `BaseCom` density circuit** (FIX 5, companion): the
largest qubit index actually referenced, plus one.  `cskip` touches nothing (`0`);
`embedU` uses `supportWidthU`; `useq` takes the max; a `meas q` node references the
MEASURED wire `q`, so it contributes `q + 1` alongside the branch maxima.  (Earlier
this case DROPPED `q`, so a `Com.meas 999 …` looked support-safe — fixed.)  Kept OUT
of `RVec` so the ALLOCATED `ambientWidth` and the TOUCHED support are never conflated. -/
noncomputable def comSupportWidth {dim : Nat} : BaseCom dim → Nat
  | Com.cskip       => 0
  | Com.embedU u    => supportWidthU u
  | Com.useq a b    => Nat.max (comSupportWidth a) (comSupportWidth b)
  | Com.meas q a b  => Nat.max (q + 1) (Nat.max (comSupportWidth a) (comSupportWidth b))

@[simp] theorem comSupportWidth_cskip {dim : Nat} :
    comSupportWidth (Com.cskip : BaseCom dim) = 0 := rfl

@[simp] theorem comSupportWidth_embedU {dim : Nat} (u : BaseUCom dim) :
    comSupportWidth (Com.embedU u) = supportWidthU u := rfl

@[simp] theorem comSupportWidth_useq {dim : Nat} (a b : BaseCom dim) :
    comSupportWidth (Com.useq a b)
      = Nat.max (comSupportWidth a) (comSupportWidth b) := rfl

@[simp] theorem comSupportWidth_meas {dim : Nat} (q : Nat) (a b : BaseCom dim) :
    comSupportWidth (Com.meas q a b)
      = Nat.max (q + 1) (Nat.max (comSupportWidth a) (comSupportWidth b)) := rfl

/-- **A well-typed unitary's touched span is within the ambient register.**  Each
`app1 _ n` in a well-typed circuit has `n < dim`, so `supportWidthU = n + 1 ≤ dim`;
`app2`/`app3` likewise; `seq` by the max.  This is the HONEST bound: it genuinely
requires well-typedness (a raw `H 999 : BaseUCom 1` touches wire 999 while `dim = 1`). -/
theorem supportWidthU_le_dim_of_wellTyped {dim : Nat} {u : BaseUCom dim}
    (h : UCom.WellTyped dim u) : supportWidthU u ≤ dim := by
  induction h with
  | seq _ _ ih1 ih2 =>
      simp only [supportWidthU]; exact Nat.max_le.mpr ⟨ih1, ih2⟩
  | app1 hn =>
      simp only [supportWidthU]; omega
  | app2 hm hn _ =>
      simp only [supportWidthU]; exact Nat.max_le.mpr ⟨hm, hn⟩
  | app3 hm hn hp _ _ _ =>
      simp only [supportWidthU]; exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hm, hn⟩, hp⟩

/-- **Structural well-typedness of a `BaseCom` density circuit.**  `BaseCom` has no
built-in well-typedness relation, so we state it explicitly over the tree: every
`embedU` leaf's unitary is `UCom.WellTyped`, AND every `meas q` node measures a wire
`q < dim` that is genuinely inside the ambient register.  The `meas` conjunct
`q < dim` is load-bearing for the FIX-5 support bound: without it a node like
`Com.meas 999 cskip cskip : BaseCom 1` — which references wire 999 far outside the
1-wire ambient — would wrongly look support-safe.  (This predicate REPLACES the
earlier `AllEmbedWellTyped`, whose `meas` case dropped `q` entirely.) -/
def BaseComWellTyped {dim : Nat} : BaseCom dim → Prop
  | Com.cskip      => True
  | Com.embedU u   => UCom.WellTyped dim u
  | Com.useq a b   => BaseComWellTyped a ∧ BaseComWellTyped b
  | Com.meas q a b => q < dim ∧ BaseComWellTyped a ∧ BaseComWellTyped b

/-- **★ FIX 5 — the touched support is within the allocated ambient register.**  For
a `BaseCom` all of whose embedded unitaries are well-typed, the companion
`comSupportWidth` never exceeds the ambient `dim`.  The hypothesis is genuinely
needed: without it a leaf can reference a wire ≥ `dim` (see
`supportWidthU_le_dim_of_wellTyped`), so the bound is `_of_wellTyped`, not
unconditional. -/
theorem comSupportWidth_le_ambient_of_wellTyped {dim : Nat} (C : BaseCom dim)
    (h : BaseComWellTyped C) : comSupportWidth C ≤ dim := by
  induction C with
  | cskip => simp
  | embedU u => exact supportWidthU_le_dim_of_wellTyped h
  | useq a b iha ihb =>
      simp only [comSupportWidth_useq]
      exact Nat.max_le.mpr ⟨iha h.1, ihb h.2⟩
  | meas q a b iha ihb =>
      -- `h : q < dim ∧ BaseComWellTyped a ∧ BaseComWellTyped b`; the `q + 1 ≤ dim`
      -- summand now follows directly from the `q < dim` conjunct.
      simp only [comSupportWidth_meas]
      exact Nat.max_le.mpr ⟨h.1, Nat.max_le.mpr ⟨iha h.2.1, ihb h.2.2⟩⟩

/-! ## §3. Consolidation with the project-wide `HasResourceCount` interface. -/

/-- The density-circuit IR `BaseCom dim` exposes the vector's `cnot`/`gates`/`qubits`
through the uniform resource interface (static-sum policy).

**RAW vs PHYSICAL — read this before quoting the interface in a paper audit.**
`HasResourceCount` is a fixed project-wide typeclass, so this instance can only
surface the vector's structural coordinates.  Its `.gates` and `.cnot` are the
RAW STRUCTURAL counts: they include every `U_I` identity `app1` node that is
present in the IR but is NEVER emitted as a physical gate.  The
physically-emitted gate count — identities dropped — is NOT what the interface
returns; it is `comPhysicalGates C` (equivalently `(comRVec C).physical.gates`,
`= comRawGates C - (comRVec C).idc`).  Use `comRawGates`/`comPhysicalGates`
(below) whenever the raw-vs-physical distinction matters, so the interface's raw
`.gates` is never silently quoted as a physical cost. -/
noncomputable instance {dim : Nat} : HasResourceCount (BaseCom dim) where
  cnot   c := (comRVec c).cnot
  gates  c := (comRVec c).gates
  qubits _ := dim

/-! ### §3¼. Named RAW vs PHYSICAL gate accessors (interface honesty).

    The `HasResourceCount` instance's `.gates` is the RAW structural count
    (identities included).  These named accessors make the raw-vs-physical split
    explicit so a paper audit is never misled into reading the raw count as the
    physically-emitted gate inventory. -/

/-- **The RAW structural gate count** of a density circuit: every primitive gate
node, INCLUDING the `U_I` identities that are structurally present but never
physically emitted.  This is exactly what the `HasResourceCount` interface's
`.gates` returns. -/
noncomputable def comRawGates {dim : Nat} (C : BaseCom dim) : Nat := (comRVec C).gates

/-- **The PHYSICALLY-EMITTED gate count** of a density circuit: the raw count with
the identities dropped (`RVec.physical` zeroes `idc` and subtracts it off
`gates`).  This — not `comRawGates` / the interface's raw `.gates` — is the
gate inventory actually laid down by the compiled circuit. -/
noncomputable def comPhysicalGates {dim : Nat} (C : BaseCom dim) : Nat :=
  (comRVec C).physical.gates

/-- The physically-emitted gate count is the raw structural count minus the
identity count (`RVec.physical` subtracts `idc` off `gates`). -/
theorem comPhysicalGates_eq {dim : Nat} (C : BaseCom dim) :
    comPhysicalGates C = comRawGates C - (comRVec C).idc := rfl

/-- Interface cross-check: an embedded CNOT resolves to one CNOT through the
consolidated instance. -/
theorem hasResourceCount_cnot_embedU_CNOT {dim : Nat} (c t : Nat) :
    HasResourceCount.cnot (Com.embedU (BaseUCom.CNOT c t) : BaseCom dim) = 1 := rfl

/-! ## §3½. FIX 3 — the T field is exactly the standalone `comTGateCount` (no drift).

    `FormalRV.Resource.comTGateCount` (BaseComTCount.lean) is a standalone literal-T
    fold.  We fence it as the vector's `.t` coordinate so it cannot drift. -/

/-- **★ No T-count drift** (FIX 3).  The vector's `t` coordinate is EXACTLY the
standalone literal-T fold `comTGateCount`.  Hence `comTGateCount` is the legacy
`.t` projection of the consolidated vector, provably identical. -/
theorem comRVec_t_eq_comTGateCount {dim : Nat} (C : BaseCom dim) :
    (comRVec C).t = FormalRV.Resource.comTGateCount C := by
  induction C with
  | cskip => rfl
  | embedU u => rfl
  | useq a b iha ihb =>
      simp only [comRVec_useq, RVec.add_t, comTGateCount_useq, iha, ihb]
  | meas q a b iha ihb =>
      -- the `with … meas := …` update leaves `.t = (comRVec a + comRVec b).t`
      show (comRVec a + comRVec b).t = comTGateCount a + comTGateCount b
      simp only [RVec.add_t, iha, ihb]

/-! ## §4. The `Gate.toUCom` bridge INTO the vector (every metric, not just T). -/

/-- **★ The physical Toffoli's exact resource vector.**  `Gate.CCX` translates to
the 7-T H/T/CNOT decomposition `BaseUCom.CCX`, whose literal content is EXACTLY
7 T / 0 S / 2 H / 0 X / 0 idc / 6 CNOT / 9 one-qubit / 15 total gates. -/
theorem uRVec_toUCom_CCX (dim a b c : Nat) :
    uRVec (Gate.toUCom dim (Gate.CCX a b c))
      = { t := 7, s := 0, h := 2, x := 0, idc := 0, cnot := 6, oneQ := 9,
          gates := 15, meas := 0, ambientWidth := dim } := by
  rw [Gate.toUCom_CCX]
  unfold uRVec
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tGateCount_CCX a b c
  · simp [sCountU, BaseUCom.CCX, BaseUCom.H, BaseUCom.T, BaseUCom.TDAG, BaseUCom.CNOT,
      U_H_ne_U_S, U_H_ne_U_SDAG, U_T_ne_U_S, U_T_ne_U_SDAG, U_TDAG_ne_U_S, U_TDAG_ne_U_SDAG]
  · simp [hCountU, BaseUCom.CCX, BaseUCom.H, BaseUCom.T, BaseUCom.TDAG, BaseUCom.CNOT,
      U_T_ne_U_H, U_TDAG_ne_U_H]
  · simp [xCountU, BaseUCom.CCX, BaseUCom.H, BaseUCom.T, BaseUCom.TDAG, BaseUCom.CNOT,
      U_H_ne_U_X, U_T_ne_U_X, U_TDAG_ne_U_X]
  · simp [idCountU, BaseUCom.CCX, BaseUCom.H, BaseUCom.T, BaseUCom.TDAG, BaseUCom.CNOT,
      U_H_ne_U_I, U_T_ne_U_I, U_TDAG_ne_U_I]
  · simp [cnotCountU, BaseUCom.CCX, BaseUCom.H, BaseUCom.T, BaseUCom.TDAG, BaseUCom.CNOT]
  · simp [oneQCountU, BaseUCom.CCX, BaseUCom.H, BaseUCom.T, BaseUCom.TDAG, BaseUCom.CNOT]
  · simp [gateCountU, BaseUCom.CCX, BaseUCom.H, BaseUCom.T, BaseUCom.TDAG, BaseUCom.CNOT]
  · rfl
  · rfl

/-- **The Pauli-X gate's exact resource vector.** -/
theorem uRVec_toUCom_X (dim q : Nat) :
    uRVec (Gate.toUCom dim (Gate.X q))
      = { t := 0, s := 0, h := 0, x := 1, idc := 0, cnot := 0, oneQ := 1,
          gates := 1, meas := 0, ambientWidth := dim } := by
  rw [Gate.toUCom_X]
  unfold uRVec
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tGateCount, BaseUCom.X, U_X_ne_U_T, U_X_ne_U_TDAG]
  · exact sCountU_X (dim := dim) q
  · exact hCountU_X (dim := dim) q
  · exact xCountU_X (dim := dim) q
  · exact idCountU_X (dim := dim) q
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- **The abstract CNOT's resource vector.**  One CNOT, no T (full vector). -/
theorem uRVec_toUCom_CX (dim c t : Nat) :
    uRVec (Gate.toUCom dim (Gate.CX c t))
      = { t := 0, s := 0, h := 0, x := 0, idc := 0, cnot := 1, oneQ := 0,
          gates := 1, meas := 0, ambientWidth := dim } := by
  rw [Gate.toUCom_CX]; rfl

/-! ## §4½. ★ THE FULL `Gate.toUCom` RESOURCE-VECTOR BRIDGE (every field, arbitrary `g`).

    A single generic theorem giving EVERY field of `uRVec (Gate.toUCom dim g)` for an
    arbitrary reversible `Gate g`, as a closed Gate-level expression in the honest
    `Resource` counters `countToffoli / countX / countCNOT / countI`.  Each field
    accounts for the PHYSICAL Toffoli decomposition:

      • `Gate.CCX` ↦ `BaseUCom.CCX` = 7 T · 0 S · 2 H · 0 X · 0 idc · 6 CNOT · 9 oneQ · 15 gates
      • `Gate.X`   ↦ `BaseUCom.X`   = 1 X / 1 oneQ / 1 gate
      • `Gate.CX`  ↦ `BaseUCom.CNOT`= 1 CNOT / 1 gate
      • `Gate.I`   ↦ `BaseUCom.ID 0`= 1 idc / 1 oneQ / 1 gate (an `app1 U_I` node)
      • `Gate.seq` ↦ componentwise sum.

    Each per-field lemma unfolds to the shared `BaseUCom` counter and inducts on `g`,
    reusing the shared counter `_seq` laws + the `Gate.toUCom_*` simp lemmas. -/

/-- The `t` field: `7 · #Toffoli`. -/
theorem uRVec_toUCom_t (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).t = 7 * Resource.countToffoli g := by
  show tGateCount (Gate.toUCom dim g) = 7 * Resource.countToffoli g
  induction g with
  | I => simp [Gate.toUCom_I, BaseUCom.ID, tGateCount, U_I_ne_U_T, U_I_ne_U_TDAG,
      Resource.countToffoli]
  | X q => simp [Gate.toUCom_X, tGateCount, BaseUCom.X, U_X_ne_U_T, U_X_ne_U_TDAG,
      Resource.countToffoli]
  | CX c t => rfl
  | CCX a b c => rw [Gate.toUCom_CCX, tGateCount_CCX]; rfl
  | seq a b iha ihb =>
      simp only [Gate.toUCom_seq, tGateCount, Resource.countToffoli_seq, iha, ihb]; ring

/-- The `s` field: no Clifford-`S` in any translated gate. -/
theorem uRVec_toUCom_s (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).s = 0 := by
  show sCountU (Gate.toUCom dim g) = 0
  induction g with
  | I => simp [Gate.toUCom_I, BaseUCom.ID, sCountU, U_I_ne_U_S, U_I_ne_U_SDAG]
  | X q => simp [Gate.toUCom_X]
  | CX c t => rfl
  | CCX a b c =>
      have := uRVec_toUCom_CCX dim a b c
      exact congrArg RVec.s this
  | seq a b iha ihb => simp only [Gate.toUCom_seq, sCountU, iha, ihb]

/-- The `h` field: `2 · #Toffoli` (each physical Toffoli carries two Hadamards). -/
theorem uRVec_toUCom_h (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).h = 2 * Resource.countToffoli g := by
  show hCountU (Gate.toUCom dim g) = 2 * Resource.countToffoli g
  induction g with
  | I => simp [Gate.toUCom_I, BaseUCom.ID, hCountU, U_I_ne_U_H, Resource.countToffoli]
  | X q => simp [Gate.toUCom_X, Resource.countToffoli]
  | CX c t => rfl
  | CCX a b c =>
      have := uRVec_toUCom_CCX dim a b c
      have hh : hCountU (Gate.toUCom dim (Gate.CCX a b c)) = 2 := congrArg RVec.h this
      rw [hh]; rfl
  | seq a b iha ihb =>
      simp only [Gate.toUCom_seq, hCountU, Resource.countToffoli_seq, iha, ihb]; ring

/-- The `x` field: `#X`. -/
theorem uRVec_toUCom_x (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).x = Resource.countX g := by
  show xCountU (Gate.toUCom dim g) = Resource.countX g
  induction g with
  | I => simp [Gate.toUCom_I, BaseUCom.ID, xCountU, U_I_ne_U_X, Resource.countX]
  | X q => simp [Gate.toUCom_X, Resource.countX]
  | CX c t => rfl
  | CCX a b c =>
      have := uRVec_toUCom_CCX dim a b c
      exact congrArg RVec.x this
  | seq a b iha ihb =>
      simp only [Gate.toUCom_seq, xCountU, Resource.countX_seq, iha, ihb]

/-- The `idc` field: `#I` (each `Gate.I` translates to one `app1 U_I` node). -/
theorem uRVec_toUCom_idc (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).idc = Resource.countI g := by
  show idCountU (Gate.toUCom dim g) = Resource.countI g
  induction g with
  | I => simp [Gate.toUCom_I, Resource.countI]
  | X q => simp [Gate.toUCom_X]
  | CX c t => rfl
  | CCX a b c =>
      have := uRVec_toUCom_CCX dim a b c
      exact congrArg RVec.idc this
  | seq a b iha ihb =>
      simp only [Gate.toUCom_seq, idCountU, Resource.countI_seq, iha, ihb]

/-- The `cnot` field: `6 · #Toffoli + #CX` (physical CNOTs — 6 per Toffoli plus the
abstract `Gate.CX`s). -/
theorem uRVec_toUCom_cnot (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).cnot
      = 6 * Resource.countToffoli g + Resource.countCNOT g := by
  show cnotCountU (Gate.toUCom dim g)
        = 6 * Resource.countToffoli g + Resource.countCNOT g
  induction g with
  | I => rfl
  | X q => rfl
  | CX c t => rfl
  | CCX a b c =>
      have := uRVec_toUCom_CCX dim a b c
      have hc : cnotCountU (Gate.toUCom dim (Gate.CCX a b c)) = 6 := congrArg RVec.cnot this
      rw [hc]; rfl
  | seq a b iha ihb =>
      simp only [Gate.toUCom_seq, cnotCountU, Resource.countToffoli_seq,
        Resource.countCNOT_seq, iha, ihb]; ring

/-- The `oneQ` field: `9 · #Toffoli + #X + #I` (all one-qubit gates: 9 per Toffoli,
plus each `Gate.X` and each `Gate.I`). -/
theorem uRVec_toUCom_oneQ (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).oneQ
      = 9 * Resource.countToffoli g + Resource.countX g + Resource.countI g := by
  show oneQCountU (Gate.toUCom dim g)
        = 9 * Resource.countToffoli g + Resource.countX g + Resource.countI g
  induction g with
  | I => rfl
  | X q => rfl
  | CX c t => rfl
  | CCX a b c =>
      have := uRVec_toUCom_CCX dim a b c
      have ho : oneQCountU (Gate.toUCom dim (Gate.CCX a b c)) = 9 := congrArg RVec.oneQ this
      rw [ho]; rfl
  | seq a b iha ihb =>
      simp only [Gate.toUCom_seq, oneQCountU, Resource.countToffoli_seq,
        Resource.countX_seq, Resource.countI_seq, iha, ihb]; ring

/-- The `gates` field: `15 · #Toffoli + #X + #I + #CX` (total primitive gates). -/
theorem uRVec_toUCom_gates (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).gates
      = 15 * Resource.countToffoli g + Resource.countX g + Resource.countI g
        + Resource.countCNOT g := by
  show gateCountU (Gate.toUCom dim g)
        = 15 * Resource.countToffoli g + Resource.countX g + Resource.countI g
          + Resource.countCNOT g
  induction g with
  | I => rfl
  | X q => rfl
  | CX c t => rfl
  | CCX a b c =>
      have := uRVec_toUCom_CCX dim a b c
      have hg : gateCountU (Gate.toUCom dim (Gate.CCX a b c)) = 15 := congrArg RVec.gates this
      rw [hg]; rfl
  | seq a b iha ihb =>
      simp only [Gate.toUCom_seq, gateCountU, Resource.countToffoli_seq,
        Resource.countX_seq, Resource.countI_seq, Resource.countCNOT_seq, iha, ihb]; ring

/-- The `meas` field: a bare unitary translation has no measurements. -/
theorem uRVec_toUCom_meas (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).meas = 0 := rfl

/-- The `ambientWidth` field: the ambient `dim`. -/
theorem uRVec_toUCom_ambientWidth (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).ambientWidth = dim := rfl

/-- **★ THE FULL BRIDGE.**  Every field of `uRVec (Gate.toUCom dim g)` for an
ARBITRARY reversible `Gate g`, as a closed Gate-level expression accounting for the
physical Toffoli decomposition.  Assembled from the ten per-field lemmas above via
`RVec.ext_iff'`. -/
theorem uRVec_toUCom (dim : Nat) (g : Gate) :
    uRVec (Gate.toUCom dim g)
      = { t     := 7 * Resource.countToffoli g,
          s     := 0,
          h     := 2 * Resource.countToffoli g,
          x     := Resource.countX g,
          idc   := Resource.countI g,
          cnot  := 6 * Resource.countToffoli g + Resource.countCNOT g,
          oneQ  := 9 * Resource.countToffoli g + Resource.countX g + Resource.countI g,
          gates := 15 * Resource.countToffoli g + Resource.countX g + Resource.countI g
                     + Resource.countCNOT g,
          meas  := 0,
          ambientWidth := dim } := by
  rw [RVec.ext_iff']
  exact ⟨uRVec_toUCom_t dim g, uRVec_toUCom_s dim g, uRVec_toUCom_h dim g,
    uRVec_toUCom_x dim g, uRVec_toUCom_idc dim g, uRVec_toUCom_cnot dim g,
    uRVec_toUCom_oneQ dim g, uRVec_toUCom_gates dim g, uRVec_toUCom_meas dim g,
    uRVec_toUCom_ambientWidth dim g⟩

/-! ### §4½ sanity checks — the full bridge specializes to the leaf partial bridges. -/

example (dim a b c : Nat) :
    uRVec (Gate.toUCom dim (Gate.CCX a b c))
      = { t := 7, s := 0, h := 2, x := 0, idc := 0, cnot := 6, oneQ := 9,
          gates := 15, meas := 0, ambientWidth := dim } := by
  rw [uRVec_toUCom]; rfl

example (dim : Nat) :
    uRVec (Gate.toUCom dim Gate.I)
      = { t := 0, s := 0, h := 0, x := 0, idc := 1, cnot := 0, oneQ := 1,
          gates := 1, meas := 0, ambientWidth := dim } := by
  rw [uRVec_toUCom]; rfl

/-! ## §5. Consolidation bridges tying the vector fields to the shared `Gate` counters.

    `Gate.toUCom` translates a reversible `Gate` to its physical `BaseUCom`.  The
    T field of the resulting vector agrees with `Resource.countT` on EVERY gate
    (both charge 7 per Toffoli).  The CNOT field does NOT agree with
    `Resource.countCNOT` — see §6. -/

/-- **T-field consolidation bridge.**  The vector's `t` field on a translated `Gate`
equals the reversible-IR `Resource.countT`. -/
theorem uRVec_toUCom_t_eq (dim : Nat) (g : Gate) :
    (uRVec (Gate.toUCom dim g)).t = Resource.countT g := by
  show tGateCount (Gate.toUCom dim g) = Resource.countT g
  rw [tGateCount_toUCom, countT_eq_tcount]

/-! ## §6. HONEST MISMATCH: the CNOT field vs `Resource.countCNOT`.

      • `Resource.countCNOT` counts abstract `Gate.CX` nodes ONLY; it returns `0` on
        `Gate.CCX` (a Toffoli is one abstract gate, not a CX).
      • `(uRVec (Gate.toUCom dim g)).cnot = cnotCountU (Gate.toUCom dim g)` counts the
        PHYSICAL CNOTs after decomposition; `Gate.CCX ↦ BaseUCom.CCX` contains 6.

    So on `Gate.CCX a b c`:  `(uRVec …).cnot = 6`  but  `Resource.countCNOT = 0`.
    They agree on I/X/CX (0/0/1) and diverge exactly at CCX (6 vs 0).  We therefore
    do NOT prove the (false) equality; we prove the two honest facts that pin the
    divergence, and record the exact witness. -/

/-- On the CX gate the physical CNOT field and the abstract `Resource.countCNOT`
DO agree (both `1`). -/
theorem uRVec_toUCom_cnot_eq_countCNOT_CX (dim c t : Nat) :
    (uRVec (Gate.toUCom dim (Gate.CX c t))).cnot = Resource.countCNOT (Gate.CX c t) := rfl

/-- **The exact divergence witness.**  On a Toffoli the physical CNOT field is `6`
while `Resource.countCNOT` is `0`. -/
theorem uRVec_toUCom_cnot_ne_countCNOT_CCX (dim a b c : Nat) :
    (uRVec (Gate.toUCom dim (Gate.CCX a b c))).cnot = 6
      ∧ Resource.countCNOT (Gate.CCX a b c) = 0
      ∧ (uRVec (Gate.toUCom dim (Gate.CCX a b c))).cnot
          ≠ Resource.countCNOT (Gate.CCX a b c) := by
  have hc : (uRVec (Gate.toUCom dim (Gate.CCX a b c))).cnot = 6 := by
    rw [uRVec_toUCom_CCX]
  have hz : Resource.countCNOT (Gate.CCX a b c) = 0 := rfl
  exact ⟨hc, hz, by rw [hc, hz]; decide⟩

/-! ## §8. The identity-erasing compiler pass `comEraseId`.

    `RVec.physical` (FIX 4) is, as a coordinate projection, only a *statement*
    that the identities are droppable; it does not exhibit the compiled circuit
    whose count it is.  This section closes that gap.  `comEraseId` is an honest
    compiler pass that STRUCTURALLY DELETES every `U_I` identity from a `BaseCom`
    density circuit, and we prove two theorems:

      • `comEraseId_c_eval_of_wellTyped` — it is SEMANTICS-PRESERVING: the compiled
        circuit's density-matrix superoperator `c_eval` is unchanged.  The
        hypothesis `BaseComWellTyped C` is genuine: dropping `app1 U_I q` is only
        sound when `q < dim` (else `uc_eval (ID q)` is a padded matrix that is NOT
        the identity — `uc_eval_ID_eq_one` needs `q < dim`).  Well-typedness of the
        embedded unitaries supplies exactly that.

      • `comRVec_comEraseId_eq_physical` — its resource vector is EXACTLY
        `(comRVec C).physical` (UNCONDITIONAL — a pure count identity).

    Together these upgrade `RVec.physical` from a bare projection into the genuine
    resource count of a real COMPILED circuit `comEraseId C` that is semantically
    equal to `C`.  So `comPhysicalGates C` is not just "raw minus idc"; it is the
    literal gate count of the identity-free compilation of `C`. -/

open Classical in
/-- **The identity-erasing pass on a `BaseUCom`.**  Returns `none` when the whole
sub-circuit is all-identity (semantically `1`), else `some u'` with every `U_I`
`app1` deleted.  `app2`/`app3` are kept verbatim (never identities in
`BaseUnitary`); a `seq` drops whichever side became `none` and keeps the other.

**EXECUTABILITY — this is a THEOREM-LEVEL / `noncomputable` pass, NOT runnable.**
The `app1` branch decides `u = U_I` via `open Classical`, and `BaseGate` equality
turns on the real-valued rotation angles of `U_I` (there is no `DecidableEq` on the
continuous gate representation), so this eraser exists only for reasoning about the
count/semantics identities below — it cannot be `#eval`'d or extracted.  A directly
EXECUTABLE eraser would require a decidable / tagged gate representation (e.g. a
`Bool`-valued `isIdentity` flag on each leaf) rather than deciding equality over ℝ;
we deliberately do NOT build one here.  The `noncomputable` keyword is load-bearing. -/
noncomputable def eraseIdU {dim : Nat} : BaseUCom dim → Option (BaseUCom dim)
  | UCom.app1 u q     => if u = U_I then none else some (UCom.app1 u q)
  | UCom.app2 u a b   => some (UCom.app2 u a b)
  | UCom.app3 u a b c => some (UCom.app3 u a b c)
  | UCom.seq a b      =>
      match eraseIdU a, eraseIdU b with
      | none,     none     => none
      | some a',  none     => some a'
      | none,     some b'  => some b'
      | some a',  some b'  => some (UCom.seq a' b')

/-- **The identity-erasing compiler pass on a `BaseCom`.**  Walks the density-circuit
tree; at an `embedU u` node it runs `eraseIdU` and replaces an all-identity unitary
by `cskip` (which has the same density action, `ρ ↦ ρ`).

**EXECUTABILITY — THEOREM-LEVEL / `noncomputable`, NOT runnable.**  Inherits the
non-executability of `eraseIdU`: it decides `u = U_I` over real rotation angles via
`Classical`, so it is a reasoning-only compilation pass witnessing the FIX-4
identity-drop count/semantics identities, NOT a circuit transform you can `#eval` or
extract.  A directly-executable version would need a decidable / tagged gate
representation; we do not build one.  The `noncomputable` keyword is load-bearing. -/
noncomputable def comEraseId {dim : Nat} : BaseCom dim → BaseCom dim
  | Com.cskip       => Com.cskip
  | Com.embedU u    => match eraseIdU u with
                       | none    => Com.cskip
                       | some u' => Com.embedU u'
  | Com.useq a b    => Com.useq (comEraseId a) (comEraseId b)
  | Com.meas n a b  => Com.meas n (comEraseId a) (comEraseId b)

/-! ### §8a. Semantic preservation of `eraseIdU` / `comEraseId`. -/

/-- **`eraseIdU` preserves `uc_eval`** (on a well-typed unitary).  A `none` result
means the erased sub-circuit was all-identity, whose semantics is `1`; a `some u'`
result carries the same matrix.  We fold both cases as: the `Option`'s "value" (with
`none ↦ 1`) equals `uc_eval u`.  The well-typedness hypothesis is exactly what
`uc_eval_ID_eq_one` needs to know an `app1 U_I q` node acts as the identity
(`q < dim`). -/
theorem eraseIdU_uc_eval_of_wellTyped {dim : Nat} {u : BaseUCom dim}
    (h : UCom.WellTyped dim u) :
    (match eraseIdU u with
      | none    => (1 : Square dim)
      | some u' => uc_eval u') = uc_eval u := by
  induction h with
  | app1 hn =>
      rename_i g n
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · subst hI
        rw [if_pos rfl]
        -- `uc_eval (app1 U_I n) = uc_eval (ID n) = 1` since `n < dim`.
        exact (uc_eval_ID_eq_one hn).symm
      · rw [if_neg hI]
  | app2 hm hn hmn =>
      simp only [eraseIdU]
  | app3 hm hn hp hmn hnp hmp =>
      simp only [eraseIdU]
  | seq ha hb iha ihb =>
      rename_i a b
      -- `iha : (match eraseIdU a …) = uc_eval a`, likewise `ihb`.  Split both
      -- erased branches; reduce each `Option` match in the IHs, then rewrite the
      -- two matrix factors (recall `uc_eval (seq x y) = uc_eval y * uc_eval x`).
      show (match eraseIdU (UCom.seq a b) with
              | none => (1 : Square dim)
              | some u' => uc_eval u') = uc_eval b * uc_eval a
      cases hea : eraseIdU a with
      | none =>
          rw [hea] at iha; simp only at iha
          cases heb : eraseIdU b with
          | none =>
              rw [heb] at ihb; simp only at ihb
              simp only [eraseIdU, hea, heb, ← iha, ← ihb, Matrix.one_mul]
          | some b' =>
              rw [heb] at ihb; simp only at ihb
              simp only [eraseIdU, hea, heb, ← iha, ← ihb, Matrix.mul_one]
      | some a' =>
          rw [hea] at iha; simp only at iha
          cases heb : eraseIdU b with
          | none =>
              rw [heb] at ihb; simp only at ihb
              simp only [eraseIdU, hea, heb, ← iha, ← ihb, Matrix.one_mul]
          | some b' =>
              rw [heb] at ihb; simp only at ihb
              simp only [eraseIdU, hea, heb, uc_eval, ← iha, ← ihb]

/-- **`comEraseId` preserves the density semantics** (on a `BaseCom` whose embedded
unitaries are all well-typed).  Structural induction: at an `embedU u` node the
`none` branch replaces `u` by `cskip` and is justified because `uc_eval u = 1`
(from `eraseIdU_uc_eval_of_wellTyped`), so `uc_eval u * ρ * (uc_eval u)ᴴ = ρ =
c_eval cskip ρ`; the `some u'` branch is justified because `uc_eval u' = uc_eval u`.
`useq`/`meas` propagate the two branch IHs. -/
theorem comEraseId_c_eval_of_wellTyped {dim : Nat} (C : BaseCom dim)
    (h : BaseComWellTyped C) (ρ : DensityMat dim) :
    c_eval (comEraseId C) ρ = c_eval C ρ := by
  induction C generalizing ρ with
  | cskip => rfl
  | embedU u =>
      -- `h : UCom.WellTyped dim u`; use the unitary-level preservation.
      have hpres := eraseIdU_uc_eval_of_wellTyped (u := u) h
      show c_eval (match eraseIdU u with
                    | none => Com.cskip
                    | some u' => Com.embedU u') ρ
            = uc_eval u * ρ * (uc_eval u).conjTranspose
      cases heu : eraseIdU u with
      | none =>
          rw [heu] at hpres; simp only at hpres
          -- hpres : 1 = uc_eval u
          show ρ = uc_eval u * ρ * (uc_eval u).conjTranspose
          rw [← hpres, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      | some u' =>
          rw [heu] at hpres; simp only at hpres
          -- hpres : uc_eval u' = uc_eval u
          show uc_eval u' * ρ * (uc_eval u').conjTranspose
                = uc_eval u * ρ * (uc_eval u).conjTranspose
          rw [hpres]
  | useq a b iha ihb =>
      show c_eval (comEraseId b) (c_eval (comEraseId a) ρ)
            = c_eval b (c_eval a ρ)
      rw [iha h.1, ihb h.2]
  | meas n a b iha ihb =>
      -- `h : n < dim ∧ BaseComWellTyped a ∧ BaseComWellTyped b`; `comEraseId`
      -- leaves the measured wire `n` untouched, so we only thread the two branch
      -- well-typedness hypotheses `h.2.1` / `h.2.2`.
      show c_eval (comEraseId a) _ + c_eval (comEraseId b) _
            = c_eval a _ + c_eval b _
      rw [iha h.2.1 _, ihb h.2.2 _]

/-! ### §8b. `eraseIdU`'s resource counts (the identities removed exactly).

    Each per-field lemma reads the erased `Option`'s field (`none ↦ 0`) against the
    original: `t/s/h/x/cnot` are UNCHANGED (an identity carries none of them),
    `oneQ` and `gates` each DROP by `idCountU u`, and the erased result's identity
    count is `0`.  All are pure structural inductions on `u`; the `seq` case splits
    on the four `Option` branches. -/

/-- `eraseIdU` never removes T gates. -/
theorem eraseIdU_t {dim : Nat} (u : BaseUCom dim) :
    (match eraseIdU u with | none => 0 | some u' => tGateCount u') = tGateCount u := by
  induction u with
  | app1 g q =>
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · subst hI; rw [if_pos rfl]; simp [tGateCount, U_I_ne_U_T, U_I_ne_U_TDAG]
      · rw [if_neg hI]
  | app2 g a b => simp only [eraseIdU]
  | app3 g a b c => simp only [eraseIdU]
  | seq a b iha ihb =>
      simp only [eraseIdU, tGateCount]
      cases hea : eraseIdU a with
      | none =>
          cases heb : eraseIdU b with
          | none => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
          | some b' => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
      | some a' =>
          cases heb : eraseIdU b with
          | none => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
          | some b' =>
              rw [hea] at iha; rw [heb] at ihb; simp only [tGateCount] at iha ihb ⊢
              rw [iha, ihb]

/-- `eraseIdU` never removes S/S† gates. -/
theorem eraseIdU_s {dim : Nat} (u : BaseUCom dim) :
    (match eraseIdU u with | none => 0 | some u' => sCountU u') = sCountU u := by
  induction u with
  | app1 g q =>
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · subst hI; rw [if_pos rfl]; simp [sCountU, U_I_ne_U_S, U_I_ne_U_SDAG]
      · rw [if_neg hI]
  | app2 g a b => simp only [eraseIdU]
  | app3 g a b c => simp only [eraseIdU]
  | seq a b iha ihb =>
      simp only [eraseIdU, sCountU]
      cases hea : eraseIdU a with
      | none =>
          cases heb : eraseIdU b with
          | none => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
          | some b' => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
      | some a' =>
          cases heb : eraseIdU b with
          | none => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
          | some b' =>
              rw [hea] at iha; rw [heb] at ihb; simp only [sCountU] at iha ihb ⊢
              rw [iha, ihb]

/-- `eraseIdU` never removes Hadamards. -/
theorem eraseIdU_h {dim : Nat} (u : BaseUCom dim) :
    (match eraseIdU u with | none => 0 | some u' => hCountU u') = hCountU u := by
  induction u with
  | app1 g q =>
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · subst hI; rw [if_pos rfl]; simp [hCountU, U_I_ne_U_H]
      · rw [if_neg hI]
  | app2 g a b => simp only [eraseIdU]
  | app3 g a b c => simp only [eraseIdU]
  | seq a b iha ihb =>
      simp only [eraseIdU, hCountU]
      cases hea : eraseIdU a with
      | none =>
          cases heb : eraseIdU b with
          | none => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
          | some b' => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
      | some a' =>
          cases heb : eraseIdU b with
          | none => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
          | some b' =>
              rw [hea] at iha; rw [heb] at ihb; simp only [hCountU] at iha ihb ⊢
              rw [iha, ihb]

/-- `eraseIdU` never removes Pauli-X gates. -/
theorem eraseIdU_x {dim : Nat} (u : BaseUCom dim) :
    (match eraseIdU u with | none => 0 | some u' => xCountU u') = xCountU u := by
  induction u with
  | app1 g q =>
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · subst hI; rw [if_pos rfl]; simp [xCountU, U_I_ne_U_X]
      · rw [if_neg hI]
  | app2 g a b => simp only [eraseIdU]
  | app3 g a b c => simp only [eraseIdU]
  | seq a b iha ihb =>
      simp only [eraseIdU, xCountU]
      cases hea : eraseIdU a with
      | none =>
          cases heb : eraseIdU b with
          | none => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
          | some b' => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
      | some a' =>
          cases heb : eraseIdU b with
          | none => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
          | some b' =>
              rw [hea] at iha; rw [heb] at ihb; simp only [xCountU] at iha ihb ⊢
              rw [iha, ihb]

/-- `eraseIdU` never removes CNOTs (`app2` is always kept). -/
theorem eraseIdU_cnot {dim : Nat} (u : BaseUCom dim) :
    (match eraseIdU u with | none => 0 | some u' => cnotCountU u') = cnotCountU u := by
  induction u with
  | app1 g q =>
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · subst hI; rw [if_pos rfl]; rfl
      · rw [if_neg hI]
  | app2 g a b => simp only [eraseIdU]
  | app3 g a b c => simp only [eraseIdU]
  | seq a b iha ihb =>
      simp only [eraseIdU, cnotCountU]
      cases hea : eraseIdU a with
      | none =>
          cases heb : eraseIdU b with
          | none => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
          | some b' => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
      | some a' =>
          cases heb : eraseIdU b with
          | none => rw [hea] at iha; rw [heb] at ihb; simp only at iha ihb ⊢; omega
          | some b' =>
              rw [hea] at iha; rw [heb] at ihb; simp only [cnotCountU] at iha ihb ⊢
              rw [iha, ihb]

/-- The erased result has NO identities left (`idCountU` of the erased result is 0). -/
theorem eraseIdU_idc {dim : Nat} (u : BaseUCom dim) :
    (match eraseIdU u with | none => 0 | some u' => idCountU u') = 0 := by
  induction u with
  | app1 g q =>
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · subst hI; rw [if_pos rfl]
      · rw [if_neg hI]; simp only; simp [idCountU, hI]
  | app2 g a b => simp only [eraseIdU]; rfl
  | app3 g a b c => simp only [eraseIdU]; rfl
  | seq a b iha ihb =>
      simp only [eraseIdU]
      cases hea : eraseIdU a with
      | none =>
          cases heb : eraseIdU b with
          | none => rfl
          | some b' =>
              rw [heb] at ihb; simp only at ihb ⊢; exact ihb
      | some a' =>
          cases heb : eraseIdU b with
          | none =>
              rw [hea] at iha; simp only at iha ⊢; exact iha
          | some b' =>
              rw [hea] at iha; rw [heb] at ihb
              simp only at iha ihb
              show idCountU (UCom.seq a' b') = 0
              simp only [idCountU]; omega

/-! ### §8b′. Monotonicity helpers: the identity count is bounded by `oneQ`/`gates`.

    Needed to justify the truncated-subtraction alignment in the `seq`/`useq`/`meas`
    folds (so `(x - i) + (y - j) = (x + y) - (i + j)` holds without underflow). -/

/-- Every identity is a 1-qubit gate, so `idCountU ≤ oneQCountU`. -/
theorem idCountU_le_oneQCountU {dim : Nat} (u : BaseUCom dim) :
    idCountU u ≤ oneQCountU u := by
  induction u with
  | seq a b iha ihb => simp only [idCountU, oneQCountU]; omega
  | app1 g q => simp only [idCountU, oneQCountU]; split <;> omega
  | app2 g a b => simp only [idCountU, oneQCountU]; omega
  | app3 g a b c => simp only [idCountU, oneQCountU]; omega

/-- Every identity is a primitive gate, so `idCountU ≤ gateCountU`. -/
theorem idCountU_le_gateCountU {dim : Nat} (u : BaseUCom dim) :
    idCountU u ≤ gateCountU u := by
  induction u with
  | seq a b iha ihb => simp only [idCountU, gateCountU]; omega
  | app1 g q => simp only [idCountU, gateCountU]; split <;> omega
  | app2 g a b => simp only [idCountU, gateCountU]; omega
  | app3 g a b c => simp only [idCountU, gateCountU]; omega

/-- The vector's `idc` never exceeds its `oneQ` (lift of `idCountU_le_oneQCountU`
across the `comRVec` fold; `meas`/`cskip` contribute `0` to both). -/
theorem idc_le_oneQ_comRVec {dim : Nat} (C : BaseCom dim) :
    (comRVec C).idc ≤ (comRVec C).oneQ := by
  induction C with
  | cskip => simp
  | embedU u => exact idCountU_le_oneQCountU u
  | useq a b iha ihb =>
      simp only [comRVec_useq, RVec.add_idc, RVec.add_oneQ]; omega
  | meas n a b iha ihb =>
      show (comRVec a + comRVec b).idc ≤ (comRVec a + comRVec b).oneQ
      simp only [RVec.add_idc, RVec.add_oneQ]; omega

/-- The vector's `idc` never exceeds its `gates` (lift of `idCountU_le_gateCountU`). -/
theorem idc_le_gates_comRVec {dim : Nat} (C : BaseCom dim) :
    (comRVec C).idc ≤ (comRVec C).gates := by
  induction C with
  | cskip => simp
  | embedU u => exact idCountU_le_gateCountU u
  | useq a b iha ihb =>
      simp only [comRVec_useq, RVec.add_idc, RVec.add_gates]; omega
  | meas n a b iha ihb =>
      show (comRVec a + comRVec b).idc ≤ (comRVec a + comRVec b).gates
      simp only [RVec.add_idc, RVec.add_gates]; omega

/-- **Truncated-subtraction distributes over two aligned differences.**  A pure
`Nat` identity, proved in a clean context (in the `eraseIdU` count folds omega
otherwise mis-atomizes the differences when the `Option`/circuit hypotheses are in
scope, so we discharge the arithmetic through this standalone helper). -/
theorem add_sub_add_of_le {oa ia ob ib : Nat} (h1 : ia ≤ oa) (h2 : ib ≤ ob) :
    (oa - ia) + (ob - ib) = (oa + ob) - (ia + ib) := by omega

/-- `eraseIdU` drops the 1-qubit total by exactly the identity count. -/
theorem eraseIdU_oneQ {dim : Nat} (u : BaseUCom dim) :
    (match eraseIdU u with | none => 0 | some u' => oneQCountU u')
      = oneQCountU u - idCountU u := by
  induction u with
  | app1 g q =>
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · subst hI; rw [if_pos rfl]; simp [oneQCountU, idCountU]
      · rw [if_neg hI]; simp only; simp [oneQCountU, idCountU, hI]
  | app2 g a b => simp only [eraseIdU]; rfl
  | app3 g a b c => simp only [eraseIdU]; rfl
  | seq a b iha ihb =>
      -- oneQCountU (seq) = oneQCountU a + oneQCountU b; identities in a ≤ oneQ a (wf).
      have hida := idCountU_le_oneQCountU a
      have hidb := idCountU_le_oneQCountU b
      simp only [eraseIdU, oneQCountU, idCountU]
      -- omega mis-atomizes the nested `Nat` truncated subtractions of the
      -- non-reducible counts, so we generalize each count to a plain nat variable.
      -- (`some u'` branches read `oneQCountU u'`; those are only present in the
      -- corresponding branch but the generalize is harmless when the term is absent.)
      cases hea : eraseIdU a with
      | none =>
          rw [hea] at iha
          cases heb : eraseIdU b with
          | none =>
              rw [heb] at ihb; simp only [oneQCountU] at iha ihb ⊢
              generalize oneQCountU a = oa at *; generalize oneQCountU b = ob at *
              generalize idCountU a = ia at *; generalize idCountU b = ib at *
              omega
          | some b' =>
              rw [heb] at ihb; simp only [oneQCountU] at iha ihb ⊢
              generalize oneQCountU b' = y at *
              generalize oneQCountU a = oa at *; generalize oneQCountU b = ob at *
              generalize idCountU a = ia at *; generalize idCountU b = ib at *
              omega
      | some a' =>
          rw [hea] at iha
          cases heb : eraseIdU b with
          | none =>
              rw [heb] at ihb; simp only [oneQCountU] at iha ihb ⊢
              generalize oneQCountU a' = x at *
              generalize oneQCountU a = oa at *; generalize oneQCountU b = ob at *
              generalize idCountU a = ia at *; generalize idCountU b = ib at *
              omega
          | some b' =>
              rw [heb] at ihb; simp only [oneQCountU] at iha ihb ⊢
              rw [iha, ihb, add_sub_add_of_le hida hidb]

/-- `eraseIdU` drops the total gate count by exactly the identity count. -/
theorem eraseIdU_gates {dim : Nat} (u : BaseUCom dim) :
    (match eraseIdU u with | none => 0 | some u' => gateCountU u')
      = gateCountU u - idCountU u := by
  induction u with
  | app1 g q =>
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · subst hI; rw [if_pos rfl]; simp [gateCountU, idCountU]
      · rw [if_neg hI]; simp only; simp [gateCountU, idCountU, hI]
  | app2 g a b => simp only [eraseIdU]; rfl
  | app3 g a b c => simp only [eraseIdU]; rfl
  | seq a b iha ihb =>
      have hida := idCountU_le_gateCountU a
      have hidb := idCountU_le_gateCountU b
      simp only [eraseIdU, gateCountU, idCountU]
      -- Same omega-atomization workaround as `eraseIdU_oneQ`: generalize each
      -- non-reducible count to a plain nat variable before omega.
      cases hea : eraseIdU a with
      | none =>
          rw [hea] at iha
          cases heb : eraseIdU b with
          | none =>
              rw [heb] at ihb; simp only [gateCountU] at iha ihb ⊢
              generalize gateCountU a = ga at *; generalize gateCountU b = gb at *
              generalize idCountU a = ia at *; generalize idCountU b = ib at *
              omega
          | some b' =>
              rw [heb] at ihb; simp only [gateCountU] at iha ihb ⊢
              generalize gateCountU b' = y at *
              generalize gateCountU a = ga at *; generalize gateCountU b = gb at *
              generalize idCountU a = ia at *; generalize idCountU b = ib at *
              omega
      | some a' =>
          rw [hea] at iha
          cases heb : eraseIdU b with
          | none =>
              rw [heb] at ihb; simp only [gateCountU] at iha ihb ⊢
              generalize gateCountU a' = x at *
              generalize gateCountU a = ga at *; generalize gateCountU b = gb at *
              generalize idCountU a = ia at *; generalize idCountU b = ib at *
              omega
          | some b' =>
              rw [heb] at ihb; simp only [gateCountU] at iha ihb ⊢
              rw [iha, ihb, add_sub_add_of_le hida hidb]

/-! ### §8c. `comRVec ∘ comEraseId = RVec.physical` (unconditional count identity). -/

/-- **★ The compiled circuit's resource vector IS `RVec.physical`.**  For every
`BaseCom` the identity-erased compilation has resource vector EXACTLY
`(comRVec C).physical`: `t/s/h/x/cnot/meas/ambientWidth` unchanged, `idc = 0`,
`oneQ` and `gates` each reduced by the identity count.  UNCONDITIONAL — a pure
structural count identity, needing no well-typedness (that hypothesis is only for
the SEMANTIC side, `comEraseId_c_eval_of_wellTyped`). -/
theorem comRVec_comEraseId_eq_physical {dim : Nat} (C : BaseCom dim) :
    comRVec (comEraseId C) = (comRVec C).physical := by
  induction C with
  | cskip =>
      -- comEraseId cskip = cskip; comRVec cskip is 0-vec with ambientWidth = dim,
      -- whose idc = 0, so physical is a no-op.
      apply (RVec.ext_iff' _ _).mpr
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩ <;> rfl
  | embedU u =>
      -- comRVec (comEraseId (embedU u)) = comRVec (match eraseIdU u …)
      -- and (comRVec (embedU u)).physical = (uRVec u).physical.
      show comRVec (match eraseIdU u with
                    | none => Com.cskip
                    | some u' => Com.embedU u') = (uRVec u).physical
      have ht := eraseIdU_t u
      have hs := eraseIdU_s u
      have hh := eraseIdU_h u
      have hx := eraseIdU_x u
      have hcn := eraseIdU_cnot u
      have hid := eraseIdU_idc u
      have hoq := eraseIdU_oneQ u
      have hg := eraseIdU_gates u
      apply (RVec.ext_iff' _ _).mpr
      cases heu : eraseIdU u with
      | none =>
          rw [heu] at ht hs hh hx hcn hid hoq hg
          simp only at ht hs hh hx hcn hid hoq hg
          -- ht : 0 = tGateCount u, … ; LHS = comRVec cskip (all-zero), RHS = (uRVec u).physical.
          -- Each field goal is `(comRVec cskip).field = (uRVec u).physical.field`.
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · show (0 : Nat) = tGateCount u; exact ht
          · show (0 : Nat) = sCountU u; exact hs
          · show (0 : Nat) = hCountU u; exact hh
          · show (0 : Nat) = xCountU u; exact hx
          · rfl
          · show (0 : Nat) = cnotCountU u; exact hcn
          · show (0 : Nat) = oneQCountU u - idCountU u; exact hoq
          · show (0 : Nat) = gateCountU u - idCountU u; exact hg
          · rfl
          · rfl
      | some u' =>
          rw [heu] at ht hs hh hx hcn hid hoq hg
          simp only at ht hs hh hx hcn hid hoq hg
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact ht
          · exact hs
          · exact hh
          · exact hx
          · show idCountU u' = 0; exact hid
          · exact hcn
          · show oneQCountU u' = oneQCountU u - idCountU u; exact hoq
          · show gateCountU u' = gateCountU u - idCountU u; exact hg
          · rfl
          · rfl
  | useq a b iha ihb =>
      -- comEraseId (useq a b) = useq (comEraseId a) (comEraseId b);
      -- comRVec of a useq is the sum; physical distributes over the sum here
      -- because idc(a+b) = idc a + idc b and the truncated subtractions align.
      show comRVec (comEraseId a) + comRVec (comEraseId b) = (comRVec a + comRVec b).physical
      rw [iha, ihb]
      -- goal: (comRVec a).physical + (comRVec b).physical = (comRVec a + comRVec b).physical
      have hwa := comRVec_wf a
      have hwb := comRVec_wf b
      -- idc ≤ oneQ and idc ≤ gates on each summand, so the subtractions add.
      have hga := idc_le_gates_comRVec a
      have hgb := idc_le_gates_comRVec b
      have hoa := idc_le_oneQ_comRVec a
      have hob := idc_le_oneQ_comRVec b
      apply (RVec.ext_iff' _ _).mpr
      refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, rfl, rfl⟩
      · -- idc: 0 + 0 = 0
        simp only [RVec.add_idc, RVec.physical_idc, Nat.add_zero]
      · -- oneQ: (aoneQ - aidc) + (boneQ - bidc) = (aoneQ + boneQ) - (aidc + bidc)
        simp only [RVec.add_oneQ, RVec.add_idc, RVec.physical_oneQ]
        exact add_sub_add_of_le hoa hob
      · -- gates: same alignment with the gate counts
        simp only [RVec.add_gates, RVec.add_idc, RVec.physical_gates]
        exact add_sub_add_of_le hga hgb
  | meas n a b iha ihb =>
      -- comEraseId (meas n a b) = meas n (comEraseId a) (comEraseId b);
      -- the meas node's `with … meas := …` update leaves t/s/h/x/idc/oneQ/gates =
      -- (a'+b').*, so the same additive-subtraction alignment applies, and the
      -- meas/ambientWidth coordinates match the physical projection (physical fixes
      -- meas and ambientWidth).
      show comRVec (Com.meas n (comEraseId a) (comEraseId b))
            = (comRVec (Com.meas n a b)).physical
      simp only [comRVec_meas, iha, ihb]
      have hga := idc_le_gates_comRVec a
      have hgb := idc_le_gates_comRVec b
      have hoa := idc_le_oneQ_comRVec a
      have hob := idc_le_oneQ_comRVec b
      apply (RVec.ext_iff' _ _).mpr
      refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_, rfl⟩
      · -- idc: (0 + 0) = physical-of-record idc = 0
        simp only [RVec.add_idc, RVec.physical_idc, Nat.add_zero]
      · -- oneQ: aligned truncated subtraction, RHS is physical-of-the-summed record
        show (comRVec a).physical.oneQ + (comRVec b).physical.oneQ
              = (comRVec a).oneQ + (comRVec b).oneQ - ((comRVec a).idc + (comRVec b).idc)
        simp only [RVec.physical_oneQ]
        exact add_sub_add_of_le hoa hob
      · -- gates: aligned truncated subtraction with the gate counts
        show (comRVec a).physical.gates + (comRVec b).physical.gates
              = (comRVec a).gates + (comRVec b).gates - ((comRVec a).idc + (comRVec b).idc)
        simp only [RVec.physical_gates]
        exact add_sub_add_of_le hga hgb
      · -- meas: physical fixes the measurement count; a.physical.meas = a.meas
        show 1 + (comRVec a).physical.meas + (comRVec b).physical.meas
              = 1 + (comRVec a).meas + (comRVec b).meas
        simp only [RVec.physical_meas]

/-- The compiled circuit's raw gate count equals the ORIGINAL's physically-emitted
gate count — the identity-erasing pass makes `RVec.physical`'s `.gates` a genuine
compiled count.  Corollary of `comRVec_comEraseId_eq_physical`. -/
theorem comRawGates_comEraseId {dim : Nat} (C : BaseCom dim) :
    comRawGates (comEraseId C) = comPhysicalGates C := by
  show (comRVec (comEraseId C)).gates = (comRVec C).physical.gates
  rw [comRVec_comEraseId_eq_physical]

/-! ### §8d. `comEraseId` as a well-typed, support-non-increasing compiler pass.

    `comEraseId` is now certified as a compiler pass that PRESERVES well-typedness
    (`baseComWellTyped_comEraseId`) and does not increase support
    (`comSupportWidth_comEraseId_le`), so the identity-erased compiled circuit is
    itself well-typed / runnable-shaped (the reviewer's round-4 task 1).  Together
    with the §8a semantic-preservation and §8c count identities, the erased circuit
    `comEraseId C` is a genuine well-typed circuit of no larger support that runs the
    same density superoperator as `C` on the physically-emitted gate inventory. -/

/-- **`eraseIdU` preserves well-typedness of the retained sub-circuit.**  Erasing
identities never makes a well-typed unitary ill-typed: a `none` result carries no
obligation (its "value" is the trivial `1`), and a `some u'` result is itself
`UCom.WellTyped`.  Proof by induction on the well-typedness derivation: `app1`
either erases (`none`) or keeps the same in-range wire; `app2`/`app3` keep the same
in-range distinct wires; `seq` retains each well-typed branch, and when both survive
`some (UCom.seq a' b')` is well-typed by `WellTyped.seq`. -/
theorem eraseIdU_wellTyped {dim : Nat} {u : BaseUCom dim}
    (h : UCom.WellTyped dim u) :
    (match eraseIdU u with
      | none    => True
      | some u' => UCom.WellTyped dim u') := by
  induction h with
  | app1 hn =>
      rename_i g n
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · rw [if_pos hI]; trivial
      · rw [if_neg hI]; exact UCom.WellTyped.app1 hn
  | app2 hm hn hmn =>
      simp only [eraseIdU]; exact UCom.WellTyped.app2 hm hn hmn
  | app3 hm hn hp hmn hnp hmp =>
      simp only [eraseIdU]; exact UCom.WellTyped.app3 hm hn hp hmn hnp hmp
  | seq ha hb iha ihb =>
      rename_i a b
      -- `iha`/`ihb` give well-typedness of each retained branch; combine per Option case.
      cases hea : eraseIdU a with
      | none =>
          rw [hea] at iha; simp only at iha
          cases heb : eraseIdU b with
          | none =>
              simp only [eraseIdU, hea, heb]
          | some b' =>
              rw [heb] at ihb; simp only at ihb
              simp only [eraseIdU, hea, heb]; exact ihb
      | some a' =>
          rw [hea] at iha; simp only at iha
          cases heb : eraseIdU b with
          | none =>
              simp only [eraseIdU, hea, heb]; exact iha
          | some b' =>
              rw [heb] at ihb; simp only at ihb
              simp only [eraseIdU, hea, heb]; exact UCom.WellTyped.seq iha ihb

/-- **★ `comEraseId` preserves structural well-typedness.**  Every embedded unitary
of the erased circuit is well-typed and every retained `meas` wire is still in range,
so `comEraseId C` is a genuine well-typed / runnable-shaped `BaseCom`.  Structural
induction on `C`: at an `embedU u` node the `none` branch becomes `cskip`
(`BaseComWellTyped cskip = True`) and the `some u'` branch is well-typed by
`eraseIdU_wellTyped`; `meas` keeps its (in-range, from `h.1`) wire and recurses on
both branches; `useq` recurses on both branches. -/
theorem baseComWellTyped_comEraseId {dim : Nat} (C : BaseCom dim)
    (h : BaseComWellTyped C) : BaseComWellTyped (comEraseId C) := by
  induction C with
  | cskip => trivial
  | embedU u =>
      -- `h : UCom.WellTyped dim u`; split the eraser result.
      have hwt := eraseIdU_wellTyped (u := u) h
      show BaseComWellTyped (match eraseIdU u with
                              | none => Com.cskip
                              | some u' => Com.embedU u')
      cases heu : eraseIdU u with
      | none => trivial
      | some u' =>
          rw [heu] at hwt; simp only at hwt
          -- `BaseComWellTyped (embedU u') = UCom.WellTyped dim u'`
          exact hwt
  | useq a b iha ihb =>
      -- `h : BaseComWellTyped a ∧ BaseComWellTyped b`
      exact ⟨iha h.1, ihb h.2⟩
  | meas q a b iha ihb =>
      -- `h : q < dim ∧ BaseComWellTyped a ∧ BaseComWellTyped b`; the wire `q` is
      -- kept by `comEraseId`, so `q < dim` transfers verbatim from `h.1`.
      exact ⟨h.1, iha h.2.1, ihb h.2.2⟩

/-- **`eraseIdU` does not increase the touched-wire span.**  Erasing gates can only
shrink the referenced span: a `none` result touches nothing (`0`); a `some u'`
result's `supportWidthU` is bounded by the original's.  Structural induction on `u`:
`app1` is either erased (`0 ≤ …`) or kept identically; `app2`/`app3` are kept
identically; `seq` combines the two branch bounds under `Nat.max` monotonicity. -/
theorem supportWidthU_eraseIdU_le {dim : Nat} (u : BaseUCom dim) :
    (match eraseIdU u with | none => 0 | some u' => supportWidthU u')
      ≤ supportWidthU u := by
  induction u with
  | app1 g q =>
      simp only [eraseIdU]
      by_cases hI : g = U_I
      · rw [if_pos hI]; exact Nat.zero_le _
      · rw [if_neg hI]
  | app2 g a b => simp only [eraseIdU]; exact le_refl _
  | app3 g a b c => simp only [eraseIdU]; exact le_refl _
  | seq a b iha ihb =>
      simp only [eraseIdU, supportWidthU]
      cases hea : eraseIdU a with
      | none =>
          rw [hea] at iha; simp only at iha
          cases heb : eraseIdU b with
          | none =>
              rw [heb] at ihb; simp only at ihb
              exact Nat.zero_le _
          | some b' =>
              rw [heb] at ihb; simp only at ihb
              exact le_trans ihb (Nat.le_max_right _ _)
      | some a' =>
          rw [hea] at iha; simp only at iha
          cases heb : eraseIdU b with
          | none =>
              rw [heb] at ihb; simp only at ihb
              exact le_trans iha (Nat.le_max_left _ _)
          | some b' =>
              rw [heb] at ihb; simp only at ihb
              simp only [supportWidthU]
              exact max_le_max iha ihb

/-- **★ `comEraseId` does not increase the touched support width.**  For every
`BaseCom` the identity-erased compilation touches no wider a wire span than the
original.  UNCONDITIONAL (a pure structural bound): `embedU` via
`supportWidthU_eraseIdU_le`; `useq`/`meas` via `Nat.max` monotonicity — the `meas`
node keeps its measured wire `q` on both sides, so the `q + 1` summand is unchanged
and the branch spans only shrink. -/
theorem comSupportWidth_comEraseId_le {dim : Nat} (C : BaseCom dim) :
    comSupportWidth (comEraseId C) ≤ comSupportWidth C := by
  induction C with
  | cskip =>
      show comSupportWidth (Com.cskip : BaseCom dim) ≤ comSupportWidth (Com.cskip : BaseCom dim)
      exact le_refl _
  | embedU u =>
      -- `comEraseId (embedU u)` is `cskip` (support 0) or `embedU u'`; bound both.
      have hle := supportWidthU_eraseIdU_le u
      show comSupportWidth (match eraseIdU u with
                              | none => Com.cskip
                              | some u' => Com.embedU u') ≤ supportWidthU u
      cases heu : eraseIdU u with
      | none =>
          rw [heu] at hle; simp only at hle
          -- `comSupportWidth cskip = 0 ≤ supportWidthU u`
          exact Nat.zero_le _
      | some u' =>
          rw [heu] at hle; simp only at hle
          -- `comSupportWidth (embedU u') = supportWidthU u' ≤ supportWidthU u`
          exact hle
  | useq a b iha ihb =>
      show comSupportWidth (Com.useq (comEraseId a) (comEraseId b))
            ≤ Nat.max (comSupportWidth a) (comSupportWidth b)
      simp only [comSupportWidth_useq]
      exact max_le_max iha ihb
  | meas q a b iha ihb =>
      -- the measured wire `q` is preserved by `comEraseId`, so `q + 1` matches on
      -- both sides; only the two branch spans (weakly) shrink.
      show comSupportWidth (Com.meas q (comEraseId a) (comEraseId b))
            ≤ Nat.max (q + 1) (Nat.max (comSupportWidth a) (comSupportWidth b))
      simp only [comSupportWidth_meas]
      exact max_le_max (le_refl _) (max_le_max iha ihb)

/-- **`comEraseId` keeps the touched support within the ambient register.**  A
corollary chaining `comSupportWidth_comEraseId_le` with the ambient bound
`comSupportWidth_le_ambient_of_wellTyped`: for a well-typed `C` the identity-erased
compilation still fits inside the allocated `dim` wires. -/
theorem comSupportWidth_comEraseId_le_ambient {dim : Nat} (C : BaseCom dim)
    (h : BaseComWellTyped C) : comSupportWidth (comEraseId C) ≤ dim :=
  le_trans (comSupportWidth_comEraseId_le C)
    (comSupportWidth_le_ambient_of_wellTyped C h)

/-! ## §9. Axiom-cleanliness.  The `#verify_clean` gates for these headlines live in
    `FormalRV/Resource.lean` (outside the R3-checked `Resource/` tree, so it may import the
    `Verifier`), keeping this counter file importing only Core/Resource IRs. -/

end FormalRV.Resource
