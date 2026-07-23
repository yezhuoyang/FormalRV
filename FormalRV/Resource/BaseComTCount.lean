/-
  FormalRV.Resource.BaseComTCount
  ───────────────────────────────
  The SHARED, generic, faithful LITERAL-T count over the density-circuit IR
  `BaseCom` (`cskip | useq | embedU (BaseUCom) | meas`).

  WHAT THIS IS.  `comTGateCount : BaseCom dim → Nat` is a pure structural tree-walk
  whose LEAF is `FormalRV.Framework.tGateCount` — the honest literal count of
  `U_T`/`U_TDAG` (`π/4` / `-π/4` `Rz`) nodes in a `BaseUCom` (Core/GidneyAND.lean).
  There is NO Toffoli model and NO `tcount / 7` heuristic: it counts the genuine
  `π/4` rotations that executing the density circuit contains.

  WHY IT SUPERSEDES `comToffoli`.  The prior `BaseCom` cost function
  `FormalRV.Shor.ComToffoliCount.comToffoli` counts `UCom.app3` (3-qubit primitive)
  nodes.  But the base gate set `BaseUnitary` has NO 3-qubit constructor
  (`R : BaseUnitary 1`, `CNOT : BaseUnitary 2`, `BaseUnitary 3` is UNINHABITED), and
  `Gate.toUCom` maps `Gate.CCX` to the 7-T H/T/CNOT decomposition `BaseUCom.CCX`
  (all `app1`/`app2`).  So `comToffoli` is IDENTICALLY `0` on every physical
  `BaseCom` — it is vacuous as a physical cost.  This file replaces it with a
  count that is NON-VACUOUS on the physical circuit: it charges every physical
  Toffoli at 7 T (`tGateCount_toUCom` + `tGateCount_CCX = 7`), witnessed by
  `comTGateCount_embedU_toUCom_CCX (…) = 7` (contrast the app3-count's `0`).

  FAITHFULNESS BRIDGE.  `tGateCount_toUCom (dim) (g) : tGateCount (Gate.toUCom dim g)
  = Gate.tcount g` — the `BaseUCom`-level literal-T count of any translated reversible
  `Gate` equals its `Gate.tcount` (0 for I/X/CX, 7 per CCX).  Lifted to `BaseCom` by
  `comTGateCount_embedU_toUCom`.

  HONEST SOUNDNESS BOUNDARY.
  (a) FAITHFUL-FOR-LITERAL-T ONLY.  The leaf `tGateCount` matches `U_T = R 0 0 (π/4)`
      / `U_TDAG = R 0 0 (-(π/4))` SYNTACTICALLY (via `BaseUnitary.R.injEq` on the
      angle).  A gadget that writes a `π/4` phase through a numerically-equal but
      non-syntactic angle (e.g. `R 0 0 (2*(π/8))`) would be UNDERCOUNTED here.  This
      is the count's soundness boundary; the physical circuits in this project build
      T-phases only through the literal `U_T`/`U_TDAG` constructors, so they are
      counted faithfully.
  (b) GENERIC / PAPER-AGNOSTIC.  Nothing here mentions any specific paper, stage, or
      Shor circuit.  Per the project's resource-infrastructure rule this SHARED
      counter belongs in the `Resource/` layer; paper-audit files only INSTANTIATE
      it on their named circuits (as `ComToffoliCount.lean` instantiates its count on
      the final physical Shor circuit).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by
  `#verify_clean` — axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Core.QuantumGate
import FormalRV.Core.Gate
import FormalRV.Core.GidneyAND
import FormalRV.Core.GateToUComDef
import FormalRV.Resource.UComCount

namespace FormalRV.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseUCom
open FormalRV.BQAlgo

/-! ## §1. `U_X` / `U_I` are syntactically distinct from `U_T` / `U_TDAG`.

    `tGateCount` on an `app1` node fires an `if u = U_T ∨ u = U_TDAG`.  `Gate.toUCom`
    sends `Gate.I → U_I` and `Gate.X → U_X`, so we need these four distinctness facts
    to discharge the `if_neg` in those cases.  Each is a single-angle contradiction on
    `BaseUnitary.R.injEq` (`U_X`: first angle `π ≠ 0`; `U_I`: third angle `0 ≠ ±π/4`),
    mirroring the private `U_H_ne_U_T` in `Core/GidneyAND.lean`. -/

theorem U_X_ne_U_T : (U_X : BaseUnitary 1) ≠ U_T := by
  rw [U_X, U_T]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_X_ne_U_TDAG : (U_X : BaseUnitary 1) ≠ U_TDAG := by
  rw [U_X, U_TDAG]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

theorem U_I_ne_U_T : (U_I : BaseUnitary 1) ≠ U_T := by
  rw [U_I, U_T]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.2.2]

theorem U_I_ne_U_TDAG : (U_I : BaseUnitary 1) ≠ U_TDAG := by
  rw [U_I, U_TDAG]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.2.2]

/-! ## §2. The `Gate.toUCom` faithfulness bridge (`BaseUCom` level).

    The literal-T count of a translated reversible `Gate` equals its `Gate.tcount`:
    0 for `I`/`X`/`CX`, 7 for each `CCX` (via `tGateCount_CCX`), summed over `seq`. -/

/-- **★ The `Gate.toUCom` literal-T identity.** `tGateCount (Gate.toUCom dim g) =
    Gate.tcount g`.  Every physical Toffoli is charged at 7 T (`Gate.CCX` translates to
    the 7-T H/T/CNOT decomposition `BaseUCom.CCX`), Cliffords/identity at 0. -/
theorem tGateCount_toUCom (dim : Nat) (g : Gate) :
    tGateCount (Gate.toUCom dim g) = Gate.tcount g := by
  induction g with
  | I =>
      show tGateCount (BaseUCom.ID 0 : BaseUCom dim) = 0
      simp only [BaseUCom.ID, tGateCount, U_I_ne_U_T, U_I_ne_U_TDAG, or_self, if_false]
  | X q =>
      show tGateCount (BaseUCom.X q : BaseUCom dim) = 0
      simp only [BaseUCom.X, tGateCount, U_X_ne_U_T, U_X_ne_U_TDAG, or_self, if_false]
  | CX c t => rfl
  | CCX a b c => exact tGateCount_CCX a b c
  | seq a b iha ihb =>
      rw [Gate.toUCom_seq]
      show tGateCount (Gate.toUCom dim a) + tGateCount (Gate.toUCom dim b)
             = Gate.tcount a + Gate.tcount b
      rw [iha, ihb]

/-! ## §3. `BaseCom` literal-T count.

    A structural tree-walk over the density-circuit IR; leaf = `tGateCount`.  A
    measurement NODE is Clifford+measurement (T-free); its two continuation branches
    ARE counted. -/

/-- **Literal-T count of a `BaseCom` density circuit**: `cskip → 0`,
    `embedU u → tGateCount u`, `useq a b → sum`, `meas _ a b → sum of branches`. -/
noncomputable def comTGateCount {dim : Nat} : BaseCom dim → Nat
  | Com.cskip        => 0
  | Com.embedU u     => tGateCount u
  | Com.useq a b     => comTGateCount a + comTGateCount b
  | Com.meas _ a b   => comTGateCount a + comTGateCount b

@[simp] theorem comTGateCount_cskip {dim : Nat} :
    comTGateCount (Com.cskip : BaseCom dim) = 0 := rfl

@[simp] theorem comTGateCount_embedU {dim : Nat} (u : BaseUCom dim) :
    comTGateCount (Com.embedU u) = tGateCount u := rfl

@[simp] theorem comTGateCount_useq {dim : Nat} (a b : BaseCom dim) :
    comTGateCount (Com.useq a b) = comTGateCount a + comTGateCount b := rfl

@[simp] theorem comTGateCount_meas {dim : Nat} (q : Nat) (a b : BaseCom dim) :
    comTGateCount (Com.meas q a b) = comTGateCount a + comTGateCount b := rfl

/-! ## §4. Faithfulness at the `BaseCom` level. -/

/-- The `Gate`-annotation bridge for the `embedU (Gate.toUCom …)` case:
    `comTGateCount (embedU (Gate.toUCom dim g)) = Gate.tcount g`. -/
theorem comTGateCount_embedU_toUCom (dim : Nat) (g : Gate) :
    comTGateCount (Com.embedU (Gate.toUCom dim g)) = Gate.tcount g := by
  rw [comTGateCount_embedU, tGateCount_toUCom]

/-- **★ THE NON-VACUOUS FAITHFULNESS WITNESS.** A single physical Toffoli embeds as a
    `BaseCom` with literal-T count `7` — in contrast to the vacuous app3-based
    `comToffoli`, which gives `0` for the very same circuit. -/
theorem comTGateCount_embedU_toUCom_CCX (dim a b c : Nat) :
    comTGateCount (Com.embedU (Gate.toUCom dim (Gate.CCX a b c))) = 7 := by
  rw [comTGateCount_embedU_toUCom]
  rfl

/-! ## §5. Generic fold laws (counter-agnostic, for instantiating on named ladders). -/

/-- Fold law with an explicit accumulator seed: `comTGateCount` of a left-fold of
    `useq` is `comTGateCount acc` plus the list-sum of the per-item counts. -/
theorem comTGateCount_foldl_useq_acc {dim : Nat} (stageAt : Nat → BaseCom dim)
    (L : List Nat) (acc : BaseCom dim) :
    comTGateCount (L.foldl (fun c j => Com.useq c (stageAt j)) acc)
      = comTGateCount acc + (L.map (fun j => comTGateCount (stageAt j))).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      simp only [comTGateCount_useq]
      omega

/-- `List.range`-map-sum equals `Finset.range` sum (a pure `Nat`/list lemma, so it is
    genuinely counter-agnostic; supplied here for local use). -/
theorem sum_map_range_eq_finset_sum (m : Nat) (f : Nat → Nat) :
    ((List.range m).map (fun j => f j)).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp

/-! ## §6. Axiom-cleanliness.  The `#verify_clean` gates for these headlines live in
    `FormalRV/Resource.lean` (outside the R3-checked `Resource/` tree, so it may import the
    `Verifier`), keeping this counter file importing only Core/Resource IRs. -/

end FormalRV.Resource
