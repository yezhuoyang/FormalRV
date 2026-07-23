/-
  FormalRV.Shor.Resource.PhysMulNDecomp — OPENING the physical window-fold multiplier
  `cGcMulNPhys` (the last STRUCTURAL layer before the measured-gadget core), reducing BOTH its
  `BaseComWellTyped` and its native `comRVec` to the PER-WINDOW measured core `mulNWindow`.
  ════════════════════════════════════════════════════════════════════════════════════════════

  WHERE THIS SITS.  `FormalRV.Shor.Resource.PhysBaseMulDecomp` reduced the whole base modular
  multiplier `cGcMulEncodeGateControlledLocalPhys` (encode-in ; in-place ; encode-out, in-place =
  pass1 ; swap ; pass2) to the TWO `cGcMulNPhys` window-fold PASSES as the single remaining
  obligation.  This file OPENS one such `cGcMulNPhys` pass — the window fold itself:

      cGcMulNPhys dim w n a N numWin S 0       = embedU (Gate.toUCom dim Gate.I)     -- base identity
      cGcMulNPhys dim w n a N numWin S (k+1)   = useq (cGcMulNPhys … k) (mulNWindow … k)

  so `cGcMulNPhys … k` is a `useq` fold over `k` windows on a base identity, each window the
  PER-WINDOW MEASURED CORE

      mulNWindow dim w n a N numWin S k
        = cGcStepPhysFlagOnly dim w (n+1) a N numWin k
            (measPhaseFnUncompute dim (flagComparePhaseU dim (n+2) (2^(n+2)−N) …) (adder_n_qubits (n+2)))

  (`cGcStepPhysFlagOnly` with the `flagComparePhaseU` comparator + `measPhaseFnUncompute` + the
  measured adder — i.e. the physical measured-gadget step).

  WHAT IS PROVED HERE.
    • `cGcMulNPhys_succ` — the window-fold splits off its last window (`rfl`).
    • `baseComWellTyped_cGcMulNPhys` — ★ WT REDUCTION.  Induction on the window count `k`: the fold's
      `BaseComWellTyped` ⇐ per-window well-typedness `∀ i < k, BaseComWellTyped (mulNWindow … i)`.  The
      `k = 0` base identity leaf `embedU (Gate.toUCom Gate.I)` is DISCHARGED from `0 < dim` (via
      `Gate.WellTyped_toUCom` on `Gate.WellTyped dim Gate.I = 0 < dim`).
    • `comRVec_cGcMulNPhys` — ★ RESOURCE FOLD (UNCONDITIONAL).  Induction on `k`: the fold's NATIVE
      `comRVec` `= uRVec (Gate.toUCom dim Gate.I) + ∑ i ∈ range k, comRVec (mulNWindow … i)` — the base
      identity leaf plus the per-window sum, purely via `comRVec_useq`/`Finset.sum_range_succ`.
    • per-field projections (`_t`/`_h`/`_cnot`/`_meas`) — each metric folds `= 0 + ∑ (window i).field`
      (the base identity leaf is T/H/CNOT/meas-free, so it contributes only to `idc`).

  COUNT DISCIPLINE (reviewer directive).  The physical count is the NATIVE `comRVec` — NOT
  `EGate.tcount`/`EGate.toffoli` (which charge the measured `EGate.mz` as cost-0 and OMIT the
  `flagComparePhaseU` comparator's genuine Toffoli content).  No `EGate` cost appears in this file.

  §5 (below) OPENS the per-window measured core `mulNWindow` ONE structural layer further into
  `lookup ; adder ; lookup` (`mulNWindow_eq`, `rfl` through `cGcStepPhysFlagOnly`/`Full`/`WithAdder`),
  reducing BOTH its `BaseComWellTyped` (`baseComWellTyped_mulNWindow`) and native `comRVec`
  (`comRVec_mulNWindow_decomp`, `= (lookup + adder) + lookup`) to the TWO deepest measured gadgets:
    • `mulNLookup` = `cGcStepLookupPhys`  — the Babbush unary-iteration QROM lookup (appears twice);
    • `mulNAdder`  = `cGidneyModAddRegMeasuredPhysWithResiduals` — the measured Gidney modular adder
      with residual clears (`measANDWordClearPhys` read-word clear + `measPhaseFnUncompute
      (flagComparePhaseU)` Cuccaro-comparator flag fixup).

  WHAT REMAINS — THE DEEPEST BOTTLENECK.  These TWO measured gadgets (`mulNLookup` / `mulNAdder`) are
  the IRREDUCIBLE bottleneck — the measured-adder `BaseCom` coherence channel is the known wall.
  Their per-gadget `BaseComWellTyped`/`comRVec` are NOT closed here; `cGcMulNPhys` now reduces to a
  PER-WINDOW obligation on `mulNWindow`, which in turn reduces to these two measured leaves — EXACTLY
  the way the QPE ladder reduces to a per-stage obligation.  Following the reviewer directive, NO
  closed integer resource formula is forced (the per-window / per-gadget `comRVec`s stay symbolic).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean` — axioms
  ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.Shor.GidneyControlledMulPhys
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Verifier

namespace FormalRV.Shor.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Resource
open FormalRV.Shor.GidneyControlledStep (cGcLocalCtrl)
open FormalRV.Shor.GidneyModAddRegPhys (cGcStepPhysFlagOnly)
open FormalRV.Shor.MeasuredPhaseFnUncompute (measPhaseFnUncompute)
open FormalRV.Shor.FlagComparePhase (flagComparePhaseU)
open FormalRV.Arithmetic.MeasuredAdder (srcA_idx)
open FormalRV.Shor.GidneyControlledMulPhys (cGcMulNPhys)
open FormalRV.Shor.GidneyControlledStepPhys (cGcStepLookupPhys cGcStepPhysWithAdder)
open FormalRV.Shor.GidneyModAddRegPhys (cGcStepPhysFull cGidneyModAddRegMeasuredPhysWithResiduals)
open FormalRV.Shor.MeasuredANDWordPhys (measANDWordClearPhys)

/-! ## §1. The per-window measured core `mulNWindow`.

    A local abbreviation for the window-`k` measured step of `cGcMulNPhys`: the FULLY CLOSED physical
    step `cGcStepPhysFlagOnly` with the flag channel filled by the comparator-phase fixup
    (`flagComparePhaseU` comparator + `measPhaseFnUncompute` on the measured adder register).  This is
    EXACTLY the second `useq` argument in the `k+1` branch of `cGcMulNPhys`. -/
noncomputable def mulNWindow (dim w n a N numWin S k : Nat) : BaseCom dim :=
  cGcStepPhysFlagOnly dim w (n + 1) a N numWin k
    (measPhaseFnUncompute dim
      (flagComparePhaseU dim (n + 2) (2 ^ (n + 2) - N) (cGcLocalCtrl w (n + 1) numWin)
        (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
      (adder_n_qubits (n + 2)))

/-- **The window fold splits off its last window.**  `cGcMulNPhys … (k+1)` is the `k`-window fold
    followed by the `k`-th per-window measured core `mulNWindow`.  Definitional (`rfl`). -/
theorem cGcMulNPhys_succ (dim w n a N numWin S k : Nat) :
    cGcMulNPhys dim w n a N numWin S (k + 1)
      = Com.useq (cGcMulNPhys dim w n a N numWin S k) (mulNWindow dim w n a N numWin S k) :=
  rfl

/-! ## §2. ★ WT REDUCTION — the window fold's well-typedness ⇐ per-window well-typedness.

    Induction on the window count `k`.  Base `k = 0`: the fold is the base identity leaf
    `embedU (Gate.toUCom Gate.I)`, well-typed from `0 < dim`.  Step `k+1`: the `useq` splits into the
    `k`-fold (IH, with `hwin` restricted to `< k`) and the window-`k` core (`hwin k`). -/

/-- **★ WT REDUCTION.**  The physical window-fold multiplier `cGcMulNPhys … k` is well-typed provided
    `0 < dim` AND every one of the first `k` per-window measured cores `mulNWindow … i` (`i < k`) is
    well-typed.  The `k = 0` base identity leaf is DISCHARGED from `0 < dim`; the per-window cores are
    the remaining obligation.  Induction on `k`. -/
theorem baseComWellTyped_cGcMulNPhys (dim w n a N numWin S : Nat) (hd : 0 < dim) (k : Nat)
    (hwin : ∀ i, i < k → BaseComWellTyped (mulNWindow dim w n a N numWin S i)) :
    BaseComWellTyped (cGcMulNPhys dim w n a N numWin S k) := by
  induction k with
  | zero =>
      -- `cGcMulNPhys … 0 = embedU (Gate.toUCom dim Gate.I)`;
      -- `BaseComWellTyped (embedU …) = UCom.WellTyped dim (Gate.toUCom dim Gate.I)`, from `0 < dim`.
      show BaseComWellTyped (Com.embedU (Gate.toUCom dim Gate.I))
      exact Gate.WellTyped_toUCom dim Gate.I hd
  | succ k ih =>
      rw [cGcMulNPhys_succ]
      refine ⟨ih (fun i hi => hwin i (by omega)), hwin k (by omega)⟩

/-! ## §3. ★ RESOURCE FOLD — the window fold's NATIVE `comRVec` = base identity + per-window sum.

    Induction on `k` (UNCONDITIONAL).  Base `k = 0`: `comRVec (embedU (Gate.toUCom Gate.I)) =
    uRVec (Gate.toUCom Gate.I)` and `∑ range 0 = 0`, so `= uRVec … + 0`.  Step `k+1`:
    `comRVec_useq` + IH + `Finset.sum_range_succ` + `add_assoc` (RVec is an `AddCommMonoid`). -/

/-- **★ RESOURCE FOLD (unconditional).**  The physical window-fold multiplier's NATIVE resource
    vector `comRVec (cGcMulNPhys … k)` is the base identity leaf `uRVec (Gate.toUCom dim Gate.I)`
    plus the sum over the first `k` per-window measured cores `∑ i ∈ range k, comRVec (mulNWindow … i)`.
    Pure `comRVec_useq`/`Finset.sum_range_succ` fold — NO well-typedness, NO `EGate.tcount`. -/
theorem comRVec_cGcMulNPhys (dim w n a N numWin S : Nat) (k : Nat) :
    comRVec (cGcMulNPhys dim w n a N numWin S k)
      = uRVec (Gate.toUCom dim Gate.I)
        + (∑ i ∈ Finset.range k, comRVec (mulNWindow dim w n a N numWin S i)) := by
  induction k with
  | zero =>
      -- base: fold is the identity leaf; sum over `range 0` is `0`
      show comRVec (Com.embedU (Gate.toUCom dim Gate.I)) = _
      rw [comRVec_embedU, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ k ih =>
      rw [cGcMulNPhys_succ, comRVec_useq, ih, Finset.sum_range_succ, add_assoc]

/-! ## §4. PER-FIELD PROJECTIONS — each metric folds `= 0 + ∑ (window i).field`.

    The base identity leaf `uRVec (Gate.toUCom dim Gate.I)` has `t = h = x = cnot = meas = 0`
    (only `idc = 1`), so on every physical metric EXCEPT `idc` the whole window-fold cost is EXACTLY
    the per-window sum.  Obtained by projecting `comRVec_cGcMulNPhys` and evaluating the leaf field
    to `0` via the `uRVec_toUCom` bridge (`countToffoli/countX Gate.I = 0`).

    `∑`-of-field ↔ field-of-`∑` commutes because `RVec.<field>` is additive
    (`(a+b).field = a.field + b.field`, an `AddMonoidHom` up to the field projection). -/

/-- The `.t`/`.h`/`.cnot`/`.meas` projection of a `range`-sum of `RVec`s commutes with the sum
    (each such field projection is additive and `(0 : RVec).field = 0`). -/
private theorem sum_range_field_t (k : Nat) (F : Nat → RVec) :
    (∑ i ∈ Finset.range k, F i).t = ∑ i ∈ Finset.range k, (F i).t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, RVec.add_t, ih]

private theorem sum_range_field_h (k : Nat) (F : Nat → RVec) :
    (∑ i ∈ Finset.range k, F i).h = ∑ i ∈ Finset.range k, (F i).h := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, RVec.add_h, ih]

private theorem sum_range_field_cnot (k : Nat) (F : Nat → RVec) :
    (∑ i ∈ Finset.range k, F i).cnot = ∑ i ∈ Finset.range k, (F i).cnot := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, RVec.add_cnot, ih]

private theorem sum_range_field_meas (k : Nat) (F : Nat → RVec) :
    (∑ i ∈ Finset.range k, F i).meas = ∑ i ∈ Finset.range k, (F i).meas := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, RVec.add_meas, ih]

/-- **★ `t` field.**  The base identity leaf is T-free, so the whole window-fold T-count is EXACTLY
    the per-window sum `0 + ∑ (window i).t`. -/
theorem comRVec_cGcMulNPhys_t (dim w n a N numWin S k : Nat) :
    (comRVec (cGcMulNPhys dim w n a N numWin S k)).t
      = 0 + ∑ i ∈ Finset.range k, (comRVec (mulNWindow dim w n a N numWin S i)).t := by
  rw [comRVec_cGcMulNPhys, RVec.add_t, uRVec_toUCom]
  simp only [Resource.countToffoli]
  rw [sum_range_field_t]

/-- **★ `h` field.**  The base identity leaf is H-free: `0 + ∑ (window i).h`. -/
theorem comRVec_cGcMulNPhys_h (dim w n a N numWin S k : Nat) :
    (comRVec (cGcMulNPhys dim w n a N numWin S k)).h
      = 0 + ∑ i ∈ Finset.range k, (comRVec (mulNWindow dim w n a N numWin S i)).h := by
  rw [comRVec_cGcMulNPhys, RVec.add_h, uRVec_toUCom]
  simp only [Resource.countToffoli]
  rw [sum_range_field_h]

/-- **★ `cnot` field.**  The base identity leaf is CNOT-free: `0 + ∑ (window i).cnot`. -/
theorem comRVec_cGcMulNPhys_cnot (dim w n a N numWin S k : Nat) :
    (comRVec (cGcMulNPhys dim w n a N numWin S k)).cnot
      = 0 + ∑ i ∈ Finset.range k, (comRVec (mulNWindow dim w n a N numWin S i)).cnot := by
  rw [comRVec_cGcMulNPhys, RVec.add_cnot, uRVec_toUCom]
  simp only [Resource.countToffoli, Resource.countCNOT]
  rw [sum_range_field_cnot]

/-- **★ `meas` field.**  The base identity leaf is a bare unitary (no measurement): the whole
    window-fold measurement inventory is EXACTLY the per-window sum `0 + ∑ (window i).meas`. -/
theorem comRVec_cGcMulNPhys_meas (dim w n a N numWin S k : Nat) :
    (comRVec (cGcMulNPhys dim w n a N numWin S k)).meas
      = 0 + ∑ i ∈ Finset.range k, (comRVec (mulNWindow dim w n a N numWin S i)).meas := by
  rw [comRVec_cGcMulNPhys, RVec.add_meas, uRVec_toUCom]
  rw [sum_range_field_meas]

/-! ### §4½. THE MISSING PROJECTIONS — completing the field-wise fold.

    §4 covered `_t/_h/_cnot/_meas` (all base-identity-leaf-free, so `= 0 + ∑`).  These
    complete the vector: `_s`/`_x` are also leaf-free (`= ∑`), while `_idc`/`_oneQ`/
    `_gates` carry the `+1` charged by the ONE base identity leaf `uRVec (Gate.toUCom
    dim Gate.I)` (`idc = oneQ = gates = 1` on `Gate.I`).  Together with §4, EVERY field
    of the window fold is now expressed as `<base-identity leaf> + ∑ windows (field)`,
    so the window fold is field-complete.

    The projection is pushed through the `∑` by the REUSABLE `RVec.sum_<field>` lemmas
    (`Resource/BaseComResourceVector.lean`), NOT a local one-off induction.

    HONEST NOTE on `_idc/_oneQ/_gates`.  The `+1` is the RAW structural count including
    the base identity leaf.  The identity is structurally present in the IR but is NEVER
    physically emitted; the compiled `comEraseId` pass would erase it (see
    `RVec.physical` / `comRVec_comEraseId_eq_physical`).  We state the raw count honestly. -/

/-- **★ `s` field.**  The base identity leaf is S-free (`Gate.I` carries no Clifford-S),
    so the whole window-fold S-count is EXACTLY the per-window sum `∑ (window i).s`. -/
theorem comRVec_cGcMulNPhys_s (dim w n a N numWin S k : Nat) :
    (comRVec (cGcMulNPhys dim w n a N numWin S k)).s
      = ∑ i ∈ Finset.range k, (comRVec (mulNWindow dim w n a N numWin S i)).s := by
  rw [comRVec_cGcMulNPhys, RVec.add_s, uRVec_toUCom, RVec.sum_s, Nat.zero_add]

/-- **★ `x` field.**  The base identity leaf is X-free (`countX Gate.I = 0`): the whole
    window-fold Pauli-X count is EXACTLY the per-window sum `∑ (window i).x`. -/
theorem comRVec_cGcMulNPhys_x (dim w n a N numWin S k : Nat) :
    (comRVec (cGcMulNPhys dim w n a N numWin S k)).x
      = ∑ i ∈ Finset.range k, (comRVec (mulNWindow dim w n a N numWin S i)).x := by
  rw [comRVec_cGcMulNPhys, RVec.add_x, uRVec_toUCom]
  simp only [Resource.countX]
  rw [RVec.sum_x, Nat.zero_add]

/-- **★ `idc` field.**  The base identity leaf IS the one identity (`countI Gate.I = 1`),
    so the RAW identity count is `1 + ∑ (window i).idc`.  (This `+1` is the structurally
    present base identity, erased by the physical projection `comEraseId`.) -/
theorem comRVec_cGcMulNPhys_idc (dim w n a N numWin S k : Nat) :
    (comRVec (cGcMulNPhys dim w n a N numWin S k)).idc
      = 1 + ∑ i ∈ Finset.range k, (comRVec (mulNWindow dim w n a N numWin S i)).idc := by
  rw [comRVec_cGcMulNPhys, RVec.add_idc, uRVec_toUCom]
  simp only [Resource.countI]
  rw [RVec.sum_idc]

/-- **★ `oneQ` field.**  The base identity leaf contributes one one-qubit gate
    (`oneQ Gate.I = 9·0 + 0 + 1 = 1`), so the RAW one-qubit total is `1 + ∑ (window i).oneQ`.
    (The `+1` is the base identity `app1 U_I` node, erased by the physical projection.) -/
theorem comRVec_cGcMulNPhys_oneQ (dim w n a N numWin S k : Nat) :
    (comRVec (cGcMulNPhys dim w n a N numWin S k)).oneQ
      = 1 + ∑ i ∈ Finset.range k, (comRVec (mulNWindow dim w n a N numWin S i)).oneQ := by
  rw [comRVec_cGcMulNPhys, RVec.add_oneQ, uRVec_toUCom]
  simp only [Resource.countToffoli, Resource.countX, Resource.countI]
  rw [RVec.sum_oneQ]

/-- **★ `gates` field.**  The base identity leaf is one primitive gate
    (`gates Gate.I = 15·0 + 0 + 1 + 0 = 1`), so the RAW total gate count is
    `1 + ∑ (window i).gates`.  (The `+1` is the base identity node, erased by the
    physical projection.) -/
theorem comRVec_cGcMulNPhys_gates (dim w n a N numWin S k : Nat) :
    (comRVec (cGcMulNPhys dim w n a N numWin S k)).gates
      = 1 + ∑ i ∈ Finset.range k, (comRVec (mulNWindow dim w n a N numWin S i)).gates := by
  rw [comRVec_cGcMulNPhys, RVec.add_gates, uRVec_toUCom]
  simp only [Resource.countToffoli, Resource.countX, Resource.countI, Resource.countCNOT]
  rw [RVec.sum_gates]

/-! ## §5. ★ OPENING the per-window measured core `mulNWindow` into `lookup ; adder ; lookup`.

    This OPENS `mulNWindow` — the single deepest object at which the compiled Cain/Xu Shor capstone
    (well-typedness) and the resource vector now bottom out — one structural layer further, reducing
    its `BaseComWellTyped` and native `comRVec` to the TWO deepest measured gadgets:

      • `mulNLookup` = `cGcStepLookupPhys` — the Babbush unary-iteration QROM lookup (measured
        AND-uncomputes `measANDUncompute`).  Appears TWICE (Bennett read/unread pair).
      • `mulNAdder` = `cGidneyModAddRegMeasuredPhysWithResiduals` — the measured Gidney modular
        adder with residual clears: the `measANDWordClearPhys` read-word clear (class (b)) plus the
        `measPhaseFnUncompute (flagComparePhaseU …)` Cuccaro-comparator flag fixup (class (d)).

    The unfold chain `cGcStepPhysFlagOnly → …Full → …WithAdder` is purely definitional (`rfl`):

      cGcStepPhysFlagOnly dim w bits a N numWin j F
        = cGcStepPhysFull   dim w bits a N numWin j (measANDWordClearPhys …) F
        = cGcStepPhysWithAdder dim w bits a N numWin j
            (cGidneyModAddRegMeasuredPhysWithResiduals dim bits N (cGcLocalCtrl w bits numWin)
              (measANDWordClearPhys …) F)
        = useq (useq (cGcStepLookupPhys …) ADDER) (cGcStepLookupPhys …)

    with `bits = n + 1`, `j = k`, and `F` the `measPhaseFnUncompute (flagComparePhaseU …)` flag fixup.

    THESE TWO MEASURED GADGETS ARE THE IRREDUCIBLE BOTTLENECK.  The measured-adder `BaseCom`
    coherence channel is the known wall; their per-gadget `BaseComWellTyped`/`comRVec` are NOT closed
    here.  (`comRVec_measANDUncompute` — `t = 0`, Clifford — already exists in `PhysLeafCounts.lean`
    for the lookup's AND-uncompute leaves; the comparator `flagComparePhaseU` = marshal(Toffoli) ; CZ ;
    reverse-marshal carries genuine Toffolis and is NOT zeroed.) -/

/-- The window-`k` **Babbush lookup** leaf of `mulNWindow` — the phase-perfect unary-iteration QROM
    lookup `cGcStepLookupPhys` at the step layout.  It appears TWICE inside `mulNWindow` (the
    Bennett read/unread pair). -/
noncomputable def mulNLookup (dim w n a N numWin k : Nat) : BaseCom dim :=
  cGcStepLookupPhys dim w (n + 1) a N numWin k

/-- The window-`k` **measured Gidney modular adder** leaf of `mulNWindow` — the concrete
    `cGidneyModAddRegMeasuredPhysWithResiduals` at the step layout (control = `cGcLocalCtrl`,
    modulus `N`), with BOTH residual channels filled: the read-word clear
    (`measANDWordClearPhys …`, class (b)) and the comparator-phase flag fixup
    (`measPhaseFnUncompute (flagComparePhaseU …)`, class (d)). -/
noncomputable def mulNAdder (dim w n N numWin S k : Nat) : BaseCom dim :=
  cGidneyModAddRegMeasuredPhysWithResiduals dim (n + 1) N (cGcLocalCtrl w (n + 1) numWin)
    (measANDWordClearPhys dim (cGcLocalCtrl w (n + 1) numWin)
      (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) read_idx (n + 1 + 1))
    (measPhaseFnUncompute dim
      (flagComparePhaseU dim (n + 2) (2 ^ (n + 2) - N) (cGcLocalCtrl w (n + 1) numWin)
        (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) target_idx S)
      (adder_n_qubits (n + 2)))

/-- **★ UNFOLD.**  The per-window measured core `mulNWindow` OPENS into `lookup ; adder ; lookup`:
    the Bennett read/unread lookup pair (`mulNLookup`, appearing twice) framing the measured Gidney
    modular adder (`mulNAdder`).  Purely definitional through `cGcStepPhysFlagOnly`/`Full`/`WithAdder`
    (`rfl`). -/
theorem mulNWindow_eq (dim w n a N numWin S k : Nat) :
    mulNWindow dim w n a N numWin S k
      = Com.useq (Com.useq (mulNLookup dim w n a N numWin k) (mulNAdder dim w n N numWin S k))
          (mulNLookup dim w n a N numWin k) := by
  unfold mulNWindow mulNLookup mulNAdder cGcStepPhysFlagOnly cGcStepPhysFull cGcStepPhysWithAdder
  rfl

/-- **★ WT REDUCTION.**  The per-window measured core `mulNWindow` is well-typed provided BOTH deepest
    measured leaves are — the Babbush lookup `mulNLookup` and the measured adder `mulNAdder`.  The
    lookup contributes TWICE (`⟨⟨hlookup, hadder⟩, hlookup⟩`).  These two per-gadget obligations are
    the remaining irreducible bottleneck. -/
theorem baseComWellTyped_mulNWindow (dim w n a N numWin S k : Nat)
    (hlookup : BaseComWellTyped (mulNLookup dim w n a N numWin k))
    (hadder : BaseComWellTyped (mulNAdder dim w n N numWin S k)) :
    BaseComWellTyped (mulNWindow dim w n a N numWin S k) := by
  rw [mulNWindow_eq]
  exact ⟨⟨hlookup, hadder⟩, hlookup⟩

/-- **★ RESOURCE DECOMPOSITION (unconditional, native `comRVec`).**  The per-window measured core's
    native resource vector is the sum of its three structural leaves — the Babbush lookup TWICE plus
    the measured Gidney adder once.  Pure `comRVec_useq` fold; NO well-typedness, NO `EGate.tcount`. -/
theorem comRVec_mulNWindow_decomp (dim w n a N numWin S k : Nat) :
    comRVec (mulNWindow dim w n a N numWin S k)
      = (comRVec (mulNLookup dim w n a N numWin k) + comRVec (mulNAdder dim w n N numWin S k))
        + comRVec (mulNLookup dim w n a N numWin k) := by
  rw [mulNWindow_eq]
  simp only [comRVec_useq]

/-- **★ `t` field of the per-window decomposition.**  The window's native T-count is `2 · (lookup).t
    + (adder).t` (the Babbush lookup fires twice).  A direct projection of
    `comRVec_mulNWindow_decomp` via `RVec.add_t`. -/
theorem comRVec_mulNWindow_decomp_t (dim w n a N numWin S k : Nat) :
    (comRVec (mulNWindow dim w n a N numWin S k)).t
      = 2 * (comRVec (mulNLookup dim w n a N numWin k)).t
        + (comRVec (mulNAdder dim w n N numWin S k)).t := by
  rw [comRVec_mulNWindow_decomp, RVec.add_t, RVec.add_t]; ring

/-- **★ `meas` field of the per-window decomposition.**  The window's native measurement inventory is
    `2 · (lookup).meas + (adder).meas` — the two measured Babbush lookups plus the measured adder's
    residual channels.  A direct projection via `RVec.add_meas`. -/
theorem comRVec_mulNWindow_decomp_meas (dim w n a N numWin S k : Nat) :
    (comRVec (mulNWindow dim w n a N numWin S k)).meas
      = 2 * (comRVec (mulNLookup dim w n a N numWin k)).meas
        + (comRVec (mulNAdder dim w n N numWin S k)).meas := by
  rw [comRVec_mulNWindow_decomp, RVec.add_meas, RVec.add_meas]; ring

/-- **★ `h` field of the per-window decomposition.**  `2 · (lookup).h + (adder).h` — the Babbush
    lookup fires twice.  Direct projection of `comRVec_mulNWindow_decomp` via `RVec.add_h`. -/
theorem comRVec_mulNWindow_decomp_h (dim w n a N numWin S k : Nat) :
    (comRVec (mulNWindow dim w n a N numWin S k)).h
      = 2 * (comRVec (mulNLookup dim w n a N numWin k)).h
        + (comRVec (mulNAdder dim w n N numWin S k)).h := by
  rw [comRVec_mulNWindow_decomp, RVec.add_h, RVec.add_h]; ring

/-- **★ `x` field of the per-window decomposition.**  `2 · (lookup).x + (adder).x`.  Direct
    projection of `comRVec_mulNWindow_decomp` via `RVec.add_x`. -/
theorem comRVec_mulNWindow_decomp_x (dim w n a N numWin S k : Nat) :
    (comRVec (mulNWindow dim w n a N numWin S k)).x
      = 2 * (comRVec (mulNLookup dim w n a N numWin k)).x
        + (comRVec (mulNAdder dim w n N numWin S k)).x := by
  rw [comRVec_mulNWindow_decomp, RVec.add_x, RVec.add_x]; ring

/-- **★ `s` field of the per-window decomposition.**  `2 · (lookup).s + (adder).s`.  Direct
    projection of `comRVec_mulNWindow_decomp` via `RVec.add_s`. -/
theorem comRVec_mulNWindow_decomp_s (dim w n a N numWin S k : Nat) :
    (comRVec (mulNWindow dim w n a N numWin S k)).s
      = 2 * (comRVec (mulNLookup dim w n a N numWin k)).s
        + (comRVec (mulNAdder dim w n N numWin S k)).s := by
  rw [comRVec_mulNWindow_decomp, RVec.add_s, RVec.add_s]; ring

/-- **★ `cnot` field of the per-window decomposition.**  `2 · (lookup).cnot + (adder).cnot`.  Direct
    projection of `comRVec_mulNWindow_decomp` via `RVec.add_cnot`. -/
theorem comRVec_mulNWindow_decomp_cnot (dim w n a N numWin S k : Nat) :
    (comRVec (mulNWindow dim w n a N numWin S k)).cnot
      = 2 * (comRVec (mulNLookup dim w n a N numWin k)).cnot
        + (comRVec (mulNAdder dim w n N numWin S k)).cnot := by
  rw [comRVec_mulNWindow_decomp, RVec.add_cnot, RVec.add_cnot]; ring

/-- **★ `idc` field of the per-window decomposition.**  `2 · (lookup).idc + (adder).idc`.  Direct
    projection of `comRVec_mulNWindow_decomp` via `RVec.add_idc`. -/
theorem comRVec_mulNWindow_decomp_idc (dim w n a N numWin S k : Nat) :
    (comRVec (mulNWindow dim w n a N numWin S k)).idc
      = 2 * (comRVec (mulNLookup dim w n a N numWin k)).idc
        + (comRVec (mulNAdder dim w n N numWin S k)).idc := by
  rw [comRVec_mulNWindow_decomp, RVec.add_idc, RVec.add_idc]; ring

/-- **★ `oneQ` field of the per-window decomposition.**  `2 · (lookup).oneQ + (adder).oneQ`.  Direct
    projection of `comRVec_mulNWindow_decomp` via `RVec.add_oneQ`. -/
theorem comRVec_mulNWindow_decomp_oneQ (dim w n a N numWin S k : Nat) :
    (comRVec (mulNWindow dim w n a N numWin S k)).oneQ
      = 2 * (comRVec (mulNLookup dim w n a N numWin k)).oneQ
        + (comRVec (mulNAdder dim w n N numWin S k)).oneQ := by
  rw [comRVec_mulNWindow_decomp, RVec.add_oneQ, RVec.add_oneQ]; ring

/-- **★ `gates` field of the per-window decomposition.**  `2 · (lookup).gates + (adder).gates`.
    Direct projection of `comRVec_mulNWindow_decomp` via `RVec.add_gates`. -/
theorem comRVec_mulNWindow_decomp_gates (dim w n a N numWin S k : Nat) :
    (comRVec (mulNWindow dim w n a N numWin S k)).gates
      = 2 * (comRVec (mulNLookup dim w n a N numWin k)).gates
        + (comRVec (mulNAdder dim w n N numWin S k)).gates := by
  rw [comRVec_mulNWindow_decomp, RVec.add_gates, RVec.add_gates]; ring

/-- **★ `ambientWidth` field of the per-window decomposition.**  UNLIKE the additive metrics, the
    ambient width is `Nat.max`-FOLDED across the three structural leaves (NOT `2·… + …`); the
    window's ambient width is the max of the lookup's (taken twice) and the adder's.  We state it
    honestly in `Nat.max` form — there is no `2·` factor here. -/
theorem comRVec_mulNWindow_decomp_ambientWidth (dim w n a N numWin S k : Nat) :
    (comRVec (mulNWindow dim w n a N numWin S k)).ambientWidth
      = Nat.max (Nat.max (comRVec (mulNLookup dim w n a N numWin k)).ambientWidth
            (comRVec (mulNAdder dim w n N numWin S k)).ambientWidth)
          (comRVec (mulNLookup dim w n a N numWin k)).ambientWidth := by
  rw [comRVec_mulNWindow_decomp, RVec.add_ambientWidth, RVec.add_ambientWidth]

end FormalRV.Shor.Resource

-- ✅ §1 the window-fold split (definitional):
#verify_clean FormalRV.Shor.Resource.cGcMulNPhys_succ
-- ✅ §2 ★ WT REDUCTION — the window fold's well-typedness ⇐ per-window measured-core well-typedness
--    (base identity leaf discharged from `0 < dim`):
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_cGcMulNPhys
-- ✅ §3 ★ RESOURCE FOLD — the window fold's NATIVE `comRVec` = base identity + per-window sum
--    (unconditional; NO `EGate.tcount`):
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulNPhys
-- ✅ §4 PER-FIELD PROJECTIONS — each physical metric folds `= 0 + ∑ (window i).field`:
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulNPhys_t
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulNPhys_h
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulNPhys_cnot
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulNPhys_meas
-- ✅ §4½ THE MISSING PROJECTIONS — every remaining field folds field-wise
--    (`_s`/`_x` leaf-free `= ∑`; `_idc`/`_oneQ`/`_gates` carry the base-identity `+1`):
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulNPhys_s
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulNPhys_x
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulNPhys_idc
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulNPhys_oneQ
#verify_clean FormalRV.Shor.Resource.comRVec_cGcMulNPhys_gates
-- ✅ §5 ★ OPENING `mulNWindow` into `lookup ; adder ; lookup` (the two deepest measured gadgets):
#verify_clean FormalRV.Shor.Resource.mulNWindow_eq
#verify_clean FormalRV.Shor.Resource.baseComWellTyped_mulNWindow
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_t
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_meas
-- ✅ §5 all remaining additive per-window field projections (`= 2·(lookup).F + (adder).F`):
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_h
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_x
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_s
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_cnot
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_idc
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_oneQ
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_gates
-- ✅ §5 the `ambientWidth` field (Nat.max-folded, NOT additive — stated honestly in `Nat.max` form):
#verify_clean FormalRV.Shor.Resource.comRVec_mulNWindow_decomp_ambientWidth
