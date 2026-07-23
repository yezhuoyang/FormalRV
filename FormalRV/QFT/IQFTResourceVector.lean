/-
  FormalRV.QFT.IQFTResourceVector — the CONSOLIDATED resource VECTOR (`RVec`) read
  off the honest inverse-QFT syntax tree, plus the Clifford Hadamard prefix.
  ════════════════════════════════════════════════════════════════════════════════

  WHAT THIS IS.  `FormalRV.QFT.IQFTCount` already proved the CLOSED-FORM independent
  counters on the actual inverse-QFT circuit `QFTinv n` (= `real_QFTinv_layer n`):

      oneQCountU (QFTinv n) = 3·(n(n−1)/2) + n + 2        (`oneQCountU_QFTinv`)
      cnotCountU (QFTinv n) = 3·⌊n/2⌋ + n·(n−1)            (`cnotCountU_QFTinv`)

  This file simply LIFTS those two closed counts into the shared multi-metric vector
  `FormalRV.Resource.RVec` via its leaf `uRVec` — no new counter is introduced.  The
  `.oneQ`, `.cnot`, `.gates` fields of `uRVec (QFTinv n)` are therefore honestly CLOSED
  (they are exactly the `IQFTCount` numbers), and the total `.gates` is their sum
  (`gateCountU_eq_oneQ_add_cnot`).

  THE ONE-QUBIT SPLIT — now CLOSED (§1.5).  `.oneQ` counts EVERY `app1` node lumped
    together.  For the inverse QFT that lump is `n` Hadamards PLUS the controlled-phase
    ladder's `Rz(±·)` rotations PLUS the two structural `SKIP`s (`ID 0 = R(0,0,0)`).  §1.5
    now SPLITS that lump into its named one-qubit sub-shapes, each a CLOSED `Nat` formula:

      • `.x = 0`   (`xCountU_QFTinv`)   — no Pauli-X anywhere (`U_Rz λ ≠ U_X` for all `λ`).
      • `.h = n`   (`hCountU_QFTinv`)   — exactly the `n` ladder-cap Hadamards.
      • `.s = 0`   (`sCountU_QFTinv`)   — no ladder rotation reaches the Clifford-S depth 0.
      • `.t = 3·(n−1)` (`tGateCount_QFTinv`) — the inverse QFT is genuinely NON-Clifford:
        each of the `n−1` non-trivial ladders carries ONE depth-1 controlled rotation whose
        THREE `Rz(±π/4)` half-angle nodes (`T†,T,T†`) are literal `U_T`/`U_TDAG` → `3` each.
      • `.idc = 2` (`idCountU_QFTinv`) — the two structural `SKIP`s (cascade tail + countdown
        tail), matching the `+2` in the `.oneQ` closed form.

    The residual `otherOneQ = .oneQ − (.t+.s+.h+.x+.idc) = 3·((n(n−1)/2) − (n−1))`
    (`otherOneQ_QFTinv`) is the HONESTLY-uncounted arbitrary-rotation content: exactly the
    depth-`≥ 2` ladder rotations `R_z(±π/2^{d+1})`, which are neither Clifford nor T and so
    stay symbolic (they are NOT named gates).  The headline `oneQ_split_QFTinv` states the
    exact decomposition `.oneQ = .t + .s + .h + .x + .idc + otherOneQ` with nothing dropped.

    The prior closed structural facts `.oneQ` (all one-qubit gates) and `.cnot` (all CNOTs),
    reused verbatim from `IQFTCount`, remain; the split refines `.oneQ` without changing it.

  THE CLIFFORD PREFIX `npar_H m` — FULLY CLOSED.  The QPE Hadamard column `npar_H m`
  is `m` Hadamards followed by ONE structural `SKIP` (`ID 0`, honestly one `app1`).  Its
  vector is EXACT and fully closed:  `m` Hadamards (`.h = m`), `0` T (`.t = 0`, Clifford),
  `0` X (`.x = 0`), `0` CNOT — with `.oneQ = .gates = m + 1` because the terminal `SKIP`
  is one honest `app1`/`app3`-free gate.  ⚠ The `+1` is the `SKIP` tail: we report it
  HONESTLY rather than dropping it (`oneQCountU_npar_H : … = m + 1`).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by
  `#verify_clean` — axioms ⊆ {propext, Classical.choice, Quot.sound}).
-/
import FormalRV.QFT.IQFTCount
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Verifier

namespace FormalRV.Resource

open FormalRV.Framework
open FormalRV.Framework.BaseUCom

/-! ## §1. The inverse-QFT vector — the CLOSED structural fields.

    Each field of `uRVec (QFTinv n)` unfolds to the correspondingly-named counter on
    `QFTinv n` (`uRVec.oneQ = oneQCountU`, `uRVec.cnot = cnotCountU`, `uRVec.gates =
    gateCountU`), so the closed `IQFTCount` numbers transfer verbatim. -/

/-- **★ IQFT vector CNOT field (CLOSED).**  `(uRVec (QFTinv n)).cnot = 3·⌊n/2⌋ + n·(n−1)`
    — the `.cnot` field is `cnotCountU`, whose value on `QFTinv n` is the closed
    `cnotCountU_QFTinv`. -/
theorem uRVec_QFTinv_cnot (dim n : Nat) :
    (uRVec (BaseUCom.QFTinv n : BaseUCom dim)).cnot = 3 * (n / 2) + n * (n - 1) :=
  cnotCountU_QFTinv n

/-- **★ IQFT vector one-qubit field (CLOSED).**  `(uRVec (QFTinv n)).oneQ =
    3·(n(n−1)/2) + n + 2` — the `.oneQ` field is `oneQCountU`, closed by
    `oneQCountU_QFTinv`.  This lump SUBSUMES the `n` Hadamards, the arbitrary-`Rz`
    controlled-phase rotations (incl. the literal `U_T`/`U_TDAG`), and the 2 `SKIP`s;
    that split is a documented finer refinement, NOT done here. -/
theorem uRVec_QFTinv_oneQ (dim n : Nat) :
    (uRVec (BaseUCom.QFTinv n : BaseUCom dim)).oneQ = 3 * (n * (n - 1) / 2) + n + 2 :=
  oneQCountU_QFTinv n

/-- **IQFT vector total-gate field (CLOSED).**  `(uRVec (QFTinv n)).gates =
    (3·(n(n−1)/2) + n + 2) + (3·⌊n/2⌋ + n·(n−1))` — one-qubit gates plus CNOTs, via
    `gateCountU_eq_oneQ_add_cnot`. -/
theorem uRVec_QFTinv_gates (dim n : Nat) :
    (uRVec (BaseUCom.QFTinv n : BaseUCom dim)).gates
      = (3 * (n * (n - 1) / 2) + n + 2) + (3 * (n / 2) + n * (n - 1)) := by
  show gateCountU (BaseUCom.QFTinv n : BaseUCom dim) = _
  rw [gateCountU_eq_oneQ_add_cnot, oneQCountU_QFTinv, cnotCountU_QFTinv]

/-! ## §1.5. The one-qubit SPLIT of `QFTinv n` — literal X / H / S / T / id counts.

    We split the `.oneQ` lump of the inverse QFT into its named one-qubit sub-shapes.
    The circuit's one-qubit leaves are (i) the `H target` capping each phase ladder, and
    (ii) the three `R_z(·)` half-angle rotations inside every `controlled_Rz`.  The two
    structural `SKIP`s (`ID 0 = U_I`) are the only identities.  We reuse `IQFTCount`'s
    exact loop-induction skeleton verbatim.

    Key angle facts (`U_Rz lam = R 0 0 lam`):
      • `U_Rz lam ≠ U_X` and `U_Rz lam ≠ U_H` for EVERY `lam` (first Euler angle `0 ≠ π`
        resp. `π/2`) ⇒ the whole QFT carries **no** X and its only H's are the `target`
        caps ⇒ `x = 0`, `h = m`.
      • A ladder rotation has angle `-(π/2^(j-target))` with half-angle `∓π/2^(j-target+1)`.
        In the ACTUAL ladder `j` runs over `[target+1, n)`, so the depth `d := j-target ≥ 1`
        ALWAYS.  Depth `d = 1` gives half-angles `T†, T` (literal T); depth `d ≥ 2` gives an
        arbitrary rotation `R_z(±π/2^{d+1})` that is neither S nor T nor I ⇒ it lands in the
        `otherOneQ` residual.  There is NEVER a depth-0 (`S†/S`) rotation ⇒ `s = 0`.
        Each `controlled_Rz` has THREE `R_z` half-angle nodes (`R_z(λ/2), R_z(−λ/2),
        R_z(λ/2)`), so a depth-1 rotation contributes exactly `3` to the literal-T count
        (two `T†` + one `T`); every ladder has AT MOST one depth-1 rotation (the very
        first, `j = target+1`), so `t = 3·(n−1)`. -/

/-! ### Atom counts for `controlled_Rz` (the five-gate controlled-phase block). -/

/-- `tGateCount` distributes over `seq` (definitional; named so `rw` can use it). -/
@[simp] theorem tGateCount_seq {dim} (a b : BaseUCom dim) :
    tGateCount (UCom.seq a b) = tGateCount a + tGateCount b := rfl

/-- `U_Rz lam ≠ U_X` for every angle (`R 0 0 lam` vs `R π 0 π`: first Euler angle differs). -/
theorem U_Rz_ne_U_X (lam : ℝ) : (U_Rz lam : BaseUnitary 1) ≠ U_X := by
  rw [U_Rz, U_X]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

/-- `U_Rz lam ≠ U_H` for every angle (`R 0 0 lam` vs `R (π/2) 0 π`: first Euler angle differs). -/
theorem U_Rz_ne_U_H (lam : ℝ) : (U_Rz lam : BaseUnitary 1) ≠ U_H := by
  rw [U_Rz, U_H]; intro h; rw [BaseUnitary.R.injEq] at h
  have := Real.pi_pos; linarith [h.1]

/-- **X count of `controlled_Rz` is `0`** for EVERY angle: the three `R_z(·)` are `U_Rz`
    nodes (never `U_X`) and the two `CNOT`s are `app2`. -/
theorem xCountU_controlled_Rz {dim} (q t : Nat) (lam : ℝ) :
    xCountU (BaseUCom.controlled_Rz q t lam : BaseUCom dim) = 0 := by
  simp only [BaseUCom.controlled_Rz, BaseUCom.Rz, BaseUCom.CNOT, xCountU,
    U_Rz_ne_U_X, if_false, add_zero]

/-- **H count of `controlled_Rz` is `0`** for EVERY angle: the three `R_z(·)` are `U_Rz`
    nodes (never `U_H`) and the two `CNOT`s are `app2`. -/
theorem hCountU_controlled_Rz {dim} (q t : Nat) (lam : ℝ) :
    hCountU (BaseUCom.controlled_Rz q t lam : BaseUCom dim) = 0 := by
  simp only [BaseUCom.controlled_Rz, BaseUCom.Rz, BaseUCom.CNOT, hCountU,
    U_Rz_ne_U_H, if_false, add_zero]

/-- The `π/2^·` scale is injective: `π/2^a = π/2^b → a = b` (`π > 0`, `2^·` strictly
    monotone).  The workhorse for classifying a half-angle `π/2^(d+1)` against the named
    Clifford+T angles `π/2^1` (S) and `π/2^2` (T). -/
theorem pi_div_two_pow_inj {a b : Nat}
    (h : Real.pi / 2 ^ a = Real.pi / 2 ^ b) : a = b := by
  have hp := Real.pi_pos
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h2 : (2 : ℝ) ^ a = 2 ^ b := mul_left_cancel₀ (ne_of_gt hp) (by linarith)
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h2)

/-- **Identity count of a ladder `controlled_Rz` is `0`.**  The half-angle `∓π/2^(d+1)`
    is never `0` (`π > 0`), so no `R_z` node is `U_I`; the `CNOT`s are `app2`. -/
theorem idCountU_controlled_Rz_ladder {dim} (q t d : Nat) :
    idCountU (BaseUCom.controlled_Rz q t (-(Real.pi / 2 ^ d)) : BaseUCom dim) = 0 := by
  have hpos : (0 : ℝ) < Real.pi / 2 ^ d := by positivity
  simp only [BaseUCom.controlled_Rz, BaseUCom.Rz, BaseUCom.CNOT, idCountU, U_Rz, U_I,
    BaseUnitary.R.injEq]
  have c1 : ¬ (-(Real.pi / 2 ^ d) / 2 = 0) := by intro h; nlinarith [hpos]
  have c2 : ¬ (-(-(Real.pi / 2 ^ d) / 2) = 0) := by intro h; nlinarith [hpos]
  simp only [c1, c2, and_false, if_false, add_zero]

/-- **S/S† count of a ladder `controlled_Rz` at depth `d ≥ 1` is `0`.**  The half-angle
    is `∓π/2^(d+1)`; it equals the S angle `±π/2 = ±π/2^1` only when `d+1 = 1`, i.e.
    `d = 0`, which `d ≥ 1` rules out. -/
theorem sCountU_controlled_Rz_ladder {dim} (q t d : Nat) (hd : 1 ≤ d) :
    sCountU (BaseUCom.controlled_Rz q t (-(Real.pi / 2 ^ d)) : BaseUCom dim) = 0 := by
  have e1 : -(Real.pi / 2 ^ d) / 2 = -(Real.pi / 2 ^ (d + 1)) := by rw [pow_succ]; ring
  have hne : Real.pi / 2 ^ (d + 1) ≠ Real.pi / 2 ^ 1 :=
    fun h => by have := pi_div_two_pow_inj h; omega
  have hpos1 : (0 : ℝ) < Real.pi / 2 ^ (d + 1) := by positivity
  have hpos2 : (0 : ℝ) < Real.pi / 2 ^ 1 := by positivity
  have hS : Real.pi / 2 ^ 1 = Real.pi / 2 := by norm_num
  simp only [BaseUCom.controlled_Rz, BaseUCom.Rz, BaseUCom.CNOT, sCountU, U_Rz, U_S,
    U_SDAG, BaseUnitary.R.injEq]
  rw [e1, show (Real.pi / 2) = Real.pi / 2 ^ 1 from hS.symm]
  have c1 : ¬ (-(Real.pi / 2 ^ (d + 1)) = Real.pi / 2 ^ 1) := by intro h; linarith
  have c2 : ¬ (-(Real.pi / 2 ^ (d + 1)) = -(Real.pi / 2 ^ 1)) := by
    intro h; apply hne; linarith
  have c3 : ¬ (- -(Real.pi / 2 ^ (d + 1)) = Real.pi / 2 ^ 1) := by
    intro h; apply hne; linarith
  have c4 : ¬ (- -(Real.pi / 2 ^ (d + 1)) = -(Real.pi / 2 ^ 1)) := by intro h; linarith
  simp only [c1, c2, c3, c4, and_false, or_self, if_false, add_zero]

/-- **T/T† count of a ladder `controlled_Rz` at depth `1` is `3`.**  The half-angles are
    `∓π/4` (`= ∓π/2^2`); all three `R_z` nodes (`T†, T, T†`) match `U_T`/`U_TDAG`. -/
theorem tGateCount_controlled_Rz_depth1 {dim} (q t : Nat) :
    tGateCount (BaseUCom.controlled_Rz q t (-(Real.pi / 2 ^ 1)) : BaseUCom dim) = 3 := by
  have hTdag : U_Rz (-(Real.pi / 2 ^ 1) / 2) = U_TDAG := by
    unfold U_Rz U_TDAG; congr 1; rw [pow_one]; ring
  have hT : U_Rz (-(-(Real.pi / 2 ^ 1) / 2)) = U_T := by
    unfold U_Rz U_T; congr 1; rw [pow_one]; ring
  simp only [BaseUCom.controlled_Rz, BaseUCom.Rz, BaseUCom.CNOT, tGateCount, hTdag, hT,
    or_true, true_or, if_true]

/-- **T/T† count of a ladder `controlled_Rz` at depth `d ≥ 2` is `0`.**  The half-angle
    `∓π/2^(d+1)` equals the T angle `±π/4 = ±π/2^2` only when `d+1 = 2`, i.e. `d = 1`,
    which `d ≥ 2` rules out. -/
theorem tGateCount_controlled_Rz_deep {dim} (q t d : Nat) (hd : 2 ≤ d) :
    tGateCount (BaseUCom.controlled_Rz q t (-(Real.pi / 2 ^ d)) : BaseUCom dim) = 0 := by
  have e1 : -(Real.pi / 2 ^ d) / 2 = -(Real.pi / 2 ^ (d + 1)) := by rw [pow_succ]; ring
  have hne : Real.pi / 2 ^ (d + 1) ≠ Real.pi / 2 ^ 2 :=
    fun h => by have := pi_div_two_pow_inj h; omega
  have hpos1 : (0 : ℝ) < Real.pi / 2 ^ (d + 1) := by positivity
  have hpos2 : (0 : ℝ) < Real.pi / 2 ^ 2 := by positivity
  have hT4 : Real.pi / 2 ^ 2 = Real.pi / 4 := by norm_num
  simp only [BaseUCom.controlled_Rz, BaseUCom.Rz, BaseUCom.CNOT, tGateCount, U_Rz, U_T,
    U_TDAG, BaseUnitary.R.injEq]
  rw [e1, show (Real.pi / 4) = Real.pi / 2 ^ 2 from hT4.symm]
  have c1 : ¬ (-(Real.pi / 2 ^ (d + 1)) = Real.pi / 2 ^ 2) := by intro h; linarith
  have c2 : ¬ (-(Real.pi / 2 ^ (d + 1)) = -(Real.pi / 2 ^ 2)) := by
    intro h; apply hne; linarith
  have c3 : ¬ (- -(Real.pi / 2 ^ (d + 1)) = Real.pi / 2 ^ 2) := by
    intro h; apply hne; linarith
  have c4 : ¬ (- -(Real.pi / 2 ^ (d + 1)) = -(Real.pi / 2 ^ 2)) := by intro h; linarith
  simp only [c1, c2, c3, c4, and_false, or_self, if_false, add_zero]

/-! ### Loop-equation lemmas (re-derived; the `IQFTCount` copies are `private`). -/

private theorem rv_ladder_loop_eq {dim : Nat} (n target j : Nat) :
    (BaseUCom.inverse_qft_phase_ladder.loop n target j : BaseUCom dim)
      = if j < n then
          UCom.seq (BaseUCom.controlled_Rz j target (-(Real.pi / (2 ^ (j - target) : ℝ))))
                   (BaseUCom.inverse_qft_phase_ladder.loop n target (j + 1))
        else BaseUCom.H target := by
  conv_lhs => unfold BaseUCom.inverse_qft_phase_ladder.loop

private theorem rv_ladder_eq {dim : Nat} (n target : Nat) :
    (BaseUCom.inverse_qft_phase_ladder n target : BaseUCom dim)
      = BaseUCom.inverse_qft_phase_ladder.loop n target (target + 1) := by
  conv_lhs => unfold BaseUCom.inverse_qft_phase_ladder

private theorem rv_brs_loop_eq {dim : Nat} (n k : Nat) :
    (BaseUCom.bit_reversal_swaps.loop n k : BaseUCom dim)
      = if k + k + 1 < n then
          UCom.seq (BaseUCom.SWAP k (n - 1 - k)) (BaseUCom.bit_reversal_swaps.loop n (k + 1))
        else BaseUCom.SKIP := by
  conv_lhs => unfold BaseUCom.bit_reversal_swaps.loop

private theorem rv_brs_eq {dim : Nat} (n : Nat) :
    (BaseUCom.bit_reversal_swaps n : BaseUCom dim) = BaseUCom.bit_reversal_swaps.loop n 0 := by
  conv_lhs => unfold BaseUCom.bit_reversal_swaps

private theorem rv_countdown_zero_eq {dim : Nat} (n : Nat) :
    (BaseUCom.real_QFTinv_layer.countdown n 0 : BaseUCom dim) = BaseUCom.SKIP := by
  conv_lhs => unfold BaseUCom.real_QFTinv_layer.countdown

private theorem rv_countdown_succ_eq {dim : Nat} (n k : Nat) :
    (BaseUCom.real_QFTinv_layer.countdown n (k + 1) : BaseUCom dim)
      = UCom.seq (BaseUCom.inverse_qft_phase_ladder n k)
                 (BaseUCom.real_QFTinv_layer.countdown n k) := by
  conv_lhs => unfold BaseUCom.real_QFTinv_layer.countdown

private theorem rv_layer_eq {dim : Nat} (n : Nat) :
    (BaseUCom.real_QFTinv_layer n : BaseUCom dim)
      = UCom.seq (BaseUCom.bit_reversal_swaps n) (BaseUCom.real_QFTinv_layer.countdown n n) := by
  conv_lhs => unfold BaseUCom.real_QFTinv_layer

/-! ### §1.5a — X count of `QFTinv n` is `0` (Task 1). -/

/-- Every leaf of a phase ladder is `H` / `R_z` / `CNOT`, none an `X`. -/
private theorem xCountU_ladder_loop {dim : Nat} (n target : Nat) :
    ∀ (fuel j : Nat), n - j = fuel →
      xCountU (BaseUCom.inverse_qft_phase_ladder.loop n target j : BaseUCom dim) = 0 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro j hj
    rw [rv_ladder_loop_eq]
    by_cases h : j < n
    · rw [if_pos h, xCountU_seq, xCountU_controlled_Rz, ih (n - (j + 1)) (by omega) (j + 1) rfl]
    · rw [if_neg h]; simp

private theorem xCountU_ladder {dim : Nat} (n target : Nat) :
    xCountU (BaseUCom.inverse_qft_phase_ladder n target : BaseUCom dim) = 0 := by
  rw [rv_ladder_eq]; exact xCountU_ladder_loop n target (n - (target + 1)) (target + 1) rfl

private theorem xCountU_brs_loop {dim : Nat} (n : Nat) :
    ∀ (fuel k : Nat), n - 2 * k = fuel →
      xCountU (BaseUCom.bit_reversal_swaps.loop n k : BaseUCom dim) = 0 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro k hk
    rw [rv_brs_loop_eq]
    by_cases h : k + k + 1 < n
    · rw [if_pos h, xCountU_seq, ih (n - 2 * (k + 1)) (by omega) (k + 1) rfl]
      show xCountU (BaseUCom.SWAP k (n - 1 - k) : BaseUCom dim) + 0 = 0
      rfl
    · rw [if_neg h]; simp [BaseUCom.SKIP, BaseUCom.ID, xCountU, U_I_ne_U_X]

private theorem xCountU_brs {dim : Nat} (n : Nat) :
    xCountU (BaseUCom.bit_reversal_swaps n : BaseUCom dim) = 0 := by
  rw [rv_brs_eq]; exact xCountU_brs_loop n n 0 (by omega)

private theorem xCountU_countdown {dim : Nat} (n : Nat) :
    ∀ k, xCountU (BaseUCom.real_QFTinv_layer.countdown n k : BaseUCom dim) = 0 := by
  intro k
  induction k with
  | zero => rw [rv_countdown_zero_eq]; simp [BaseUCom.SKIP, BaseUCom.ID, xCountU, U_I_ne_U_X]
  | succ m ih => rw [rv_countdown_succ_eq, xCountU_seq, xCountU_ladder, ih]

/-- **★ Task 1 — the inverse QFT contains NO Pauli-X.**  `xCountU (QFTinv m) = 0`: every
    leaf is `H` / `R_z` / `CNOT` / `SWAP` (all built from `H`, `U_Rz`, `CNOT`) or the two
    structural `SKIP`s (`U_I`), none of which is `U_X`. -/
theorem xCountU_QFTinv {dim : Nat} (m : Nat) :
    xCountU (BaseUCom.QFTinv m : BaseUCom dim) = 0 := by
  show xCountU (BaseUCom.real_QFTinv_layer m : BaseUCom dim) = 0
  rw [rv_layer_eq, xCountU_seq, xCountU_brs, xCountU_countdown]

/-! ### §1.5b — H count of `QFTinv n` is `m` (Task 2). -/

/-- Each ladder terminates in exactly one `H target`; every rotation adds `0` H. -/
private theorem hCountU_ladder_loop {dim : Nat} (n target : Nat) :
    ∀ (fuel j : Nat), n - j = fuel →
      hCountU (BaseUCom.inverse_qft_phase_ladder.loop n target j : BaseUCom dim) = 1 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro j hj
    rw [rv_ladder_loop_eq]
    by_cases h : j < n
    · rw [if_pos h, hCountU_seq, hCountU_controlled_Rz, ih (n - (j + 1)) (by omega) (j + 1) rfl]
    · rw [if_neg h, hCountU_H]

private theorem hCountU_ladder {dim : Nat} (n target : Nat) :
    hCountU (BaseUCom.inverse_qft_phase_ladder n target : BaseUCom dim) = 1 := by
  rw [rv_ladder_eq]; exact hCountU_ladder_loop n target (n - (target + 1)) (target + 1) rfl

private theorem hCountU_brs_loop {dim : Nat} (n : Nat) :
    ∀ (fuel k : Nat), n - 2 * k = fuel →
      hCountU (BaseUCom.bit_reversal_swaps.loop n k : BaseUCom dim) = 0 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro k hk
    rw [rv_brs_loop_eq]
    by_cases h : k + k + 1 < n
    · rw [if_pos h, hCountU_seq, ih (n - 2 * (k + 1)) (by omega) (k + 1) rfl]
      show hCountU (BaseUCom.SWAP k (n - 1 - k) : BaseUCom dim) + 0 = 0
      rfl
    · rw [if_neg h]; simp [BaseUCom.SKIP, BaseUCom.ID, hCountU, U_I_ne_U_H]

private theorem hCountU_brs {dim : Nat} (n : Nat) :
    hCountU (BaseUCom.bit_reversal_swaps n : BaseUCom dim) = 0 := by
  rw [rv_brs_eq]; exact hCountU_brs_loop n n 0 (by omega)

/-- The countdown of `k` ladders contributes exactly `k` Hadamards. -/
private theorem hCountU_countdown {dim : Nat} (n : Nat) :
    ∀ k, hCountU (BaseUCom.real_QFTinv_layer.countdown n k : BaseUCom dim) = k := by
  intro k
  induction k with
  | zero => rw [rv_countdown_zero_eq]; simp [BaseUCom.SKIP, BaseUCom.ID, hCountU, U_I_ne_U_H]
  | succ m ih => rw [rv_countdown_succ_eq, hCountU_seq, hCountU_ladder, ih]; omega

/-- **★ Task 2 — the inverse QFT has exactly `m` Hadamards.**  `hCountU (QFTinv m) = m`:
    one `H` caps each of the `m` phase ladders; the bit-reversal cascade and the rotations
    carry none. -/
theorem hCountU_QFTinv {dim : Nat} (m : Nat) :
    hCountU (BaseUCom.QFTinv m : BaseUCom dim) = m := by
  show hCountU (BaseUCom.real_QFTinv_layer m : BaseUCom dim) = m
  rw [rv_layer_eq, hCountU_seq, hCountU_brs, hCountU_countdown]; omega

/-! ### §1.5c — S count of `QFTinv n` is `0`. -/

/-- Every ladder rotation sits at depth `j − target ≥ 1` (the loop starts at
    `j = target + 1`), so no half-angle is the S angle `±π/2`.  The `target < j` invariant
    is preserved along the loop. -/
private theorem sCountU_ladder_loop {dim : Nat} (n target : Nat) :
    ∀ (fuel j : Nat), n - j = fuel → target < j →
      sCountU (BaseUCom.inverse_qft_phase_ladder.loop n target j : BaseUCom dim) = 0 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro j hj htj
    rw [rv_ladder_loop_eq]
    by_cases h : j < n
    · rw [if_pos h, sCountU_seq,
        sCountU_controlled_Rz_ladder j target (j - target) (by omega),
        ih (n - (j + 1)) (by omega) (j + 1) rfl (by omega)]
    · rw [if_neg h, sCountU_H]

private theorem sCountU_ladder {dim : Nat} (n target : Nat) :
    sCountU (BaseUCom.inverse_qft_phase_ladder n target : BaseUCom dim) = 0 := by
  rw [rv_ladder_eq]
  exact sCountU_ladder_loop n target (n - (target + 1)) (target + 1) rfl (by omega)

private theorem sCountU_brs_loop {dim : Nat} (n : Nat) :
    ∀ (fuel k : Nat), n - 2 * k = fuel →
      sCountU (BaseUCom.bit_reversal_swaps.loop n k : BaseUCom dim) = 0 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro k hk
    rw [rv_brs_loop_eq]
    by_cases h : k + k + 1 < n
    · rw [if_pos h, sCountU_seq, ih (n - 2 * (k + 1)) (by omega) (k + 1) rfl]
      show sCountU (BaseUCom.SWAP k (n - 1 - k) : BaseUCom dim) + 0 = 0
      rfl
    · rw [if_neg h]; simp [BaseUCom.SKIP, BaseUCom.ID, sCountU, U_I_ne_U_S, U_I_ne_U_SDAG]

private theorem sCountU_brs {dim : Nat} (n : Nat) :
    sCountU (BaseUCom.bit_reversal_swaps n : BaseUCom dim) = 0 := by
  rw [rv_brs_eq]; exact sCountU_brs_loop n n 0 (by omega)

private theorem sCountU_countdown {dim : Nat} (n : Nat) :
    ∀ k, sCountU (BaseUCom.real_QFTinv_layer.countdown n k : BaseUCom dim) = 0 := by
  intro k
  induction k with
  | zero =>
      rw [rv_countdown_zero_eq]
      simp [BaseUCom.SKIP, BaseUCom.ID, sCountU, U_I_ne_U_S, U_I_ne_U_SDAG]
  | succ m ih => rw [rv_countdown_succ_eq, sCountU_seq, sCountU_ladder, ih]

/-- **S/S† count of `QFTinv m` is `0`.**  No ladder rotation reaches depth `0` (the loop
    starts at `j = target + 1`), so no half-angle is the Clifford S angle `±π/2` — the
    inverse QFT carries no literal S/S† gate. -/
theorem sCountU_QFTinv {dim : Nat} (m : Nat) :
    sCountU (BaseUCom.QFTinv m : BaseUCom dim) = 0 := by
  show sCountU (BaseUCom.real_QFTinv_layer m : BaseUCom dim) = 0
  rw [rv_layer_eq, sCountU_seq, sCountU_brs, sCountU_countdown]

/-! ### §1.5d — identity (`SKIP`) count of `QFTinv n` is `2` (Task 4). -/

/-- Each ladder rotation's half-angle is nonzero (never `U_I`) and the terminal `H` is not
    `U_I`, so a phase ladder carries `0` identities. -/
private theorem idCountU_ladder_loop {dim : Nat} (n target : Nat) :
    ∀ (fuel j : Nat), n - j = fuel →
      idCountU (BaseUCom.inverse_qft_phase_ladder.loop n target j : BaseUCom dim) = 0 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro j hj
    rw [rv_ladder_loop_eq]
    by_cases h : j < n
    · rw [if_pos h, idCountU_seq, idCountU_controlled_Rz_ladder j target (j - target),
        ih (n - (j + 1)) (by omega) (j + 1) rfl]
    · rw [if_neg h, idCountU_H]

private theorem idCountU_ladder {dim : Nat} (n target : Nat) :
    idCountU (BaseUCom.inverse_qft_phase_ladder n target : BaseUCom dim) = 0 := by
  rw [rv_ladder_eq]; exact idCountU_ladder_loop n target (n - (target + 1)) (target + 1) rfl

/-- The bit-reversal cascade carries exactly one identity — its terminal `SKIP` — for
    EVERY sub-loop offset `k` (each `SWAP` adds `0`; recursion bottoms out in the single
    `SKIP`).  Mirrors `oneQCountU_bit_reversal_swaps = 1`. -/
private theorem idCountU_brs_loop {dim : Nat} (n : Nat) :
    ∀ (fuel k : Nat), n - 2 * k = fuel →
      idCountU (BaseUCom.bit_reversal_swaps.loop n k : BaseUCom dim) = 1 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro k hk
    rw [rv_brs_loop_eq]
    by_cases h : k + k + 1 < n
    · rw [if_pos h, idCountU_seq, ih (n - 2 * (k + 1)) (by omega) (k + 1) rfl]
      show idCountU (BaseUCom.SWAP k (n - 1 - k) : BaseUCom dim) + 1 = 1
      rfl
    · rw [if_neg h]; simp [BaseUCom.SKIP, BaseUCom.ID, idCountU]

/-- The bit-reversal cascade carries exactly one identity — its terminal `SKIP`. -/
private theorem idCountU_brs {dim : Nat} (n : Nat) :
    idCountU (BaseUCom.bit_reversal_swaps n : BaseUCom dim) = 1 := by
  rw [rv_brs_eq]; exact idCountU_brs_loop n n 0 (by omega)

/-- The countdown of ladders carries `0` identities (each ladder has none) plus the single
    terminal `SKIP` at `countdown n 0`. -/
private theorem idCountU_countdown {dim : Nat} (n : Nat) :
    ∀ k, idCountU (BaseUCom.real_QFTinv_layer.countdown n k : BaseUCom dim) = 1 := by
  intro k
  induction k with
  | zero => rw [rv_countdown_zero_eq]; simp [BaseUCom.SKIP, BaseUCom.ID, idCountU]
  | succ m ih => rw [rv_countdown_succ_eq, idCountU_seq, idCountU_ladder, ih]

/-- **★ Task 4 — the inverse QFT has exactly `2` structural identities (`SKIP`s).**
    `idCountU (QFTinv m) = 2`: the terminal `SKIP` of the bit-reversal cascade plus the
    terminal `SKIP` of the ladder countdown — exactly the `+2` in the `oneQ` closed form. -/
theorem idCountU_QFTinv {dim : Nat} (m : Nat) :
    idCountU (BaseUCom.QFTinv m : BaseUCom dim) = 2 := by
  show idCountU (BaseUCom.real_QFTinv_layer m : BaseUCom dim) = 2
  rw [rv_layer_eq, idCountU_seq, idCountU_brs, idCountU_countdown]

/-! ### §1.5e — literal T count of `QFTinv n` is `3·(m−1)`. -/

/-- **All-deep sub-loop.**  If the loop starts at `j ≥ target + 2`, every remaining
    rotation has depth `j − target ≥ 2`, so the sub-loop carries `0` literal T (and the
    `H` cap carries none). -/
private theorem tGateCount_ladder_loop_deep {dim : Nat} (n target : Nat) :
    ∀ (fuel j : Nat), n - j = fuel → target + 2 ≤ j →
      tGateCount (BaseUCom.inverse_qft_phase_ladder.loop n target j : BaseUCom dim) = 0 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro j hj htj
    rw [rv_ladder_loop_eq]
    by_cases h : j < n
    · rw [if_pos h, tGateCount_seq,
        tGateCount_controlled_Rz_deep j target (j - target) (by omega),
        ih (n - (j + 1)) (by omega) (j + 1) rfl (by omega)]
    · rw [if_neg h]
      simp [BaseUCom.H, tGateCount, Ne.symm U_T_ne_U_H, Ne.symm U_TDAG_ne_U_H]

/-- **A single phase ladder's literal-T count.**  A ladder for `target` starts at
    `j = target + 1`.  If `target + 1 < n` its first rotation has depth `1` (contributing
    `3` T = two `T†` + one `T`), and every later rotation is depth `≥ 2` (contributing
    `0`), so the ladder's T count is `3`.  If `target + 1 ≥ n` the ladder is the lone
    `H target` (T count `0`).  Hence `= 3·(if target + 1 < n then 1 else 0)`. -/
private theorem tGateCount_ladder {dim : Nat} (n target : Nat) :
    tGateCount (BaseUCom.inverse_qft_phase_ladder n target : BaseUCom dim)
      = 3 * (if target + 1 < n then 1 else 0) := by
  rw [rv_ladder_eq, rv_ladder_loop_eq]
  by_cases h : target + 1 < n
  · rw [if_pos h, if_pos h, tGateCount_seq]
    have hdepth : target + 1 - target = 1 := by omega
    rw [hdepth, tGateCount_controlled_Rz_depth1,
        tGateCount_ladder_loop_deep n target (n - (target + 2)) (target + 2) rfl (by omega)]
  · rw [if_neg h, if_neg h]
    simp [BaseUCom.H, tGateCount, Ne.symm U_T_ne_U_H, Ne.symm U_TDAG_ne_U_H]

private theorem tGateCount_brs_loop {dim : Nat} (n : Nat) :
    ∀ (fuel k : Nat), n - 2 * k = fuel →
      tGateCount (BaseUCom.bit_reversal_swaps.loop n k : BaseUCom dim) = 0 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro k hk
    rw [rv_brs_loop_eq]
    by_cases h : k + k + 1 < n
    · rw [if_pos h, tGateCount_seq, ih (n - 2 * (k + 1)) (by omega) (k + 1) rfl]
      show tGateCount (BaseUCom.SWAP k (n - 1 - k) : BaseUCom dim) + 0 = 0
      rfl
    · rw [if_neg h]
      simp [BaseUCom.SKIP, BaseUCom.ID, tGateCount, U_I_ne_U_T, U_I_ne_U_TDAG]

private theorem tGateCount_brs {dim : Nat} (n : Nat) :
    tGateCount (BaseUCom.bit_reversal_swaps n : BaseUCom dim) = 0 := by
  rw [rv_brs_eq]; exact tGateCount_brs_loop n n 0 (by omega)

/-- The countdown of `k` ladders (targets `0 … k−1`) carries `3` literal T per target that
    HAS a rotation (i.e. `target + 1 < n`, so `target ≤ n − 2`).  Among targets `0 … k−1`
    exactly `min k (n−1)` satisfy that, so the T count is `3·min k (n−1)`.  The boundary
    target `n − 1` (a bare `H`, no rotation) contributes `0` — this is why the top-level
    `countdown n n` gives `3·(n−1)`, not `3·n`. -/
private theorem tGateCount_countdown {dim : Nat} (n : Nat) :
    ∀ k, tGateCount (BaseUCom.real_QFTinv_layer.countdown n k : BaseUCom dim)
        = 3 * Nat.min k (n - 1) := by
  intro k
  induction k with
  | zero =>
      rw [rv_countdown_zero_eq]
      simp [BaseUCom.SKIP, BaseUCom.ID, tGateCount, U_I_ne_U_T, U_I_ne_U_TDAG]
  | succ m ih =>
      rw [rv_countdown_succ_eq, tGateCount_seq, tGateCount_ladder, ih]
      by_cases h : m + 1 < n
      · rw [if_pos h]; simp only [Nat.min_def]; split <;> split <;> omega
      · rw [if_neg h]; simp only [Nat.min_def]; split <;> split <;> omega

/-- **★ Literal T count of `QFTinv m` is `3·(m − 1)`.**  Each of the `m − 1` phase ladders
    for targets `0 … m − 2` contributes its single depth-1 controlled rotation `= 3` T
    (two `T†` + one `T`); the last ladder (target `m − 1`) is a bare `H` (no rotation), and
    the bit-reversal cascade carries none.  So the inverse QFT is genuinely NON-Clifford:
    it carries `3·(m − 1)` literal T gates. -/
theorem tGateCount_QFTinv {dim : Nat} (m : Nat) :
    tGateCount (BaseUCom.QFTinv m : BaseUCom dim) = 3 * (m - 1) := by
  show tGateCount (BaseUCom.real_QFTinv_layer m : BaseUCom dim) = 3 * (m - 1)
  rw [rv_layer_eq, tGateCount_seq, tGateCount_brs, tGateCount_countdown m m]
  have hmin : Nat.min m (m - 1) = m - 1 := by simp only [Nat.min_def]; split <;> omega
  rw [hmin]; omega

/-! ## §2. The honest one-qubit SPLIT relation (arbitrary-rotation content NOT dropped).

    `.oneQ` is the sum of the five one-qubit sub-shapes we can name — literal-T
    (`.t`), Clifford S/S† (`.s`), Hadamard (`.h`), Pauli-X (`.x`), identity (`.idc`) —
    PLUS an arbitrary-rotation catch-all `RVec.otherOneQ := .oneQ − (.t + .s + .h + .x +
    .idc)`.  We state that split as a definitional identity, making explicit that the
    arbitrary-rotation remainder is a genuine, UNCOUNTED (here) part of the one-qubit
    budget — NOT assumed to be zero.  (Reuses the shared record projection
    `RVec.otherOneQ`.) -/

/-- **The honest one-qubit split.**  For any vector whose named one-qubit sub-counts do
    not overflow `.oneQ` (`h_le`), the total one-qubit count decomposes as
    `.oneQ = .t + .s + .h + .x + .idc + RVec.otherOneQ`.  The point (reviewer): the
    arbitrary-rotation content `RVec.otherOneQ` is retained as an explicit summand, NOT
    silently dropped or assumed zero.  For `QFTinv n` this residual is nonzero. -/
theorem oneQ_split (v : RVec) (h_le : v.t + v.s + v.h + v.x + v.idc ≤ v.oneQ) :
    v.oneQ = v.t + v.s + v.h + v.x + v.idc + RVec.otherOneQ v := by
  unfold RVec.otherOneQ
  omega

/-! ### §2a — the named one-qubit vector fields of `QFTinv m`, all CLOSED.

    Each `uRVec` field is definitionally its underlying counter, so the closed counts
    established in §1.5 transfer verbatim. -/

/-- **★ Task 1 (vector).**  `(uRVec (QFTinv m)).x = 0` — the inverse QFT contains no
    Pauli-X.  Lets the Cain/Xu `_x` projection close to `1 + (∑ stages).x`. -/
theorem uRVec_QFTinv_x (dim m : Nat) :
    (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).x = 0 :=
  xCountU_QFTinv m

/-- **★ Task 2 (vector).**  `(uRVec (QFTinv m)).h = m` — exactly one Hadamard per ladder. -/
theorem uRVec_QFTinv_h (dim m : Nat) :
    (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).h = m :=
  hCountU_QFTinv m

/-- **S/S† field (vector), CLOSED.**  `(uRVec (QFTinv m)).s = 0` — no ladder rotation
    reaches the Clifford S depth. -/
theorem uRVec_QFTinv_s (dim m : Nat) :
    (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).s = 0 :=
  sCountU_QFTinv m

/-- **★ Literal-T field (vector), CLOSED.**  `(uRVec (QFTinv m)).t = 3·(m − 1)` — the
    inverse QFT is genuinely non-Clifford; each of the `m − 1` non-trivial ladders carries
    one depth-1 controlled rotation `= 3` literal T (two `T†` + one `T`). -/
theorem uRVec_QFTinv_t (dim m : Nat) :
    (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).t = 3 * (m - 1) :=
  tGateCount_QFTinv m

/-- **★ Task 4 (vector).**  `(uRVec (QFTinv m)).idc = 2` — the two structural `SKIP`s
    (cascade tail + countdown tail), exactly the `+2` in the `.oneQ` closed form. -/
theorem uRVec_QFTinv_idc (dim m : Nat) :
    (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).idc = 2 :=
  idCountU_QFTinv m

/-! ### §2b — the HEADLINE refinements: the one-qubit lump of `QFTinv m`, split.

    Combining the closed named fields with the always-true `oneQ_split` refinement gives
    the exact statement of what the inverse QFT's one-qubit budget contains. -/

/-- **★★ HEADLINE — the honest one-qubit split of `QFTinv m` (reviewer task 3).**  The
    inverse QFT's one-qubit total decomposes EXACTLY as
    `oneQ = t + s + h + x + idc + otherOneQ`, with the named fields all CLOSED
    (`t = 3(m−1)`, `s = 0`, `h = m`, `x = 0`, `idc = 2`) and `otherOneQ` the genuine
    arbitrary-rotation residual (the depth `≥ 2` controlled-phase rotations `R_z(±π/2^{d+1})`,
    which are neither Clifford nor T).  Nothing is dropped or assumed zero. -/
theorem oneQ_split_QFTinv (dim m : Nat) :
    (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).oneQ
      = (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).t
        + (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).s
        + (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).h
        + (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).x
        + (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).idc
        + RVec.otherOneQ (uRVec (BaseUCom.QFTinv m : BaseUCom dim)) :=
  oneQ_split _ (uRVec_wf _)

/-- **★★ The arbitrary-rotation residual of `QFTinv m`, in CLOSED form.**  Substituting the
    closed named fields into `otherOneQ = oneQ − (t+s+h+x+idc)` gives the exact number of
    non-Clifford-non-T one-qubit rotations carried by the inverse QFT:
    `otherOneQ = (3·(m(m−1)/2) + m + 2) − (3(m−1) + 0 + m + 0 + 2) = 3·(m(m−1)/2) − 3(m−1)
               = 3·((m(m−1)/2) − (m − 1))`.  These are exactly the depth-`≥ 2` ladder
    rotations (`3` half-angle nodes each) — the honestly-uncounted arbitrary rotations. -/
theorem otherOneQ_QFTinv (dim m : Nat) :
    RVec.otherOneQ (uRVec (BaseUCom.QFTinv m : BaseUCom dim))
      = 3 * (m * (m - 1) / 2) - 3 * (m - 1) := by
  unfold RVec.otherOneQ
  rw [uRVec_QFTinv_t, uRVec_QFTinv_s, uRVec_QFTinv_h, uRVec_QFTinv_x, uRVec_QFTinv_idc,
      show (uRVec (BaseUCom.QFTinv m : BaseUCom dim)).oneQ = _ from uRVec_QFTinv_oneQ dim m]
  omega

/-! ## §3. The Clifford Hadamard prefix `npar_H m` — FULLY closed vector.

    `npar_H m = H 0 ; … ; H (m−1)` with a terminal `SKIP` (`ID 0 = app1 U_I 0`).  Each
    field is exact: `m` Hadamards, `0` T/X, `0` CNOT, and `m + 1` one-qubit/total gates
    (the `+1` is the honest `SKIP` tail). -/

/- (`U_I_ne_U_H` and `U_I_ne_U_X` are now provided by the shared `Resource.UComCount`;
    the previously-local copies were removed to avoid a duplicate declaration.) -/

/-- **The Hadamard column `npar_H m` has literal-T count `0`** — Clifford prefix.  Each
    `app1 U_H` node and the terminal `SKIP` (`U_I`) are neither `U_T` nor `U_TDAG`.
    (QFT-layer inline copy of the Shor-layer `tGateCount_npar_H_eq_zero`.) -/
theorem tGateCount_npar_H_zero (dim m : Nat) :
    FormalRV.Framework.tGateCount (BaseUCom.npar_H m : BaseUCom dim) = 0 := by
  induction m with
  | zero =>
      simp only [BaseUCom.npar_H_zero, BaseUCom.SKIP, BaseUCom.ID, tGateCount,
        U_I_ne_U_T, U_I_ne_U_TDAG, or_self, if_false]
  | succ m ih =>
      rw [BaseUCom.npar_H_succ]
      show FormalRV.Framework.tGateCount (BaseUCom.npar_H m : BaseUCom dim)
            + FormalRV.Framework.tGateCount (BaseUCom.H m : BaseUCom dim) = 0
      rw [ih]
      simp only [BaseUCom.H, tGateCount, Ne.symm U_T_ne_U_H, Ne.symm U_TDAG_ne_U_H,
        or_self, if_false]

/-- Hadamard field of `npar_H m`: exactly `m` (the `SKIP` tail's `U_I ≠ U_H`, and every
    `H k` matches `U_H`). -/
theorem hCountU_npar_H (dim m : Nat) :
    hCountU (BaseUCom.npar_H m : BaseUCom dim) = m := by
  induction m with
  | zero =>
      simp only [BaseUCom.npar_H_zero, BaseUCom.SKIP, BaseUCom.ID, hCountU,
        U_I_ne_U_H, if_false]
  | succ m ih =>
      rw [BaseUCom.npar_H_succ]
      show hCountU (BaseUCom.npar_H m : BaseUCom dim) + hCountU (BaseUCom.H m : BaseUCom dim) = m + 1
      rw [ih, hCountU_H]

/-- Pauli-X field of `npar_H m`: exactly `0` (no `U_X` anywhere; the `SKIP` tail's
    `U_I ≠ U_X`, each `H k`'s `U_H ≠ U_X`). -/
theorem xCountU_npar_H (dim m : Nat) :
    xCountU (BaseUCom.npar_H m : BaseUCom dim) = 0 := by
  induction m with
  | zero =>
      simp only [BaseUCom.npar_H_zero, BaseUCom.SKIP, BaseUCom.ID, xCountU,
        U_I_ne_U_X, if_false]
  | succ m ih =>
      rw [BaseUCom.npar_H_succ]
      show xCountU (BaseUCom.npar_H m : BaseUCom dim) + xCountU (BaseUCom.H m : BaseUCom dim) = 0
      rw [ih, xCountU_H]

/-- **S/S† field of `npar_H m` is `0`** — Clifford prefix carries no phase gate.  Each
    `app1 U_H` node and the terminal `SKIP` (`U_I`) are neither `U_S` nor `U_SDAG`. -/
theorem sCountU_npar_H (dim m : Nat) :
    sCountU (BaseUCom.npar_H m : BaseUCom dim) = 0 := by
  induction m with
  | zero =>
      simp only [BaseUCom.npar_H_zero, BaseUCom.SKIP, BaseUCom.ID, sCountU,
        U_I_ne_U_S, U_I_ne_U_SDAG, or_self, if_false]
  | succ m ih =>
      rw [BaseUCom.npar_H_succ]
      show sCountU (BaseUCom.npar_H m : BaseUCom dim) + sCountU (BaseUCom.H m : BaseUCom dim) = 0
      rw [ih, sCountU_H]

/-- **Identity field of `npar_H m` is `1`** — exactly the terminal `SKIP` (`ID 0 = U_I`);
    every `H k` matches `U_H ≠ U_I`.  This is the honest `+1` tail, now classified as an
    IDENTITY (`idc`), removed under the physical policy (`uRVec_npar_H_physical`). -/
theorem idCountU_npar_H (dim m : Nat) :
    idCountU (BaseUCom.npar_H m : BaseUCom dim) = 1 := by
  induction m with
  | zero =>
      simp only [BaseUCom.npar_H_zero, BaseUCom.SKIP, BaseUCom.ID, idCountU, if_true]
  | succ m ih =>
      rw [BaseUCom.npar_H_succ]
      show idCountU (BaseUCom.npar_H m : BaseUCom dim) + idCountU (BaseUCom.H m : BaseUCom dim) = 1
      rw [ih, idCountU_H]

/-- **★ The Clifford Hadamard prefix's EXACT resource vector.**  `npar_H m` = `m`
    Hadamards + terminal `SKIP`: `m` H, `0` T, `0` S, `0` X, `1` identity, `0` CNOT, and
    `m + 1` one-qubit / total gates.  ⚠ HONEST `+1`: the terminal `SKIP` (`ID 0`) is one
    genuine `app1` in the tree, now honestly classified as an IDENTITY (`idc := 1`) — we
    report it rather than dropping it (see `uRVec_npar_H_physical` for the physical policy).
    `.t = 0` is the Clifford fact `tGateCount_npar_H_zero`. -/
theorem uRVec_npar_H (dim m : Nat) :
    uRVec (BaseUCom.npar_H m : BaseUCom dim)
      = { t := 0, s := 0, h := m, x := 0, idc := 1, cnot := 0, oneQ := m + 1,
          gates := m + 1, meas := 0, ambientWidth := dim } := by
  unfold uRVec
  rw [RVec.ext_iff']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tGateCount_npar_H_zero dim m
  · exact sCountU_npar_H dim m
  · exact hCountU_npar_H dim m
  · exact xCountU_npar_H dim m
  · exact idCountU_npar_H dim m
  · exact cnotCountU_npar_H m
  · exact oneQCountU_npar_H m
  · rw [gateCountU_eq_oneQ_add_cnot, oneQCountU_npar_H, cnotCountU_npar_H]
  · rfl
  · rfl

/-- **★ FIX-4 PAYOFF — the Hadamard prefix under the PHYSICAL policy.**  `RVec.physical`
    zeroes the identity count and subtracts it off both `oneQ` and `gates`, so under the
    physically-emitted reading the terminal `SKIP` disappears: `m` Hadamards, `0` T/S/X,
    `0` identities, `m` one-qubit gates, `m` total gates — the honest Hadamard-column cost
    with NO `+1`.  This directly answers the reviewer's "recompute `npar_H` under the
    physical policy". -/
theorem uRVec_npar_H_physical (dim m : Nat) :
    (uRVec (BaseUCom.npar_H m : BaseUCom dim)).physical
      = { t := 0, s := 0, h := m, x := 0, idc := 0, cnot := 0, oneQ := m,
          gates := m, meas := 0, ambientWidth := dim } := by
  rw [uRVec_npar_H]
  rw [RVec.ext_iff']
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · show (m + 1) - 1 = m; omega
  · show (m + 1) - 1 = m; omega

/-! ## §4. Verifier gate — the honest headline vector facts are axiom-clean. -/

#verify_clean FormalRV.Resource.uRVec_QFTinv_cnot
#verify_clean FormalRV.Resource.uRVec_QFTinv_oneQ
#verify_clean FormalRV.Resource.uRVec_QFTinv_gates
#verify_clean FormalRV.Resource.oneQ_split
-- The §1.5 one-qubit SPLIT of `QFTinv m`: every named field CLOSED, plus the honest split.
#verify_clean FormalRV.Resource.xCountU_QFTinv
#verify_clean FormalRV.Resource.hCountU_QFTinv
#verify_clean FormalRV.Resource.sCountU_QFTinv
#verify_clean FormalRV.Resource.tGateCount_QFTinv
#verify_clean FormalRV.Resource.idCountU_QFTinv
#verify_clean FormalRV.Resource.uRVec_QFTinv_x
#verify_clean FormalRV.Resource.uRVec_QFTinv_h
#verify_clean FormalRV.Resource.uRVec_QFTinv_s
#verify_clean FormalRV.Resource.uRVec_QFTinv_t
#verify_clean FormalRV.Resource.uRVec_QFTinv_idc
#verify_clean FormalRV.Resource.oneQ_split_QFTinv
#verify_clean FormalRV.Resource.otherOneQ_QFTinv
#verify_clean FormalRV.Resource.hCountU_npar_H
#verify_clean FormalRV.Resource.xCountU_npar_H
#verify_clean FormalRV.Resource.sCountU_npar_H
#verify_clean FormalRV.Resource.idCountU_npar_H
#verify_clean FormalRV.Resource.uRVec_npar_H
#verify_clean FormalRV.Resource.uRVec_npar_H_physical

end FormalRV.Resource
