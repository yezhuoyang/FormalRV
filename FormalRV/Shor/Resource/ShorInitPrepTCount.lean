/-
  FormalRV.Shor.Resource.ShorInitPrepTCount — a REAL state-prep circuit for the
  Shor initial state, with a proved faithful T-cost of 0.
  ════════════════════════════════════════════════════════════════════════════

  WHAT THIS IS.  The final Shor semantic theorem starts from
  `pureDensity (Shor_initial_state m n anc)`, where

      Shor_initial_state m n anc  =  |0⟩_m ⊗ |1⟩_n ⊗ |0⟩_anc

  is a STATE definition, not a circuit — so a reviewer can object that the cost
  of PREPARING that state is never charged.  This file removes that objection by
  supplying an ACTUAL preparation circuit and charging its T-cost in the shared
  faithful counter `FormalRV.Resource.comTGateCount`.

  THE CIRCUIT (`shorInitPrep m n anc`).  The all-zeros register is `|0…0⟩`; the
  target differs from it in exactly one wire — the single set bit of the `n`-register
  value `1`.  Under the repo's `funbool_to_nat` (MSB-first) convention the value `1`
  in the `n`-block, followed by `anc` zero wires, is the basis state `|2^anc⟩`, whose
  set bit is absolute wire `m + n - 1`.  So the prep is literally ONE Pauli-`X`:

      shorInitPrep m n anc  :=  BaseUCom.X (m + n - 1).

  Keeping it a single `BaseUCom.X` makes the T-count MANIFESTLY `0`.

  FAITHFUL T-COST (Tier 1, CLOSED).  `comTGateCount (embedU (shorInitPrep …)) = 0`.
  An `X` gate is `UCom.app1 U_X _`, and `U_X ≠ U_T`, `U_X ≠ U_TDAG`
  (`FormalRV.Resource.U_X_ne_U_T` / `U_X_ne_U_TDAG`), so the leaf `tGateCount` fires
  its `if_neg` and returns `0`.  Consequently prep is CHARGED in the shared model and
  found T-FREE, matching the paper convention that "initialization to a computational
  basis state is free / in-processor" (init-to-|1⟩ is Clifford).  The composite
  "prep ;; circuit" then has the SAME total T-cost as the circuit alone
  (`comTGateCount_prepended`).

  PREP SEMANTICS (Tier 2, CLOSED).  `uc_eval_shorInitPrep`:

      uc_eval (shorInitPrep m n anc) (kron_zeros (m + (n + anc)))
        = Shor_initial_state m n anc,

  i.e. the circuit really produces the initial state from `|0…0⟩`.  Proved through
  the `f_to_vec` bit-flip bridge (`f_to_vec_X_uc_eval`, `kron_zeros_eq_f_to_vec_false`)
  and the MSB-first `funbool_to_nat` value bookkeeping, then a `basis_vector`-combine
  chain reconciling the resulting `|2^anc⟩` with the `kron_vec`/`QState.cast` layout of
  `Shor_initial_state`.  Both endianness (`funbool_to_nat` reverses wire↔bit) and the
  `(m+n)+anc → m+(n+anc)` associativity cast are handled explicitly.

  With Tier 2 closed, the fully-prepared circuit T-cost can be stated directly from
  the all-zeros input (`comTGateCount_shorInitPrep`, `comTGateCount_prepended`).

  Kernel-clean: axioms ⊆ {propext, Classical.choice, Quot.sound}; no `sorry`,
  no `native_decide`, no `axiom`, no `unsafe`.  Both Tier-1 and Tier-2 headlines are
  gated by `#verify_clean`.
-/
import FormalRV.Resource.BaseComTCount
import FormalRV.Shor.MainAlgorithm.QuantumAndContinuedFractions.ShorStatesAndHeadlineStatements
import FormalRV.Verifier

namespace FormalRV.Shor.Resource

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Framework.BaseUCom
open FormalRV.Resource
open FormalRV.SQIRPort (Shor_initial_state)

/-! ## §1. The concrete prep circuit. -/

/-- **The Shor initial-state preparation circuit.**  A single Pauli-`X` on the wire
    carrying the set bit of the `n`-register value `1` (which, followed by `anc` zero
    wires, is the composite basis state `|2^anc⟩` on `m + (n + anc)` qubits, whose set
    bit is absolute wire `m + n - 1` under the MSB-first `funbool_to_nat` convention).
    Literally an `X` gate, so its faithful T-count is manifestly `0`. -/
noncomputable def shorInitPrep (m n anc : Nat) : BaseUCom (m + (n + anc)) :=
  BaseUCom.X (m + n - 1)

/-! ## §2. Tier 1 — the faithful T-cost is 0 (prep is CHARGED and T-free). -/

/-- **★ Tier 1(2).  The prep circuit's faithful literal-T count is `0`.**  `X` is
    `UCom.app1 U_X _`, and `U_X` is syntactically neither `U_T` nor `U_TDAG`
    (`U_X_ne_U_T` / `U_X_ne_U_TDAG`), so the `tGateCount` leaf's `if` takes its false
    branch.  Prep is thereby CHARGED in the shared `comTGateCount` model and found
    T-FREE (Clifford), as the paper's "initialization is free" convention expects. -/
theorem comTGateCount_shorInitPrep (m n anc : Nat) :
    comTGateCount (Com.embedU (shorInitPrep m n anc)) = 0 := by
  rw [comTGateCount_embedU]
  show tGateCount (UCom.app1 U_X (m + n - 1) : BaseUCom (m + (n + anc))) = 0
  simp only [tGateCount, U_X_ne_U_T, U_X_ne_U_TDAG, or_self, if_false]

/-- **★ Tier 1(3).  Prepending the prep circuit adds `0` to the total T-cost.**  The
    composite "prep ;; circuit" has the SAME faithful T-count as the circuit `C`
    alone — the prep contributes nothing.  (Uses `comTGateCount_useq` + step 2.) -/
theorem comTGateCount_prepended (m n anc : Nat) (C : BaseCom (m + (n + anc))) :
    comTGateCount (Com.useq (Com.embedU (shorInitPrep m n anc)) C) = comTGateCount C := by
  rw [comTGateCount_useq, comTGateCount_shorInitPrep, Nat.zero_add]

/-! ## §3. Tier 2 — the prep circuit produces the initial state from |0…0⟩. -/

/-- **`QState.cast` of a `basis_vector` preserves the numerical index.**  Casting a
    `basis_vector (2^A) k` along a Nat equality `2^A = 2^B` (arising from `A = B`) gives
    `basis_vector (2^B) k`.  (`QState.cast`'s `Fin.cast` is value-preserving.) -/
theorem qstate_cast_basis_vector {A B : Nat} (h : (2 ^ A : Nat) = 2 ^ B) (k : Nat) :
    (FormalRV.SQIRPort.QState.cast h
        (FormalRV.Framework.basis_vector (2 ^ A) k)
      : FormalRV.SQIRPort.QState (2 ^ B))
      = FormalRV.Framework.basis_vector (2 ^ B) k := by
  funext i col
  obtain rfl : col = 0 := Subsingleton.elim col 0
  show (if (Fin.cast h.symm i).val = k then (1 : ℂ) else 0)
      = if i.val = k then (1 : ℂ) else 0
  rfl

/-- **The `Shor_initial_state` is the single basis vector `|2^anc⟩`.**  On `m + (n + anc)`
    qubits: the `n`-register value `1`, weighted by the `anc` trailing zero wires
    (`1 · 2^anc + 0`), with the `m` leading zero wires contributing `0`, all wrapped in
    the `(m+n)+anc → m+(n+anc)` associativity cast.  A `basis_vector`-combine chain
    (`kron_vec_of_basis_combine`) plus the `QState.cast` index-preservation above. -/
theorem shor_initial_state_eq_basis (m n anc : Nat) (hn : 0 < n) :
    Shor_initial_state m n anc
      = FormalRV.Framework.basis_vector (2 ^ (m + (n + anc))) (2 ^ anc) := by
  unfold Shor_initial_state
  -- inner: kron_vec (kron_zeros m) (basis_vector (2^n) 1) = basis_vector (2^(m+n)) 1
  have hmn : FormalRV.Framework.kron_vec
        (FormalRV.Framework.kron_zeros m) (FormalRV.Framework.basis_vector (2 ^ n) 1)
      = FormalRV.Framework.basis_vector (2 ^ (m + n)) 1 := by
    rw [show (FormalRV.Framework.kron_zeros m : Matrix (Fin (2 ^ m)) (Fin 1) ℂ)
          = FormalRV.Framework.basis_vector (2 ^ m) 0 from rfl]
    have hc := FormalRV.Framework.kron_vec_of_basis_combine m n
      (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))
      (⟨1, Nat.one_lt_two_pow (by omega)⟩ : Fin (2 ^ n))
    rw [hc]
    congr 1
    show 0 * 2 ^ n + 1 = 1
    omega
  -- outer: kron_vec (basis_vector (2^(m+n)) 1) (kron_zeros anc) = basis_vector (2^((m+n)+anc)) (2^anc)
  have houter : FormalRV.Framework.kron_vec
        (FormalRV.Framework.basis_vector (2 ^ (m + n)) 1)
        (FormalRV.Framework.kron_zeros anc)
      = FormalRV.Framework.basis_vector (2 ^ ((m + n) + anc)) (2 ^ anc) := by
    rw [show (FormalRV.Framework.kron_zeros anc : Matrix (Fin (2 ^ anc)) (Fin 1) ℂ)
          = FormalRV.Framework.basis_vector (2 ^ anc) 0 from rfl]
    have hc := FormalRV.Framework.kron_vec_of_basis_combine (m + n) anc
      (⟨1, Nat.one_lt_two_pow (by omega)⟩ : Fin (2 ^ (m + n)))
      (⟨0, Nat.two_pow_pos anc⟩ : Fin (2 ^ anc))
    rw [hc]
    congr 1
    show 1 * 2 ^ anc + 0 = 2 ^ anc
    omega
  rw [hmn, houter, qstate_cast_basis_vector]

/-- **★ Tier 2.  The prep circuit produces the Shor initial state from `|0…0⟩`.**

      uc_eval (shorInitPrep m n anc) (kron_zeros (m + (n + anc))) = Shor_initial_state m n anc.

    Proved through the `f_to_vec` single-bit-flip bridge: `|0…0⟩ = f_to_vec _ (const false)`
    (`kron_zeros_eq_f_to_vec_false`), then `X` on wire `m+n-1` flips exactly that bit
    (`f_to_vec_X_uc_eval`), and `funbool_to_nat` of the resulting single-set-bit function is
    `2^anc` (MSB-first `funbool_to_nat_update_eq`: `dim − (m+n−1) − 1 = anc`).  The target is
    then `basis_vector (2^(m+(n+anc))) (2^anc)` by `shor_initial_state_eq_basis`.

    Requires `0 < n` (a value `1` in the `n`-register is only meaningful for `n ≥ 1`; for
    `n = 0` the register `basis_vector (2^0) 1` is the zero vector and there is nothing to
    prepare). -/
theorem uc_eval_shorInitPrep (m n anc : Nat) (hn : 0 < n) :
    FormalRV.SQIRPort.uc_eval (shorInitPrep m n anc)
        (FormalRV.Framework.kron_zeros (m + (n + anc)))
      = Shor_initial_state m n anc := by
  -- Unfold SQIRPort.uc_eval to the matrix action, and the circuit to a raw `X`.
  show FormalRV.Framework.uc_eval (BaseUCom.X (m + n - 1) : BaseUCom (m + (n + anc)))
        * FormalRV.Framework.kron_zeros (m + (n + anc))
      = Shor_initial_state m n anc
  set D := m + (n + anc) with hD
  have hw : m + n - 1 < D := by rw [hD]; omega
  -- |0…0⟩ = f_to_vec D (const false); X flips wire (m+n-1).
  rw [FormalRV.Framework.kron_zeros_eq_f_to_vec_false D,
      FormalRV.Framework.f_to_vec_X_uc_eval D (m + n - 1) hw (fun _ => false)]
  -- `!false = true`; f_to_vec = basis_vector at funbool_to_nat, which is 2^anc.
  show FormalRV.Framework.basis_vector (2 ^ D)
        (FormalRV.Framework.funbool_to_nat D
          (FormalRV.Framework.update (fun _ => false) (m + n - 1) true))
      = Shor_initial_state m n anc
  rw [FormalRV.Framework.funbool_to_nat_update_eq D (m + n - 1) hw (fun _ => false) true,
      shor_initial_state_eq_basis m n anc hn]
  congr 1
  -- (funbool_to_nat (m+n-1) (const false)) * 2^(D-(m+n-1)) + 1 * 2^(D-(m+n-1)-1) = 2^anc,
  -- with the first term 0 (const-false) and D - (m+n-1) - 1 = anc.
  have hidx : FormalRV.Framework.funbool_to_nat (m + n - 1) (fun _ => false)
          * 2 ^ (D - (m + n - 1)) + (if true then 1 else 0) * 2 ^ (D - (m + n - 1) - 1)
        + FormalRV.Framework.funbool_to_nat (D - (m + n - 1) - 1)
            (fun p => (fun _ => false) (p + (m + n - 1) + 1))
      = 2 ^ anc := by
    simp only [FormalRV.Framework.funbool_to_nat_const_false, Nat.zero_mul, Nat.zero_add,
      Nat.add_zero, if_true, Nat.one_mul]
    rw [show D - (m + n - 1) - 1 = anc from by rw [hD]; omega]
  exact hidx

/-! ## §4. The fully-prepared circuit: T-cost + semantics together. -/

/-- **★ The fully-prepared circuit fact (Tier 1 + Tier 2 packaged).**  For any embeddable
    unitary body `body : BaseUCom (m + (n + anc))`, the circuit `shorInitPrep ;; body`:
    (1) has the SAME faithful T-cost as `body` alone (prep is T-free), and
    (2) starting from `|0…0⟩`, its prep stage produces exactly `Shor_initial_state m n anc`,
        so the whole circuit can be stated from the all-zeros input.
    This makes state-prep a genuine, charged, T-free part of the resource model. -/
theorem shorInitPrep_fully_prepared (m n anc : Nat) (hn : 0 < n)
    (body : BaseUCom (m + (n + anc))) :
    comTGateCount (Com.useq (Com.embedU (shorInitPrep m n anc)) (Com.embedU body))
        = comTGateCount (Com.embedU body)
      ∧ FormalRV.SQIRPort.uc_eval (shorInitPrep m n anc)
            (FormalRV.Framework.kron_zeros (m + (n + anc)))
          = Shor_initial_state m n anc :=
  ⟨comTGateCount_prepended m n anc (Com.embedU body), uc_eval_shorInitPrep m n anc hn⟩

/-! ## §5. Verifier gate — every headline is axiom-clean
    (axioms ⊆ {propext, Classical.choice, Quot.sound}). -/

-- Tier 1 (the essential resource deliverable).
#verify_clean FormalRV.Shor.Resource.comTGateCount_shorInitPrep
#verify_clean FormalRV.Shor.Resource.comTGateCount_prepended
-- Tier 2 (the prep semantics — CLOSED).
#verify_clean FormalRV.Shor.Resource.shor_initial_state_eq_basis
#verify_clean FormalRV.Shor.Resource.uc_eval_shorInitPrep
-- Fully-prepared circuit (Tier 1 + Tier 2 packaged).
#verify_clean FormalRV.Shor.Resource.shorInitPrep_fully_prepared

end FormalRV.Shor.Resource
