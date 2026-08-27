/-
  FormalRV.PPM.Proofs.LadderArity
  ───────────────────────────────
  **THE CNOT PARITY LADDER AT ARBITRARY ARITY — one rung per Pauli factor.**

  `ToCirc.measPCircAtWire` emits, for `measure P₁ P₂ … P_k -> m`, a ladder with ONE `CX` per factor:

      lad = ws.foldl (fun acc w => acc ; CX w measAnc)     ws = the wires `P` names
      unl = ws.reverse.foldl (…)                            the same rungs, reversed

  `PauliProjectors.ladder2_conj_padZ` proves the `k = 2` case, which is all a single-factor data
  axis needs (`Z_q ⊗ Z_anc`).  Every OTHER gadget in the corpus measures a TWO-factor data axis
  (`Z_c X_t ⊗ Z_anc`, three rungs), and a `CCX` would measure a three-factor one (four rungs).

  ## ⚠ WHY THIS IS A THEOREM AND NOT A CONJUGATION

  An `X` factor is handled by the lowering's basis change (`fromZBasis .x = H w`), so it costs a
  conjugation.  An EXTRA FACTOR is not: it adds a rung to the ladder, and the ladder's correctness
  is an induction over the rung list.  This file does that induction once, at every arity.

  ## ★ THE TWO INGREDIENTS, BOTH ALREADY PROVED

  * `cnot_conj_padZ`  — one rung turns `Z_M` into `Z_w · Z_M`   (the step)
  * `cnot_comm_padZ`  — a rung commutes with `Z_v` for any `v ≠ M`  (so the accumulated product
    survives the next rung — note `v = w` IS allowed, `Z` on the control commutes with the gate)
-/
import FormalRV.PPM.Proofs.PauliProjectors

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.PPM.Proofs.LadderArity

open FormalRV.Framework
open FormalRV.BQAlgo
open Matrix
open FormalRV.PPM.Proofs.PauliProjectors

/-! ## §1 THE LADDER, ITS REVERSE, AND THE PAULI PRODUCT -/

/-- The latch: `CX w₁ M ; CX w₂ M ; …`, as a matrix (last applied is leftmost). -/
noncomputable def ladder (dim M : Nat) : List Nat → Square dim
  | []      => 1
  | w :: ws => ladder dim M ws * ueval_cnot dim w M

/-- The unlatch: the same rungs in reverse order. -/
noncomputable def ladderRev (dim M : Nat) : List Nat → Square dim
  | []      => 1
  | w :: ws => ueval_cnot dim w M * ladderRev dim M ws

/-- `Z_{w₁} · Z_{w₂} · …` — the data half of the measured axis. -/
noncomputable def padZprod (dim : Nat) : List Nat → Square dim
  | []      => 1
  | w :: ws => pad_u dim w σz * padZprod dim ws

/-! ## §2 THE ACCUMULATED AXIS SURVIVES THE NEXT RUNG -/

theorem ladder_comm_padZ (dim M v : Nat) (hM : M < dim) (hv : v < dim) (hvM : v ≠ M) :
    ∀ ws : List Nat, (∀ w ∈ ws, w < dim) → (∀ w ∈ ws, w ≠ M) →
      ladder dim M ws * pad_u dim v σz = pad_u dim v σz * ladder dim M ws := by
  intro ws
  induction ws with
  | nil => intro _ _; rw [ladder, Matrix.one_mul, Matrix.mul_one]
  | cons w ws ih =>
      intro hlt hne
      have hw : w < dim := hlt w List.mem_cons_self
      have hwM : w ≠ M := hne w List.mem_cons_self
      have hlt' : ∀ x ∈ ws, x < dim := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have hne' : ∀ x ∈ ws, x ≠ M := fun x hx => hne x (List.mem_cons_of_mem _ hx)
      have hstep := cnot_comm_padZ dim w M v hw hM hv hwM hvM
      rw [ladder, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, ih hlt' hne', Matrix.mul_assoc]

theorem ladderRev_comm_padZ (dim M v : Nat) (hM : M < dim) (hv : v < dim) (hvM : v ≠ M) :
    ∀ ws : List Nat, (∀ w ∈ ws, w < dim) → (∀ w ∈ ws, w ≠ M) →
      ladderRev dim M ws * pad_u dim v σz = pad_u dim v σz * ladderRev dim M ws := by
  intro ws
  induction ws with
  | nil => intro _ _; rw [ladderRev, Matrix.one_mul, Matrix.mul_one]
  | cons w ws ih =>
      intro hlt hne
      have hw : w < dim := hlt w List.mem_cons_self
      have hwM : w ≠ M := hne w List.mem_cons_self
      have hlt' : ∀ x ∈ ws, x < dim := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have hne' : ∀ x ∈ ws, x ≠ M := fun x hx => hne x (List.mem_cons_of_mem _ hx)
      have hstep := cnot_comm_padZ dim w M v hw hM hv hwM hvM
      rw [ladderRev, Matrix.mul_assoc, ih hlt' hne', ← Matrix.mul_assoc, hstep, Matrix.mul_assoc]

/-! ## §3 ★★★★★★ **THE LADDER AT ANY ARITY**

    ladder ws · Z_M · ladderRev ws  =  (Z_{w₁} … Z_{w_k}) · Z_M

★ `PauliProjectors.ladder2_conj_padZ` is the `ws = [Q, A]` case.  This is every case. -/

theorem ladder_conj_padZ (dim M : Nat) (hM : M < dim) :
    ∀ ws : List Nat, (∀ w ∈ ws, w < dim) → (∀ w ∈ ws, w ≠ M) →
      ladder dim M ws * pad_u dim M σz * ladderRev dim M ws
        = padZprod dim ws * pad_u dim M σz := by
  intro ws
  induction ws with
  | nil =>
      intro _ _
      rw [ladder, ladderRev, padZprod, Matrix.one_mul, Matrix.mul_one]
  | cons w ws ih =>
      intro hlt hne
      have hw : w < dim := hlt w List.mem_cons_self
      have hwM : w ≠ M := hne w List.mem_cons_self
      have hlt' : ∀ x ∈ ws, x < dim := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have hne' : ∀ x ∈ ws, x ≠ M := fun x hx => hne x (List.mem_cons_of_mem _ hx)
      have hrung := cnot_conj_padZ dim w M hw hM hwM
      calc ladder dim M (w :: ws) * pad_u dim M σz * ladderRev dim M (w :: ws)
          = ladder dim M ws
              * (ueval_cnot dim w M * pad_u dim M σz * ueval_cnot dim w M)
              * ladderRev dim M ws := by
            rw [ladder, ladderRev]
            simp only [Matrix.mul_assoc]
        _ = ladder dim M ws * (pad_u dim w σz * pad_u dim M σz) * ladderRev dim M ws := by
            rw [hrung]
        _ = pad_u dim w σz * (ladder dim M ws * pad_u dim M σz * ladderRev dim M ws) := by
            rw [← Matrix.mul_assoc, ladder_comm_padZ dim M w hM hw hwM ws hlt' hne']
            simp only [Matrix.mul_assoc]
        _ = pad_u dim w σz * (padZprod dim ws * pad_u dim M σz) := by
            rw [ih hlt' hne']
        _ = padZprod dim (w :: ws) * pad_u dim M σz := by
            rw [padZprod]
            simp only [Matrix.mul_assoc]

/-! ## §4 ⚠ ANTI-VACUITY — the two-rung case really is the one already proved -/

theorem ladder_two_agrees (dim Q A M : Nat) :
    ladder dim M [Q, A] = ueval_cnot dim A M * ueval_cnot dim Q M := by
  rw [ladder, ladder, ladder, Matrix.one_mul]

theorem ladderRev_two_agrees (dim Q A M : Nat) :
    ladderRev dim M [Q, A] = ueval_cnot dim Q M * ueval_cnot dim A M := by
  rw [ladderRev, ladderRev, ladderRev, Matrix.mul_one]

#print axioms ladder_conj_padZ
#print axioms ladder_two_agrees

end FormalRV.PPM.Proofs.LadderArity
