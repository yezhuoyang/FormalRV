/-
  FormalRV.Descent.KronRebracket
  ──────────────────────────────
  **`kronSq` RE-BRACKETING: the `(m+r)+s` ↔ `m+(r+s)` width step, and why one route is forced.**

  The assembly of `PPMSuccessFam.FamPhaseMarginalBridge` needs to apply lemmas stated at the
  `m | r` register split — `PhaseMargExchange.phaseMarg_revPerm`,
  `BitRevCancel.highMarg_bitRevResidual` — to a bracket produced at a DIFFERENT split.
  `FamWidthTransport.fam_stage_mulVec_sqir` delivers

      revPerm W * (c • kronSq M (1 : Square s)) * revPerm W ,
        W = m + r + s,  M : Square (m + r),  s = famAnc …

  i.e. the operator splits at `(m+r) | s` while the marginal splits at `m | (r+s)`.  Both widths are
  `Nat`-equal (`Nat.add_assoc`) and NOT definitionally equal, and `kronSq` has no associativity
  lemma anywhere in the repo (grep-verified: `ShiftBaseCom` has `kronSq_mul`, `kronSq_one`,
  `kronSq_conjTranspose`, `kronSq_add_right`, `kronSq_zero_right`; `WidthTransport` adds
  `kronSq_smul_left`; there is no `kronSq_assoc`).

  ## The two routes, and the one that works

  * **ROUTE (b) — the `generalize … at` / `subst` idiom of `FamWidthBridge.transport_to_famWidth` —
    DOES NOT WORK HERE, and `naive_rw_route_fails` records that in Lean.**  That idiom retypes a
    bound variable whose type mentions the width; it cannot retype `kronSq (kronSq A B) C`, because
    that term's width is not an argument of `kronSq` at all — it is DERIVED from the types of the
    factors (`@kronSq (m+r) s (@kronSq m r A B) C`).  Abstracting the `Nat` `m + r + s` therefore
    leaves the term at the old type, and both `generalize` and `rw` fail with *"result / motive is
    not type correct"*.  The idiom does work for terms whose width IS an explicit argument — which
    is exactly why `scast_revPerm` below is `by subst h; rfl`.

  * **ROUTE (a) — ENTRY-WISE — WORKS, and its statement carries no cast:**
    `kronSq_assoc_apply` compares `kronSq (kronSq A B) C i j` with `kronSq A (kronSq B C) i' j'`
    at indices of the two widths that agree as naturals.  Its whole content is three `Nat`
    identities (`idx_hi`, `idx_mid`, `idx_lo`).

  ## The cast cannot be deleted — but it can be made INERT

  Route (b)'s failure is a real obstruction, not a missing lemma: an equation between
  `Square ((m+r)+s)` and `Square (m+(r+s))` is not well-typed, so SOME reindex must appear.  What
  §2 does is make it harmless: `wcast h : Fin (2^W) ≃ Fin (2^W')` is VALUE-PRESERVING
  (`wcast_val`, `wcast_symm_val`, both `rfl`), so every `Nat`-level index predicate in this
  development — `phaseMarg`'s `j % 2^m`, `bitReverseVal` — is invariant under it, and the reindex
  passes through `mulVec` and through the marginal without residue (`scast_mulVec`,
  `phaseMarg_wcast`, `phaseMarg_scast`).  `scast h` is a `Matrix.submatrix` along that equiv, and
  it is a `*`-, `1`-, `•`- and `revPerm`-homomorphism.

  ## Orientation

  `kronSq`'s FIRST factor is the HIGH block (`ShiftBaseCom.kronSq_apply`), so padding on the RIGHT
  widens the LOW block: the fused high divisor is `2^(r+s)`, not `2^r` (`high_block_pad_right`).
  That orientation is not symmetric — `WidthTransport.naive_pad_high_is_false` is the repo's
  matrix-level proof that swapping the two blocks is genuinely wrong — and §5 pins it decidably
  here too, with negative controls (`#guard`s plus `naive_unfused_high_is_false`,
  `naive_swapped_mid_is_false`).

  ## Honest scope

  * This file is the ALGEBRA of the width step only.  It does not prove
    `PPMSuccessFam.FamPhaseMarginalBridge`, and it says nothing about the clean-control-ancilla
    sector hypothesis, which is irremovable and is carried by the transport lemmas in
    `FamWidthTransport` / `FamWidthBridge`, not here.
  * `phaseMarg_revPerm_resplit` and `phaseMarg_revPerm_pad_residual` are the two composites the
    assembly consumes.  The second shows the padded `bitRevResidual` and the frame reversal
    ANNIHILATE at the fused split, leaving the outcome `w` itself — the `m | (r+s)` form of
    `BitRevCancel.highMarg_bitRevResidual`.  Neither is the bridge.
  * ⚠ `phaseMarg_revPerm_pad_residual` requires the padded residual to be the LEADING factor after
    the `revPerm` frame.  In `FamWidthTransport.fam_stage_mulVec_sqir` the bracket is
    `QFTinv * bitRevResidual … * oracle * npar_H`, so the residual is SECOND; a consumer must first
    split the padded product (`scast_kronSq_pad_mul`) and move the `QFTinv` factor out of the way.
    That commutation is NOT proved here.
  * `scast` is NOT a way to prove a false width identity: it is a bijective reindex, so
    `scast h M = N` is exactly as strong as an entry-wise equality at equal index values.
  * No `sorry`, no `axiom`, no `native_decide`, no `by decide` in any parameter-binding theorem.
-/
import FormalRV.Descent.PhaseMargExchange
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.KronRebracket

open FormalRV.Framework FormalRV.Descent
open FormalRV.Shor.ShiftBaseCom (kronSq kronSq_apply kronSq_mul kronSq_one)
open FormalRV.Descent.Dictionary (revPerm revFin revFin_involutive)
open FormalRV.Descent.WidthTransport (bitRevResidual)
open FormalRV.Descent.PPMSuccess (phaseMarg)

/-! ## §1. The three `Nat` index identities behind the re-bracketing.

With `v` a composite index, `kronSq (kronSq A B) C` reads the blocks as
`(v / 2^s / 2^r, v / 2^s % 2^r, v % 2^s)` and `kronSq A (kronSq B C)` reads them as
`(v / 2^(r+s), v % 2^(r+s) / 2^s, v % 2^(r+s) % 2^s)`.  These three lemmas are the whole content
of associativity. -/

/-- HIGH block: dividing by `2^s` then `2^r` is dividing by `2^(r+s)`. -/
theorem idx_hi (r s v : Nat) : v / 2 ^ s / 2 ^ r = v / 2 ^ (r + s) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm s r]

/-- MIDDLE block: the low `r` bits above `s` are the high `r` bits of the low `r+s` bits. -/
theorem idx_mid (r s v : Nat) : v / 2 ^ s % 2 ^ r = v % 2 ^ (r + s) / 2 ^ s := by
  rw [Nat.add_comm r s, pow_add, Nat.mod_mul_right_div_self]

/-- LOW block: the low `s` bits are unaffected by first truncating to `r+s` bits. -/
theorem idx_lo (r s v : Nat) : v % 2 ^ s = v % 2 ^ (r + s) % 2 ^ s :=
  (Nat.mod_mod_of_dvd v (pow_dvd_pow 2 (Nat.le_add_left s r))).symm

/-! ## §2. The width reindex: value-preserving on indices, a homomorphism on matrices. -/

/-- **The width reindex on indices.**  `wcast h : Fin (2^W) ≃ Fin (2^W')` for `h : W = W'`.  It is
VALUE-PRESERVING (`wcast_val`, `wcast_symm_val`, both `rfl`), which is the property that makes it
inert against every `Nat`-level index predicate used in this development. -/
def wcast {W W' : Nat} (h : W = W') : Fin (2 ^ W) ≃ Fin (2 ^ W') :=
  finCongr (congrArg (2 ^ ·) h)

@[simp] theorem wcast_val {W W' : Nat} (h : W = W') (i : Fin (2 ^ W)) :
    ((wcast h i : Fin (2 ^ W')) : Nat) = (i : Nat) := rfl

@[simp] theorem wcast_symm_val {W W' : Nat} (h : W = W') (i : Fin (2 ^ W')) :
    (((wcast h).symm i : Fin (2 ^ W)) : Nat) = (i : Nat) := rfl

theorem wcast_symm_apply_apply {W W' : Nat} (h : W = W') (i : Fin (2 ^ W)) :
    (wcast h).symm (wcast h i) = i := rfl

theorem wcast_apply_symm_apply {W W' : Nat} (h : W = W') (i : Fin (2 ^ W')) :
    wcast h ((wcast h).symm i) = i := rfl

/-- **The width reindex on operators.**  `scast h M : Square W'` for `M : Square W`, `h : W = W'`.
It is a bijective reindex along `wcast h`, so it loses nothing. -/
noncomputable def scast {W W' : Nat} (h : W = W') (M : Square W) : Square W' :=
  M.submatrix (wcast h).symm (wcast h).symm

theorem scast_apply {W W' : Nat} (h : W = W') (M : Square W) (i j : Fin (2 ^ W')) :
    scast h M i j = M ((wcast h).symm i) ((wcast h).symm j) := rfl

theorem scast_rfl {W : Nat} (M : Square W) : scast rfl M = M := rfl

theorem scast_mul {W W' : Nat} (h : W = W') (M N : Square W) :
    scast h (M * N) = scast h M * scast h N := by
  rw [scast, scast, scast, Matrix.submatrix_mul_equiv]

theorem scast_one {W W' : Nat} (h : W = W') : scast h (1 : Square W) = 1 := by
  rw [scast, Matrix.submatrix_one_equiv]

theorem scast_smul {W W' : Nat} (h : W = W') (c : ℂ) (M : Square W) :
    scast h (c • M) = c • scast h M := rfl

theorem scast_scast_symm {W W' : Nat} (h : W = W') (M : Square W) :
    scast h.symm (scast h M) = M := rfl

theorem scast_symm_scast {W W' : Nat} (h : W = W') (M : Square W') :
    scast h (scast h.symm M) = M := rfl

/-- **The `generalize`/`subst` idiom DOES work when the width is an explicit argument.**
`revPerm W`'s type is determined by its `Nat` argument, so `subst` retypes it — in contrast to
`kronSq`, see `naive_rw_route_fails`. -/
theorem scast_revPerm {W W' : Nat} (h : W = W') : scast h (revPerm W) = revPerm W' := by
  subst h; rfl

/-- The reindex passes through `mulVec`: transporting the operator and the vector together just
relabels the output index. -/
theorem scast_mulVec {W W' : Nat} (h : W = W') (M : Square W) (v : Fin (2 ^ W) → ℂ)
    (i : Fin (2 ^ W')) :
    (scast h M).mulVec (fun j => v ((wcast h).symm j)) i = M.mulVec v ((wcast h).symm i) := by
  simp only [Matrix.mulVec, dotProduct, scast_apply]
  exact Fintype.sum_equiv (wcast h).symm _ _ (fun _ => rfl)

/-! ## §3. ★★ THE RE-BRACKETING. -/

/-- **★★★ `kronSq` ASSOCIATIVITY, ENTRY-WISE — ROUTE (a), NO CAST IN THE STATEMENT.**
The two sides live at `(m+r)+s` and `m+(r+s)`; the hypotheses are that the indices agree as
naturals.  Content: `idx_hi`, `idx_mid`, `idx_lo`. -/
theorem kronSq_assoc_apply {m r s : Nat} (A : Square m) (B : Square r) (C : Square s)
    (i j : Fin (2 ^ (m + r + s))) (i' j' : Fin (2 ^ (m + (r + s))))
    (hi : (i : Nat) = (i' : Nat)) (hj : (j : Nat) = (j' : Nat)) :
    kronSq (kronSq A B) C i j = kronSq A (kronSq B C) i' j' := by
  rw [kronSq_apply, kronSq_apply, kronSq_apply, kronSq_apply]
  have e1 : (kron_vec_high (a := m) (b := r) (kron_vec_high (a := m + r) (b := s) i))
      = kron_vec_high (a := m) (b := r + s) i' :=
    Fin.ext (by show (i : Nat) / 2 ^ s / 2 ^ r = (i' : Nat) / 2 ^ (r + s); rw [idx_hi, hi])
  have e2 : (kron_vec_low (a := m) (b := r) (kron_vec_high (a := m + r) (b := s) i))
      = kron_vec_high (a := r) (b := s) (kron_vec_low (a := m) (b := r + s) i') :=
    Fin.ext (by
      show (i : Nat) / 2 ^ s % 2 ^ r = (i' : Nat) % 2 ^ (r + s) / 2 ^ s
      rw [idx_mid, hi])
  have e3 : (kron_vec_low (a := m + r) (b := s) i)
      = kron_vec_low (a := r) (b := s) (kron_vec_low (a := m) (b := r + s) i') :=
    Fin.ext (by show (i : Nat) % 2 ^ s = (i' : Nat) % 2 ^ (r + s) % 2 ^ s; rw [← idx_lo, hi])
  have f1 : (kron_vec_high (a := m) (b := r) (kron_vec_high (a := m + r) (b := s) j))
      = kron_vec_high (a := m) (b := r + s) j' :=
    Fin.ext (by show (j : Nat) / 2 ^ s / 2 ^ r = (j' : Nat) / 2 ^ (r + s); rw [idx_hi, hj])
  have f2 : (kron_vec_low (a := m) (b := r) (kron_vec_high (a := m + r) (b := s) j))
      = kron_vec_high (a := r) (b := s) (kron_vec_low (a := m) (b := r + s) j') :=
    Fin.ext (by
      show (j : Nat) / 2 ^ s % 2 ^ r = (j' : Nat) % 2 ^ (r + s) / 2 ^ s
      rw [idx_mid, hj])
  have f3 : (kron_vec_low (a := m + r) (b := s) j)
      = kron_vec_low (a := r) (b := s) (kron_vec_low (a := m) (b := r + s) j') :=
    Fin.ext (by show (j : Nat) % 2 ^ s = (j' : Nat) % 2 ^ (r + s) % 2 ^ s; rw [← idx_lo, hj])
  rw [e1, e2, e3, f1, f2, f3, mul_assoc]

/-- **★★★ `kronSq` ASSOCIATIVITY as a matrix identity**, with the (unavoidable, see
`naive_rw_route_fails`) width step carried by the value-preserving reindex `scast`. -/
theorem kronSq_assoc (m r s : Nat) (A : Square m) (B : Square r) (C : Square s) :
    scast (Nat.add_assoc m r s) (kronSq (kronSq A B) C) = kronSq A (kronSq B C) := by
  ext i j
  rw [scast_apply]
  exact kronSq_assoc_apply A B C _ _ i j rfl rfl

/-- The same, read the other way. -/
theorem kronSq_assoc' (m r s : Nat) (A : Square m) (B : Square r) (C : Square s) :
    kronSq (kronSq A B) C = scast (Nat.add_assoc m r s).symm (kronSq A (kronSq B C)) := by
  rw [← kronSq_assoc m r s A B C, scast_scast_symm]

/-- **ORIENTATION.**  `kronSq`'s first factor is the HIGH block, so padding on the RIGHT leaves the
high block's VALUE alone while widening the divisor from `2^r` to `2^(r+s)`.  (The matrix-level
proof that the opposite orientation is wrong is `WidthTransport.naive_pad_high_is_false`.) -/
theorem high_block_pad_right (m r s : Nat) (i : Fin (2 ^ (m + r + s))) :
    (kron_vec_high (a := m) (b := r) (kron_vec_high (a := m + r) (b := s) i))
      = kron_vec_high (a := m) (b := r + s) (wcast (Nat.add_assoc m r s) i) :=
  Fin.ext (by show (i : Nat) / 2 ^ s / 2 ^ r = (i : Nat) / 2 ^ (r + s); rw [idx_hi])

/-! ## §4. ★ THE SPECIALISATIONS THE ASSEMBLY NEEDS. -/

/-- Padding on the right is multiplicative: `kronSq (M*N) 1 = kronSq M 1 * kronSq N 1`. -/
theorem kronSq_pad_mul {m r s : Nat} (M N : Square (m + r)) :
    kronSq (M * N) (1 : Square s) = kronSq M (1 : Square s) * kronSq N (1 : Square s) := by
  rw [kronSq_mul, Matrix.one_mul]

/-- …hence a padded product re-brackets factor by factor. -/
theorem scast_kronSq_pad_mul (m r s : Nat) (M N : Square (m + r)) :
    scast (Nat.add_assoc m r s) (kronSq (M * N) (1 : Square s))
      = scast (Nat.add_assoc m r s) (kronSq M (1 : Square s))
        * scast (Nat.add_assoc m r s) (kronSq N (1 : Square s)) := by
  rw [kronSq_pad_mul, scast_mul]

/-- …and a padded scalar multiple. -/
theorem scast_kronSq_pad_smul (m r s : Nat) (c : ℂ) (M : Square (m + r)) :
    scast (Nat.add_assoc m r s) (kronSq (c • M) (1 : Square s))
      = c • scast (Nat.add_assoc m r s) (kronSq M (1 : Square s)) := by
  rw [FormalRV.Descent.WidthTransport.kronSq_smul_left, scast_smul]

/-- **★★ THE IDENTITIES FUSE.**  An operator padded by `1_r` and then by `1_s` is the SAME operator
padded by `1_(r+s)` — the `kronSq_one` fusion at the re-bracketed split. -/
theorem kronSq_one_pad_fuse (m r s : Nat) (A : Square m) :
    scast (Nat.add_assoc m r s) (kronSq (kronSq A (1 : Square r)) (1 : Square s))
      = kronSq A (1 : Square (r + s)) := by
  rw [kronSq_assoc, kronSq_one]

/-- **★★★ TASK-2 SPECIALISATION.**  `bitRevResidual m r` padded by `1_s` IS `bitRevResidual m (r+s)`:
`kronSq (kronSq (revPerm m) 1_r) 1_s` re-brackets to `kronSq (revPerm m) 1_(r+s)`.  This is what
makes `BitRevCancel.highMarg_bitRevResidual`, stated at the `m | r` split, apply to the bracket. -/
theorem bitRevResidual_pad (m r s : Nat) :
    scast (Nat.add_assoc m r s) (kronSq (bitRevResidual m r) (1 : Square s))
      = bitRevResidual m (r + s) := by
  rw [bitRevResidual, bitRevResidual, kronSq_one_pad_fuse]

/-- The same statement with `bitRevResidual` unfolded, i.e. literally the re-bracketing asked for. -/
theorem kronSq_revPerm_pad (m r s : Nat) :
    scast (Nat.add_assoc m r s) (kronSq (kronSq (revPerm m) (1 : Square r)) (1 : Square s))
      = kronSq (revPerm m) (1 : Square (r + s)) :=
  kronSq_one_pad_fuse m r s (revPerm m)

/-! ## §5. ★★ THE MARGINAL-LEVEL RE-SPLIT — what the assembly actually consumes. -/

/-- `phaseMarg`'s index predicate is a `Nat` condition, so the value-preserving reindex is inert. -/
theorem phaseMarg_wcast {W W' : Nat} (h : W = W') (m w : Nat) (v : Fin (2 ^ W) → ℂ) :
    phaseMarg m w v = phaseMarg m w (fun j => v ((wcast h).symm j)) := by
  unfold phaseMarg
  exact Fintype.sum_equiv (wcast h) _ _ (fun _ => rfl)

/-- …hence a marginal of `M.mulVec v` may be recomputed at the transported width. -/
theorem phaseMarg_scast {W W' : Nat} (h : W = W') (m w : Nat) (M : Square W)
    (v : Fin (2 ^ W) → ℂ) :
    phaseMarg m w (M.mulVec v)
      = phaseMarg m w ((scast h M).mulVec (fun j => v ((wcast h).symm j))) := by
  rw [phaseMarg_wcast h m w (M.mulVec v)]
  exact congrArg (phaseMarg m w) (funext fun i => (scast_mulVec h M v i).symm)

/-- **★★★★ THE RE-SPLIT AT THE MARGINAL.**  A `revPerm`-fronted operator at width `m+r+s` —
the shape `FamWidthTransport.fam_stage_mulVec_sqir` delivers — has its LOW-`m`-bit `phaseMarg`
equal to the HIGH-block marginal at the FUSED split `m | (r+s)`.  This is the step that lets
`PhaseMargExchange.phaseMarg_revPerm` (stated at `m | r`) reach a bracket built at `(m+r) | s`. -/
theorem phaseMarg_revPerm_resplit (m r s : Nat) (X : Square (m + r + s))
    (ψ : Fin (2 ^ (m + r + s)) → ℂ) (w : Fin (2 ^ m)) :
    phaseMarg m (w : Nat) ((revPerm (m + r + s) * X).mulVec ψ)
      = BitRevCancel.highMarg m (r + s) (revFin m w)
          ((scast (Nat.add_assoc m r s) X).mulVec
            (fun j => ψ ((wcast (Nat.add_assoc m r s)).symm j))) := by
  rw [phaseMarg_scast (Nat.add_assoc m r s) m (w : Nat) (revPerm (m + r + s) * X) ψ,
      scast_mul, scast_revPerm, ← Matrix.mulVec_mulVec,
      PhaseMargExchange.phaseMarg_revPerm m (r + s)]

/-- **(b4) AT THE FUSED SPLIT.**  `BitRevCancel.highMarg_bitRevResidual` applied to the PADDED
residual: the padding is absorbed by `bitRevResidual_pad`. -/
theorem highMarg_bitRevResidual_pad (m r s : Nat) (v : Fin (2 ^ (m + (r + s))) → ℂ)
    (w : Fin (2 ^ m)) :
    BitRevCancel.highMarg m (r + s) w
        ((scast (Nat.add_assoc m r s) (kronSq (bitRevResidual m r) (1 : Square s))).mulVec v)
      = BitRevCancel.highMarg m (r + s) (revFin m w) v := by
  rw [bitRevResidual_pad, BitRevCancel.highMarg_bitRevResidual]

/-- **★★★★ THE PADDED RESIDUAL AND THE FRAME REVERSAL ANNIHILATE.**  For a bracket whose leading
factor (after the `revPerm` frame) is the PADDED `bitRevResidual m r`, the two bit reversals cancel
and the marginal is read at the outcome `w` ITSELF — no `revFin` left.  This is
`BitRevCancel.highMarg_bitRevResidual` in the `m | (r+s)` form the bracket needs, and it is why
(b4) is matched rather than eliminated. -/
theorem phaseMarg_revPerm_pad_residual (m r s : Nat) (Y : Square (m + r + s))
    (ψ : Fin (2 ^ (m + r + s)) → ℂ) (w : Fin (2 ^ m)) :
    phaseMarg m (w : Nat)
        ((revPerm (m + r + s) * (kronSq (bitRevResidual m r) (1 : Square s) * Y)).mulVec ψ)
      = BitRevCancel.highMarg m (r + s) w
          ((scast (Nat.add_assoc m r s) Y).mulVec
            (fun j => ψ ((wcast (Nat.add_assoc m r s)).symm j))) := by
  rw [phaseMarg_revPerm_resplit m r s _ ψ w, scast_mul, ← Matrix.mulVec_mulVec,
      highMarg_bitRevResidual_pad, revFin_involutive]

/-- **THE RE-SPLIT, LANDING ON THE BRIDGE'S OWN CONVENTION.**  Same as
`phaseMarg_revPerm_resplit`, chained through `BornBitRevCancel.prob_partial_meas_eq_highMarg`, so
the right-hand side is a SQIR `prob_partial_meas` at the bit-reversed outcome.  `Θ` is taken as a
parameter with its column pinned by `hΘ`, which is how a consumer holding its own final state
(e.g. `WholeProgramExact.finalStateOfOp`) uses this. -/
theorem phaseMarg_revPerm_resplit_prob (m r s : Nat) (X : Square (m + r + s))
    (ψ : Fin (2 ^ (m + r + s)) → ℂ) (w : Fin (2 ^ m))
    (Θ : FormalRV.SQIRPort.QState (2 ^ (m + (r + s))))
    (hΘ : ∀ i, Θ i 0
            = (scast (Nat.add_assoc m r s) X).mulVec
                (fun j => ψ ((wcast (Nat.add_assoc m r s)).symm j)) i) :
    phaseMarg m (w : Nat) ((revPerm (m + r + s) * X).mulVec ψ)
      = FormalRV.SQIRPort.prob_partial_meas
          (FormalRV.SQIRPort.basis_vector (2 ^ m) ((revFin m w : Fin (2 ^ m)) : Nat)) Θ := by
  rw [phaseMarg_revPerm_resplit m r s X ψ w,
      BornBitRevCancel.prob_partial_meas_eq_highMarg m (r + s) Θ (revFin m w)]
  exact congrArg (BitRevCancel.highMarg m (r + s) (revFin m w)) (funext (fun i => (hΘ i).symm))

/-! ## §6. ★ ROUTE (b) ON THE RECORD, AND THE NEGATIVE CONTROLS.

The `#guard`s sweep the index arithmetic of §1 and of `bitRevResidual_pad` at toy widths, each
paired with a wrong re-bracketing that must FAIL decidably.  Sweeping (not one pair) is deliberate:
at `r = s` several of the wrong forms coincide with the right one. -/

set_option linter.unusedVariables false in
/-- **ROUTE (b)'S FAILURE, MACHINE-CHECKED.**  The `generalize`/`subst`-style rewrite of the width
cannot retype a `kronSq` term, so the naive `rw [Nat.add_assoc]` on the associativity goal fails.
Recorded as a theorem so the claim in this file's header cannot be re-asserted from prose alone
(the repo's convention, cf. `FamWidthBridge.fam_stage_applies_at_famWidth`).

⚠ Honest reading: this says the NAIVE rewrite fails, i.e. route (b) does not apply to `kronSq`.
It does not say associativity is unprovable — `kronSq_assoc` above proves it via route (a). -/
theorem naive_rw_route_fails (m r s : Nat) (A : Square m) (B : Square r) (C : Square s) : True := by
  fail_if_success
    (have _h : HEq (kronSq (kronSq A B) C) (kronSq A (kronSq B C)) := by rw [Nat.add_assoc m r s])
  trivial

/-- The three index identities, as one decidable predicate. -/
private def okTriple (r s v : Nat) : Bool :=
  (v / 2 ^ s / 2 ^ r == v / 2 ^ (r + s))
    && (v / 2 ^ s % 2 ^ r == v % 2 ^ (r + s) / 2 ^ s)
    && (v % 2 ^ s == v % 2 ^ (r + s) % 2 ^ s)

#guard (List.range (2 ^ 3)).all (okTriple 1 1)
#guard (List.range (2 ^ 4)).all (okTriple 1 2)
#guard (List.range (2 ^ 4)).all (okTriple 2 1)
#guard (List.range (2 ^ 5)).all (okTriple 2 2)

-- NEGATIVE CONTROL 1: high block WITHOUT widening the divisor (`2^r` instead of `2^(r+s)`).
#guard ! (List.range (2 ^ 3)).all (fun v => v / 2 ^ 1 / 2 ^ 1 == v / 2 ^ 1)
-- NEGATIVE CONTROL 2: middle block read with the inner divisor `r` instead of `s` — the `B`/`C`
-- orientation swapped inside the fused low block.  Needs `r ≠ s` to be visible.
#guard ! (List.range (2 ^ 4)).all (fun v => v / 2 ^ 2 % 2 ^ 1 == v % 2 ^ (1 + 2) / 2 ^ 1)
-- NEGATIVE CONTROL 3: low block read off the fused HIGH side.
#guard ! (List.range (2 ^ 4)).all (fun v => v % 2 ^ 2 == v / 2 ^ (1 + 2))

/-- The residual's index action, computed through the `(m+r) | s` bracket. -/
private def padResIdx (m r s v : Nat) : Nat :=
  (bitReverseVal m (v / 2 ^ s / 2 ^ r) * 2 ^ r + v / 2 ^ s % 2 ^ r) * 2 ^ s + v % 2 ^ s

/-- The residual's index action, computed through the FUSED `m | (r+s)` bracket. -/
private def fusedResIdx (m r s v : Nat) : Nat :=
  bitReverseVal m (v / 2 ^ (r + s)) * 2 ^ (r + s) + v % 2 ^ (r + s)

#guard (List.range (2 ^ 4)).all (fun v => padResIdx 2 1 1 v == fusedResIdx 2 1 1 v)
#guard (List.range (2 ^ 5)).all (fun v => padResIdx 3 1 1 v == fusedResIdx 3 1 1 v)
#guard (List.range (2 ^ 5)).all (fun v => padResIdx 2 2 1 v == fusedResIdx 2 2 1 v)
#guard (List.range (2 ^ 5)).all (fun v => padResIdx 2 1 2 v == fusedResIdx 2 1 2 v)

-- NEGATIVE CONTROL 4: reversing `m+r` bits instead of `m` — the residual on the wrong block.
#guard ! (List.range (2 ^ 4)).all
  (fun v => padResIdx 2 1 1 v == bitReverseVal 3 (v / 2 ^ 1) * 2 ^ 1 + v % 2 ^ 1)
-- NEGATIVE CONTROL 5: no reversal at all — the padded residual is NOT the identity, matching
-- `WidthTransport.bitRevResidual_ne_one`.
#guard ! (List.range (2 ^ 4)).all (fun v => padResIdx 2 1 1 v == v)

/-- NEGATIVE CONTROL 1, as a theorem: the un-widened high block is a genuinely different map. -/
theorem naive_unfused_high_is_false : ¬ (∀ v : Nat, v / 2 ^ 1 / 2 ^ 1 = v / 2 ^ 1) :=
  fun h => absurd (h 4) (by norm_num)

/-- NEGATIVE CONTROL 2, as a theorem: the middle block is read with the divisor `2^s`, not `2^r`. -/
theorem naive_swapped_mid_is_false :
    ¬ (∀ v : Nat, v / 2 ^ 2 % 2 ^ 1 = v % 2 ^ (1 + 2) / 2 ^ 1) :=
  fun h => absurd (h 2) (by norm_num)

/-! ## §7. Gates. -/

#verify_clean FormalRV.Descent.KronRebracket.idx_hi
#verify_clean FormalRV.Descent.KronRebracket.idx_mid
#verify_clean FormalRV.Descent.KronRebracket.idx_lo
#verify_clean FormalRV.Descent.KronRebracket.wcast_val
#verify_clean FormalRV.Descent.KronRebracket.wcast_symm_val
#verify_clean FormalRV.Descent.KronRebracket.wcast_symm_apply_apply
#verify_clean FormalRV.Descent.KronRebracket.wcast_apply_symm_apply
#verify_clean FormalRV.Descent.KronRebracket.scast_apply
#verify_clean FormalRV.Descent.KronRebracket.scast_rfl
#verify_clean FormalRV.Descent.KronRebracket.scast_mul
#verify_clean FormalRV.Descent.KronRebracket.scast_one
#verify_clean FormalRV.Descent.KronRebracket.scast_smul
#verify_clean FormalRV.Descent.KronRebracket.scast_scast_symm
#verify_clean FormalRV.Descent.KronRebracket.scast_symm_scast
#verify_clean FormalRV.Descent.KronRebracket.scast_revPerm
#verify_clean FormalRV.Descent.KronRebracket.scast_mulVec
#verify_clean FormalRV.Descent.KronRebracket.kronSq_assoc_apply
#verify_clean FormalRV.Descent.KronRebracket.kronSq_assoc
#verify_clean FormalRV.Descent.KronRebracket.kronSq_assoc'
#verify_clean FormalRV.Descent.KronRebracket.high_block_pad_right
#verify_clean FormalRV.Descent.KronRebracket.kronSq_pad_mul
#verify_clean FormalRV.Descent.KronRebracket.scast_kronSq_pad_mul
#verify_clean FormalRV.Descent.KronRebracket.scast_kronSq_pad_smul
#verify_clean FormalRV.Descent.KronRebracket.kronSq_one_pad_fuse
#verify_clean FormalRV.Descent.KronRebracket.bitRevResidual_pad
#verify_clean FormalRV.Descent.KronRebracket.kronSq_revPerm_pad
#verify_clean FormalRV.Descent.KronRebracket.phaseMarg_wcast
#verify_clean FormalRV.Descent.KronRebracket.phaseMarg_scast
#verify_clean FormalRV.Descent.KronRebracket.phaseMarg_revPerm_resplit
#verify_clean FormalRV.Descent.KronRebracket.highMarg_bitRevResidual_pad
#verify_clean FormalRV.Descent.KronRebracket.phaseMarg_revPerm_pad_residual
#verify_clean FormalRV.Descent.KronRebracket.phaseMarg_revPerm_resplit_prob
#verify_clean FormalRV.Descent.KronRebracket.naive_rw_route_fails
#verify_clean FormalRV.Descent.KronRebracket.naive_unfused_high_is_false
#verify_clean FormalRV.Descent.KronRebracket.naive_swapped_mid_is_false

end FormalRV.Descent.KronRebracket
