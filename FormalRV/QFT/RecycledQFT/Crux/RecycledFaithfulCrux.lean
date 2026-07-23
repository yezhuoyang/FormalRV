/-
  FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux
  ════════════════════════════════════════════════════════════════════════════
  THE CANONICAL INTERFACE for the cross-dimensional recycled-QFT identity (round: DEFINITIONS + a
  target STATEMENT only, no hard proofs).

  ── WHAT THIS FILE LOCKS ──  The reviewed canonical design for a `pkCore`-parametric (a LOCAL phase-kick
  core on the small frame `1 + T`) recycled-QFT faithfulness identity:

    • `embRec` / `embCoh` — the two canonical wire embeddings of the small `1 + T` core frame into the
      full `1 + (w + T)` frame (reused control wire `0` and the `w` records `[1, 1+w)` interleaved with the
      `T` work wires `[1+w, 1+w+T)`).  `pkRec` / `pkCoh` are the `map_qubits`-relocated phase-kicks.
    • `recCanon` / `angCanon` — the canonical record-wire layout (`rec k = 1 + k`) and QFT angles
      (`ladderAngleAt 1 k (1 + j)`).
    • `freshRecords` / `freshInput` — the fresh `|0⟩_0 ⊗ |0…0⟩_records ⊗ ρ_work` input.
    • `distStageFaithful` / `distCountdownFaithful` — the DISTINCT-WIRE intermediate as a REAL `BaseCom`
      (enables a direct `h2foldAt` later).
    • `RecMarginalIdentityFaithfulCore` — the all-index diagonal TARGET (`def : Prop`, UNPROVED this round).

  ── SCOPE (this round) ──  DEFINITIONS + the target Prop.  Everything TYPECHECKS.  The target Prop is a
  `def : Prop` (NOT a `sorry`-ed theorem).  No hard proofs.

  Kernel-clean: no `sorry` / `native_decide` / `admit` / new axiom.  (Only the OPTIONAL sanity lemma, if
  proved, needs `#verify_clean`; the target is a `def`.)
-/
import FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT
import FormalRV.QFT.RecycledQFT.Support.SwapRelocation
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux

open FormalRV.Framework
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT
open FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
open FormalRV.SQIRPort (map_qubits)
open FormalRV.Shor.ShiftBaseCom (kronSq)

/-! ### §1 — the two canonical wire embeddings + the relocated phase-kicks.

The LOCAL phase-kick core `pkCore : Nat → BaseUCom (1 + T)` acts on the small frame with wire `0` the
control and wires `1..T` the work.  The full frame is `1 + (w + T)`: wire `0` the reused control,
`[1, 1+w)` the `w` record wires, `[1+w, 1+w+T)` the `T` work wires.

* `embRec` — the RECYCLED embedding: core wire `0 → 0` (the reused control), core work wire `j → w + j`
  (so `1..T → 1+w..w+T`, the work block).
* `embCoh` — the COHERENT embedding for stage `k`: core wire `0 → 1 + k` (the record/control wire for
  stage `k`), core work wire `j → w + j` (the SAME work block).
-/

/-- The RECYCLED wire embedding of the `1 + T` core into `1 + (w + T)`: control `0 → 0`, work `j → w + j`. -/
def embRec (w T : Nat) : Nat → Nat := fun j => if j = 0 then 0 else w + j

/-- The COHERENT wire embedding (stage `k`) of the `1 + T` core into `1 + (w + T)`: control `0 → 1 + k`
    (record/control wire for stage `k`), work `j → w + j` (same work block). -/
def embCoh (w T k : Nat) : Nat → Nat := fun j => if j = 0 then 1 + k else w + j

/-- The RECYCLED phase-kick on the full frame: `pkCore k` reindexed by `embRec` (control stays wire `0`). -/
noncomputable def pkRec (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) :
    BaseUCom (1 + (w + T)) :=
  map_qubits (embRec w T) (pkCore k)

/-- The COHERENT phase-kick on the full frame: `pkCore k` reindexed by `embCoh … k` (control relocated to
    record wire `1 + k`). -/
noncomputable def pkCoh (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) :
    BaseUCom (1 + (w + T)) :=
  map_qubits (embCoh w T k) (pkCore k)

/-! ### §2 — the canonical record layout + angles. -/

/-- The canonical record-wire layout: stage `k`'s record wire is `1 + k` (the record block `[1, 1+w)`). -/
def recCanon : Nat → Nat := fun k => 1 + k

/-- The canonical QFT angles: `angCanon k j = ladderAngleAt 1 k (1 + j)` (base `1`, so the record block
    starts at absolute wire `1`). -/
noncomputable def angCanon : Nat → Nat → ℝ := fun k j => ladderAngleAt 1 k (1 + j)

/-! ### §3 — the fresh input `|0⟩_0 ⊗ |0…0⟩_records ⊗ ρ_work`.

`freshRecords w T ρ = |0⟩⟨0|^{⊗w} ⊗ ρ : Square (w + T)` — the `w` fresh record wires (each `|0⟩⟨0|`),
tensored with the work density `ρ`.  Recursion on `w`, prepending one `kronSq proj0` per record wire.

The recursive step produces `kronSq proj0 (freshRecords w T ρ) : Square (1 + (w + T))`, but the target
type at `w + 1` is `Square ((w + 1) + T)`.  These are NOT defeq (`Nat.add` recurses on its second
argument), so we insert an explicit `cast` along the arithmetic proof `1 + (w + T) = (w + 1) + T`. -/

/-- `|0⟩⟨0|^{⊗w} ⊗ ρ : Square (w + T)`.  The `w` fresh record wires (`|0⟩⟨0|` each) tensored with the
    work density `ρ`.  Recursion on `w`; the step's `Nat.add`-assoc mismatch (`1 + (w+T)` vs `(w+1)+T`)
    is handled by an explicit `cast` along `(rfl-provable) Nat.add` reassociation (`Nat.add_right_comm`
    / `omega`). -/
noncomputable def freshRecords (w T : Nat) (ρ : Square T) : Square (w + T) :=
  match w with
  | 0 => cast (by rw [show (0 : Nat) + T = T by omega]) ρ
  | w + 1 =>
      cast (by rw [show (1 : Nat) + (w + T) = (w + 1) + T by omega])
        (kronSq proj0 (freshRecords w T ρ) : Square (1 + (w + T)))

/-- The fresh full-frame input `|0⟩_0 ⊗ |0…0⟩_records ⊗ ρ_work : DensityMat (1 + (w + T))`.  Wire `0`
    (reused control) AND all `w` record wires are `|0⟩`; the work block carries `ρ_work`. -/
noncomputable def freshInput (w T : Nat) (ρ_work : Square T) : DensityMat (1 + (w + T)) :=
  kronSq proj0 (freshRecords w T ρ_work)

/-! ### §4 — the DISTINCT-WIRE intermediate as a REAL `BaseCom`.

Per the reviewed design, the distinct-wire intermediate is a REAL `BaseCom (1 + (w + T))` (NOT a matrix
channel) so that a direct `h2foldAt` reduction is available in a later round.  Each stage is
`H (1 + k) ; pkCoh k ; scStageAt (1+(w+T)) 1 w k` — the coherent H-prep on control wire `1 + k`, the
relocated phase-kick, and one offset semi-classical stage on the record sub-register at base `1`. -/

/-- One DISTINCT-WIRE faithful stage: `H (1 + k) ; embedU (pkCoh k) ; scStageAt (1+(w+T)) 1 w k`. -/
noncomputable def distStageFaithful (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) :
    BaseCom (1 + (w + T)) :=
  Com.useq (Com.embedU (BaseUCom.H (1 + k)))
    (Com.useq (Com.embedU (pkCoh w T pkCore k)) (scStageAt (1 + (w + T)) 1 w k))

/-- The DISTINCT-WIRE faithful COUNTDOWN: stages `k = n-1 … 0` in countdown order. -/
noncomputable def distCountdownFaithful (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    Nat → BaseCom (1 + (w + T))
  | 0 => Com.cskip
  | k + 1 => Com.useq (distStageFaithful w T pkCore k) (distCountdownFaithful w T pkCore k)

/-! ### §5 — the all-index diagonal TARGET Prop (UNPROVED this round).

`RecMarginalIdentityFaithfulCore` states that, for EVERY diagonal index `idx`, the recycled faithful
countdown `recCountdownFaithful … (pkRec …)` on the fresh input equals the COHERENT countdown
`coherentCountdownAt (1+(w+T)) 1 w w` on the coherent phase-kicked input `coherentPrepInput (pkCoh …)`.

This is the `pkCore`-parametric canonical target.  We do NOT prove it this round — it is a `def : Prop`
left as the interface for the hard cross-dimensional proof in later rounds.  (`recCountdownFaithful`'s
signature: `recCountdownFaithful (dim) w ang rec pk : Nat → BaseCom dim`, so we supply
`angCanon`, `recCanon`, `pkRec w T pkCore` and run all `w` stages.  `coherentPrepInput`'s `τ` arg is
`freshRecords w T ρ_work`, so `kronSq proj0 τ = freshInput w T ρ_work`.) -/

/-- **★ THE ALL-INDEX DIAGONAL TARGET (`def : Prop`, UNPROVED).**  For every diagonal index `idx`, the
    recycled faithful countdown on the fresh input equals the coherent countdown on the coherent
    phase-kicked input.  The canonical `pkCore`-parametric faithfulness Prop; left as the interface. -/
def RecMarginalIdentityFaithfulCore (w T : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (ρ_work : Square T) : Prop :=
  ∀ idx : Fin (2 ^ (1 + (w + T))),
    (BaseCom.c_eval
        (recCountdownFaithful (dim := 1 + (w + T)) w angCanon recCanon (pkRec w T pkCore) w)
        (freshInput w T ρ_work)) idx idx
      = (BaseCom.c_eval
          (Com.embedU (coherentCountdownAt (1 + (w + T)) 1 w w))
          (coherentPrepInput (pkCoh w T pkCore) (freshRecords w T ρ_work))) idx idx

/-! ### §6 — F1: THE RECORD-RESET CHANNEL = SWAP-AFTER-MEASURE (record-|0⟩ density).

The recycled analog of `SwapRelocation.swap_measure_relocate` (F3).  On a density whose record wire
`r` is `|0⟩`, the RECORD-RESET channel `Com.meas 0 (recordResetBody 0 r) cskip` — which measures wire
`0`, copies the outcome to the fresh record wire `r`, and re-prepares `0` to `|0⟩` — is EXACTLY the
SWAP-after-measure channel `SWAP 0 r ∘ measure 0`.  Numerically validated exact (error 0.0).

Proof is branch-by-branch after expanding both sides into a `|1⟩`-branch + a `|0⟩`-branch.
-/

open FormalRV.Framework
open FormalRV.QFT.RecycledQFT.Support.SwapRelocation (BitFixed bitFixed_left bitFixed_right
  swap_self_adjoint swapFn swapFn_involutive swap_fixes_bitFixed_zero)

/-- **Generic conjugation transport.**  If two operators `U`, `S` agree post-composed with a block `B`
    (`U * B = S * B`) and `S` is self-adjoint, then they conjugate the sandwiched density `B ρ Bᴴ`
    identically: `U · (B ρ Bᴴ) · Uᴴ = S · (B ρ Bᴴ) · S`.  A small, fast matrix-algebra fact reused by the
    |1⟩ branch.  (Uses `Uᴴ` via `(U B)ᴴ = Bᴴ Uᴴ` so `U·B = S·B` transports to the adjoint side too.) -/
theorem conj_transport {dim : Nat} (U S B ρ : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ)
    (hUS : U * B = S * B) (hSself : S.conjTranspose = S) :
    U * (B * ρ * B.conjTranspose) * U.conjTranspose
      = S * (B * ρ * B.conjTranspose) * S := by
  have hUST : B.conjTranspose * U.conjTranspose = B.conjTranspose * S.conjTranspose := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hUS]
  calc U * (B * ρ * B.conjTranspose) * U.conjTranspose
      = (U * B) * ρ * (B.conjTranspose * U.conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = (S * B) * ρ * (B.conjTranspose * S.conjTranspose) := by rw [hUS, hUST]
    _ = S * (B * ρ * B.conjTranspose) * S.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = S * (B * ρ * B.conjTranspose) * S := by rw [hSself]

/-- **The |1⟩-branch operator identity** (on the record-`|0⟩` support).  With
    `U = uc_eval (X 0) · uc_eval (CNOT 0 r)`, both `U` and `SWAP 0 r` send the `(wire 0 = 1, wire r = 0)`
    computational subspace identically: `(0↦1, r↦0) ↦ (0↦0, r↦1)`.  Formally, post-composed with the
    product projector `proj 0 true · proj r false` (which selects exactly that subspace),
    `U · proj 0 true · proj r false = SWAP 0 r · proj 0 true · proj r false`.  Proven column-by-column
    via `matrix_eq_of_f_to_vec_action`: on a surviving column (`f 0 = true`, `f r = false`), `CNOT 0 r`
    flips `r` to `1` (`xor false true`), `X 0` resets `0` to `false`, matching `SWAP 0 r`'s double-update. -/
theorem recordReset_U_eq_swap_on_support {dim : Nat} (r : Nat) (hd : 0 < dim) (hr : r < dim)
    (hr0 : (0 : Nat) ≠ r) :
    (uc_eval (BaseUCom.X 0 : BaseUCom dim) * uc_eval (BaseUCom.CNOT 0 r : BaseUCom dim))
        * BaseUCom.proj 0 dim true * BaseUCom.proj r dim false
      = uc_eval (BaseUCom.SWAP 0 r : BaseUCom dim)
          * BaseUCom.proj 0 dim true * BaseUCom.proj r dim false := by
  apply FormalRV.SQIRPort.matrix_eq_of_f_to_vec_action
  intro f
  -- Peel `proj r false` then `proj 0 true` off the shared column `f_to_vec dim f`.
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim r hr f]
  by_cases hfr : f r
  · -- record wire already `1`: the `false`-projector kills the column, both sides `0`.
    rw [if_pos hfr]
    simp only [Matrix.mul_zero]
  · rw [if_neg hfr, proj_true_on_f_to_vec dim 0 hd f]
    by_cases hf0 : f 0
    · rw [if_pos hf0]
      -- surviving column: `f 0 = true`, `f r = false`.  Compute both sides.
      have hf0' : f 0 = true := hf0
      have hfr' : f r = false := Bool.not_eq_true _ |>.mp hfr
      -- LHS: CNOT 0 r flips r to 1, then X 0 flips 0 to false.
      rw [f_to_vec_CNOT_proved dim 0 r f hd hr hr0, hfr', hf0']
      have hcnot : update f r (xor false true) = update f r true := by
        simp [Bool.xor]
      rw [hcnot, f_to_vec_X_uc_eval dim 0 hd (update f r true)]
      rw [show (update f r true) 0 = true from by rw [update_neq f r 0 true hr0, hf0']]
      -- RHS: SWAP 0 r as the wire-reindex by `swapFn 0 r`.
      rw [FormalRV.QFT.RecycledQFT.Support.SwapRelocation.swap_f_to_vec 0 r hd hr hr0 f]
      -- Both columns are the same basis function.
      congr 1
      funext k
      simp only [update_apply, swapFn, Bool.not_true]
      by_cases hk0 : k = 0
      · -- position 0: LHS `false`, RHS `f (swapFn 0 r 0) = f r = false`.
        rw [if_pos hk0, if_pos hk0, hfr']
      · rw [if_neg hk0]
        by_cases hkr : k = r
        · -- position r: LHS `true`, RHS `f (swapFn 0 r r) = f 0 = true`.
          rw [if_pos hkr, if_neg hk0, if_pos hkr, hf0']
        · -- elsewhere: both `f k`.
          rw [if_neg hkr, if_neg hk0, if_neg hkr]
    · rw [if_neg hf0]
      simp only [Matrix.mul_zero]

/-- **★ F1 — THE RECORD-RESET CHANNEL = SWAP-AFTER-MEASURE.**  On a density `ρ` whose record wire `r`
    is `|0⟩` (`BitFixed r false ρ`), the RECORD-RESET channel `Com.meas 0 (recordResetBody 0 r) cskip`
    equals the SWAP-after-measure channel `SWAP 0 r ∘ measure 0`.  Recycled analog of
    `SwapRelocation.swap_measure_relocate` (F3).  NUMERICALLY VALIDATED EXACT (error 0.0). -/
theorem recordReset_eq_swap_measure {dim : Nat} (r : Nat) (hd : 0 < dim) (hr : r < dim)
    (hr0 : (0 : Nat) ≠ r) (ρ : DensityMat dim) (hbf : BitFixed r false ρ) :
    BaseCom.c_eval (Com.meas 0 (FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordResetBody 0 r) Com.cskip) ρ
      = BaseCom.c_eval (Com.embedU (BaseUCom.SWAP 0 r : BaseUCom dim))
          (BaseCom.c_eval (BaseCom.measure 0) ρ) := by
  set P₁ := BaseUCom.proj 0 dim true with hP₁
  set P₀ := BaseUCom.proj 0 dim false with hP₀
  set Qr := BaseUCom.proj r dim false with hQr
  set S := uc_eval (BaseUCom.SWAP 0 r : BaseUCom dim) with hSdef
  -- SWAP self-adjoint.
  have hSself : S.conjTranspose = S := by rw [hSdef]; exact swap_self_adjoint 0 r hd hr hr0
  -- Record-wire projector facts (Qr self-adjoint; BitFixed absorption on both sides).
  have hQrself : Qr.conjTranspose = Qr :=
    FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose r false
  have hQrρ : Qr * ρ = ρ := bitFixed_left r false ρ hbf
  have hρQr : ρ * Qr = ρ := bitFixed_right r false ρ hbf
  -- P₁ρP₁ᴴ = (P₁·Qr)·ρ·(P₁·Qr)ᴴ  (insert the record-wire projector using `hbf`).
  have hP₁self : P₁.conjTranspose = P₁ :=
    FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose 0 true
  have hinsert : P₁ * ρ * P₁.conjTranspose
      = (P₁ * Qr) * ρ * (P₁ * Qr).conjTranspose := by
    rw [Matrix.conjTranspose_mul, hQrself, hP₁self]
    symm
    calc (P₁ * Qr) * ρ * (Qr * P₁)
        = P₁ * (Qr * ρ) * (Qr * P₁) := by simp only [Matrix.mul_assoc]
      _ = P₁ * ρ * (Qr * P₁) := by rw [hQrρ]
      _ = P₁ * (ρ * Qr) * P₁ := by simp only [Matrix.mul_assoc]
      _ = P₁ * ρ * P₁ := by rw [hρQr]
  -- The |1⟩-branch operator identity, and its conjugate-transpose.
  have hUeq : (uc_eval (BaseUCom.X 0 : BaseUCom dim) * uc_eval (BaseUCom.CNOT 0 r : BaseUCom dim))
        * P₁ * Qr = S * P₁ * Qr := by
    rw [hP₁, hQr, hSdef]; exact recordReset_U_eq_swap_on_support r hd hr hr0
  -- Expand the LHS: `c_eval_meas` → true-branch (record body) + false-branch (cskip).
  rw [BaseCom.c_eval_meas, FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord.recordResetBody, BaseCom.c_eval_useq,
      BaseCom.c_eval_embedU, BaseCom.c_eval_embedU, BaseCom.c_eval_skip, ← hP₁, ← hP₀]
  -- Expand the RHS: `measure 0` two-outcome sum, then SWAP-conjugation distributed.
  rw [BaseCom.c_eval_measure, ← hP₁, ← hP₀, BaseCom.c_eval_embedU, ← hSdef, hSself,
      Matrix.mul_add, Matrix.add_mul]
  -- Match branch-by-branch.
  congr 1
  · -- |1⟩ branch: `X0·(CNOT·(P₁ρP₁ᴴ)·CNOTᴴ)·X0ᴴ = S·(P₁ρP₁ᴴ)·S`.  Insert the record-wire projector
    -- (`hinsert`) to form the block `B := P₁·Qr`, reshape the nested-`uc_eval` product into a single
    -- `U = X0·CNOT` conjugation, then apply `conj_transport` with `hUeq' : U·B = S·B`.
    rw [hinsert]
    -- Name the two unitary operators opaquely to keep `whnf` off `uc_eval`.
    generalize hX : uc_eval (BaseUCom.X 0 : BaseUCom dim) = X0
    generalize hC : uc_eval (BaseUCom.CNOT 0 r : BaseUCom dim) = CN
    -- Reshape `X0 * (CN * BLOCK * CNᴴ) * X0ᴴ` into `(X0*CN) * BLOCK * (CNᴴ*X0ᴴ)`, then fold the adjoint.
    have hreshape : X0 * (CN * (P₁ * Qr * ρ * (P₁ * Qr).conjTranspose) * CN.conjTranspose) * X0.conjTranspose
        = (X0 * CN) * (P₁ * Qr * ρ * (P₁ * Qr).conjTranspose) * (CN.conjTranspose * X0.conjTranspose) := by
      simp only [Matrix.mul_assoc]
    rw [hreshape, ← Matrix.conjTranspose_mul]
    have hUeq' : (X0 * CN) * (P₁ * Qr) = S * (P₁ * Qr) := by
      rw [← hX, ← hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact hUeq
    exact conj_transport (X0 * CN) S (P₁ * Qr) ρ hUeq' hSself
  · -- |0⟩ branch: `P₀ρP₀ᴴ = S·(P₀ρP₀ᴴ)·S` (SWAP invisible when both wires bit-fixed to false).
    have hP₀self : P₀.conjTranspose = P₀ :=
      FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose 0 false
    -- The |0⟩-branch density `P₀ρP₀ᴴ` is BitFixed to false on BOTH wire 0 and wire r.
    have hbf0 : BitFixed 0 false (P₀ * ρ * P₀.conjTranspose) := by
      unfold BitFixed
      rw [← hP₀, hP₀self]
      have hP₀P₀ : P₀ * P₀ = P₀ := BaseUCom.proj_mul_proj 0 dim false
      calc P₀ * (P₀ * ρ * P₀) * P₀
          = (P₀ * P₀) * ρ * (P₀ * P₀) := by simp only [Matrix.mul_assoc]
        _ = P₀ * ρ * P₀ := by rw [hP₀P₀]
    have hbfr : BitFixed r false (P₀ * ρ * P₀.conjTranspose) := by
      unfold BitFixed
      rw [← hQr, hQrself, hP₀self]
      -- Qr commutes with P₀ (disjoint wires 0 ≠ r); then absorb ρ via hbf.
      have hcomm : Qr * P₀ = P₀ * Qr := by
        rw [hQr, hP₀]
        show pad_u dim r (BaseUCom.bool_to_matrix false) * pad_u dim 0 (BaseUCom.bool_to_matrix false)
          = pad_u dim 0 (BaseUCom.bool_to_matrix false) * pad_u dim r (BaseUCom.bool_to_matrix false)
        exact pad_u_disjoint_comm dim r 0 (BaseUCom.bool_to_matrix false) (BaseUCom.bool_to_matrix false)
          hr hd (Ne.symm hr0)
      -- `Qr` absorbs from the left (commute past `P₀`, then `Qr·ρ = ρ`).
      have hleft : Qr * (P₀ * ρ * P₀) = P₀ * ρ * P₀ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc P₀ Qr ρ, hQrρ]
      -- `Qr` absorbs from the right (commute past `P₀`, then `ρ·Qr = ρ`).
      have hright : (P₀ * ρ * P₀) * Qr = P₀ * ρ * P₀ := by
        rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, Matrix.mul_assoc P₀ ρ Qr, hρQr]
      rw [Matrix.mul_assoc, hright, hleft]
    have := swap_fixes_bitFixed_zero (dim := dim) 0 r hd hr hr0 (P₀ * ρ * P₀.conjTranspose) hbf0 hbfr
    rw [BaseCom.c_eval_embedU, ← hSdef, hSself] at this
    exact this.symm

#verify_clean recordReset_U_eq_swap_on_support
#verify_clean recordReset_eq_swap_measure

/-! ### §9 — STEP 4a: THE PER-STAGE SWAP RELOCATION (one matrix identity).

The recycled coherent-core stage matrix `recCohStageMatFaithful` acts on the reused control wire `0`; the
DISTINCT-wire coherent-core stage `distCohStageMat` acts on the record/control wire `1 + k`.  These two matrices
are related by CONJUGATION by the wire transposition `SWAP 0 (1 + k)`.  This section proves that relocation.

Decomposition: `recCohStageMatFaithful w k angCanon recCanon (pkRec w T pkCore)` unfolds to
`uc_eval (H 0) · recCrzFold recCanon 0 (angCanon k) L · uc_eval (pkRec w T pkCore k) · uc_eval (H 0)`,
`L = List.range' (k+1) (w-(k+1))`.  Conjugating by `S := uc_eval (SWAP 0 (1+k))` splits over the four factors
(insert `S·S = 1`); each factor relocates:
* `S · uc_eval (H 0) · S = uc_eval (H (1+k))` — `swap_conj_H` (`swapFn 0 (1+k) 0 = 1+k`);
* `S · recCrzFold … · S = crzFoldMatAt (1+(w+T)) 1 w k` — `recCrzFold_swap_reloc` below;
* `S · uc_eval (pkRec … k) · S = uc_eval (pkCoh … k)` — `swap_conj_map_qubits` + `map_qubits_comp_local`
  + the wire-map identity `swapFn 0 (1+k) ∘ embRec w T = embCoh w T k`. -/

open FormalRV.QFT.RecycledQFT.Support.SwapRelocation
  (swapFn swapFn_involutive swap_involution swap_conj_H swap_conj_controlled_Rz swap_conj_map_qubits
   map_qubits_swapFn_wellTyped)
open FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone (recCrzFold recCrzFold_eq_crzFoldMatAt)
open FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone (recCohStageMat)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (crzFoldMatAt ladderAngleAt map_qubits_comp_local)
open FormalRV.SQIRPort (controlled_Rz)
open scoped Matrix

/-- **The DISTINCT-WIRE coherent-core stage matrix** for stage `k` on the full `1 + (w + T)` frame: the
    coherent ladder on the record wires at base `1` (target `1 + k`, controls `[1+k+1, 1+w)`), the relocated
    phase-kick `pkCoh k` (control on record wire `1 + k`), sandwiched by `H (1 + k)`.  This is the coherent
    counterpart of `recCohStageMatFaithful` with the reused wire `0` moved to the record/control wire `1 + k`. -/
noncomputable def distCohStageMat (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) :
    Square (1+(w+T)) :=
  uc_eval (BaseUCom.H (1 + k) : BaseUCom (1+(w+T)))
    * crzFoldMatAt (1+(w+T)) 1 w k
    * uc_eval (pkCoh w T pkCore k)
    * uc_eval (BaseUCom.H (1 + k) : BaseUCom (1+(w+T)))

/-- **Conjugation-insert helper.**  Given `S · S = 1`, conjugation of a two-factor product distributes:
    `S · (A · F) · S = (S · A · S) · (S · F · S)` (insert `S·S = 1` between `A` and `F`).  Pure matrix algebra. -/
theorem conjInsert {dim : Nat} (S A F : Matrix (Fin (2^dim)) (Fin (2^dim)) ℂ)
    (hSS : S * S = 1) :
    S * (A * F) * S = (S * A * S) * (S * F * S) := by
  have h1 : (S * A * S) * (S * F * S) = (S * A) * (S * S) * (F * S) := by
    simp only [Matrix.mul_assoc]
  rw [h1, hSS, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Fold-conjugation.**  Conjugating a left-multiplying `foldl` by a self-inverse `S` (`S·S = 1`) pushes the
    conjugation onto each factor: `S · (foldl (fun M x => g x · M) 1 l) · S = foldl (fun M x => (S·g x·S) · M) 1 l`.
    Reverse-recursion on `l`, inserting `S·S = 1` at the appended factor via `conjInsert`. -/
theorem foldlConj {dim : Nat} (S : Matrix (Fin (2^dim)) (Fin (2^dim)) ℂ)
    (hSS : S * S = 1) (g : Nat → Matrix (Fin (2^dim)) (Fin (2^dim)) ℂ) (l : List Nat) :
    S * (l.foldl (fun M x => g x * M) 1) * S
      = l.foldl (fun M x => (S * g x * S) * M) 1 := by
  induction l using List.reverseRecOn with
  | nil => simp [hSS]
  | append_singleton l y ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih,
        conjInsert S (g y) _ hSS]

/-- **Per-element factor relocation.**  The single conjugated `controlled_Rz` factor of the recycled fold:
    for a fold element `jc ∈ List.range' (k+1) (w-(k+1))` (so `k+1 ≤ jc < w`), conjugating
    `controlled_Rz (recCanon jc) 0 (angCanon k jc)` by `SWAP 0 (1+k)` relocates it to
    `controlled_Rz (1+jc) (1+k) (ladderAngleAt 1 k (1+jc))` — the corresponding `crzFoldMatAt` factor.
    `swapFn 0 (1+k) (recCanon jc) = swapFn 0 (1+k) (1+jc) = 1+jc` (since `1+jc ≠ 0, 1+jc ≠ 1+k` for `jc > k`),
    `swapFn 0 (1+k) 0 = 1+k`; `angCanon k jc = ladderAngleAt 1 k (1+jc)` (DEFEQ).  Kept standalone so the fold
    reindex does NOT force a `whnf` on the (exponential-dim) matrices inside `List.foldl_ext`. -/
theorem recCrzFactor_swap_reloc (w T k jc : Nat) (hk : k < w)
    (hmem : jc ∈ List.range' (k+1) (w-(k+1))) :
    uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1+(w+T)))
        * uc_eval (controlled_Rz (recCanon jc) 0 (angCanon k jc) : BaseUCom (1+(w+T)))
        * uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1+(w+T)))
      = uc_eval (controlled_Rz (1 + jc) (1 + k) (ladderAngleAt 1 k (1+jc)) : BaseUCom (1+(w+T))) := by
  rw [List.mem_range'_1] at hmem
  have h0d : (0:Nat) < 1+(w+T) := by omega
  have hkd : 1 + k < 1+(w+T) := by omega
  have h1jc0 : (1:Nat) + jc ≠ 0 := by omega
  have h1jcd : 1 + jc < 1+(w+T) := by omega
  have hrec : recCanon jc = 1 + jc := rfl
  have hang : angCanon k jc = ladderAngleAt 1 k (1+jc) := rfl
  rw [hrec, hang, swap_conj_controlled_Rz 0 (1+k) (1+jc) 0 h0d hkd (by omega) h1jcd h0d h1jc0
        (ladderAngleAt 1 k (1+jc))]
  have hs1 : swapFn 0 (1+k) (1+jc) = 1+jc := by
    unfold swapFn; rw [if_neg (by omega), if_neg (by omega)]
  have hs2 : swapFn 0 (1+k) 0 = 1+k := by unfold swapFn; rw [if_pos rfl]
  rw [hs1, hs2]

/-- **★ THE `recCrzFold` FACTOR RELOCATES TO `crzFoldMatAt`.**  Conjugating the recycled coherent phase-fold
    `recCrzFold recCanon 0 (angCanon k) L` (`L = List.range' (k+1) (w-(k+1))`; controls `recCanon jc = 1+jc`,
    target `0`) by `SWAP 0 (1+k)` yields the DISTINCT-wire ladder fold `crzFoldMatAt (1+(w+T)) 1 w k` (controls
    `1+jc`, target `1+k`, angles `ladderAngleAt 1 k (1+jc)`).  PROOF: `foldlConj` pushes the conjugation onto
    each factor, `List.foldl_ext` + `recCrzFactor_swap_reloc` relocate each `controlled_Rz` gate, then the
    reindexed fold is LITERALLY `recCrzFold (1+·) (1+k) (fun jc => ladderAngleAt 1 k (1+jc)) L`, which
    `recCrzFold_eq_crzFoldMatAt` (base `1`) equals `crzFoldMatAt (1+(w+T)) 1 w k`. -/
theorem recCrzFold_swap_reloc (w T k : Nat) (hk : k < w) :
    uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1+(w+T)))
      * recCrzFold recCanon 0 (angCanon k) (List.range' (k+1) (w-(k+1)))
      * uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1+(w+T)))
    = crzFoldMatAt (1+(w+T)) 1 w k := by
  set S := uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1+(w+T))) with hSdef
  have h0d : (0:Nat) < 1+(w+T) := by omega
  have hkd : 1 + k < 1+(w+T) := by omega
  have hSS : S * S = 1 := by rw [hSdef]; exact swap_involution 0 (1+k) h0d hkd (by omega)
  unfold recCrzFold
  rw [foldlConj S hSS (fun jc => uc_eval (controlled_Rz (recCanon jc) 0 (angCanon k jc)))]
  have hfold : (List.foldl (fun M jc =>
        (S * uc_eval (controlled_Rz (recCanon jc) 0 (angCanon k jc)) * S) * M) 1
          (List.range' (k+1) (w-(k+1))))
      = recCrzFold (fun jc => 1 + jc) (1+k) (fun jc => ladderAngleAt 1 k (1+jc))
          (List.range' (k+1) (w-(k+1))) := by
    unfold recCrzFold
    apply List.foldl_ext
    intro acc jc hjc
    rw [hSdef] at *
    rw [recCrzFactor_swap_reloc w T k jc hk hjc]
  rw [hfold, recCrzFold_eq_crzFoldMatAt (dim := 1+(w+T)) 1 w k]

/-- **`WellTyped` transport under an arbitrary in-range injective relabeling.**  If `g` sends every wire `< d`
    into `< dim` (`hg`) and is injective on those wires (`hinj`), then `map_qubits g` preserves `WellTyped`.
    Generic version of `map_qubits_swapFn_wellTyped` — used to type `pkRec w T pkCore k = map_qubits (embRec w T)
    (pkCore k)` from `hwt : WellTyped (1+T) (pkCore k)` and the injectivity/range of `embRec`. -/
theorem map_qubits_inrange_wellTyped {d dim : Nat} (g : Nat → Nat)
    (hg : ∀ q, q < d → g q < dim) (hinj : Function.Injective g)
    (U : BaseUCom d) (hwt : UCom.WellTyped d U) :
    UCom.WellTyped dim (FormalRV.SQIRPort.map_qubits g U : BaseUCom dim) := by
  induction hwt with
  | seq _ _ ih₁ ih₂ => exact UCom.WellTyped.seq ih₁ ih₂
  | app1 hn => rename_i u n; exact UCom.WellTyped.app1 (hg n hn)
  | app2 hm hn hmn =>
      rename_i u m n
      exact UCom.WellTyped.app2 (hg m hm) (hg n hn) (fun h => hmn (hinj h))
  | app3 hm hn hp hmn hnp hmp =>
      rename_i u m n p
      exact UCom.WellTyped.app3 (hg m hm) (hg n hn) (hg p hp)
        (fun h => hmn (hinj h)) (fun h => hnp (hinj h)) (fun h => hmp (hinj h))

/-- `embRec w T` is injective. -/
theorem embRec_injective (w T : Nat) : Function.Injective (embRec w T) := by
  intro x y hxy
  unfold embRec at hxy
  split_ifs at hxy <;> omega

/-- **`swapFn 0 (1+k) ∘ embRec w T = embCoh w T k`** for `k < w`.  Core wire `0 ↦ swapFn 0 (1+k) 0 = 1+k`
    (the record/control wire = `embCoh … 0`); core work wire `j ≥ 1 ↦ embRec = w+j`, and
    `swapFn 0 (1+k) (w+j) = w+j` since `w+j ≠ 0` and `w+j ≠ 1+k` (`k < w ⟹ 1+k ≤ w < w+j`) `= embCoh … j`. -/
theorem swapFn_comp_embRec (w T k : Nat) (hk : k < w) :
    (fun q => swapFn 0 (1+k) (embRec w T q)) = embCoh w T k := by
  funext j
  simp only [embRec, embCoh, swapFn]
  by_cases hj : j = 0
  · subst hj; simp
  · rw [if_neg hj, if_neg hj, if_neg (by omega), if_neg (by omega)]

/-- **★ THE `pkRec` FACTOR RELOCATES TO `pkCoh`.**  Conjugating the recycled phase-kick `pkRec w T pkCore k`
    (= `map_qubits (embRec w T) (pkCore k)`, control on reused wire `0`) by `SWAP 0 (1+k)` yields the coherent
    phase-kick `pkCoh w T pkCore k` (control relocated to record wire `1+k`).  PROOF: `swap_conj_map_qubits`
    (needs `pkRec k` `WellTyped`, from `map_qubits_inrange_wellTyped` + `embRec_injective`) then
    `map_qubits_comp_local` composes the two relabelings, and `swapFn_comp_embRec` identifies the composite with
    `embCoh w T k` (`= pkCoh`). -/
theorem pkRec_swap_reloc (w T k : Nat) (hk : k < w) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : UCom.WellTyped (1 + T) (pkCore k)) :
    uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1+(w+T)))
      * uc_eval (pkRec w T pkCore k)
      * uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1+(w+T)))
    = uc_eval (pkCoh w T pkCore k) := by
  have h0d : (0:Nat) < 1+(w+T) := by omega
  have hkd : 1 + k < 1+(w+T) := by omega
  -- pkRec k WellTyped on the full frame
  have hembd : ∀ q, q < 1 + T → embRec w T q < 1+(w+T) := by
    intro q hq; unfold embRec; split <;> omega
  have hwtRec : UCom.WellTyped (1+(w+T)) (pkRec w T pkCore k) := by
    unfold pkRec
    exact map_qubits_inrange_wellTyped (embRec w T) hembd (embRec_injective w T) (pkCore k) hwt
  rw [swap_conj_map_qubits 0 (1+k) (pkRec w T pkCore k) hwtRec h0d hkd (by omega)]
  -- map_qubits (swapFn 0 (1+k)) (map_qubits (embRec w T) (pkCore k)) = map_qubits (embCoh w T k) (pkCore k)
  unfold pkRec pkCoh
  rw [map_qubits_comp_local (swapFn 0 (1+k)) (embRec w T) (pkCore k)]
  rw [swapFn_comp_embRec w T k hk]

/-- **★★ STEP 4a — THE PER-STAGE SWAP RELOCATION.**  Conjugating the recycled coherent-core stage matrix
    `recCohStageMatFaithful w k angCanon recCanon (pkRec w T pkCore)` by `SWAP 0 (1+k)` yields the DISTINCT-wire
    coherent-core stage matrix `distCohStageMat w T pkCore k`.  This is the core of the per-stage equality
    (numerically validated exact, `validate_perstage.py` tests B/C).  PROOF: unfold `recCohStageMatFaithful`
    (= `H 0 · recCrzFold · pkRec k · H 0`), split the conjugation over the four factors via `conjInsert` + `S·S=1`,
    and relocate each: `H 0 → H (1+k)` (`swap_conj_H`, `swapFn 0 (1+k) 0 = 1+k`), `recCrzFold → crzFoldMatAt`
    (`recCrzFold_swap_reloc`), `pkRec k → pkCoh k` (`pkRec_swap_reloc`). -/
theorem recCohStageMatFaithful_swap_reloc (w T k : Nat) (hk : k < w)
    (pkCore : Nat → BaseUCom (1 + T)) (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) :
    uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1+(w+T)))
      * recCohStageMatFaithful w k angCanon recCanon (pkRec w T pkCore)
      * uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1+(w+T)))
      = distCohStageMat w T pkCore k := by
  set S := uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1+(w+T))) with hSdef
  have h0d : (0:Nat) < 1+(w+T) := by omega
  have hkd : 1 + k < 1+(w+T) := by omega
  have hab : (0:Nat) ≠ 1 + k := by omega
  have hSS : S * S = 1 := by rw [hSdef]; exact swap_involution 0 (1+k) h0d hkd hab
  -- unfold the recycled coherent-core stage matrix into the four-factor product A·B·C·D
  have hunfold : recCohStageMatFaithful w k angCanon recCanon (pkRec w T pkCore)
      = uc_eval (BaseUCom.H 0 : BaseUCom (1+(w+T)))
          * recCrzFold recCanon 0 (angCanon k) (List.range' (k+1) (w-(k+1)))
          * uc_eval (pkRec w T pkCore k)
          * uc_eval (BaseUCom.H 0 : BaseUCom (1+(w+T))) := by
    unfold recCohStageMatFaithful recCohStageMat
    rfl
  rw [hunfold]
  -- H 0 relocation facts
  have hH0 : swapFn 0 (1+k) 0 = 1+k := by unfold swapFn; rw [if_pos rfl]
  have hSHS : S * uc_eval (BaseUCom.H 0 : BaseUCom (1+(w+T))) * S
      = uc_eval (BaseUCom.H (1+k) : BaseUCom (1+(w+T))) := by
    rw [hSdef, swap_conj_H 0 (1+k) 0 h0d hkd hab h0d, hH0]
  -- the B/C factor relocations, phrased with the `set` local `S`
  have hSBS : S * recCrzFold recCanon 0 (angCanon k) (List.range' (k+1) (w-(k+1))) * S
      = crzFoldMatAt (1+(w+T)) 1 w k := by
    rw [hSdef]; exact recCrzFold_swap_reloc w T k hk
  have hSCS : S * uc_eval (pkRec w T pkCore k) * S = uc_eval (pkCoh w T pkCore k) := by
    rw [hSdef]; exact pkRec_swap_reloc w T k hk pkCore (hwt k)
  -- split the conjugation S·(A·B·C·A)·S into (S·A·S)(S·B·S)(S·C·S)(S·A·S) by iterated conjInsert
  set A := uc_eval (BaseUCom.H 0 : BaseUCom (1+(w+T))) with hAdef
  set B := recCrzFold recCanon 0 (angCanon k) (List.range' (k+1) (w-(k+1))) with hBdef
  set C := uc_eval (pkRec w T pkCore k) with hCdef
  have hsplit : S * (A * B * C * A) * S
      = (S * A * S) * (S * B * S) * (S * C * S) * (S * A * S) := by
    have e1 : A * B * C * A = A * (B * (C * A)) := by simp only [Matrix.mul_assoc]
    rw [e1, conjInsert S A _ hSS, conjInsert S B _ hSS, conjInsert S C _ hSS]
    simp only [Matrix.mul_assoc]
  rw [hsplit, hSHS, hSBS, hSCS]
  unfold distCohStageMat
  simp only [Matrix.mul_assoc]

#verify_clean recordReset_U_eq_swap_on_support
#verify_clean recordReset_eq_swap_measure
#verify_clean recCrzFold_swap_reloc
#verify_clean map_qubits_inrange_wellTyped
#verify_clean embRec_injective
#verify_clean swapFn_comp_embRec
#verify_clean pkRec_swap_reloc
#verify_clean recCohStageMatFaithful_swap_reloc

/-! ### §10 — STEP 4b: THE PER-STAGE CHANNEL EQUALITY (recycled faithful = distinct faithful).

The recycled faithful stage `recStageFaithful w k angCanon recCanon (pkRec …)` and the DISTINCT-wire
faithful stage `distStageFaithful w T pkCore k` are EQUAL AS DENSITY CHANNELS on a fresh-enough input
(`h0 : BitFixed 0 false ρ`, `hkfresh : BitFixed (1+k) false ρ`, `hmfhi : higher records MeasFixed`).
Numerically validated EXACT (`validate_perstage.py` test B, 2.8e-17, general `pkCore`).

The proof glues: (1) `recStageFaithful_eq_cohStage` coherentizes the recycled stage to the record-reset
channel of `M := recCohStageMatFaithful …`; (2) `scStageAt_coherent` (base 1) coherentizes the distinct
stage to the measure-`(1+k)` channel of `distCohStageMat …`; (3) STEP-4a
(`recCohStageMatFaithful_swap_reloc`) + F1 (`recordReset_eq_swap_measure`) + F3 (`swap_measure_relocate`)
+ F4 (`swap_fixes_bitFixed_zero`) relocate both channels to the SAME `S·measure 0(M ρ Mᴴ)·S`.

The locality helpers below derive the `proj q · uc_eval (map_qubits g U) = uc_eval (map_qubits g U) · proj q`
commutations from a generic `is_fresh q (map_qubits g U)` (`q ∉ range g`), reusing the framework
`pad_u_comm_uc_eval_of_fresh`. -/

open FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify
  (MeasFixed measFixed_conj proj_comm_controlled_Rz)
open FormalRV.SQIRPort (pad_u_comm_uc_eval_of_fresh)

/-- **GENERIC map-qubits freshness.**  If `q` is outside the image of the wire-relabeling `g`
    (`∀ n, q ≠ g n`), then `q` is `is_fresh` in `map_qubits g U`.  Structural induction on `U`
    (each gate wire `n` becomes `g n ≠ q`).  Dim-generic (source `d`, target `dim` free). -/
theorem is_fresh_map_qubits_of_not_mem {d dim : Nat} (g : Nat → Nat) (q : Nat)
    (hq : ∀ n, q ≠ g n) (U : BaseUCom d) :
    BaseUCom.is_fresh q (FormalRV.SQIRPort.map_qubits g U : BaseUCom dim) := by
  induction U with
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | app1 _ n => exact hq n
  | app2 _ m n => exact ⟨hq m, hq n⟩
  | app3 _ m n p => exact ⟨hq m, hq n, hq p⟩

/-- **Projector commutes past a `map_qubits`-relocated unitary when the wire is outside the image.**
    From `is_fresh_map_qubits_of_not_mem` + `pad_u_comm_uc_eval_of_fresh` (recall
    `proj q dim b = pad_u dim q (bool_to_matrix b)` definitionally). -/
theorem proj_comm_map_qubits {d dim : Nat} (g : Nat → Nat) (q : Nat)
    (hq : ∀ n, q ≠ g n) (U : BaseUCom d) (b : Bool) :
    BaseUCom.proj q dim b * uc_eval (FormalRV.SQIRPort.map_qubits g U : BaseUCom dim)
      = uc_eval (FormalRV.SQIRPort.map_qubits g U : BaseUCom dim) * BaseUCom.proj q dim b := by
  show pad_u dim q (BaseUCom.bool_to_matrix b)
      * uc_eval (FormalRV.SQIRPort.map_qubits g U : BaseUCom dim) = _
  exact pad_u_comm_uc_eval_of_fresh q (FormalRV.SQIRPort.map_qubits g U)
    (is_fresh_map_qubits_of_not_mem g q hq U) (BaseUCom.bool_to_matrix b)

/-- **`1 + jc` is outside `embRec w T`'s image** for `k < jc < w` (`jc ≠ 0` covered by any `jc`, and
    `1 ≤ 1+jc ≤ w < w+n` while `embRec … 0 = 0`).  Used to feed `proj_comm_map_qubits` for `pkRec`. -/
theorem oneplus_not_mem_embRec (w T k jc : Nat) (hjc1 : k + 1 ≤ jc) (hjc2 : jc < w) :
    ∀ n, (1 + jc) ≠ embRec w T n := by
  intro n; unfold embRec; split_ifs <;> omega

/-- **`1 + jc` is outside `embCoh w T k`'s image** for `k < jc < w` (`1+jc ≠ 1+k` since `jc ≠ k`, and
    `1+jc ≤ w < w+n`).  Used to feed `proj_comm_map_qubits` for `pkCoh`. -/
theorem oneplus_not_mem_embCoh (w T k jc : Nat) (hjc1 : k + 1 ≤ jc) (hjc2 : jc < w) :
    ∀ n, (1 + jc) ≠ embCoh w T k n := by
  intro n; unfold embCoh; split_ifs <;> omega

/-- **`1 + k` is outside `embRec w T`'s image** for `k < w` (`embRec … 0 = 0 ≠ 1+k`, and
    `embRec … n = w+n ≥ w+1 > w ≥ 1+k`).  Used for the `BitFixed (1+k)`-preservation through `M`. -/
theorem oneplusk_not_mem_embRec (w T k : Nat) (hk : k < w) :
    ∀ n, (1 + k) ≠ embRec w T n := by
  intro n; unfold embRec; split_ifs <;> omega

/-- **`proj t` commutes past a `recCrzFold` (control-map `g`, target `tgt`).**  Every fold factor is
    `controlled_Rz (g jc) tgt (a jc)`, diagonal; `proj t dim b` is diagonal too, so they commute
    provided each control `g jc ≠ tgt` — regardless of whether `t` collides with a control or target.
    Reverse-recursion reusing `proj_comm_controlled_Rz`.  (`b`-general analog of the Scratch
    `proj_false_comm_recCrzFold`; here `t` is free and `b` arbitrary.) -/
theorem proj_comm_recCrzFold {dim : Nat} (t tgt : Nat) (ht : t < dim) (htgt : tgt < dim)
    (b : Bool) (g : Nat → Nat) (a : Nat → ℝ) (js : List Nat)
    (hg : ∀ jc ∈ js, g jc < dim) (hg0 : ∀ jc ∈ js, g jc ≠ tgt) :
    BaseUCom.proj t dim b * recCrzFold (dim := dim) g tgt a js
      = recCrzFold (dim := dim) g tgt a js * BaseUCom.proj t dim b := by
  unfold recCrzFold
  induction js using List.reverseRecOn with
  | nil => simp
  | append_singleton l y ih =>
    have hl := ih (fun jc hjc => hg jc (by simp [List.mem_append, hjc]))
                  (fun jc hjc => hg0 jc (by simp [List.mem_append, hjc]))
    have hgy := hg y (by simp)
    have hgy0 := hg0 y (by simp)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← Matrix.mul_assoc,
        proj_comm_controlled_Rz t (g y) tgt ht hgy htgt hgy0 b (a y),
        Matrix.mul_assoc, hl, ← Matrix.mul_assoc]

/-- **`M := recCohStageMatFaithful …` does not touch the record wire `1 + k`.**  Hence `BitFixed (1+k) false`
    is preserved by conjugation `ρ ↦ M ρ Mᴴ`.  `M = recCohStageMat · pkRec k · H 0`; the degenerate core
    `recCohStageMat = H 0 · recCrzFold (ctrl 1+jc for jc>k, tgt 0)` and `H 0` all live on wires `≠ 1+k`, and
    `pkRec k` has image `embRec` (missing `1+k` by `oneplusk_not_mem_embRec`).  Proven by showing
    `proj (1+k) false` commutes with `M` (product of the three factors' commutes), then absorbing `ρ`. -/
theorem bitFixed_oneplusk_conj_M (w T k : Nat) (hk : k < w)
    (pkCore : Nat → BaseUCom (1 + T)) (ρ : DensityMat (1 + (w + T)))
    (h : BitFixed (1 + k) false ρ) :
    BitFixed (1 + k)
        (dim := 1 + (w + T)) false
        (recCohStageMatFaithful w k angCanon recCanon (pkRec w T pkCore) * ρ
          * (recCohStageMatFaithful w k angCanon recCanon (pkRec w T pkCore)).conjTranspose) := by
  set P := BaseUCom.proj (1 + k) (1 + (w + T)) false with hP
  set M := recCohStageMatFaithful w k angCanon recCanon (pkRec w T pkCore) with hM
  have hd : (0 : Nat) < 1 + (w + T) := by omega
  have hkd : 1 + k < 1 + (w + T) := by omega
  -- P commutes with M (it commutes with each of the three factors of the unfolded M).
  have hPcomm : P * M = M * P := by
    -- unfold M into H0 · recCrzFold · pkRec k · H0
    have hunfold : M = uc_eval (BaseUCom.H 0 : BaseUCom (1+(w+T)))
        * recCrzFold recCanon 0 (angCanon k) (List.range' (k+1) (w-(k+1)))
        * uc_eval (pkRec w T pkCore k)
        * uc_eval (BaseUCom.H 0 : BaseUCom (1+(w+T))) := by
      rw [hM]; unfold recCohStageMatFaithful recCohStageMat; rfl
    rw [hunfold]
    -- P commutes with H 0 (disjoint wire 1+k ≠ 0)
    have hPH : P * uc_eval (BaseUCom.H 0 : BaseUCom (1+(w+T)))
        = uc_eval (BaseUCom.H 0 : BaseUCom (1+(w+T))) * P := by
      rw [hP]
      exact FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_H_disjoint
        (1+k) 0 hkd hd (by omega) false
    -- P commutes with recCrzFold (all controls 1+jc>1+k, target 0, all ≠ 1+k; P is diagonal on all)
    have hPfold : P * recCrzFold recCanon 0 (angCanon k) (List.range' (k+1) (w-(k+1)))
        = recCrzFold recCanon 0 (angCanon k) (List.range' (k+1) (w-(k+1))) * P := by
      rw [hP]
      exact proj_comm_recCrzFold (dim := 1+(w+T)) (1+k) 0 hkd hd false recCanon (angCanon k)
        (List.range' (k+1) (w-(k+1)))
        (fun jc hjc => by
          rw [List.mem_range'_1] at hjc
          have hrec : recCanon jc = 1 + jc := rfl
          rw [hrec]; omega)
        (fun jc _ => by
          have hrec : recCanon jc = 1 + jc := rfl
          rw [hrec]; omega)
    -- P commutes with pkRec k (image embRec omits 1+k)
    have hPpk : P * uc_eval (pkRec w T pkCore k)
        = uc_eval (pkRec w T pkCore k) * P := by
      rw [hP]; unfold pkRec
      exact proj_comm_map_qubits (embRec w T) (1+k) (oneplusk_not_mem_embRec w T k hk) (pkCore k) false
    -- chain the four commutations: push P from the left past A·B·C·A to the right.
    set A := uc_eval (BaseUCom.H 0 : BaseUCom (1+(w+T))) with hAdef
    set B := recCrzFold recCanon 0 (angCanon k) (List.range' (k+1) (w-(k+1))) with hBdef
    set C := uc_eval (pkRec w T pkCore k) with hCdef
    calc P * (A * B * C * A)
        = ((P * A) * B * C * A) := by simp only [Matrix.mul_assoc]
      _ = ((A * P) * B * C * A) := by rw [hPH]
      _ = (A * (P * B) * C * A) := by simp only [Matrix.mul_assoc]
      _ = (A * (B * P) * C * A) := by rw [hPfold]
      _ = (A * B * (P * C) * A) := by simp only [Matrix.mul_assoc]
      _ = (A * B * (C * P) * A) := by rw [hPpk]
      _ = (A * B * C * (P * A)) := by simp only [Matrix.mul_assoc]
      _ = (A * B * C * (A * P)) := by rw [hPH]
      _ = (A * B * C * A * P) := by simp only [Matrix.mul_assoc]
  -- now absorb ρ using the BitFixed hypothesis: P (M ρ Mᴴ) Pᴴ = M (P ρ Pᴴ) Mᴴ = M ρ Mᴴ
  have hPself : P.conjTranspose = P :=
    FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose (1+k) false
  simp only [FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed] at h ⊢
  rw [← hP] at h ⊢
  calc P * (M * ρ * M.conjTranspose) * P.conjTranspose
      = (P * M) * ρ * (M.conjTranspose * P.conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = (M * P) * ρ * (P.conjTranspose * M.conjTranspose) := by
        rw [hPcomm]; congr 1
        rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hPcomm]
    _ = M * (P * ρ * P.conjTranspose) * M.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = M * ρ * M.conjTranspose := by rw [h]

#verify_clean is_fresh_map_qubits_of_not_mem
#verify_clean proj_comm_map_qubits
#verify_clean oneplus_not_mem_embRec
#verify_clean oneplus_not_mem_embCoh
#verify_clean oneplusk_not_mem_embRec
#verify_clean proj_comm_recCrzFold
#verify_clean bitFixed_oneplusk_conj_M

open FormalRV.QFT.RecycledQFT.Support.SwapRelocation (swap_measure_relocate)

/-- **★★★ STEP 4b — THE PER-STAGE CHANNEL EQUALITY.**  ONE recycled faithful stage equals ONE
    DISTINCT-wire faithful stage as density channels, on a fresh-enough input (`h0 : BitFixed 0 false ρ`,
    `hkfresh : BitFixed (1+k) false ρ`, `hmfhi : higher records MeasFixed`).  Numerically validated
    EXACT (`validate_perstage.py` test B, 2.8e-17, general `pkCore`).

    PROOF (see the section header): (1) `recStageFaithful_eq_cohStage` coherentizes the recycled stage to
    the record-reset channel of `M := recCohStageMatFaithful …`, then F1 (`recordReset_eq_swap_measure`,
    using `BitFixed (1+k) false (M ρ Mᴴ)` from `bitFixed_oneplusk_conj_M`) turns it into
    `S · measure 0 (M ρ Mᴴ) · S` with `S := uc_eval (SWAP 0 (1+k))`.  (2) `scStageAt_coherent` (base 1)
    coherentizes the distinct stage to the measure-`(1+k)` channel of `distCohStageMat …`; STEP-4a
    (`recCohStageMatFaithful_swap_reloc`, `distCoh = S·M·S`) + F4 (`swap_fixes_bitFixed_zero`,
    `S·ρ·S = ρ`) + F3 (`swap_measure_relocate`) turn it into the SAME `S · measure 0 (M ρ Mᴴ) · S`. -/
theorem recStageFaithful_eq_distStageFaithful (w T k : Nat) (hk : k < w)
    (pkCore : Nat → BaseUCom (1 + T)) (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i))
    (ρ : DensityMat (1 + (w + T)))
    (h0 : FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false ρ)
    (hkfresh : FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed (1 + k) false ρ)
    (hmfhi : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (1 + jc) ρ) :
    BaseCom.c_eval (recStageFaithful w k angCanon recCanon (pkRec w T pkCore)) ρ
      = BaseCom.c_eval (distStageFaithful w T pkCore k) ρ := by
  have hd : (0 : Nat) < 1 + (w + T) := by omega
  have hkd : 1 + k < 1 + (w + T) := by omega
  have hab : (0 : Nat) ≠ 1 + k := by omega
  set M := recCohStageMatFaithful w k angCanon recCanon (pkRec w T pkCore) with hM
  set S := uc_eval (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1 + (w + T))) with hSdef
  -- ═══ (1) recycled stage → S · measure 0 (M ρ Mᴴ) · S ═══
  -- hrec0 / hpk_comm for recStageFaithful_eq_cohStage (recCanon jc = 1+jc outside embRec image)
  have hrec0 : ∀ jc, k + 1 ≤ jc → jc < w → recCanon jc < 1 + (w + T) ∧ recCanon jc ≠ 0 := by
    intro jc hjc1 hjc2
    have hrec : recCanon jc = 1 + jc := rfl
    rw [hrec]; exact ⟨by omega, by omega⟩
  have hpk_comm : ∀ jc, k + 1 ≤ jc → jc < w → ∀ b,
      BaseUCom.proj (recCanon jc) (1 + (w + T)) b * uc_eval (pkRec w T pkCore k)
        = uc_eval (pkRec w T pkCore k) * BaseUCom.proj (recCanon jc) (1 + (w + T)) b := by
    intro jc hjc1 hjc2 b
    have hrec : recCanon jc = 1 + jc := rfl
    rw [hrec]; unfold pkRec
    exact proj_comm_map_qubits (dim := 1 + (w + T)) (embRec w T) (1+jc)
      (oneplus_not_mem_embRec w T k jc hjc1 hjc2) (pkCore k) b
  have hmf : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (recCanon jc) ρ := by
    intro jc hjc1 hjc2
    have hrec : recCanon jc = 1 + jc := rfl
    rw [hrec]; exact hmfhi jc hjc1 hjc2
  -- coherentize the recycled stage
  have hrec_coh := recStageFaithful_eq_cohStage (dim := 1 + (w + T)) w k angCanon recCanon
    (pkRec w T pkCore) hd hrec0 ρ hmf hpk_comm
  -- BitFixed (1+k) false (M ρ Mᴴ) via bitFixed_oneplusk_conj_M
  have hBF_M : FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed (1 + k)
      (dim := 1 + (w + T)) false
      (M * ρ * M.conjTranspose) := bitFixed_oneplusk_conj_M w T k hk pkCore ρ hkfresh
  -- F1: record-reset channel = SWAP-after-measure
  have hF1 := recordReset_eq_swap_measure (dim := 1 + (w + T)) (1 + k) hd hkd hab
    (M * ρ * M.conjTranspose) hBF_M
  -- assemble LHS  (recStageFaithful_eq_cohStage's rec k = recCanon k = 1+k, defeq)
  have hLHS : BaseCom.c_eval (recStageFaithful w k angCanon recCanon (pkRec w T pkCore)) ρ
      = BaseCom.c_eval (Com.embedU (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1 + (w + T))))
          (BaseCom.c_eval (BaseCom.measure 0) (M * ρ * M.conjTranspose)) := by
    rw [hrec_coh, hM]
    exact hF1
  -- ═══ (2) distinct stage → S · measure 0 (M ρ Mᴴ) · S ═══
  -- σ' := c_eval(embedU pkCoh)(c_eval(embedU H(1+k)) ρ)
  set σ' : DensityMat (1 + (w + T)) :=
    BaseCom.c_eval (Com.embedU (pkCoh w T pkCore k))
      (BaseCom.c_eval (Com.embedU (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))) ρ) with hσ'
  -- h' : higher records MeasFixed on σ'  (H(1+k) and pkCoh k both disjoint from 1+jc for jc>k)
  have hfit : 1 + w ≤ 1 + (w + T) := by omega
  have hk' : 1 + k < 1 + (w + T) := by omega
  have h' : ∀ jc, 1 + k + 1 ≤ jc → jc < 1 + w → MeasFixed jc σ' := by
    intro jc hjc1 hjc2
    obtain ⟨jc', rfl⟩ : ∃ jc', jc = 1 + jc' := ⟨jc - 1, by omega⟩
    have hjc'1 : k + 1 ≤ jc' := by omega
    have hjc'2 : jc' < w := by omega
    have hmfρ : MeasFixed (1 + jc') ρ := hmfhi jc' hjc'1 hjc'2
    have hjc'd : 1 + jc' < 1 + (w + T) := by omega
    have hH : MeasFixed (1 + jc')
        (BaseCom.c_eval (Com.embedU (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))) ρ) :=
      measFixed_conj (1 + jc') (BaseUCom.H (1 + k)) ρ hmfρ
        (FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_H_disjoint
          (1 + jc') (1 + k) hjc'd hk' (by omega) false)
        (FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_H_disjoint
          (1 + jc') (1 + k) hjc'd hk' (by omega) true)
    rw [hσ']
    exact measFixed_conj (1 + jc') (pkCoh w T pkCore k) _ hH
      (by unfold pkCoh
          exact proj_comm_map_qubits (dim := 1 + (w + T)) (embCoh w T k) (1 + jc')
            (oneplus_not_mem_embCoh w T k jc' hjc'1 hjc'2) (pkCore k) false)
      (by unfold pkCoh
          exact proj_comm_map_qubits (dim := 1 + (w + T)) (embCoh w T k) (1 + jc')
            (oneplus_not_mem_embCoh w T k jc' hjc'1 hjc'2) (pkCore k) true)
  -- coherentize the distinct stage's scStageAt part (base = 1, target 1+k)
  have hsc := scStageAt_coherent (dim := 1 + (w + T)) 1 w k hfit hk' σ' h'
  have hRHS : BaseCom.c_eval (distStageFaithful w T pkCore k) ρ
      = BaseCom.c_eval (BaseCom.measure (1 + k))
          (distCohStageMat w T pkCore k * ρ * (distCohStageMat w T pkCore k).conjTranspose) := by
    unfold distStageFaithful
    rw [BaseCom.c_eval_useq, BaseCom.c_eval_useq]
    show BaseCom.c_eval (scStageAt (1 + (w + T)) 1 w k) σ' = _
    rw [hsc, hσ']
    simp only [BaseCom.c_eval_embedU]
    unfold distCohStageMat
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  -- ═══ (3) relocate the distinct channel to the recycled form ═══
  have hSS : S * S = 1 := by
    rw [hSdef]
    exact FormalRV.QFT.RecycledQFT.Support.SwapRelocation.swap_involution 0 (1+k) hd hkd hab
  have h4a : distCohStageMat w T pkCore k = S * M * S := by
    have hreloc := recCohStageMatFaithful_swap_reloc w T k hk pkCore hwt
    rw [← hM, ← hSdef] at hreloc
    -- hreloc : S * M * S = distCohStageMat w T pkCore k
    exact hreloc.symm
  have hSself : S.conjTranspose = S := by
    rw [hSdef]; exact swap_self_adjoint 0 (1 + k) hd hkd hab
  have hSρS : BaseCom.c_eval (Com.embedU (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1 + (w + T)))) ρ = ρ :=
    swap_fixes_bitFixed_zero 0 (1 + k) hd hkd hab ρ h0 hkfresh
  have hSρS' : S * ρ * S = ρ := by
    have hcopy := hSρS
    rw [BaseCom.c_eval_embedU, ← hSdef, hSself] at hcopy
    exact hcopy
  -- F3 : measure (1+k) = SWAP ∘ measure 0 ∘ SWAP
  have hF3 := swap_measure_relocate (dim := 1 + (w + T)) 0 (1 + k) hd hkd hab
    (distCohStageMat w T pkCore k * ρ * (distCohStageMat w T pkCore k).conjTranspose)
  -- inner : S (distCoh ρ distCohᴴ) S = M (S ρ S) Mᴴ = M ρ Mᴴ
  have hinner : BaseCom.c_eval (Com.embedU (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1 + (w + T))))
      (distCohStageMat w T pkCore k * ρ * (distCohStageMat w T pkCore k).conjTranspose)
        = M * ρ * M.conjTranspose := by
    rw [BaseCom.c_eval_embedU, ← hSdef, hSself, h4a]
    calc S * ((S * M * S) * ρ * (S * M * S).conjTranspose) * S
        = (S * S) * M * (S * ρ * S) * (M.conjTranspose * (S * S)) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSself]
          simp only [Matrix.mul_assoc]
      _ = M * (S * ρ * S) * M.conjTranspose := by
          rw [hSS, Matrix.one_mul, Matrix.mul_one]
      _ = M * ρ * M.conjTranspose := by rw [hSρS']
  have hRHS2 : BaseCom.c_eval (distStageFaithful w T pkCore k) ρ
      = BaseCom.c_eval (Com.embedU (BaseUCom.SWAP 0 (1 + k) : BaseUCom (1 + (w + T))))
          (BaseCom.c_eval (BaseCom.measure 0) (M * ρ * M.conjTranspose)) := by
    rw [hRHS, hF3, hinner]
  -- ═══ conclude ═══
  rw [hLHS, hRHS2]

#verify_clean recStageFaithful_eq_distStageFaithful

/-! ### §11 — STEP 5: THE COUNTDOWN INDUCTION (full-density equality).

The recycled faithful countdown `recCountdownFaithful … (pkRec …)` and the DISTINCT-wire faithful
countdown `distCountdownFaithful w T pkCore` are EQUAL AS DENSITY CHANNELS on the fresh input
`freshInput w T ρ_work`.  Numerically validated EXACT full-density (`validate_countdown.py`,
general per-stage `pkCore`, 0.0/4.2e-17).

The proof is an invariant-carrying induction mirroring `recH2FoldFaithful_aux`.  The invariant
`RecInvariant w T n ρ` records the state at countdown level `n` (about to run stages `n-1 … 0`):
wire `0` is fresh (`BitFixed 0 false`), records `< n` are unprocessed (`BitFixed (1+jc) false`), and
records `[n, w)` are already processed (`MeasFixed (1+jc)`).  The per-stage bridge is
`recStageFaithful_eq_distStageFaithful` (STEP 4b); preservation is computed on the DISTINCT stage
(which never touches wire `0` or records `< n`); the base is `freshInput_RecInvariant`. -/

open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (scStageAt scStageAt_carries_measFixed coherentLadderAt uc_eval_coherentLadderAt
   proj_comm_crzFold_H_At)
open FormalRV.Shor.ShiftBaseCom (kronSq kronSq_mul kronSq_conjTranspose)

/-! #### §11.0 — generic `BitFixed` preservation helpers (mirror the `MeasFixed` ones). -/

/-- **`BitFixed` is preserved by conjugating with a unitary that commutes with `proj q`.**  Mirror
    of `measFixed_conj`; `BitFixed q b ρ := proj q b · ρ · proj q bᴴ = ρ` has the same shape as
    `MeasFixed`, so the argument is identical: `U · (P ρ Pᴴ) · Uᴴ = P · (U ρ Uᴴ) · Pᴴ` when `P·U = U·P`,
    hence conjugating a `BitFixed` density preserves the fixedness. -/
theorem bitFixed_conj {dim : Nat} (q : Nat) (b : Bool) (U : BaseUCom dim) (ρ : DensityMat dim)
    (h : BitFixed q b ρ)
    (hc : BaseUCom.proj q dim b * uc_eval U = uc_eval U * BaseUCom.proj q dim b) :
    BitFixed q b (BaseCom.c_eval (Com.embedU U) ρ) := by
  unfold BitFixed at h ⊢
  rw [BaseCom.c_eval_embedU]
  set P := BaseUCom.proj q dim b with hP
  have hcH : (uc_eval U).conjTranspose * P.conjTranspose = P.conjTranspose * (uc_eval U).conjTranspose := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hc]
  calc P * (uc_eval U * ρ * (uc_eval U).conjTranspose) * P.conjTranspose
      = (P * uc_eval U) * ρ * ((uc_eval U).conjTranspose * P.conjTranspose) := by
        simp only [Matrix.mul_assoc]
    _ = (uc_eval U * P) * ρ * (P.conjTranspose * (uc_eval U).conjTranspose) := by rw [hc, hcH]
    _ = uc_eval U * (P * ρ * P.conjTranspose) * (uc_eval U).conjTranspose := by
        simp only [Matrix.mul_assoc]
    _ = uc_eval U * ρ * (uc_eval U).conjTranspose := by rw [h]

/-- **`BitFixed q b` is PRESERVED by measuring ANOTHER wire `k ≠ q`.**  Mirror of
    `measFixed_measure_other`: the computational projectors on wires `q ≠ k` commute, so the outcome-sum
    channel `measure k` conjugation slides through the `proj q b` sandwich. -/
theorem bitFixed_measure_other {dim : Nat} (q k : Nat) (b : Bool) (hq : q < dim) (hk : k < dim)
    (hqk : q ≠ k) (ρ : DensityMat dim) (h : BitFixed q b ρ) :
    BitFixed q b (BaseCom.c_eval (BaseCom.measure k) ρ) := by
  unfold BitFixed at h ⊢
  set P := BaseUCom.proj q dim b with hP
  have swap : ∀ (c : Bool),
      P * (BaseUCom.proj k dim c * ρ * (BaseUCom.proj k dim c).conjTranspose) * P.conjTranspose
        = BaseUCom.proj k dim c * (P * ρ * P.conjTranspose) * (BaseUCom.proj k dim c).conjTranspose := by
    intro c
    have hcomm := FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_proj_ne
      q k hq hk hqk b c
    have hcomm' : (BaseUCom.proj k dim c).conjTranspose * P.conjTranspose
        = P.conjTranspose * (BaseUCom.proj k dim c).conjTranspose := by
      rw [hP, ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hcomm]
    calc P * (BaseUCom.proj k dim c * ρ * (BaseUCom.proj k dim c).conjTranspose) * P.conjTranspose
        = (P * BaseUCom.proj k dim c) * ρ
            * ((BaseUCom.proj k dim c).conjTranspose * P.conjTranspose) := by
          simp only [Matrix.mul_assoc]
      _ = (BaseUCom.proj k dim c * P) * ρ
            * (P.conjTranspose * (BaseUCom.proj k dim c).conjTranspose) := by rw [hP, hcomm, hcomm']
      _ = BaseUCom.proj k dim c * (P * ρ * P.conjTranspose) * (BaseUCom.proj k dim c).conjTranspose := by
          simp only [Matrix.mul_assoc]
  rw [BaseCom.c_eval_measure, Matrix.mul_add, Matrix.add_mul, swap true, swap false, h]

#verify_clean bitFixed_conj
#verify_clean bitFixed_measure_other

/-! #### §11.1 — the DISTINCT stage's density action coherentizes to `measure (1+k) ∘ distCohStageMat`. -/

/-- **The DISTINCT-WIRE faithful stage coherentizes.**  Under the higher-record MeasFixed invariant
    (`hmfhi`), `c_eval (distStageFaithful w T pkCore k) ρ` equals the coherent form
    `measure (1+k) (distCohStageMat … · ρ · distCohStageMatᴴ)`.  This is exactly the `hRHS` derivation of
    `recStageFaithful_eq_distStageFaithful` extracted for reuse in the preservation step (the coherent form
    is where `bitFixed_conj` / `bitFixed_measure_other` / `scStageAt_carries_measFixed` apply). -/
theorem distStageFaithful_coherent (w T k : Nat) (hk : k < w)
    (pkCore : Nat → BaseUCom (1 + T)) (ρ : DensityMat (1 + (w + T)))
    (hmfhi : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (1 + jc) ρ) :
    BaseCom.c_eval (distStageFaithful w T pkCore k) ρ
      = BaseCom.c_eval (BaseCom.measure (1 + k))
          (distCohStageMat w T pkCore k * ρ * (distCohStageMat w T pkCore k).conjTranspose) := by
  set σ' : DensityMat (1 + (w + T)) :=
    BaseCom.c_eval (Com.embedU (pkCoh w T pkCore k))
      (BaseCom.c_eval (Com.embedU (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))) ρ) with hσ'
  have hfit : 1 + w ≤ 1 + (w + T) := by omega
  have hk' : 1 + k < 1 + (w + T) := by omega
  have h' : ∀ jc, 1 + k + 1 ≤ jc → jc < 1 + w → MeasFixed jc σ' := by
    intro jc hjc1 hjc2
    obtain ⟨jc', rfl⟩ : ∃ jc', jc = 1 + jc' := ⟨jc - 1, by omega⟩
    have hjc'1 : k + 1 ≤ jc' := by omega
    have hjc'2 : jc' < w := by omega
    have hmfρ : MeasFixed (1 + jc') ρ := hmfhi jc' hjc'1 hjc'2
    have hjc'd : 1 + jc' < 1 + (w + T) := by omega
    have hH : MeasFixed (1 + jc')
        (BaseCom.c_eval (Com.embedU (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))) ρ) :=
      measFixed_conj (1 + jc') (BaseUCom.H (1 + k)) ρ hmfρ
        (FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_H_disjoint
          (1 + jc') (1 + k) hjc'd hk' (by omega) false)
        (FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_H_disjoint
          (1 + jc') (1 + k) hjc'd hk' (by omega) true)
    rw [hσ']
    exact measFixed_conj (1 + jc') (pkCoh w T pkCore k) _ hH
      (by unfold pkCoh
          exact proj_comm_map_qubits (dim := 1 + (w + T)) (embCoh w T k) (1 + jc')
            (oneplus_not_mem_embCoh w T k jc' hjc'1 hjc'2) (pkCore k) false)
      (by unfold pkCoh
          exact proj_comm_map_qubits (dim := 1 + (w + T)) (embCoh w T k) (1 + jc')
            (oneplus_not_mem_embCoh w T k jc' hjc'1 hjc'2) (pkCore k) true)
  have hsc := scStageAt_coherent (dim := 1 + (w + T)) 1 w k hfit hk' σ' h'
  unfold distStageFaithful
  rw [BaseCom.c_eval_useq, BaseCom.c_eval_useq]
  show BaseCom.c_eval (scStageAt (1 + (w + T)) 1 w k) σ' = _
  rw [hsc, hσ']
  simp only [BaseCom.c_eval_embedU]
  unfold distCohStageMat
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

#verify_clean distStageFaithful_coherent

/-! #### §11.2 — `proj t` commutes with the DISTINCT coherent-core stage matrix (`t ≠ 1+k`, `t ∉ image embCoh`). -/

open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (crzFoldMatAt)

/-- **`proj t` commutes with `distCohStageMat w T pkCore k`** when `t ≠ 1+k` and `t` is outside the image
    of `embCoh w T k` (so it is neither the ladder/H target `1+k` nor a wire the phase-kick `pkCoh` touches).
    `distCohStageMat = H(1+k) · crzFoldMatAt · pkCoh · H(1+k)`; `proj t` slides past each factor:
    `H(1+k)`/`crzFoldMatAt` via `proj_comm_crzFold_H_At` (`t ≠ 1+k`), the bare `H(1+k)` via
    `proj_comm_H_disjoint`, and `pkCoh` via `proj_comm_map_qubits`. -/
theorem proj_comm_distCohStageMat (w T k t : Nat) (hk : k < w) (ht : t < 1 + (w + T))
    (htk : t ≠ 1 + k) (htimg : ∀ n, t ≠ embCoh w T k n) (pkCore : Nat → BaseUCom (1 + T)) (b : Bool) :
    BaseUCom.proj t (1 + (w + T)) b * distCohStageMat w T pkCore k
      = distCohStageMat w T pkCore k * BaseUCom.proj t (1 + (w + T)) b := by
  set P := BaseUCom.proj t (1 + (w + T)) b with hP
  have hfit : 1 + w ≤ 1 + (w + T) := by omega
  have hkd : 1 + k < 1 + (w + T) := by omega
  -- proj commutes with the H(1+k)·crzFold pair (t ≠ 1+k)
  have hHfold : P * (uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T))) * crzFoldMatAt (1+(w+T)) 1 w k)
      = (uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T))) * crzFoldMatAt (1+(w+T)) 1 w k) * P := by
    rw [hP]
    have := proj_comm_crzFold_H_At (dim := 1+(w+T)) t 1 w k hfit ht hkd (by omega) b
    simpa using this
  -- proj commutes with the bare H(1+k) (disjoint)
  have hH : P * uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))
      = uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T))) * P := by
    rw [hP]
    exact FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.proj_comm_H_disjoint
      t (1 + k) ht hkd htk b
  -- proj commutes with pkCoh (t outside embCoh image)
  have hpk : P * uc_eval (pkCoh w T pkCore k) = uc_eval (pkCoh w T pkCore k) * P := by
    rw [hP]; unfold pkCoh
    exact proj_comm_map_qubits (dim := 1 + (w + T)) (embCoh w T k) t htimg (pkCore k) b
  -- assemble: distCohStageMat = (H·crzFold) · pkCoh · H
  unfold distCohStageMat
  set A := uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T))) with hAdef
  set F := crzFoldMatAt (1+(w+T)) 1 w k with hFdef
  set C := uc_eval (pkCoh w T pkCore k) with hCdef
  calc P * (A * F * C * A)
      = (P * (A * F)) * C * A := by simp only [Matrix.mul_assoc]
    _ = ((A * F) * P) * C * A := by rw [hHfold]
    _ = (A * F) * (P * C) * A := by simp only [Matrix.mul_assoc]
    _ = (A * F) * (C * P) * A := by rw [hpk]
    _ = (A * F * C) * (P * A) := by simp only [Matrix.mul_assoc]
    _ = (A * F * C) * (A * P) := by rw [hH]
    _ = A * F * C * A * P := by simp only [Matrix.mul_assoc]

#verify_clean proj_comm_distCohStageMat

/-! #### §11.3 — matrix-conjugation preservation of `BitFixed` / `MeasFixed`. -/

/-- **`BitFixed q b` preserved by conjugating with a matrix `M` commuting with `proj q`.**  Raw-matrix
    variant of `bitFixed_conj` (`M` need not be a `BaseUCom`), for the coherent-core matrix `distCohStageMat`. -/
theorem bitFixed_conj_mat {dim : Nat} (q : Nat) (b : Bool)
    (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (ρ : DensityMat dim) (h : BitFixed q b ρ)
    (hc : BaseUCom.proj q dim b * M = M * BaseUCom.proj q dim b) :
    BitFixed q b (M * ρ * M.conjTranspose) := by
  unfold BitFixed at h ⊢
  set P := BaseUCom.proj q dim b with hP
  have hcH : M.conjTranspose * P.conjTranspose = P.conjTranspose * M.conjTranspose := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hc]
  calc P * (M * ρ * M.conjTranspose) * P.conjTranspose
      = (P * M) * ρ * (M.conjTranspose * P.conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = (M * P) * ρ * (P.conjTranspose * M.conjTranspose) := by rw [hc, hcH]
    _ = M * (P * ρ * P.conjTranspose) * M.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = M * ρ * M.conjTranspose := by rw [h]

/-- **`MeasFixed j` preserved by conjugating with a matrix `M` commuting with both `proj j` projectors.**
    Raw-matrix variant of `measFixed_conj`. -/
theorem measFixed_conj_mat {dim : Nat} (j : Nat)
    (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (ρ : DensityMat dim) (h : MeasFixed j ρ)
    (hc0 : BaseUCom.proj j dim false * M = M * BaseUCom.proj j dim false)
    (hc1 : BaseUCom.proj j dim true * M = M * BaseUCom.proj j dim true) :
    MeasFixed j (M * ρ * M.conjTranspose) := by
  unfold MeasFixed at h ⊢
  have hcH : ∀ (bb : Bool), M.conjTranspose * (BaseUCom.proj j dim bb).conjTranspose
      = (BaseUCom.proj j dim bb).conjTranspose * M.conjTranspose := by
    intro bb; cases bb
    · rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hc0]
    · rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hc1]
  have push : ∀ (bb : Bool),
      BaseUCom.proj j dim bb * (M * ρ * M.conjTranspose) * (BaseUCom.proj j dim bb).conjTranspose
        = M * (BaseUCom.proj j dim bb * ρ * (BaseUCom.proj j dim bb).conjTranspose) * M.conjTranspose := by
    intro bb
    have hcbb : BaseUCom.proj j dim bb * M = M * BaseUCom.proj j dim bb := by cases bb <;> [exact hc0; exact hc1]
    calc BaseUCom.proj j dim bb * (M * ρ * M.conjTranspose) * (BaseUCom.proj j dim bb).conjTranspose
        = (BaseUCom.proj j dim bb * M) * ρ * (M.conjTranspose * (BaseUCom.proj j dim bb).conjTranspose) := by
          simp only [Matrix.mul_assoc]
      _ = (M * BaseUCom.proj j dim bb) * ρ * ((BaseUCom.proj j dim bb).conjTranspose * M.conjTranspose) := by
          rw [hcbb, hcH bb]
      _ = M * (BaseUCom.proj j dim bb * ρ * (BaseUCom.proj j dim bb).conjTranspose) * M.conjTranspose := by
          simp only [Matrix.mul_assoc]
  simp only [BaseCom.c_eval_measure] at h ⊢
  rw [push true, push false, ← Matrix.add_mul, ← Matrix.mul_add, h]

#verify_clean bitFixed_conj_mat
#verify_clean measFixed_conj_mat

/-- **`t` outside `embCoh w T k`'s image** whenever `t ≠ 1+k` and `t ≤ w` (records `[0,w]` in the full frame
    other than the stage-`k` control `1+k`).  `embCoh … m = if m=0 then 1+k else w+m`; the first branch is
    excluded by `htk`, the second by `t ≤ w < w+1 ≤ w+m`.  Covers records BELOW the stage (`jc < k`) AND wire
    `0`, complementing `oneplus_not_mem_embCoh` (which only covers records ABOVE). -/
theorem not_mem_embCoh_of_le (w T k t : Nat) (htk : t ≠ 1 + k) (htw : t ≤ w) :
    ∀ n, t ≠ embCoh w T k n := by
  intro n; unfold embCoh; split_ifs with h
  · exact htk
  · omega

#verify_clean not_mem_embCoh_of_le

/-! #### §11.4 — THE INVARIANT + its preservation across one DISTINCT stage. -/

/-- **The countdown invariant at level `n`.**  About to run stages `n-1 … 0`: the reused control wire `0`
    is fresh (`BitFixed 0 false`), records `< n` are still `|0⟩` (`BitFixed (1+jc) false`, unprocessed), and
    records `[n, w)` are already processed/measured (`MeasFixed (1+jc)`). -/
def RecInvariant (w T n : Nat) (ρ : DensityMat (1 + (w + T))) : Prop :=
  BitFixed 0 false ρ
    ∧ (∀ jc, jc < n → BitFixed (1 + jc) false ρ)
    ∧ (∀ jc, n ≤ jc → jc < w → MeasFixed (1 + jc) ρ)

/-- **★ INVARIANT PRESERVATION across one DISTINCT stage.**  If `RecInvariant w T (n+1) σ` holds and
    `n+1 ≤ w`, then after the DISTINCT stage `n` the level drops to `n`:
    `RecInvariant w T n (c_eval (distStageFaithful w T pkCore n) σ)`.  Computed on the DISTINCT stage
    (`distStageFaithful_coherent`, whose higher-record MeasFixed input is clause 3 of the level-`n+1`
    invariant): the stage's density action is `measure (1+n) ∘ (distCohStageMat n conj)`, which touches only
    wire `1+n` and the phase-kick wires (`embCoh` image); every OTHER fixed wire survives by
    `bitFixed_conj_mat`/`measFixed_conj_mat` (proj commutes past `distCohStageMat` via
    `proj_comm_distCohStageMat`) then `bitFixed_measure_other`/`measFixed_measure_other`, and the freshly
    measured `1+n` becomes `MeasFixed` via `measFixed_of_measure`. -/
theorem recInvariant_preserved (w T n : Nat) (hn1 : n + 1 ≤ w)
    (pkCore : Nat → BaseUCom (1 + T)) (σ : DensityMat (1 + (w + T)))
    (hInv : RecInvariant w T (n + 1) σ) :
    RecInvariant w T n (BaseCom.c_eval (distStageFaithful w T pkCore n) σ) := by
  obtain ⟨h0, hlow, hhi⟩ := hInv
  have hnw : n < w := by omega
  -- coherentize the stage on σ (higher records MeasFixed = clause 3 for jc > n)
  have hmfhi : ∀ jc, n + 1 ≤ jc → jc < w → MeasFixed (1 + jc) σ := fun jc h1 h2 => hhi jc h1 h2
  have hcoh := distStageFaithful_coherent w T n hnw pkCore σ hmfhi
  set M := distCohStageMat w T pkCore n with hM
  -- helper: proj at a fixed wire t (≠ 1+n, ≤ w) commutes with M
  have hcomm : ∀ t, t < 1 + (w + T) → t ≠ 1 + n → t ≤ w → ∀ b,
      BaseUCom.proj t (1 + (w + T)) b * M = M * BaseUCom.proj t (1 + (w + T)) b := by
    intro t htd htn htw b
    rw [hM]
    exact proj_comm_distCohStageMat w T n t hnw htd htn (not_mem_embCoh_of_le w T n t htn htw) pkCore b
  refine ⟨?_, ?_, ?_⟩
  · -- BitFixed 0 false: 0 ≠ 1+n, 0 ≤ w
    rw [hcoh]
    have hbfM : BitFixed 0 false (M * σ * M.conjTranspose) :=
      bitFixed_conj_mat 0 false M σ h0 (hcomm 0 (by omega) (by omega) (by omega) false)
    exact bitFixed_measure_other 0 (1 + n) false (by omega) (by omega) (by omega)
      (M * σ * M.conjTranspose) hbfM
  · -- BitFixed (1+jc) false for jc < n
    intro jc hjc
    rw [hcoh]
    have hbfσ : BitFixed (1 + jc) false σ := hlow jc (by omega)
    have hbfM : BitFixed (1 + jc) false (M * σ * M.conjTranspose) :=
      bitFixed_conj_mat (1 + jc) false M σ hbfσ
        (hcomm (1 + jc) (by omega) (by omega) (by omega) false)
    exact bitFixed_measure_other (1 + jc) (1 + n) false (by omega) (by omega) (by omega)
      (M * σ * M.conjTranspose) hbfM
  · -- MeasFixed (1+jc) for n ≤ jc < w
    intro jc hjcn hjcw
    rw [hcoh]
    rcases eq_or_lt_of_le hjcn with hjceq | hjcgt
    · -- jc = n: freshly measured
      subst hjceq
      exact FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.measFixed_of_measure
        (1 + n) (M * σ * M.conjTranspose)
    · -- jc > n: survives the stage
      have hmfσ : MeasFixed (1 + jc) σ := hhi jc (by omega) hjcw
      have hmfM : MeasFixed (1 + jc) (M * σ * M.conjTranspose) :=
        measFixed_conj_mat (1 + jc) M σ hmfσ
          (hcomm (1 + jc) (by omega) (by omega) (by omega) false)
          (hcomm (1 + jc) (by omega) (by omega) (by omega) true)
      exact FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify.measFixed_measure_other
        (1 + jc) (1 + n) (by omega) (by omega) (by omega) (M * σ * M.conjTranspose) hmfM

#verify_clean recInvariant_preserved

/-! #### §11.5 — the invariant-carrying countdown induction. -/

/-- **★★ THE COUNTDOWN INDUCTION (aux).**  For every `n ≤ w` and every density `σ` satisfying the level-`n`
    invariant, the recycled faithful countdown `recCountdownFaithful … (pkRec …) n` equals the DISTINCT
    countdown `distCountdownFaithful w T pkCore n` as density channels.  Mirrors
    `RecycledFaithfulQFT.recH2FoldFaithful_aux`: the per-stage bridge is
    `recStageFaithful_eq_distStageFaithful` (STEP 4b, extracting `h0`/`hkfresh`/`hmfhi` from the invariant),
    then `recInvariant_preserved` drops the level and the IH closes on the post-stage density. -/
theorem recCountdownFaithful_eq_dist_aux (w T : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) :
    ∀ n, n ≤ w → ∀ (σ : DensityMat (1 + (w + T))), RecInvariant w T n σ →
      BaseCom.c_eval
          (recCountdownFaithful (dim := 1 + (w + T)) w angCanon recCanon (pkRec w T pkCore) n) σ
        = BaseCom.c_eval (distCountdownFaithful w T pkCore n) σ := by
  intro n
  induction n with
  | zero =>
    intro _ σ _
    show BaseCom.c_eval (Com.cskip : BaseCom (1 + (w + T))) σ = BaseCom.c_eval (Com.cskip) σ
    rfl
  | succ k ih =>
    intro hk σ hInv
    obtain ⟨h0, hlow, hhi⟩ := hInv
    have hkw : k < w := by omega
    -- extract the per-stage hypotheses from the level-(k+1) invariant
    have hkfresh : FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed (1 + k) false σ :=
      hlow k (by omega)
    have hmfhi : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (1 + jc) σ := fun jc h1 h2 => hhi jc h1 h2
    -- one recycled stage = one distinct stage (STEP 4b)
    have hstage : BaseCom.c_eval (recStageFaithful w k angCanon recCanon (pkRec w T pkCore)) σ
        = BaseCom.c_eval (distStageFaithful w T pkCore k) σ :=
      recStageFaithful_eq_distStageFaithful w T k hkw pkCore hwt σ h0 hkfresh hmfhi
    -- the post-stage density satisfies the level-k invariant
    have hpres : RecInvariant w T k (BaseCom.c_eval (distStageFaithful w T pkCore k) σ) :=
      recInvariant_preserved w T k (by omega) pkCore σ ⟨h0, hlow, hhi⟩
    -- unfold both countdowns and recurse
    show BaseCom.c_eval
          (recCountdownFaithful (dim := 1 + (w + T)) w angCanon recCanon (pkRec w T pkCore) k)
          (BaseCom.c_eval (recStageFaithful w k angCanon recCanon (pkRec w T pkCore)) σ)
        = BaseCom.c_eval (distCountdownFaithful w T pkCore k)
            (BaseCom.c_eval (distStageFaithful w T pkCore k) σ)
    rw [hstage, ih (by omega) _ hpres]

#verify_clean recCountdownFaithful_eq_dist_aux

/-! #### §11.6 — the fresh input satisfies the top-level (`n = w`) invariant. -/

open FormalRV.Core.DensityPtrace (proj_zero_factor)
open FormalRV.Shor.ShiftBaseCom (proj_shift)
open FormalRV.Framework (proj0_mul_proj0)

/-- `proj0 : Square 1` is self-adjoint (concrete 2×2 hermiticity). -/
theorem proj0_conjTranspose : (proj0 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = proj0 := by
  ext a c; fin_cases a <;> fin_cases c <;> simp [proj0, Matrix.conjTranspose_apply]

/-- **`BitFixed` transports across a `Square`-dimension cast.**  For `h : a = b` a `Nat` equality, a
    `BitFixed q b' M` on `M : Square a` becomes `BitFixed q b'` on the cast `Square b`.  `subst h` collapses the
    cast to the identity. -/
theorem cast_bitFixed {a b : Nat} (h : a = b) (M : Square a) (q : Nat) (b' : Bool)
    (hbf : BitFixed q b' M) :
    BitFixed q b' (cast (by rw [h] : Square a = Square b) M) := by
  subst h
  simpa using hbf

/-- **`BitFixed q b` of a left-`kronSq`-conjugated density transports one wire up.**  If `τ : Square (w+T)`
    is `BitFixed q b`, then `kronSq A τ : Square (1+(w+T))` is `BitFixed (1+q) b` — the projector at the
    shifted wire `1+q` is `kronSq 1 (proj q b)` (`proj_shift`, `m=1`), which conjugates through the leading
    `A`-factor untouched (`1·A·1 = A` on the left block, `proj·τ·projᴴ = τ` on the right block via `hbf`). -/
theorem bitFixed_kronSq_shift {w T : Nat} (A : Square 1) (q : Nat) (b : Bool) (τ : Square (w + T))
    (hbf : BitFixed q b τ) :
    BitFixed (1 + q) b (kronSq A τ : Square (1 + (w + T))) := by
  unfold BitFixed at hbf ⊢
  have hps : BaseUCom.proj (1 + q) (1 + (w + T)) b = kronSq (1 : Square 1) (BaseUCom.proj q (w + T) b) :=
    proj_shift 1 (w + T) q b
  rw [hps, kronSq_conjTranspose, Matrix.conjTranspose_one, kronSq_mul, kronSq_mul,
      Matrix.one_mul, Matrix.mul_one, hbf]

/-- **`freshRecords` is `BitFixed` on every record wire `jc < w`.**  Induction on `w`: at `w+1` the cast-wrapped
    `kronSq proj0 (freshRecords w T ρ)` has wire `0` fixed (`proj_zero_factor`, `proj0·proj0 = proj0`) and each
    wire `1+jc'` (`jc' < w`) fixed by lifting the IH via `bitFixed_kronSq_shift`.  The `Nat.add` reassociation
    `(w+1)+T = 1+(w+T)` is handled by `subst`-generalizing the cast away with `omega`-proved equalities. -/
theorem freshRecords_bitFixed (w T : Nat) (ρ : Square T) :
    ∀ jc, jc < w → BitFixed jc false (freshRecords w T ρ) := by
  induction w with
  | zero => intro jc hjc; omega
  | succ w ih =>
    intro jc hjc
    -- unfold the recursive freshRecords; peel the cast by rewriting the dim equality
    have hstep : freshRecords (w + 1) T ρ
        = cast (by rw [show (1 : Nat) + (w + T) = (w + 1) + T by omega])
            (kronSq proj0 (freshRecords w T ρ) : Square (1 + (w + T))) := rfl
    -- prove the un-cast BitFixed on Square (1+(w+T)), then transport it across the cast
    have huncast : BitFixed jc false (kronSq proj0 (freshRecords w T ρ) : Square (1 + (w + T))) := by
      match jc, hjc with
      | 0, _ =>
        -- wire 0: proj 0 false = kronSq proj0 1
        unfold BitFixed
        have hp0 : BaseUCom.proj 0 (1 + (w + T)) false
            = kronSq (proj0 : Square 1) (1 : Square (w + T)) := by
          rw [proj_zero_factor]; rfl
        rw [hp0, kronSq_conjTranspose, Matrix.conjTranspose_one, proj0_conjTranspose,
            kronSq_mul, kronSq_mul, proj0_mul_proj0, proj0_mul_proj0, Matrix.one_mul, Matrix.mul_one]
      | jc' + 1, hjc' =>
        have hjc'w : jc' < w := by omega
        have := bitFixed_kronSq_shift (w := w) (T := T) proj0 jc' false (freshRecords w T ρ)
          (ih jc' hjc'w)
        rwa [show (1 : Nat) + jc' = jc' + 1 by omega] at this
    -- transport huncast across the cast in hstep
    rw [hstep]
    exact cast_bitFixed (show (1 : Nat) + (w + T) = (w + 1) + T by omega)
      (kronSq proj0 (freshRecords w T ρ)) jc false huncast

/-- **Wire `0` of a leading-`kronSq proj0` density is `BitFixed 0 false`.**  `proj 0 false = kronSq proj0 1`
    (`proj_zero_factor`), and `proj0·proj0·proj0ᴴ = proj0`, `1·τ·1 = τ`. -/
theorem bitFixed_zero_kronSq_proj0 {w T : Nat} (τ : Square (w + T)) :
    BitFixed 0 false (kronSq (proj0 : Square 1) τ : Square (1 + (w + T))) := by
  unfold BitFixed
  have hp0 : BaseUCom.proj 0 (1 + (w + T)) false
      = kronSq (proj0 : Square 1) (1 : Square (w + T)) := by rw [proj_zero_factor]; rfl
  rw [hp0, kronSq_conjTranspose, Matrix.conjTranspose_one, proj0_conjTranspose,
      kronSq_mul, kronSq_mul, proj0_mul_proj0, proj0_mul_proj0, Matrix.one_mul, Matrix.mul_one]

#verify_clean bitFixed_kronSq_shift
#verify_clean proj0_conjTranspose
#verify_clean cast_bitFixed
#verify_clean freshRecords_bitFixed
#verify_clean bitFixed_zero_kronSq_proj0

/-- **★ THE FRESH INPUT SATISFIES THE TOP-LEVEL (`n = w`) INVARIANT.**  `freshInput w T ρ = kronSq proj0
    (freshRecords w T ρ)`: wire `0` is fresh (`bitFixed_zero_kronSq_proj0`), every record `1+jc` (`jc < w`) is
    fresh (`bitFixed_kronSq_shift` on `freshRecords_bitFixed`), and the `MeasFixed` clause is VACUOUS
    (`w ≤ jc < w` is empty). -/
theorem freshInput_RecInvariant (w T : Nat) (ρ_work : Square T) :
    RecInvariant w T w (freshInput w T ρ_work) := by
  unfold RecInvariant freshInput
  refine ⟨?_, ?_, ?_⟩
  · exact bitFixed_zero_kronSq_proj0 (freshRecords w T ρ_work)
  · intro jc hjc
    exact bitFixed_kronSq_shift (w := w) (T := T) proj0 jc false (freshRecords w T ρ_work)
      (freshRecords_bitFixed w T ρ_work jc hjc)
  · intro jc hjcn hjcw; omega

#verify_clean freshInput_RecInvariant

/-! #### §11.7 — ★★★ THE TOP-LEVEL FULL-DENSITY EQUALITY. -/

/-- **★★★ STEP 5 — THE RECYCLED FAITHFUL COUNTDOWN = THE DISTINCT-WIRE FAITHFUL COUNTDOWN (full density).**
    On the fresh input `|0⟩_0 ⊗ |0…0⟩_records ⊗ ρ_work`, the whole recycled faithful countdown (reusing wire `0`
    for all `w` stages) equals the DISTINCT-wire faithful countdown (a fresh record/control wire per stage), as a
    FULL density-matrix equality.  Numerically validated EXACT (`validate_countdown.py`, general `pkCore`,
    0.0/4.2e-17).  Instantiate `recCountdownFaithful_eq_dist_aux` at `n = w` with `freshInput_RecInvariant`. -/
theorem recCountdownFaithful_eq_distCountdownFaithful (w T : Nat)
    (pkCore : Nat → BaseUCom (1 + T)) (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i))
    (ρ_work : Square T) :
    BaseCom.c_eval
        (recCountdownFaithful (dim := 1 + (w + T)) w angCanon recCanon (pkRec w T pkCore) w)
        (freshInput w T ρ_work)
      = BaseCom.c_eval (distCountdownFaithful w T pkCore w) (freshInput w T ρ_work) :=
  recCountdownFaithful_eq_dist_aux w T pkCore hwt w (le_refl w) (freshInput w T ρ_work)
    (freshInput_RecInvariant w T ρ_work)

#verify_clean recCountdownFaithful_eq_distCountdownFaithful

/-! ### §12 — STEP 6: THE PREFIX-EXTRACTION CHANNEL IDENTITY.

The DISTINCT-wire faithful countdown `distCountdownFaithful w T pkCore w` interleaves, per stage `k`, a
coherent PREFIX `H (1+k) ; pkCoh k` (on wire `1+k` and the work block) with the BARE offset semi-classical
body `scStageAt (1+(w+T)) 1 w k` (on wires `[1+k, 1+w)`).  Because — for `k' < k` — a lower prefix's wires
`{1+k'} ∪ work` are DISJOINT from the body's wires `[1+k, 1+w)`, the bodies commute past the lower prefixes,
so ALL prefixes gather to the front (`= coherentPrepPk (pkCoh …) w ; coherentPrepH w`) and the bare bodies
reassemble as `semiClassicalCountdownAt (1+(w+T)) 1 w w`.  This is the CROSS-DIMENSIONAL reorder step 6.

The commutation engine is `FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uComm_defers` fed a `UComm (uc_eval prefixesUpTo_k) …`:
the prefix product `V := uc_eval (prefixesUpTo w T pkCore k)` (a UNITARY, whose every wire is `< 1+k` or
`≥ 1+w`) commutes as a density channel past the whole body channel `scStageAt (1+(w+T)) 1 w k` — its measures
INCLUDED — via the single freshness fact `is_fresh_prefixesUpTo`.  Numerically validated exact ~1e-17. -/

open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (scLadderAt ladderAngleAt UComm uComm_defers coherentLadderAt)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase)
open FormalRV.SQIRPort (pad_u_comm_uc_eval_of_fresh map_qubits)

/-- The coherent PREFIX for stage `k` as a `BaseUCom`: `H (1+k)` FIRST, then the relocated phase-kick
    `pkCoh k`.  As a `uc_eval` matrix this is `uc_eval (pkCoh k) · uc_eval (H (1+k))` (seq applies the
    second component last).  Its wires are `{1+k}` (the H) and the image of `embCoh w T k` (the pkCoh). -/
noncomputable def prefixUnitary (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) :
    BaseUCom (1 + (w + T)) :=
  UCom.seq (BaseUCom.H (1 + k)) (pkCoh w T pkCore k)

/-- The gathered PREFIXES of stages `n-1 … 0` as a single `BaseUCom`: stage `k`'s prefix applied FIRST
    (highest first, matching the countdown order), lower prefixes after.  So as a channel
    `c_eval (embedU (prefixesUpTo (k+1))) = c_eval (embedU (prefixesUpTo k)) ∘ c_eval (embedU (prefixUnitary k))`. -/
noncomputable def prefixesUpTo (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    Nat → BaseUCom (1 + (w + T))
  | 0 => BaseUCom.SKIP
  | k + 1 => UCom.seq (prefixUnitary w T pkCore k) (prefixesUpTo w T pkCore k)

/-- **`q` is fresh in `prefixUnitary w T pkCore k'`** whenever `k' < q - 1` … concretely for every body wire
    `q` with `1 + k ≤ q < 1 + w` and every LOWER stage `k' < k`.  The `H (1+k')` wire is `1+k' ≤ k < 1+k ≤ q`,
    and every `pkCoh k'` wire is in `embCoh w T k'`'s image `{1+k'} ∪ {w+j : j ≥ 1}` — the first excluded as
    above, the rest `≥ w+1 > w ≥ q`… i.e. `q < 1+w ≤ w+j`.  So `q ∉` prefix `k'` wires. -/
theorem is_fresh_prefixUnitary (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k k' q : Nat)
    (hk'k : k' < k) (hq1 : 1 + k ≤ q) (hq2 : q < 1 + w) :
    BaseUCom.is_fresh q (prefixUnitary w T pkCore k') := by
  refine ⟨?_, ?_⟩
  · show q ≠ 1 + k'; omega
  · exact is_fresh_map_qubits_of_not_mem (embCoh w T k') q
      (fun n => by unfold embCoh; split_ifs <;> omega) (pkCore k')

/-- **`q` is fresh in the whole gathered prefix `prefixesUpTo w T pkCore k`** for every body wire `q`
    (`1 + k ≤ q < 1 + w`).  Induction on `k`: base `SKIP` needs `q ≠ 0` (`q ≥ 1`); step conjoins the current
    stage's prefix freshness (`is_fresh_prefixUnitary`) with the IH (bumped one lower). -/
theorem is_fresh_prefixesUpTo (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    ∀ (k q : Nat), 1 + k ≤ q → q < 1 + w → BaseUCom.is_fresh q (prefixesUpTo w T pkCore k) := by
  intro k
  induction k with
  | zero => intro q hq1 _; show q ≠ 0; omega
  | succ k ih =>
    intro q hq1 hq2
    refine ⟨?_, ?_⟩
    · exact is_fresh_prefixUnitary w T pkCore (k + 1) k q (by omega) hq1 hq2
    · exact ih q (by omega) hq2

/-- **The prefix product `V := uc_eval (prefixesUpTo w T pkCore k)` commutes with a body leaf.**  Every body
    wire `q` (`1 + k ≤ q < 1 + w`) is fresh in `prefixesUpTo`, so `V` commutes with `pad_u q M` for any `M`.
    Fed to `UComm` at each `embedU` (`M = rotation`) and each `meas`/`measure` node (`M = bool_to_matrix b`). -/
theorem V_comm_pad (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k q : Nat)
    (hq1 : 1 + k ≤ q) (hq2 : q < 1 + w) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    uc_eval (prefixesUpTo w T pkCore k) * pad_u (1 + (w + T)) q M
      = pad_u (1 + (w + T)) q M * uc_eval (prefixesUpTo w T pkCore k) :=
  (pad_u_comm_uc_eval_of_fresh q (prefixesUpTo w T pkCore k)
    (is_fresh_prefixesUpTo w T pkCore k q hq1 hq2) M).symm

/-- Local abbreviation for the prefix product matrix `V_k := uc_eval (prefixesUpTo w T pkCore k)`. -/
noncomputable abbrev Vpref (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) :
    Square (1 + (w + T)) := uc_eval (prefixesUpTo w T pkCore k)

/-- `V_k` commutes with `proj q b` for any body wire `q` (`1+k ≤ q < 1+w`).  `proj q b = pad_u q (bool_to_matrix b)`. -/
theorem Vpref_comm_proj (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k q : Nat)
    (hq1 : 1 + k ≤ q) (hq2 : q < 1 + w) (b : Bool) :
    Vpref w T pkCore k * BaseUCom.proj q (1 + (w + T)) b
      = BaseUCom.proj q (1 + (w + T)) b * Vpref w T pkCore k :=
  V_comm_pad w T pkCore k q hq1 hq2 (BaseUCom.bool_to_matrix b)

/-- `UComm (V_k) (scCPhase jc (1+k) θ)` for a body control `jc` (`1+k+1 ≤ jc < 1+w`).  `scCPhase = meas jc
    (embedU (Rz θ (1+k))) cskip`; the measure wire `jc` commutes (proj) and the `Rz θ (1+k)` leaf commutes
    (`pad_u` at wire `1+k`, a body wire). -/
theorem uComm_scCPhase_pref (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k jc : Nat)
    (hk : k < w) (hjc1 : 1 + k + 1 ≤ jc) (hjc2 : jc < 1 + w) (θ : ℝ) :
    UComm (Vpref w T pkCore k) (scCPhase jc (1 + k) θ : BaseCom (1 + (w + T))) := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · exact Vpref_comm_proj w T pkCore k jc (by omega) hjc2 false
  · exact Vpref_comm_proj w T pkCore k jc (by omega) hjc2 true
  · show Vpref w T pkCore k * uc_eval (BaseUCom.Rz θ (1 + k) : BaseUCom (1 + (w + T))) = _
    show Vpref w T pkCore k * pad_u (1 + (w + T)) (1 + k) (rotation 0 0 θ) = _
    exact V_comm_pad w T pkCore k (1 + k) (by omega) (by omega) (rotation 0 0 θ)

/-- `UComm (V_k) (scLadderAt (1+(w+T)) 1 w k)` for `k < w`.  The ladder is `(control fold of scCPhase) ; H (1+k)`;
    controls `jc ∈ [1+k+1, 1+w)` are body wires (`uComm_scCPhase_pref`), and the final `H (1+k)` is a `pad_u`
    body leaf.  Note `scLadderAt dim 1 w k`'s target is `1 + k` and controls run over `[1+k+1, 1+w)`. -/
theorem uComm_scLadderAt_pref (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) (hk : k < w) :
    UComm (Vpref w T pkCore k) (scLadderAt (1 + (w + T)) 1 w k : BaseCom (1 + (w + T))) := by
  refine ⟨?_, ?_⟩
  · apply FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uComm_foldl_useq
    intro jc hjc
    rw [List.mem_range'] at hjc
    obtain ⟨i, hi, hje⟩ := hjc
    -- `scLadderAt` uses `scCPhase jc (1 + k) (ladderAngleAt 1 k jc)`; `1 + k + 1 = 1 + k + 1`.
    have hjc1 : 1 + k + 1 ≤ jc := by omega
    have hjc2 : jc < 1 + w := by omega
    exact uComm_scCPhase_pref w T pkCore k jc hk hjc1 hjc2 (ladderAngleAt 1 k jc)
  · show Vpref w T pkCore k * uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T))) = _
    show Vpref w T pkCore k * pad_u (1 + (w + T)) (1 + k) (rotation (Real.pi / 2) 0 Real.pi) = _
    exact V_comm_pad w T pkCore k (1 + k) (by omega) (by omega) (rotation (Real.pi / 2) 0 Real.pi)

/-- **★ `UComm (V_k) (scStageAt (1+(w+T)) 1 w k)`.**  Stage = `scLadderAt ; measure (1+k)`; the ladder by
    `uComm_scLadderAt_pref`, and the freshly-measured wire `1+k` (a body wire) by `Vpref_comm_proj`.  This is
    what `uComm_defers` consumes to defer the whole prefix product past the bare body. -/
theorem uComm_scStageAt_pref (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) (hk : k < w) :
    UComm (Vpref w T pkCore k) (scStageAt (1 + (w + T)) 1 w k : BaseCom (1 + (w + T))) := by
  refine ⟨uComm_scLadderAt_pref w T pkCore k hk, ?_, ?_, trivial, trivial⟩
  · exact Vpref_comm_proj w T pkCore k (1 + k) (by omega) (by omega) false
  · exact Vpref_comm_proj w T pkCore k (1 + k) (by omega) (by omega) true

#verify_clean is_fresh_prefixUnitary
#verify_clean is_fresh_prefixesUpTo
#verify_clean uComm_scStageAt_pref

/-- **★★ THE BODY DEFERS PAST THE GATHERED LOWER PREFIXES.**  The prefix product channel
    `c_eval (embedU (prefixesUpTo w T pkCore k))` (all wires `< 1+k` or `≥ 1+w`) commutes past the bare body
    channel `c_eval (scStageAt (1+(w+T)) 1 w k)` (all wires in `[1+k, 1+w)`) — INCLUDING the body's measure.
    Direct from `uComm_defers (Vpref …) (scStageAt …)` fed `uComm_scStageAt_pref`, unfolding both `embedU`
    conjugations. -/
theorem prefixesUpTo_defers_body (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) (hk : k < w)
    (σ : DensityMat (1 + (w + T))) :
    BaseCom.c_eval (Com.embedU (prefixesUpTo w T pkCore k))
        (BaseCom.c_eval (scStageAt (1 + (w + T)) 1 w k) σ)
      = BaseCom.c_eval (scStageAt (1 + (w + T)) 1 w k)
          (BaseCom.c_eval (Com.embedU (prefixesUpTo w T pkCore k)) σ) := by
  show Vpref w T pkCore k * (BaseCom.c_eval (scStageAt (1 + (w + T)) 1 w k) σ)
        * (Vpref w T pkCore k).conjTranspose
      = BaseCom.c_eval (scStageAt (1 + (w + T)) 1 w k)
          (Vpref w T pkCore k * σ * (Vpref w T pkCore k).conjTranspose)
  exact uComm_defers (Vpref w T pkCore k) (scStageAt (1 + (w + T)) 1 w k)
    (uComm_scStageAt_pref w T pkCore k hk) σ

#verify_clean prefixesUpTo_defers_body

/-! ### §12.1 — the general prefix-extraction induction (over the countdown index `n`). -/

/-- **★★ THE PREFIX-EXTRACTION INDUCTION.**  For every `n ≤ w` and every input `σ`, the DISTINCT-wire
    faithful countdown of the first `n` stages equals the BARE offset semi-classical countdown of those
    stages run AFTER gathering their prefixes to the front:
    `c_eval (distCountdownFaithful w T pkCore n) σ
       = c_eval (semiClassicalCountdownAt (1+(w+T)) 1 w n) (c_eval (embedU (prefixesUpTo w T pkCore n)) σ)`.
    Induction on `n`: peel the top stage `k` (its prefix `H(1+k);pkCoh k` is already at the FRONT), apply the
    IH to `distCountdownFaithful k`, then commute the bare body `scStageAt k` past the gathered LOWER prefixes
    `prefixesUpTo k` via `prefixesUpTo_defers_body`, reassembling `semiClassicalCountdownAt (k+1)` and
    `prefixesUpTo (k+1)`. -/
theorem distCountdownFaithful_prefix_extract_aux (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    ∀ n, n ≤ w → ∀ (σ : DensityMat (1 + (w + T))),
      BaseCom.c_eval (distCountdownFaithful w T pkCore n) σ
        = BaseCom.c_eval (semiClassicalCountdownAt (1 + (w + T)) 1 w n)
            (BaseCom.c_eval (Com.embedU (prefixesUpTo w T pkCore n)) σ) := by
  intro n
  induction n with
  | zero =>
    intro _ σ
    -- both sides: distCountdownFaithful 0 = cskip, semiClassicalCountdownAt 0 = cskip,
    -- prefixesUpTo 0 = SKIP (identity conjugation).
    show BaseCom.c_eval (Com.cskip : BaseCom (1 + (w + T))) σ
        = BaseCom.c_eval (Com.cskip : BaseCom (1 + (w + T)))
            (BaseCom.c_eval (Com.embedU (BaseUCom.SKIP : BaseUCom (1 + (w + T)))) σ)
    have hskip : (uc_eval (BaseUCom.SKIP : BaseUCom (1 + (w + T))) : Square (1 + (w + T))) = 1 := by
      show pad_u (1 + (w + T)) 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    simp only [BaseCom.c_eval_skip, BaseCom.c_eval_embedU, hskip, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one]
  | succ k ih =>
    intro hk σ
    have hkw : k < w := by omega
    -- distCountdownFaithful (k+1) = useq (distStageFaithful k) (distCountdownFaithful k)
    -- distStageFaithful k = useq (embedU H(1+k)) (useq (embedU pkCoh k) (scStageAt 1 w k))
    show BaseCom.c_eval (distCountdownFaithful w T pkCore k)
          (BaseCom.c_eval (scStageAt (1 + (w + T)) 1 w k)
            (BaseCom.c_eval (Com.embedU (pkCoh w T pkCore k))
              (BaseCom.c_eval (Com.embedU (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))) σ)))
        = BaseCom.c_eval (semiClassicalCountdownAt (1 + (w + T)) 1 w (k + 1))
            (BaseCom.c_eval (Com.embedU (prefixesUpTo w T pkCore (k + 1))) σ)
    -- the front prefix of stage k, as one embedU (prefixUnitary): H(1+k) then pkCoh k
    have hpref_k : BaseCom.c_eval (Com.embedU (pkCoh w T pkCore k))
          (BaseCom.c_eval (Com.embedU (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))) σ)
        = BaseCom.c_eval (Com.embedU (prefixUnitary w T pkCore k)) σ := by
      show BaseCom.c_eval (Com.embedU (pkCoh w T pkCore k))
            (BaseCom.c_eval (Com.embedU (BaseUCom.H (1 + k))) σ)
          = BaseCom.c_eval (Com.embedU (UCom.seq (BaseUCom.H (1 + k)) (pkCoh w T pkCore k))) σ
      exact (congrFun
        (BaseCom.c_equiv_useq_embedU_embedU (BaseUCom.H (1 + k)) (pkCoh w T pkCore k)) σ)
    rw [hpref_k]
    -- IH on distCountdownFaithful k, applied to `c_eval (scStageAt k) (c_eval (embedU prefixUnitary_k) σ)`
    rw [ih (by omega)]
    -- LHS is now:  semiClassicalCountdownAt k ∘ prefixesUpTo k ∘ scStageAt k ∘ prefixUnitary_k
    -- commute prefixesUpTo k past scStageAt k
    rw [prefixesUpTo_defers_body w T pkCore k hkw]
    -- RHS: semiClassicalCountdownAt (k+1) = scStageAt k then semiClassicalCountdownAt k
    --      prefixesUpTo (k+1) = prefixUnitary k then prefixesUpTo k
    show BaseCom.c_eval (semiClassicalCountdownAt (1 + (w + T)) 1 w k)
          (BaseCom.c_eval (scStageAt (1 + (w + T)) 1 w k)
            (BaseCom.c_eval (Com.embedU (prefixesUpTo w T pkCore k))
              (BaseCom.c_eval (Com.embedU (prefixUnitary w T pkCore k)) σ)))
        = BaseCom.c_eval (semiClassicalCountdownAt (1 + (w + T)) 1 w k)
            (BaseCom.c_eval (scStageAt (1 + (w + T)) 1 w k)
              (BaseCom.c_eval (Com.embedU (prefixesUpTo w T pkCore (k + 1))) σ))
    -- fold the two front embedU's into prefixesUpTo (k+1) = seq (prefixUnitary k) (prefixesUpTo k)
    congr 2
    show BaseCom.c_eval (Com.embedU (prefixesUpTo w T pkCore k))
          (BaseCom.c_eval (Com.embedU (prefixUnitary w T pkCore k)) σ)
        = BaseCom.c_eval
            (Com.embedU (UCom.seq (prefixUnitary w T pkCore k) (prefixesUpTo w T pkCore k))) σ
    exact (congrFun
      (BaseCom.c_equiv_useq_embedU_embedU (prefixUnitary w T pkCore k) (prefixesUpTo w T pkCore k)) σ)

#verify_clean distCountdownFaithful_prefix_extract_aux

/-! ### §12.2 — the reorder: `prefixesUpTo w = coherentPrepPk (pkCoh) w ; coherentPrepH w` (as a channel).

`prefixesUpTo w` INTERLEAVES, per stage `k`, `H(1+k)` then `pkCoh k`.  `coherentPrepH w` is all the H's;
`coherentPrepPk (pkCoh) w` all the phase-kicks.  Because — across DISTINCT stages — an H `H(1+k')` (`k' < k`)
lives on wire `1+k' ≠` any wire of `pkCoh k` (whose wires are `{1+k} ∪ work`), the interleaving reorders to
all-H-first-then-all-pk.  We package `coherentPrepPk` as a single `BaseUCom` (`coherentPrepPkU`) so the whole
reorder is a UNITARY matrix identity `uc_eval (prefixesUpTo w) = uc_eval (coherentPrepPkU w) · uc_eval
(coherentPrepH w)`, then lift it to the channel level. -/

open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT (coherentPrepH coherentPrepPk coherentPrepInput)

/-- `coherentPrepPk (pkCoh) w` as a SINGLE `BaseUCom` (fold of `pkCoh k`, `pkCoh k` FIRST — matching the
    channel order of `coherentPrepPk`).  `uc_eval (coherentPrepPkU (k+1)) = uc_eval (coherentPrepPkU k) · uc_eval
    (pkCoh k)`. -/
noncomputable def coherentPrepPkU (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    Nat → BaseUCom (1 + (w + T))
  | 0 => BaseUCom.SKIP
  | k + 1 => UCom.seq (pkCoh w T pkCore k) (coherentPrepPkU w T pkCore k)

/-- `c_eval (coherentPrepPk (pkCoh w T pkCore) k) = c_eval (embedU (coherentPrepPkU w T pkCore k))` — the
    fold of `embedU`'s is the `embedU` of the folded unitary.  Induction folding
    `BaseCom.c_equiv_useq_embedU_embedU`. -/
theorem coherentPrepPk_eq_embedU (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    ∀ (k : Nat) (σ : DensityMat (1 + (w + T))),
      BaseCom.c_eval (coherentPrepPk (pkCoh w T pkCore) k) σ
        = BaseCom.c_eval (Com.embedU (coherentPrepPkU w T pkCore k)) σ := by
  intro k
  induction k with
  | zero =>
    intro σ
    show BaseCom.c_eval (Com.cskip : BaseCom (1 + (w + T))) σ
        = BaseCom.c_eval (Com.embedU (BaseUCom.SKIP : BaseUCom (1 + (w + T)))) σ
    have hskip : (uc_eval (BaseUCom.SKIP : BaseUCom (1 + (w + T))) : Square (1 + (w + T))) = 1 := by
      show pad_u (1 + (w + T)) 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    simp only [BaseCom.c_eval_skip, BaseCom.c_eval_embedU, hskip, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one]
  | succ k ih =>
    intro σ
    show BaseCom.c_eval (coherentPrepPk (pkCoh w T pkCore) k)
          (BaseCom.c_eval (Com.embedU (pkCoh w T pkCore k)) σ)
        = BaseCom.c_eval
            (Com.embedU (UCom.seq (pkCoh w T pkCore k) (coherentPrepPkU w T pkCore k))) σ
    rw [ih]
    exact (congrFun
      (BaseCom.c_equiv_useq_embedU_embedU (pkCoh w T pkCore k) (coherentPrepPkU w T pkCore k)) σ)

/-- **`H(1+k')` is fresh in `pkCoh k`** for `k' < k`.  `pkCoh k = map_qubits (embCoh w T k)`; its image is
    `{1+k} ∪ {w+n : n ≥ 1}`, and `1+k' ≠ 1+k` (`k'<k`), `1+k' ≤ k < 1+w ≤ w+n`. -/
theorem is_fresh_H_pkCoh (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k k' : Nat)
    (hk'k : k' < k) (hkw : k < w) :
    BaseUCom.is_fresh (1 + k') (pkCoh w T pkCore k) := by
  unfold pkCoh
  exact is_fresh_map_qubits_of_not_mem (embCoh w T k) (1 + k')
    (fun n => by unfold embCoh; split_ifs <;> omega) (pkCore k)

/-- **`uc_eval (coherentPrepH j)` commutes with `uc_eval (pkCoh k)`** for `j ≤ k < w`.  `coherentPrepH j` is a
    product of `H(1+j')` (`j' < j ≤ k`) each on a wire fresh in `pkCoh k` (`is_fresh_H_pkCoh`); induction on
    `j` folding `pad_u_comm_uc_eval_of_fresh`. -/
theorem coherentPrepH_comm_pkCoh (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) (hkw : k < w) :
    ∀ j, j ≤ k →
      uc_eval (coherentPrepH j : BaseUCom (1 + (w + T))) * uc_eval (pkCoh w T pkCore k)
        = uc_eval (pkCoh w T pkCore k) * uc_eval (coherentPrepH j : BaseUCom (1 + (w + T))) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hskip : (uc_eval (coherentPrepH 0 : BaseUCom (1 + (w + T))) : Square (1 + (w + T))) = 1 := by
      show pad_u (1 + (w + T)) 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    rw [hskip, Matrix.one_mul, Matrix.mul_one]
  | succ j ih =>
    intro hj
    -- coherentPrepH (j+1) = seq (H(1+j)) (coherentPrepH j); uc_eval = uc_eval(coherentPrepH j) * pad_u (1+j)
    simp only [coherentPrepH, uc_eval_seq]
    have hH : uc_eval (BaseUCom.H (1 + j) : BaseUCom (1 + (w + T)))
        = pad_u (1 + (w + T)) (1 + j) (rotation (Real.pi / 2) 0 Real.pi) := rfl
    rw [hH, Matrix.mul_assoc,
        pad_u_comm_uc_eval_of_fresh (1 + j) (pkCoh w T pkCore k)
          (is_fresh_H_pkCoh w T pkCore k j (by omega) hkw) (rotation (Real.pi / 2) 0 Real.pi),
        ← Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc]

/-- **★ THE REORDER (matrix identity).**  `uc_eval (prefixesUpTo w T pkCore n) = uc_eval (coherentPrepPkU w T
    pkCore n) · uc_eval (coherentPrepH n)` for `n ≤ w`: gather all H's to the right (applied first) and all
    phase-kicks to the left.  Induction on `n`: the new stage contributes `uc(pkCoh n) · uc(H(1+n))`; the
    inductive `Hprod_n` slides past `uc(pkCoh n)` by `coherentPrepH_comm_pkCoh`. -/
theorem prefixesUpTo_eq_reorder (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    ∀ n, n ≤ w →
      uc_eval (prefixesUpTo w T pkCore n)
        = uc_eval (coherentPrepPkU w T pkCore n)
            * uc_eval (coherentPrepH n : BaseUCom (1 + (w + T))) := by
  intro n
  induction n with
  | zero =>
    intro _
    have hskip : (uc_eval (BaseUCom.SKIP : BaseUCom (1 + (w + T))) : Square (1 + (w + T))) = 1 := by
      show pad_u (1 + (w + T)) 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    show uc_eval (BaseUCom.SKIP : BaseUCom (1 + (w + T)))
        = uc_eval (BaseUCom.SKIP : BaseUCom (1 + (w + T)))
            * uc_eval (BaseUCom.SKIP : BaseUCom (1 + (w + T)))
    rw [hskip, Matrix.one_mul]
  | succ k ih =>
    intro hk
    have hkw : k < w := by omega
    -- LHS: uc_eval (prefixesUpTo (k+1)) = uc_eval (prefixesUpTo k) * (uc_eval (pkCoh k) * uc_eval (H(1+k)))
    -- RHS: (uc(coherentPrepPkU k) * uc(pkCoh k)) * (uc(coherentPrepH k) * uc(H(1+k)))
    simp only [prefixesUpTo, prefixUnitary, coherentPrepPkU, coherentPrepH, uc_eval_seq]
    rw [ih (by omega)]
    -- goal: (Pk · Hk) · (uc(pkCoh k) · Hgate) = (Pk · uc(pkCoh k)) · (Hk · Hgate)
    -- fully right-associate, then swap Hk · uc(pkCoh k) = uc(pkCoh k) · Hk
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        coherentPrepH_comm_pkCoh w T pkCore k hkw k (le_refl k)]

/-- **★★ THE PREFIX CHANNEL SPLITS as `coherentPrepPk ; embedU coherentPrepH`.**  Lifts the matrix reorder to
    the density channel: `c_eval (embedU (prefixesUpTo w T pkCore n)) σ = c_eval (coherentPrepPk (pkCoh …) n)
    (c_eval (embedU (coherentPrepH n)) σ)` for `n ≤ w`. -/
theorem prefixesUpTo_channel_split (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (n : Nat) (hn : n ≤ w)
    (σ : DensityMat (1 + (w + T))) :
    BaseCom.c_eval (Com.embedU (prefixesUpTo w T pkCore n)) σ
      = BaseCom.c_eval (coherentPrepPk (pkCoh w T pkCore) n)
          (BaseCom.c_eval (Com.embedU (coherentPrepH n : BaseUCom (1 + (w + T)))) σ) := by
  rw [coherentPrepPk_eq_embedU w T pkCore n]
  show uc_eval (prefixesUpTo w T pkCore n) * σ * (uc_eval (prefixesUpTo w T pkCore n)).conjTranspose
      = uc_eval (coherentPrepPkU w T pkCore n)
          * (uc_eval (coherentPrepH n : BaseUCom (1 + (w + T))) * σ
            * (uc_eval (coherentPrepH n : BaseUCom (1 + (w + T)))).conjTranspose)
          * (uc_eval (coherentPrepPkU w T pkCore n)).conjTranspose
  rw [prefixesUpTo_eq_reorder w T pkCore n hn, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

#verify_clean coherentPrepPk_eq_embedU
#verify_clean coherentPrepH_comm_pkCoh
#verify_clean prefixesUpTo_eq_reorder
#verify_clean prefixesUpTo_channel_split

/-! ### §12.3 — ★★★ STEP 6: THE PREFIX-EXTRACTION CHANNEL IDENTITY (top level). -/

/-- **★★★ STEP 6 — THE PREFIX-EXTRACTION CHANNEL IDENTITY.**  For ANY input `σ` (holds for any `σ` — a pure
    disjoint-wire circuit commutation, numerically validated exact ~1e-17 for general `pkCore`), the whole
    DISTINCT-wire faithful countdown `distCountdownFaithful w T pkCore w` equals the BARE offset semi-classical
    countdown `semiClassicalCountdownAt (1+(w+T)) 1 w w` run on the coherently-prepped input `coherentPrepPk
    (pkCoh …) w ; embedU (coherentPrepH w)` — i.e. all `H;pkCoh` prefixes gather to the front.  PROOF:
    `distCountdownFaithful_prefix_extract_aux` at `n = w` (peel-and-defer induction, engine
    `FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.uComm_defers`) then `prefixesUpTo_channel_split` at `n = w` (the reorder to
    `coherentPrepPk ; coherentPrepH`). -/
theorem distCountdownFaithful_prefix_extract (w T : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) (σ : DensityMat (1 + (w + T))) :
    BaseCom.c_eval (distCountdownFaithful w T pkCore w) σ
      = BaseCom.c_eval (semiClassicalCountdownAt (1 + (w + T)) 1 w w)
          (BaseCom.c_eval (coherentPrepPk (pkCoh w T pkCore) w)
            (BaseCom.c_eval (Com.embedU (coherentPrepH w)) σ)) := by
  rw [distCountdownFaithful_prefix_extract_aux w T pkCore w (le_refl w) σ,
      prefixesUpTo_channel_split w T pkCore w (le_refl w) σ]

#verify_clean distCountdownFaithful_prefix_extract

/-! ### §13 — ★★★ STEP 7: THE CORE THEOREM (recycled faithful = coherent, diagonally). -/

open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (semiClassicalCountdownAt coherentCountdownAt h2foldAt)

/-- **★★★ STEP 7 — THE CORE THEOREM `RecMarginalIdentityFaithfulCore` HOLDS.**  For every diagonal index
    `idx`, the recycled faithful countdown (reusing wire `0` for all `w` stages) on the fresh input equals the
    COHERENT countdown `coherentCountdownAt (1+(w+T)) 1 w w` on the coherent phase-kicked input
    `coherentPrepInput (pkCoh …) (freshRecords …)`.  This CLOSES the `pkCore`-parametric faithfulness
    interface.  PROOF (uniform in `w`):
      (1) `recCountdownFaithful_eq_distCountdownFaithful` (STEP 5) rewrites the recycled countdown to the
          DISTINCT-wire one on `freshInput` (full-density equality, hence entrywise);
      (2) `distCountdownFaithful_prefix_extract` (STEP 6) gathers the `H;pkCoh` prefixes to the front — and,
          since `freshInput w T ρ_work = kronSq proj0 (freshRecords w T ρ_work)` DEFINITIONALLY, the prepped
          input `coherentPrepPk (pkCoh …) w ; embedU (coherentPrepH w)` applied to `freshInput` is LITERALLY
          `coherentPrepInput (pkCoh …) (freshRecords …)`;
      (3) `h2foldAt` (base `1`, `hfit : 1+w ≤ 1+(w+T)`, `hdim : 0 < 1+(w+T)`) turns the BARE offset
          semi-classical countdown's diagonal into the COHERENT `embedU (coherentCountdownAt …)` diagonal — on
          the SAME prepped input = RHS. -/
theorem RecMarginalIdentityFaithfulCore_holds (w T : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) (ρ_work : Square T) :
    RecMarginalIdentityFaithfulCore w T pkCore ρ_work := by
  intro idx
  -- (1) STEP 5: recycled countdown = distinct countdown on freshInput (full density ⇒ entrywise)
  rw [recCountdownFaithful_eq_distCountdownFaithful w T pkCore hwt ρ_work]
  -- (2) STEP 6: gather prefixes; freshInput = kronSq proj0 (freshRecords) so the prepped input is
  --     literally coherentPrepInput (pkCoh …) (freshRecords …).
  rw [distCountdownFaithful_prefix_extract w T pkCore hwt (freshInput w T ρ_work)]
  -- the prepped input is `coherentPrepInput (pkCoh …) (freshRecords …)` DEFINITIONALLY
  --   (freshInput w T ρ_work = kronSq proj0 (freshRecords w T ρ_work)).
  show (BaseCom.c_eval (semiClassicalCountdownAt (1 + (w + T)) 1 w w)
          (coherentPrepInput (pkCoh w T pkCore) (freshRecords w T ρ_work))) idx idx
      = (BaseCom.c_eval (Com.embedU (coherentCountdownAt (1 + (w + T)) 1 w w))
          (coherentPrepInput (pkCoh w T pkCore) (freshRecords w T ρ_work))) idx idx
  -- (3) h2foldAt (base 1): the semi-classical countdown's diagonal = the coherent countdown's diagonal.
  exact h2foldAt 1 w (by omega) (by omega)
    (coherentPrepInput (pkCoh w T pkCore) (freshRecords w T ρ_work)) idx

#verify_clean RecMarginalIdentityFaithfulCore_holds

/-! ### §14 — ★★★ STEP 8a: THE RECORD-MARGINAL COROLLARY (`ptraceFirst`/`partial_meas_index` shape).

The CORE THEOREM `RecMarginalIdentityFaithfulCore_holds` is an ALL-INDEX diagonal equality of the two FULL
densities on the reused-control frame `1 + (w + T)`.  This section derives the record-register MARGINAL form
matching the closed `SemiClassicalTwoRegIQFTBornMarginal_lifted`: trace out the reused control wire `0`
(`ptraceFirst 1 (w+T)`) and read the diagonal at the partial-measurement slot `partial_meas_index`.

The reduction rests on ONE structural fact — BOTH densities are wire-`0`-`|0⟩`-supported (`BitFixed 0 false`):
  • the LHS `recCountdownFaithful … w (freshInput …)` because the last stage's record-reset returns wire `0`
    to `|0⟩` (via `recH2FoldFaithful` ⇒ `recCohCountdownFaithful_factorization`, `w>0`; the `w=0` case is
    `freshInput` itself, a leading `kronSq proj0`);
  • the RHS `embedU (coherentCountdownAt (1+(w+T)) 1 w w)` on `coherentPrepInput` because NOTHING touches wire
    `0` (the countdown/prep-H/prep-pk all live on wires `≥ 1`).
On a `BitFixed 0 false` density, `ptraceFirst 1 (w+T) ρ j j = ρ (combine 0 j)(combine 0 j)` (the wire-`0`=`1`
diagonal vanishes; via the `kronSq proj0` reconstruction `ctrl0_supported_kronSq_proj0`), so the per-slice
marginal diagonal is the FULL diagonal at the lifted index `kron_vec_combine 0 (partial_meas_index …)` — where
the CORE THEOREM applies verbatim. -/

open FormalRV.Core.DensityPtrace (ptraceFirst)
open FormalRV.QFT.RecycledQFT.Support.RecycledOutcomeRecord (ctrl0_supported_kronSq_proj0)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT (coherentPrepH coherentPrepPk coherentPrepInput)
open FormalRV.SQIRPort (partial_meas_index)

/-! #### §14.1 — the ptrace-diagonal helper. -/

/-- **★ THE PTRACE-DIAGONAL HELPER.**  For a wire-`0`-`|0⟩`-supported density `ρ` (`BitFixed 0 false ρ`), the
    reduced-density diagonal at `j` equals the FULL diagonal at the wire-`0`=`0` lift `kron_vec_combine 0 j`.
    `ρ = kronSq proj0 (ptraceFirst 1 t ρ)` (`ctrl0_supported_kronSq_proj0`), and reading `kronSq proj0 X` at the
    `(combine 0 j)` diagonal gives `proj0 0 0 · X j j = X j j` — exactly the reduced diagonal `(ptraceFirst) j j`. -/
theorem ptrace_diag_of_bitFixed0 {t : Nat} (ρ : DensityMat (1 + t))
    (hbf : FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false ρ) (j : Fin (2 ^ t)) :
    (ptraceFirst 1 t ρ) j j
      = ρ (FormalRV.Framework.kron_vec_combine (0 : Fin (2 ^ 1)) j)
          (FormalRV.Framework.kron_vec_combine (0 : Fin (2 ^ 1)) j) := by
  have hrec : ρ = kronSq proj0 (ptraceFirst 1 t ρ) := by
    apply ctrl0_supported_kronSq_proj0
    unfold FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed at hbf
    exact hbf
  conv_rhs => rw [hrec]
  rw [FormalRV.Shor.ShiftBaseCom.kronSq_apply, FormalRV.Framework.kron_vec_high_combine,
      FormalRV.Framework.kron_vec_low_combine,
      show (proj0 : Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin (2 ^ 1)) (0 : Fin (2 ^ 1)) = 1 from by simp [proj0],
      one_mul]

#verify_clean ptrace_diag_of_bitFixed0

/-! #### §14.2 — `BitFixed → MeasFixed` bridge (needed to feed `recH2FoldFaithful`'s fresh-record inputs). -/

/-- **`BitFixed q b σ ⟹ MeasFixed q σ`.**  A wire fixed to a single computational value is trivially diagonal
    (already measured) on that wire: the OTHER-outcome branch `proj q (¬b) · σ · proj q (¬b)ᴴ` vanishes
    (`proj (¬b) · proj b = 0` via `bitFixed_left`), leaving `proj q b · σ · proj q bᴴ = σ`. -/
theorem measFixed_of_bitFixed {dim : Nat} (q : Nat) (b : Bool) (σ : DensityMat dim)
    (h : FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed q b σ) : MeasFixed q σ := by
  unfold MeasFixed
  rw [BaseCom.c_eval_measure]
  have hbl : BaseUCom.proj q dim b * σ = σ :=
    FormalRV.QFT.RecycledQFT.Support.SwapRelocation.bitFixed_left q b σ h
  cases b with
  | false =>
    have htrue : BaseUCom.proj q dim true * σ * (BaseUCom.proj q dim true).conjTranspose = 0 := by
      rw [← hbl, ← Matrix.mul_assoc,
          FormalRV.Framework.BaseUCom.proj_mul_proj_ne q dim true false (by simp),
          Matrix.zero_mul, Matrix.zero_mul]
    rw [htrue, (show BaseUCom.proj q dim false * σ * (BaseUCom.proj q dim false).conjTranspose = σ from h),
        zero_add]
  | true =>
    have hfalse : BaseUCom.proj q dim false * σ * (BaseUCom.proj q dim false).conjTranspose = 0 := by
      rw [← hbl, ← Matrix.mul_assoc,
          FormalRV.Framework.BaseUCom.proj_mul_proj_ne q dim false true (by simp),
          Matrix.zero_mul, Matrix.zero_mul]
    rw [(show BaseUCom.proj q dim true * σ * (BaseUCom.proj q dim true).conjTranspose = σ from h), hfalse,
        add_zero]

#verify_clean measFixed_of_bitFixed

/-! #### §14.3 — LHS wire-`0`-`|0⟩` fact. -/

/-- **★ THE LHS IS WIRE-`0`-`|0⟩`-SUPPORTED.**  `recCountdownFaithful … w (freshInput …)` is `BitFixed 0 false`.
    `w = 0`: it is `freshInput = kronSq proj0 (freshRecords …)` (`bitFixed_zero_kronSq_proj0`).  `w = w'+1`: the
    recycled countdown coincides with the coherent one on `freshInput` (`recH2FoldFaithful`, whose hypotheses
    hold for the canonical `recCanon = 1+·` / `pkRec` — records in range, injective, phase-kick commutes off the
    record wires by `proj_comm_map_qubits`, fresh records `MeasFixed` via `freshRecords_bitFixed` +
    `measFixed_of_bitFixed`), which then factors as `kronSq proj0 (ptraceFirst …)` by
    `recCohCountdownFaithful_factorization`. -/
theorem bitFixed_zero_lhs (w T : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) (ρ_work : Square T) :
    FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false
      (BaseCom.c_eval
        (recCountdownFaithful (dim := 1 + (w + T)) w angCanon recCanon (pkRec w T pkCore) w)
        (freshInput w T ρ_work)) := by
  cases w with
  | zero =>
    -- recCountdownFaithful … 0 = cskip; freshInput 0 T ρ = kronSq proj0 (freshRecords 0 T ρ)
    show FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false
      (BaseCom.c_eval (Com.cskip : BaseCom (1 + (0 + T))) (freshInput 0 T ρ_work))
    rw [BaseCom.c_eval_skip]
    unfold freshInput
    exact bitFixed_zero_kronSq_proj0 (freshRecords 0 T ρ_work)
  | succ w' =>
    have hdim : 0 < 1 + ((w' + 1) + T) := by omega
    have hrange : ∀ jc, jc < (w' + 1) → recCanon jc < 1 + ((w' + 1) + T) ∧ recCanon jc ≠ 0 := by
      intro jc _; have hrec : recCanon jc = 1 + jc := rfl
      rw [hrec]; exact ⟨by omega, by omega⟩
    have hinj : ∀ jc jc', jc < (w' + 1) → jc' < (w' + 1) → recCanon jc = recCanon jc' → jc = jc' := by
      intro jc jc' _ _ he
      have h1 : recCanon jc = 1 + jc := rfl
      have h2 : recCanon jc' = 1 + jc' := rfl
      rw [h1, h2] at he; omega
    have hpk_comm : ∀ k jc, jc < (w' + 1) → ∀ b,
        BaseUCom.proj (recCanon jc) (1 + ((w' + 1) + T)) b * uc_eval (pkRec (w' + 1) T pkCore k)
          = uc_eval (pkRec (w' + 1) T pkCore k) * BaseUCom.proj (recCanon jc) (1 + ((w' + 1) + T)) b := by
      intro k jc _ b
      have hrec : recCanon jc = 1 + jc := rfl
      rw [hrec]; unfold pkRec
      exact proj_comm_map_qubits (dim := 1 + ((w' + 1) + T)) (embRec (w' + 1) T) (1 + jc)
        (fun n => by unfold embRec; split_ifs <;> omega) (pkCore k) b
    have hmf : ∀ jj, jj < (w' + 1) → MeasFixed (recCanon jj) (freshInput (w' + 1) T ρ_work) := by
      intro jj hjj
      have hrec : recCanon jj = 1 + jj := rfl
      rw [hrec]
      have hbf : FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed (1 + jj) false
          (freshInput (w' + 1) T ρ_work) := by
        unfold freshInput
        exact bitFixed_kronSq_shift (w := w' + 1) (T := T) proj0 jj false (freshRecords (w' + 1) T ρ_work)
          (freshRecords_bitFixed (w' + 1) T ρ_work jj hjj)
      exact measFixed_of_bitFixed (1 + jj) false _ hbf
    rw [recH2FoldFaithful (dim := 1 + ((w' + 1) + T)) (w' + 1) angCanon recCanon
      (pkRec (w' + 1) T pkCore) hdim hrange hinj hpk_comm (freshInput (w' + 1) T ρ_work) hmf]
    have hr : recCanon 0 < 1 + ((w' + 1) + T) := by have h : recCanon 0 = 1 := rfl; rw [h]; omega
    have hr0 : (0 : Nat) ≠ recCanon 0 := by have h : recCanon 0 = 1 := rfl; rw [h]; omega
    rw [recCohCountdownFaithful_factorization (t := (w' + 1) + T) (w' + 1) angCanon recCanon
      (pkRec (w' + 1) T pkCore) hr hr0 w' (freshInput (w' + 1) T ρ_work)]
    exact bitFixed_zero_kronSq_proj0 _

#verify_clean bitFixed_zero_lhs

/-! #### §14.4 — RHS wire-`0`-`|0⟩` fact (nothing touches wire `0`). -/

/-- `0` is outside `embCoh w T k`'s image (`embCoh … 0 = 1+k ≥ 1`, `embCoh … n = w+n ≥ 1`). -/
theorem zero_not_mem_embCoh (w T k : Nat) : ∀ n, (0 : Nat) ≠ embCoh w T k n := by
  intro n; unfold embCoh; split_ifs <;> omega

/-- **`proj 0` commutes with the coherent H-prep `coherentPrepH k`** (`k ≤ w`).  Every H is on a record wire
    `1 + j` (`j < k ≤ w`), disjoint from wire `0`; induction folding `pad_u_disjoint_comm`. -/
theorem proj_zero_comm_coherentPrepH (w T : Nat) (b : Bool) :
    ∀ k, k ≤ w →
      BaseUCom.proj 0 (1 + (w + T)) b * uc_eval (coherentPrepH k : BaseUCom (1 + (w + T)))
        = uc_eval (coherentPrepH k : BaseUCom (1 + (w + T))) * BaseUCom.proj 0 (1 + (w + T)) b := by
  intro k
  induction k with
  | zero =>
    intro _
    have hskip : (uc_eval (coherentPrepH 0 : BaseUCom (1 + (w + T))) : Square (1 + (w + T))) = 1 := by
      show pad_u (1 + (w + T)) 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    rw [hskip, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    intro hk
    simp only [coherentPrepH, uc_eval_seq]
    set P := BaseUCom.proj 0 (1 + (w + T)) b with hP
    set CP := uc_eval (coherentPrepH k : BaseUCom (1 + (w + T))) with hCP
    have hHcomm : P * uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))
        = uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T))) * P := by
      rw [hP]
      show pad_u (1 + (w + T)) 0 (BaseUCom.bool_to_matrix b)
          * pad_u (1 + (w + T)) (1 + k) (rotation (Real.pi / 2) 0 Real.pi)
        = pad_u (1 + (w + T)) (1 + k) (rotation (Real.pi / 2) 0 Real.pi)
          * pad_u (1 + (w + T)) 0 (BaseUCom.bool_to_matrix b)
      exact pad_u_disjoint_comm (1 + (w + T)) 0 (1 + k) (BaseUCom.bool_to_matrix b)
        (rotation (Real.pi / 2) 0 Real.pi) (by omega) (by omega) (by omega)
    calc P * (CP * uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T))))
        = (P * CP) * uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T))) := by rw [Matrix.mul_assoc]
      _ = (CP * P) * uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T))) := by rw [ih (by omega)]
      _ = CP * (P * uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))) := by rw [Matrix.mul_assoc]
      _ = CP * (uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T))) * P) := by rw [hHcomm]
      _ = (CP * uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + (w + T)))) * P := by rw [Matrix.mul_assoc]

/-- **`BitFixed 0 false` is preserved by the coherent phase-kick prep `coherentPrepPk (pkCoh …) k`.**  Each
    stage `embedU (pkCoh j)` has image `embCoh w T j` missing wire `0` (`zero_not_mem_embCoh`), so `proj 0`
    commutes past it (`proj_comm_map_qubits`); `bitFixed_conj` carries the fixedness, then recurse. -/
theorem bitFixed_zero_coherentPrepPk (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    ∀ (k : Nat) (σ : DensityMat (1 + (w + T))),
      FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false σ →
      FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false
        (BaseCom.c_eval (coherentPrepPk (pkCoh w T pkCore) k) σ) := by
  intro k
  induction k with
  | zero =>
    intro σ hbf
    show FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false (BaseCom.c_eval Com.cskip σ)
    rw [BaseCom.c_eval_skip]; exact hbf
  | succ k ih =>
    intro σ hbf
    show FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false
      (BaseCom.c_eval (coherentPrepPk (pkCoh w T pkCore) k)
        (BaseCom.c_eval (Com.embedU (pkCoh w T pkCore k)) σ))
    apply ih
    apply bitFixed_conj 0 false (pkCoh w T pkCore k) σ hbf
    unfold pkCoh
    exact proj_comm_map_qubits (dim := 1 + (w + T)) (embCoh w T k) 0
      (zero_not_mem_embCoh w T k) (pkCore k) false

/-- **`proj 0` commutes with the coherent countdown `coherentCountdownAt (1+(w+T)) 1 w k`** (`k ≤ w`).  Every
    ladder targets a record wire `1 + k' ≥ 1 ≠ 0`, so `proj_comm_coherentLadderAt` fires; induction on `k`. -/
theorem proj_zero_comm_coherentCountdownAt (w T : Nat) (b : Bool) :
    ∀ k, k ≤ w →
      BaseUCom.proj 0 (1 + (w + T)) b
          * uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w k
              : BaseUCom (1 + (w + T)))
        = uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w k
              : BaseUCom (1 + (w + T)))
          * BaseUCom.proj 0 (1 + (w + T)) b := by
  intro k
  induction k with
  | zero =>
    intro _
    have hskip : (uc_eval (BaseUCom.SKIP : BaseUCom (1 + (w + T))) : Square (1 + (w + T))) = 1 := by
      show pad_u (1 + (w + T)) 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    show BaseUCom.proj 0 (1 + (w + T)) b * uc_eval (BaseUCom.SKIP : BaseUCom (1 + (w + T)))
        = uc_eval (BaseUCom.SKIP : BaseUCom (1 + (w + T))) * BaseUCom.proj 0 (1 + (w + T)) b
    rw [hskip, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    intro hk
    show BaseUCom.proj 0 (1 + (w + T)) b
        * (uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w k)
            * uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentLadderAt (1 + (w + T)) 1 w k))
      = (uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w k)
            * uc_eval (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentLadderAt (1 + (w + T)) 1 w k))
        * BaseUCom.proj 0 (1 + (w + T)) b
    rw [← Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc,
        FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.proj_comm_coherentLadderAt (dim := 1 + (w + T)) 0 1 w k
          (by omega) (by omega) (by omega) (by omega) b,
        ← Matrix.mul_assoc]

/-- **★ THE RHS IS WIRE-`0`-`|0⟩`-SUPPORTED.**  `embedU (coherentCountdownAt (1+(w+T)) 1 w w)` on
    `coherentPrepInput (pkCoh …) (freshRecords …)` is `BitFixed 0 false`.  The fresh input `kronSq proj0 …` is
    `BitFixed 0 false` (`bitFixed_zero_kronSq_proj0`); the H-prep (`proj_zero_comm_coherentPrepH`), the pk-prep
    (`bitFixed_zero_coherentPrepPk`), and the countdown (`proj_zero_comm_coherentCountdownAt`) all commute past
    wire `0`, preserving the fixedness (`bitFixed_conj`). -/
theorem bitFixed_zero_rhs (w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (ρ_work : Square T) :
    FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false
      (BaseCom.c_eval (Com.embedU (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w))
        (coherentPrepInput (pkCoh w T pkCore) (freshRecords w T ρ_work))) := by
  -- base: fresh input is BitFixed 0 false
  have hbase : FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false
      (kronSq proj0 (freshRecords w T ρ_work) : DensityMat (1 + (w + T))) :=
    bitFixed_zero_kronSq_proj0 (freshRecords w T ρ_work)
  -- after the H-prep
  have hH : FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false
      (BaseCom.c_eval (Com.embedU (coherentPrepH w : BaseUCom (1 + (w + T))))
        (kronSq proj0 (freshRecords w T ρ_work))) :=
    bitFixed_conj 0 false (coherentPrepH w) _ hbase (proj_zero_comm_coherentPrepH w T false w (le_refl w))
  -- after the pk-prep = coherentPrepInput
  have hPrep : FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed 0 false
      (coherentPrepInput (pkCoh w T pkCore) (freshRecords w T ρ_work)) := by
    unfold coherentPrepInput
    exact bitFixed_zero_coherentPrepPk w T pkCore w _ hH
  -- after the coherent countdown
  exact bitFixed_conj 0 false (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w) _ hPrep
    (proj_zero_comm_coherentCountdownAt w T false w (le_refl w))

#verify_clean zero_not_mem_embCoh
#verify_clean proj_zero_comm_coherentPrepH
#verify_clean bitFixed_zero_coherentPrepPk
#verify_clean proj_zero_comm_coherentCountdownAt
#verify_clean bitFixed_zero_rhs

/-! #### §14.5 — ★★★ THE RECORD-MARGINAL COROLLARY. -/

/-- **★★★ STEP 8a — THE RECORD-MARGINAL COROLLARY OF THE CORE THEOREM.**  Tracing out the reused control wire
    `0` (`ptraceFirst 1 (w+T)`), the FIBRE-SUMMED diagonal record marginal of the recycled faithful countdown on
    the fresh input equals that of the coherent countdown on the coherent phase-kicked input, at every
    partial-measurement slot `partial_meas_index h_dvd ⟨s,hs⟩ y` — matching the `ptraceFirst`/`partial_meas_index`
    shape of the closed `SemiClassicalTwoRegIQFTBornMarginal_lifted`.  NUMERICALLY VALIDATED (per-slice
    ~4.4e-16, `.recycle_design/validate_round3b.py`).

    PROOF: per-slice, BOTH densities are wire-`0`-`|0⟩`-supported (`bitFixed_zero_lhs` / `bitFixed_zero_rhs`), so
    `ptrace_diag_of_bitFixed0` turns each marginal diagonal into the FULL diagonal at the lifted index
    `kron_vec_combine 0 (partial_meas_index …)`, where the CORE THEOREM
    `RecMarginalIdentityFaithfulCore_holds` equates the two full diagonals; `Finset.sum_congr` + `congrArg
    Complex.re` lift the per-slice equality to the fibre sum. -/
theorem recycled_record_marginal_eq (w T : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) (ρ_work : Square T)
    (s : Nat) (hs : s < 2 ^ w) (h_dvd : 2 ^ w ∣ 2 ^ (w + T)) :
    (∑ y : Fin (2 ^ (w + T) / 2 ^ w),
        ((ptraceFirst 1 (w + T)
            (BaseCom.c_eval (recCountdownFaithful (dim := 1 + (w + T)) w angCanon recCanon (pkRec w T pkCore) w)
              (freshInput w T ρ_work)))
          (partial_meas_index h_dvd ⟨s, hs⟩ y) (partial_meas_index h_dvd ⟨s, hs⟩ y)).re)
      = (∑ y : Fin (2 ^ (w + T) / 2 ^ w),
        ((ptraceFirst 1 (w + T)
            (BaseCom.c_eval (Com.embedU (FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.coherentCountdownAt (1 + (w + T)) 1 w w))
              (coherentPrepInput (pkCoh w T pkCore) (freshRecords w T ρ_work))))
          (partial_meas_index h_dvd ⟨s, hs⟩ y) (partial_meas_index h_dvd ⟨s, hs⟩ y)).re) := by
  -- the two full densities are wire-0-|0⟩-supported
  have hL := bitFixed_zero_lhs w T pkCore hwt ρ_work
  have hR := bitFixed_zero_rhs w T pkCore ρ_work
  -- the core theorem (all-index diagonal equality of the two full densities)
  have hcore := RecMarginalIdentityFaithfulCore_holds w T pkCore hwt ρ_work
  -- per-slice: reduce each marginal diagonal to the full diagonal at the lifted index, then apply the core
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 1
  rw [ptrace_diag_of_bitFixed0 _ hL (partial_meas_index h_dvd ⟨s, hs⟩ y),
      ptrace_diag_of_bitFixed0 _ hR (partial_meas_index h_dvd ⟨s, hs⟩ y)]
  exact hcore (FormalRV.Framework.kron_vec_combine (0 : Fin (2 ^ 1)) (partial_meas_index h_dvd ⟨s, hs⟩ y))

#verify_clean recycled_record_marginal_eq

end FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux
