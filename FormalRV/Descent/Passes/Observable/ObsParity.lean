import FormalRV.Descent.Passes.Observable.ObsCapsule

/-!
# The record-parity branch, as an observable capsule

`when ⊕ i < n . (c[e(i)] ∧ P(i)): body` is compiled to one parity record `m[r]` — flipped by a
classically controlled `X` for each selected record that reads one — and ONE branch on it.  The
source runs the body once per selected record that reads one.  The two agree because the body is
its own inverse and touches neither the records nor the parity record: flipping the parity
record for a record, then branching on the parity record and resetting it, is branching on the
record (`ParityAlg.step`).  Along the records (`ParityAlg.parity_eq_chain`), and with the parity
record's junk invisible to data observables (`trace_reset`), the body's capsule becomes a capsule
for the per-record chain, with the body's own error (`parity_capsule`).

`docs/design/RECORD_PARITY_GUARD.md`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.ParityAlg

variable {R : Type*} [Ring R]

/-- The projections of the record wire (`A` reads one, `A'` zero), of the parity wire (`W`, `W'`),
and the flip `X` of the parity wire; `Bf` is the body's channel. -/
structure Frame (A A' W W' X : R) (Bf : R → R) : Prop where
  add : ∀ a b, Bf (a + b) = Bf a + Bf b
  inv : ∀ a, Bf (Bf a) = a
  bA : ∀ a, Bf (A * a * A) = A * Bf a * A
  bA' : ∀ a, Bf (A' * a * A') = A' * Bf a * A'
  bW : ∀ a, Bf (W * a * W) = W * Bf a * W
  bW' : ∀ a, Bf (W' * a * W') = W' * Bf a * W'
  bX : ∀ a, Bf (X * a * X) = X * Bf a * X
  aW : A * W = W * A
  aW' : A * W' = W' * A
  a'W : A' * W = W * A'
  a'W' : A' * W' = W' * A'
  xA : X * A = A * X
  xA' : X * A' = A' * X
  xx : X * X = 1
  xW : X * W = W' * X
  xW' : X * W' = W * X
  wX : W * X = X * W'
  w'X : W' * X = X * W
  ww : W * W = W
  w'w' : W' * W' = W'
  ww' : W * W' = 0
  w'w : W' * W = 0

variable {A A' W W' X : R} {Bf : R → R}

theorem Frame.zero (h : Frame A A' W W' X Bf) : Bf 0 = 0 := by
  have := h.add 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

/-- the classically controlled flip of the parity wire on the record -/
def flip (A A' X : R) (σ : R) : R := X * (A * σ * A) * X + A' * σ * A'
/-- the branch on the parity wire, running the body on one -/
def branchW (W W' : R) (Bf : R → R) (σ : R) : R := Bf (W * σ * W) + W' * σ * W'
/-- the reset of the parity wire: read it, and flip it back on one -/
def reset (W W' X : R) (ρ : R) : R := X * (W * ρ * W) * X + W' * ρ * W'
/-- the branch on the record, running the body on one -/
def branchR (A A' : R) (Bf : R → R) (ρ : R) : R := Bf (A * ρ * A) + A' * ρ * A'

/-- `X W X = W'` and `X W' X = W`. -/
theorem Frame.xwx (h : Frame A A' W W' X Bf) : X * W * X = W' := by
  rw [h.xW, mul_assoc, h.xx, mul_one]
theorem Frame.xw'x (h : Frame A A' W W' X Bf) : X * W' * X = W := by
  rw [h.xW', mul_assoc, h.xx, mul_one]

/-- ★ **The step.**  Flipping the parity wire on the record, then branching on the parity wire
and resetting it, is branching on the record after branching on the parity wire and resetting it:
the body is its own inverse, and it commutes with both reads. -/
theorem step (h : Frame A A' W W' X Bf) (σ : R) :
    reset W W' X (branchW W W' Bf (flip A A' X σ))
      = branchR A A' Bf (reset W W' X (branchW W W' Bf σ)) := by
  have z := h.zero
  -- the rewriting facts, each on an arbitrary middle term
  have E1 : ∀ t, W * (X * t * X) * W = X * (W' * t * W') * X := fun t ↦ by
    calc W * (X * t * X) * W = (W * X) * t * (X * W) := by simp only [mul_assoc]
      _ = X * (W' * t * W') * X := by rw [h.wX, h.xW]; simp only [mul_assoc]
  have E2 : ∀ t, W' * (X * t * X) * W' = X * (W * t * W) * X := fun t ↦ by
    calc W' * (X * t * X) * W' = (W' * X) * t * (X * W') := by simp only [mul_assoc]
      _ = X * (W * t * W) * X := by rw [h.w'X, h.xW']; simp only [mul_assoc]
  have E3 : ∀ t, X * (X * t * X) * X = t := fun t ↦ by
    calc X * (X * t * X) * X = (X * X) * t * (X * X) := by simp only [mul_assoc]
      _ = t := by rw [h.xx, one_mul, mul_one]
  have E4 : ∀ t, W * (W' * t * W') * W = 0 := fun t ↦ by
    calc W * (W' * t * W') * W = (W * W') * t * (W' * W) := by simp only [mul_assoc]
      _ = 0 := by rw [h.ww', zero_mul, zero_mul]
  have E4' : ∀ t, W' * (W * t * W) * W' = 0 := fun t ↦ by
    calc W' * (W * t * W) * W' = (W' * W) * t * (W * W') := by simp only [mul_assoc]
      _ = 0 := by rw [h.w'w, zero_mul, zero_mul]
  have E5 : ∀ t, W' * (W' * t * W') * W' = W' * t * W' := fun t ↦ by
    calc W' * (W' * t * W') * W' = (W' * W') * t * (W' * W') := by simp only [mul_assoc]
      _ = W' * t * W' := by rw [h.w'w']
  have E5' : ∀ t, W * (W * t * W) * W = W * t * W := fun t ↦ by
    calc W * (W * t * W) * W = (W * W) * t * (W * W) := by simp only [mul_assoc]
      _ = W * t * W := by rw [h.ww]
  have cA : ∀ s, A * (X * s) = X * (A * s) := fun s ↦ by rw [← mul_assoc, ← mul_assoc, h.xA]
  have cA' : ∀ s, A' * (X * s) = X * (A' * s) := fun s ↦ by
    rw [← mul_assoc, ← mul_assoc, h.xA']
  have dA : ∀ s, A * (W' * s) = W' * (A * s) := fun s ↦ by
    rw [← mul_assoc, ← mul_assoc, h.aW']
  have dA' : ∀ s, A' * (W' * s) = W' * (A' * s) := fun s ↦ by
    rw [← mul_assoc, ← mul_assoc, h.a'W']
  have eA : ∀ s, A * (W * s) = W * (A * s) := fun s ↦ by
    rw [← mul_assoc, ← mul_assoc, h.aW]
  have eA' : ∀ s, A' * (W * s) = W * (A' * s) := fun s ↦ by
    rw [← mul_assoc, ← mul_assoc, h.a'W]
  have E6 : ∀ t, A * (X * t * X) * A = X * (A * t * A) * X := fun t ↦ by
    simp only [mul_assoc]; rw [cA, h.xA]
  have E6' : ∀ t, A' * (X * t * X) * A' = X * (A' * t * A') * X := fun t ↦ by
    simp only [mul_assoc]; rw [cA', h.xA']
  have E7 : ∀ t, A * (W' * t * W') * A = W' * (A * t * A) * W' := fun t ↦ by
    simp only [mul_assoc]; rw [dA, ← h.aW']
  have E7' : ∀ t, A' * (W' * t * W') * A' = W' * (A' * t * A') * W' := fun t ↦ by
    simp only [mul_assoc]; rw [dA', ← h.a'W']
  have E8 : ∀ t, A * (W * t * W) * A = W * (A * t * A) * W := fun t ↦ by
    simp only [mul_assoc]; rw [eA, ← h.aW]
  have E8' : ∀ t, A' * (W * t * W) * A' = W * (A' * t * A') * W := fun t ↦ by
    simp only [mul_assoc]; rw [eA', ← h.a'W]
  -- reset and the branches are additive
  have rA : ∀ a b, reset W W' X (a + b) = reset W W' X a + reset W W' X b := fun a b ↦ by
    simp only [reset, mul_add, add_mul]; abel
  have bRA : ∀ a b, branchR A A' Bf (a + b) = branchR A A' Bf a + branchR A A' Bf b :=
    fun a b ↦ by simp only [branchR, mul_add, add_mul, h.add]; abel
  -- the four terms of the left side (`u = AσA`, `u' = A'σA'`)
  have hL : branchW W W' Bf (flip A A' X σ)
      = X * Bf (W' * (A * σ * A) * W') * X + Bf (W * (A' * σ * A') * W)
        + X * (W * (A * σ * A) * W) * X + W' * (A' * σ * A') * W' := by
    simp only [branchW, flip, mul_add, add_mul, h.add, E1, E2, h.bX]
    abel
  have r1 : ∀ u, reset W W' X (X * Bf (W' * u * W') * X) = Bf (W' * u * W') := fun u ↦ by
    simp only [reset, E1, E2, E3, h.bW', E5, E4, mul_zero, zero_mul, add_zero]
  have r2 : ∀ u, reset W W' X (Bf (W * u * W)) = X * Bf (W * u * W) * X := fun u ↦ by
    simp only [reset, h.bW, E5', E4', add_zero]
  have r3 : ∀ u, reset W W' X (X * (W * u * W) * X) = X * (W * u * W) * X := fun u ↦ by
    simp only [reset, E1, E2, E3, E5', E4', zero_add]
  have r4 : ∀ u, reset W W' X (W' * u * W') = W' * u * W' := fun u ↦ by
    simp only [reset, E4, E5, mul_zero, zero_mul, zero_add]
  -- the right side
  have hR : reset W W' X (branchW W W' Bf σ) = X * Bf (W * σ * W) * X + W' * σ * W' := by
    rw [branchW, rA, r2, r4]
  have b1 : branchR A A' Bf (X * Bf (W * σ * W) * X)
      = X * (W * (A * σ * A) * W) * X + X * Bf (W * (A' * σ * A') * W) * X := by
    simp only [branchR, E6, E6', ← h.bA, ← h.bA', E8, E8', h.bX, h.inv]
  have b2 : branchR A A' Bf (W' * σ * W')
      = Bf (W' * (A * σ * A) * W') + W' * (A' * σ * A') * W' := by
    simp only [branchR, E7, E7']
  rw [hL, rA, rA, rA, r1, r2, r3, r4, hR, bRA, b1, b2]
  abel

/-- The flips of the parity wire, one per record, in order. -/
def flips {ι : Type*} (pr : ι → R × R) (X : R) (L : List ι) (σ : R) : R :=
  L.foldl (fun τ i ↦ flip (pr i).1 (pr i).2 X τ) σ

/-- The per-record chain of the source: the body on every record that reads one. -/
def chain {ι : Type*} (pr : ι → R × R) (Bf : R → R) (L : List ι) (σ : R) : R :=
  L.foldl (fun τ i ↦ branchR (pr i).1 (pr i).2 Bf τ) σ

/-- The step, along a list of records. -/
theorem flips_chain {ι : Type*} (pr : ι → R × R) {W W' X : R} {Bf : R → R} :
    ∀ (L : List ι), (∀ i ∈ L, Frame (pr i).1 (pr i).2 W W' X Bf) → ∀ (τ : R),
      reset W W' X (branchW W W' Bf (flips pr X L τ)) = chain pr Bf L (reset W W' X (branchW W W' Bf τ))
  | [], _, _ => rfl
  | i :: L, h, τ => by
      have e1 : flips pr X (i :: L) τ = flips pr X L (flip (pr i).1 (pr i).2 X τ) := rfl
      rw [e1, flips_chain pr L (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)),
        step (h i List.mem_cons_self)]
      rfl

/-- ★★ **The parity is the chain.**  On a state whose parity wire is clean, flipping the parity
wire once per record, branching on it once and resetting it is the per-record chain. -/
theorem parity_eq_chain {ι : Type*} (pr : ι → R × R) {W W' X : R} {Bf : R → R}
    (L : List ι) (h : ∀ i ∈ L, Frame (pr i).1 (pr i).2 W W' X Bf) (hw : W * W' = 0)
    (hB : Bf 0 = 0) (σ : R) (hσ : W' * σ * W' = σ) :
    reset W W' X (branchW W W' Bf (flips pr X L σ)) = chain pr Bf L σ := by
  have e : W * σ * W = 0 := by
    calc W * σ * W = W * (W' * σ * W') * W := by rw [hσ]
      _ = (W * W') * σ * (W' * W) := by simp only [mul_assoc]
      _ = 0 := by rw [hw, zero_mul, zero_mul]
  have base : reset W W' X (branchW W W' Bf σ) = σ := by
    simp only [branchW, reset, e, hB, zero_add, hσ, mul_zero, zero_mul]
  rw [flips_chain pr L h σ, base]

end FormalRV.Descent.Passes.ParityAlg

namespace FormalRV.Descent.Passes.ParityMat

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk (ComFresh)
open FormalRV.QParamSpecPPM.Junk (resourceLocal_c_eval_of_fresh)
open FormalRV.QParamPPM.LadderConjugation (padX_conjTranspose)
open Matrix

variable {dim : Nat}

/-- The flip of wire `w`. -/
noncomputable abbrev Xw (dim w : Nat) : Square dim := pad_u dim w σx

theorem proj_eq (q : Nat) (b : Bool) : BaseUCom.proj q dim b = pad_u dim q (BaseUCom.bool_to_matrix b) := rfl

theorem conj_fresh (B : BaseCom dim) {q : Nat} (hq : q < dim) (hf : ComFresh q B)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : (pad_u dim q M)ᴴ = pad_u dim q M) (a : Square dim) :
    c_eval B (pad_u dim q M * a * pad_u dim q M) = pad_u dim q M * c_eval B a * pad_u dim q M := by
  have := resourceLocal_c_eval_of_fresh M hq B hf a
  rw [hM] at this
  exact this.symm

/-- ★ The frame of one record `r` and the parity wire `w`, for a body fresh on both that is its
own inverse. -/
theorem frame (B : BaseCom dim) {r w : Nat} (hr : r < dim) (hw : w < dim) (hrw : r ≠ w)
    (hinv : ∀ ρ, c_eval B (c_eval B ρ) = ρ) (hfr : ComFresh r B) (hfw : ComFresh w B) :
    FormalRV.Descent.Passes.ParityAlg.Frame (BaseUCom.proj r dim true) (BaseUCom.proj r dim false)
      (BaseUCom.proj w dim true) (BaseUCom.proj w dim false) (Xw dim w) (c_eval B) := by
  have hP : ∀ q b, (pad_u dim q (BaseUCom.bool_to_matrix b))ᴴ = pad_u dim q (BaseUCom.bool_to_matrix b) :=
    fun q b ↦ BaseUCom.proj_conjTranspose q dim b
  refine {
    add := fun a b ↦ c_eval_add B a b
    inv := hinv
    bA := conj_fresh B hr hfr _ (hP r true)
    bA' := conj_fresh B hr hfr _ (hP r false)
    bW := conj_fresh B hw hfw _ (hP w true)
    bW' := conj_fresh B hw hfw _ (hP w false)
    bX := conj_fresh B hw hfw σx (padX_conjTranspose dim w)
    aW := pad_u_disjoint_comm dim r w _ _ hr hw hrw
    aW' := pad_u_disjoint_comm dim r w _ _ hr hw hrw
    a'W := pad_u_disjoint_comm dim r w _ _ hr hw hrw
    a'W' := pad_u_disjoint_comm dim r w _ _ hr hw hrw
    xA := pad_u_disjoint_comm dim w r _ _ hw hr (Ne.symm hrw)
    xA' := pad_u_disjoint_comm dim w r _ _ hw hr (Ne.symm hrw)
    xx := ?_, xW := ?_, xW' := ?_, wX := ?_, w'X := ?_
    ww := BaseUCom.proj_mul_proj w dim true
    w'w' := BaseUCom.proj_mul_proj w dim false
    ww' := BaseUCom.proj_mul_proj_ne w dim true false (by decide)
    w'w := BaseUCom.proj_mul_proj_ne w dim false true (by decide) }
  · show pad_u dim w σx * pad_u dim w σx = 1
    rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id hw]
  · show pad_u dim w σx * pad_u dim w proj1 = pad_u dim w proj0 * pad_u dim w σx
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_proj1]
  · show pad_u dim w σx * pad_u dim w proj0 = pad_u dim w proj1 * pad_u dim w σx
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_proj0]
  · show pad_u dim w proj1 * pad_u dim w σx = pad_u dim w σx * pad_u dim w proj0
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_proj0]
  · show pad_u dim w proj0 * pad_u dim w σx = pad_u dim w σx * pad_u dim w proj1
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_proj1]

/-! ## The commands -/

/-- The flip of the parity wire `w` on the record `r`: a classically controlled `X`. -/
noncomputable def flipCom (r w : Nat) : BaseCom dim := Com.meas r (Com.embedU (BaseUCom.X w)) Com.cskip

/-- The flips of the parity wire, one per record, in order. -/
noncomputable def flipsCom (w : Nat) (rs : List Nat) : BaseCom dim :=
  rs.foldl (fun acc r ↦ Com.useq acc (flipCom r w)) Com.cskip

/-- The per-record chain: the body on every record that reads one. -/
def chainCom (B : BaseCom dim) (rs : List Nat) : BaseCom dim :=
  rs.foldl (fun acc r ↦ Com.useq acc (Com.meas r B Com.cskip)) Com.cskip

/-- ★ The record parity, grounded: the flips, then the body once on the parity wire. -/
noncomputable def parCom (w : Nat) (rs : List Nat) (B : BaseCom dim) : BaseCom dim :=
  Com.useq (flipsCom w rs) (Com.meas w B Com.cskip)

/-- A record's two projections. -/
noncomputable def pr (dim : Nat) (r : Nat) : Square dim × Square dim :=
  (BaseUCom.proj r dim true, BaseUCom.proj r dim false)

theorem uc_eval_X (w : Nat) : uc_eval (BaseUCom.X w : BaseUCom dim) = Xw dim w := by
  show pad_u dim w (rotation Real.pi 0 Real.pi) = _
  rw [rotation_X]

theorem c_eval_branch (n : Nat) (B : BaseCom dim) (σ : DensityMat dim) :
    c_eval (Com.meas n B Com.cskip) σ
      = FormalRV.Descent.Passes.ParityAlg.branchR (BaseUCom.proj n dim true) (BaseUCom.proj n dim false) (c_eval B) σ := by
  simp only [c_eval_meas, c_eval_skip, BaseUCom.proj_conjTranspose, FormalRV.Descent.Passes.ParityAlg.branchR]

theorem c_eval_flipCom (r w : Nat) (σ : DensityMat dim) :
    c_eval (flipCom r w) σ
      = FormalRV.Descent.Passes.ParityAlg.flip (BaseUCom.proj r dim true) (BaseUCom.proj r dim false) (Xw dim w) σ := by
  simp only [flipCom, c_eval_meas, c_eval_skip, c_eval_embedU, BaseUCom.proj_conjTranspose,
    uc_eval_X, padX_conjTranspose, FormalRV.Descent.Passes.ParityAlg.flip]

theorem c_eval_flipsCom_aux (w : Nat) :
    ∀ (rs : List Nat) (S : BaseCom dim) (σ : DensityMat dim),
      c_eval (rs.foldl (fun acc r ↦ Com.useq acc (flipCom r w)) S) σ
        = FormalRV.Descent.Passes.ParityAlg.flips (pr dim) (Xw dim w) rs (c_eval S σ)
  | [], _, _ => rfl
  | r :: rs, S, σ => by
      rw [List.foldl_cons, c_eval_flipsCom_aux w rs]
      simp only [c_eval_useq, c_eval_flipCom, FormalRV.Descent.Passes.ParityAlg.flips, List.foldl_cons, pr]

theorem c_eval_flipsCom (w : Nat) (rs : List Nat) (σ : DensityMat dim) :
    c_eval (flipsCom w rs) σ = FormalRV.Descent.Passes.ParityAlg.flips (pr dim) (Xw dim w) rs σ :=
  c_eval_flipsCom_aux w rs _ σ

theorem c_eval_chainCom_aux (B : BaseCom dim) :
    ∀ (rs : List Nat) (S : BaseCom dim) (σ : DensityMat dim),
      c_eval (rs.foldl (fun acc r ↦ Com.useq acc (Com.meas r B Com.cskip)) S) σ
        = FormalRV.Descent.Passes.ParityAlg.chain (pr dim) (c_eval B) rs (c_eval S σ)
  | [], _, _ => rfl
  | r :: rs, S, σ => by
      rw [List.foldl_cons, c_eval_chainCom_aux B rs]
      simp only [c_eval_useq, c_eval_branch, FormalRV.Descent.Passes.ParityAlg.chain, List.foldl_cons, pr]

theorem c_eval_chainCom (B : BaseCom dim) (rs : List Nat) (σ : DensityMat dim) :
    c_eval (chainCom B rs) σ = FormalRV.Descent.Passes.ParityAlg.chain (pr dim) (c_eval B) rs σ :=
  c_eval_chainCom_aux B rs _ σ

/-- ★ The reset of the parity wire is invisible to an observable trivial on it. -/
theorem trace_reset (w : Nat) (hw : w < dim) (O : Square dim)
    (hO : FormalRV.QParamPPM.GenericQuarterChannel.CommutesAt O w) (τ : Square dim) :
    (O * FormalRV.Descent.Passes.ParityAlg.reset (BaseUCom.proj w dim true) (BaseUCom.proj w dim false) (Xw dim w) τ).trace
      = (O * τ).trace := by
  set W := BaseUCom.proj w dim true
  set W' := BaseUCom.proj w dim false
  set X := Xw dim w
  have oX : O * X = X * O := hO σx
  have oW : O * W = W * O := hO _
  have oW' : O * W' = W' * O := hO _
  have xx : X * X = 1 := by
    show pad_u dim w σx * pad_u dim w σx = 1
    rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id hw]
  have ww : W * W = W := BaseUCom.proj_mul_proj w dim true
  have w'w' : W' * W' = W' := BaseUCom.proj_mul_proj w dim false
  have hsum : W + W' = 1 := BaseUCom.proj_true_add_proj_false w dim hw
  have t1 : (O * (X * (W * τ * W) * X)).trace = (O * W * τ).trace := by
    calc (O * (X * (W * τ * W) * X)).trace = ((O * X) * ((W * τ * W) * X)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((X * O) * ((W * τ * W) * X)).trace := by rw [oX]
      _ = (((W * τ * W) * X) * (X * O)).trace := Matrix.trace_mul_comm _ _
      _ = ((W * τ * W) * (X * X) * O).trace := by simp only [Matrix.mul_assoc]
      _ = ((W * τ) * (W * O)).trace := by rw [xx, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((W * τ) * (O * W)).trace := by rw [oW]
      _ = (((W * τ) * O) * W).trace := by simp only [Matrix.mul_assoc]
      _ = (W * ((W * τ) * O)).trace := Matrix.trace_mul_comm _ _
      _ = ((W * W) * (τ * O)).trace := by simp only [Matrix.mul_assoc]
      _ = (τ * O * W).trace := by rw [ww]; rw [Matrix.trace_mul_comm]
      _ = (τ * (O * W)).trace := by simp only [Matrix.mul_assoc]
      _ = ((O * W) * τ).trace := Matrix.trace_mul_comm _ _
  have t2 : (O * (W' * τ * W')).trace = (O * W' * τ).trace := by
    calc (O * (W' * τ * W')).trace = ((O * W' * τ) * W').trace := by simp only [Matrix.mul_assoc]
      _ = (W' * (O * W' * τ)).trace := Matrix.trace_mul_comm _ _
      _ = ((W' * O) * W' * τ).trace := by simp only [Matrix.mul_assoc]
      _ = ((O * W') * W' * τ).trace := by rw [oW']
      _ = (O * (W' * W') * τ).trace := by simp only [Matrix.mul_assoc]
      _ = (O * W' * τ).trace := by rw [w'w']
  simp only [FormalRV.Descent.Passes.ParityAlg.reset, Matrix.mul_add, Matrix.trace_add, t1, t2]
  rw [← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add, hsum, Matrix.mul_one]

/-! ## Freshness and well-formedness of the flips -/

theorem flipsCom_fresh_aux (w q : Nat) (hqw : q ≠ w) :
    ∀ (rs : List Nat) (S : BaseCom dim), (∀ r ∈ rs, q ≠ r) → ComFresh q S →
      ComFresh q (rs.foldl (fun acc r ↦ Com.useq acc (flipCom r w)) S)
  | [], _, _, hS => hS
  | r :: rs, S, hr, hS => by
      rw [List.foldl_cons]
      exact flipsCom_fresh_aux w q hqw rs _ (fun x hx ↦ hr x (List.mem_cons_of_mem _ hx))
        ⟨hS, hr r List.mem_cons_self, hqw, trivial⟩

theorem flipsCom_fresh (w q : Nat) (hqw : q ≠ w) (rs : List Nat) (hq : ∀ r ∈ rs, q ≠ r) :
    ComFresh q (flipsCom w rs : BaseCom dim) :=
  flipsCom_fresh_aux w q hqw rs _ hq trivial

open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK c_eval_trace_preserving c_eval_psd_preserving)

theorem flipsCom_ok_aux (w : Nat) (hw : w < dim) :
    ∀ (rs : List Nat) (S : BaseCom dim), (∀ r ∈ rs, r < dim) → ComOK S →
      ComOK (rs.foldl (fun acc r ↦ Com.useq acc (flipCom r w)) S)
  | [], _, _, hS => hS
  | r :: rs, S, hr, hS => by
      rw [List.foldl_cons]
      exact flipsCom_ok_aux w hw rs _ (fun x hx ↦ hr x (List.mem_cons_of_mem _ hx))
        (ComOK.useq hS (ComOK.meas (hr r List.mem_cons_self) (ComOK.embedU (UCom.WellTyped.app1 hw))
          ComOK.cskip))

theorem flipsCom_ok (w : Nat) (hw : w < dim) (rs : List Nat) (hr : ∀ r ∈ rs, r < dim) :
    ComOK (flipsCom w rs : BaseCom dim) :=
  flipsCom_ok_aux w hw rs _ hr ComOK.cskip

/-! ## ★★★ The capsule -/

open FormalRV.QParamSpecPPM.RegionComposition (pool mem_pool pool_sub pool_bounds)
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.QParamSpecPPM.Junk (CleanOn cleanOn_c_eval_of_fresh cleanOn_mono)
open FormalRV.Descent.Passes (OCapsule DualOn cleanOn_proj cleanOn_add not_mem_pool commutesAt_add
  commutesAt_mul commutesAt_proj)
open FormalRV.Descent.Passes (DObs Obs obs_pinch re_trace_nonneg)
open scoped ComplexOrder

variable {D M : Nat}

/-- ★★★ **THE RECORD-PARITY BRANCH RULE.**  A body whose capsule starts one record past the
parity record `lo` — and which is its own inverse and touches neither the parity record nor the
retained records `rs` (data wires) — is, run once on the parity of `rs`, a capsule for the source's
per-record chain, with the body's own error.  The parity record is junk the data cannot see. -/
theorem parity_capsule {lo hi : Nat} {Bp Bs : BaseCom dim} {ε : ℝ} (rs : List Nat)
    (h : OCapsule dim D M (lo + 1) hi Bp (c_eval Bs) ε) (hlo : D ≤ lo)
    (hrs : ∀ r ∈ rs, r < D)
    (hinv : ∀ ρ, c_eval Bs (c_eval Bs ρ) = ρ)
    (hfr : ∀ r ∈ rs, ComFresh r Bs) (hfw : ComFresh lo Bs) :
    OCapsule dim D M lo hi (parCom lo rs Bp) (c_eval (chainCom Bs rs)) ε := by
  have hord := h.ordered; have hrb := h.record_before; have hsl := h.syndrome_lt
  have hlod : lo < dim := by omega
  have hrd : ∀ r ∈ rs, r < dim := fun r hr ↦ by have := hrs r hr; omega
  have hrl : ∀ r ∈ rs, r ≠ lo := fun r hr ↦ by have := hrs r hr; omega
  set W := BaseUCom.proj lo dim true
  set W' := BaseUCom.proj lo dim false
  have hW : Wᴴ = W := BaseUCom.proj_conjTranspose lo dim true
  have hW' : W'ᴴ = W' := BaseUCom.proj_conjTranspose lo dim false
  have frames : ∀ r ∈ rs, FormalRV.Descent.Passes.ParityAlg.Frame (pr dim r).1 (pr dim r).2 W W' (Xw dim lo) (c_eval Bs) :=
    fun r hr ↦ frame Bs (hrd r hr) hlod (hrl r hr) hinv (hfr r hr) hfw
  -- the target: flips, then the body on the parity record
  have hcp : ∀ ρ, c_eval (parCom lo rs Bp) ρ
      = c_eval Bp (W * c_eval (flipsCom lo rs) ρ * W) + W' * c_eval (flipsCom lo rs) ρ * W' := by
    intro ρ
    simp only [parCom, c_eval_useq, c_eval_meas, c_eval_skip, BaseUCom.proj_conjTranspose]
    rfl
  -- the parity record is outside the body's pool and the pools after it
  have hlo_not : ∀ a b, lo < a → b ≤ M → lo ∉ pool M a b := fun a b ha hb ↦ by
    rw [mem_pool]; omega
  have hr_not : ∀ r ∈ rs, ∀ a b, D ≤ a → b ≤ M → r ∉ pool M a b := fun r hr a b ha hb ↦ by
    have := hrs r hr; rw [mem_pool]; omega
  -- the flips leave every other wire clean
  have flips_clean : ∀ a b, lo < a → b ≤ M → ∀ ρ, CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b) (c_eval (flipsCom lo rs) ρ) := by
    intro a b ha hb ρ hρ
    refine cleanOn_c_eval_of_fresh (pool_bounds dim M a b hb hsl) _ (fun q hq ↦ ?_) hρ
    refine flipsCom_fresh lo q (fun e ↦ hlo_not a b ha hb (e ▸ hq)) rs (fun r hr e ↦ ?_)
    exact hr_not r hr a b (by omega) hb (e ▸ hq)
  -- the state the body sees
  have body_clean : ∀ ρ, CleanOn dim (pool M lo hi) ρ →
      CleanOn dim (pool M (lo + 1) hi) (W * c_eval (flipsCom lo rs) ρ * W) := by
    intro ρ hρ
    have hc := flips_clean (lo + 1) hi (by omega) hrb ρ
      (cleanOn_mono (fun w hw ↦ pool_sub M lo hi (lo + 1) hi (by omega) le_rfl w hw) hρ)
    exact cleanOn_proj (hlo_not (lo + 1) hi (by omega) hrb) true hc
  have body_psd : ∀ ρ : DensityMat dim, ρ.PosSemidef →
      (W * c_eval (flipsCom lo rs) ρ * W).PosSemidef := by
    intro ρ hp
    have := (c_eval_psd_preserving (flipsCom lo rs) ρ hp).conjTranspose_mul_mul_same W
    rwa [hW] at this
  have hsplit : ∀ τ : Square dim, (W * τ * W).trace + (W' * τ * W').trace = τ.trace := by
    intro τ
    rw [Matrix.trace_mul_comm (W * τ), ← Matrix.mul_assoc, BaseUCom.proj_mul_proj,
      Matrix.trace_mul_comm (W' * τ), ← Matrix.mul_assoc, BaseUCom.proj_mul_proj, ← Matrix.trace_add,
      ← Matrix.add_mul, BaseUCom.proj_true_add_proj_false lo dim hlod, Matrix.one_mul]
  have hflipsOK := flipsCom_ok (dim := dim) lo hlod rs hrd
  -- ★ the source is the reset of the body run once on the parity
  have hsrc : ∀ ρ, CleanOn dim (pool M lo hi) ρ → c_eval (chainCom Bs rs) ρ
      = FormalRV.Descent.Passes.ParityAlg.reset W W' (Xw dim lo)
          (c_eval Bs (W * c_eval (flipsCom lo rs) ρ * W) + W' * c_eval (flipsCom lo rs) ρ * W') := by
    intro ρ hρ
    have hσ : W' * ρ * W' = ρ := by
      have := hρ lo (by rw [mem_pool]; omega)
      exact this
    rw [c_eval_chainCom, c_eval_flipsCom,
      ← FormalRV.Descent.Passes.ParityAlg.parity_eq_chain (pr dim) rs frames
        (BaseUCom.proj_mul_proj_ne lo dim true false (by decide)) (c_eval_zero Bs) ρ hσ]
    rfl
  -- one branch on a retained record keeps a pool clean
  have branch_clean : ∀ a b, D ≤ a → b ≤ M → ∀ r, r < D → ∀ ρ, CleanOn dim (pool M a b) ρ →
      CleanOn dim (pool M a b)
        (FormalRV.Descent.Passes.ParityAlg.branchR (BaseUCom.proj r dim true) (BaseUCom.proj r dim false) (c_eval Bs) ρ) := by
    intro a b ha hb r hr ρ hρ
    have hn : r ∉ pool M a b := by rw [mem_pool]; omega
    exact cleanOn_add (h.ideal_clean a b ha hb _ (cleanOn_proj hn true hρ)) (cleanOn_proj hn false hρ)
  have chain_clean : ∀ a b, D ≤ a → b ≤ M → ∀ (L : List Nat), (∀ r ∈ L, r < D) → ∀ ρ,
      CleanOn dim (pool M a b) ρ →
        CleanOn dim (pool M a b) (FormalRV.Descent.Passes.ParityAlg.chain (pr dim) (c_eval Bs) L ρ) := by
    intro a b ha hb L
    induction L with
    | nil => intro _ ρ hρ; exact hρ
    | cons r L ih =>
        intro hL ρ hρ
        exact ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)) _
          (branch_clean a b ha hb r (hL r List.mem_cons_self) ρ hρ)
  -- ★ the source's dual on data observables, one record at a time (`OCapsule.cond`'s)
  have chain_dual : ∀ (L : List Nat), (∀ r ∈ L, r < D) → ∀ O : Square dim, DObs D O →
      ∃ O', DObs D O' ∧ ∀ X, CleanOn dim (pool M lo hi) X →
        (O * FormalRV.Descent.Passes.ParityAlg.chain (pr dim) (c_eval Bs) L X).trace = (O' * X).trace := by
    intro L
    induction L with
    | nil => intro _ O hO; exact ⟨O, hO, fun X _ ↦ rfl⟩
    | cons r L ih =>
        intro hL O hO
        have hr := hL r List.mem_cons_self
        have hrdim : r < dim := by omega
        obtain ⟨O1, hO1, e1⟩ := ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)) O hO
        obtain ⟨O2, hO2, e2⟩ := h.ideal O1 hO1
        set P := BaseUCom.proj r dim true
        set Q := BaseUCom.proj r dim false
        have hPh : Pᴴ = P := BaseUCom.proj_conjTranspose r dim true
        have hQh : Qᴴ = Q := BaseUCom.proj_conjTranspose r dim false
        have hn : r ∉ pool M (lo + 1) hi := by rw [mem_pool]; omega
        refine ⟨Pᴴ * O2 * P + Qᴴ * O1 * Q, ⟨obs_pinch hO2.1 hO1.1 P Q (by
            rw [hPh, hQh, BaseUCom.proj_mul_proj, BaseUCom.proj_mul_proj,
              BaseUCom.proj_true_add_proj_false r dim hrdim]), fun w hw ↦ ?_⟩, fun X hX ↦ ?_⟩
        · have hrw : r ≠ w := by omega
          rw [hPh, hQh]
          exact commutesAt_add
            (commutesAt_mul (commutesAt_mul (commutesAt_proj true hrw) (hO2.2 w hw))
              (commutesAt_proj true hrw))
            (commutesAt_mul (commutesAt_mul (commutesAt_proj false hrw) (hO1.2 w hw))
              (commutesAt_proj false hrw))
        · have hXc : CleanOn dim (pool M (lo + 1) hi) X :=
            cleanOn_mono (fun w hw ↦ pool_sub M lo hi (lo + 1) hi (by omega) le_rfl w hw) hX
          have hb := branch_clean lo hi hlo hrb r hr X hX
          have t1 : (O2 * (P * X * P)).trace = (P * O2 * P * X).trace := by
            have := FormalRV.Descent.Passes.trace_mul_conj O2 P X; rwa [hPh] at this
          have t2 : (O1 * (Q * X * Q)).trace = (Q * O1 * Q * X).trace := by
            have := FormalRV.Descent.Passes.trace_mul_conj O1 Q X; rwa [hQh] at this
          show (O * FormalRV.Descent.Passes.ParityAlg.chain (pr dim) (c_eval Bs) L (FormalRV.Descent.Passes.ParityAlg.branchR P Q (c_eval Bs) X)).trace = _
          rw [e1 _ hb, FormalRV.Descent.Passes.ParityAlg.branchR, Matrix.mul_add, Matrix.trace_add,
            e2 _ (cleanOn_proj hn true hXc), hPh, hQh, Matrix.add_mul, Matrix.trace_add, t1, t2]
  refine {
    ordered := by omega, record_after := hlo, record_before := hrb, syndrome_lt := hsl
    lowering := fun ρ hρ hp O hO ↦ ?_
    ideal_clean := fun a b ha hb ρ hρ ↦ by
      rw [c_eval_chainCom]; exact chain_clean a b ha hb rs hrs ρ hρ
    command_preserves := fun a b ha hb ρ hρ hV ↦ by
      rw [hcp]
      have hτ := flips_clean a b (by omega) hb ρ hV
      exact cleanOn_add (h.command_preserves a b ha hb _ (body_clean ρ hρ)
        (cleanOn_proj (hlo_not a b (by omega) hb) true hτ))
        (cleanOn_proj (hlo_not a b (by omega) hb) false hτ)
    target_psd := fun ρ _ hp ↦ c_eval_psd_preserving _ ρ hp
    target_trace := fun ρ hρ hp ↦ ?_
    ideal := fun O hO ↦ by
      obtain ⟨O', hO', e⟩ := chain_dual rs hrs O hO
      exact ⟨O', hO', fun X hX ↦ by rw [c_eval_chainCom]; exact e X hX⟩
    error_nonneg := h.error_nonneg }
  · -- ★ the lowering: the reset is invisible, and the only difference is the body on one branch
    set τ := c_eval (flipsCom lo rs) ρ
    have hinvis := trace_reset lo hlod O (hO.2 lo hlo) (c_eval Bs (W * τ * W) + W' * τ * W')
    have hb := h.lowering _ (body_clean ρ hρ) (body_psd ρ hp) O hO
    have e : (O * (c_eval (parCom lo rs Bp) ρ - c_eval (chainCom Bs rs) ρ)).trace
        = (O * (c_eval Bp (W * τ * W) - c_eval Bs (W * τ * W))).trace := by
      rw [hcp, hsrc ρ hρ, Matrix.mul_sub, Matrix.trace_sub, hinvis, Matrix.mul_sub, Matrix.trace_sub,
        Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
      ring
    rw [e]
    have ht := hsplit τ
    have htp : τ.trace = ρ.trace := c_eval_trace_preserving hflipsOK ρ
    have hq := re_trace_nonneg (show (W' * τ * W').PosSemidef by
      have := (c_eval_psd_preserving (flipsCom lo rs) ρ hp).conjTranspose_mul_mul_same W'
      rwa [hW'] at this)
    have e2 := congrArg Complex.re ht
    rw [Complex.add_re, htp] at e2
    calc _ ≤ ε * (W * τ * W).trace.re := hb
      _ ≤ ε * ρ.trace.re := mul_le_mul_of_nonneg_left (by linarith) h.error_nonneg
  · -- the trace
    rw [hcp, Matrix.trace_add, Complex.add_re]
    set τ := c_eval (flipsCom lo rs) ρ
    have t1 := h.target_trace _ (body_clean ρ hρ) (body_psd ρ hp)
    have e2 := congrArg Complex.re (hsplit τ)
    have htp : τ.trace = ρ.trace := c_eval_trace_preserving hflipsOK ρ
    rw [Complex.add_re, htp] at e2
    linarith

#verify_clean FormalRV.Descent.Passes.ParityAlg.step
#verify_clean FormalRV.Descent.Passes.ParityAlg.parity_eq_chain
#verify_clean trace_reset
#verify_clean parity_capsule

end FormalRV.Descent.Passes.ParityMat
