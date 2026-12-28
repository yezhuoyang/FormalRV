-- §4's band development, over an arbitrary wire family.  This file's §4 is that
--   development at `wire i = base + i`, and says so below rather than repeating it.
import FormalRV.QParam.Ex1_HBandWires
import FormalRV.QParam.Elab
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Core.DensitySem
import FormalRV.Core.Symbolic.EvalSimpEnvSet
import FormalRV.Shor.MeasuredANDUncompute

/-!
# Worked exercise: the parallel Hadamard layer

This module carries one parametric gadget, the Hadamard band `hLayer` written as a `forRange`, from
syntax to a state claim along the canonical path. Elaboration gives the `n`-fold sequence of `H`
gates (`elab_hLayer`), the shipped lowering `Circ.toBaseCom` sends it to `hBandCom`
(`hLayer_lowers`), and the state layer proves that the band takes `|0…0⟩` to the uniform
superposition (`hBandCom_makes_uniform`), using the contiguous case of `Ex1_HBandWires`. The gadget
theorem `hLayer_uniform_superposition` composes the three at abstract `base`, `n` and `dim`.

## Structure

The two layers are kept in separate sections: §2 (structure) states only `Circ = Circ` equations and
never mentions `dim`; §3 states the shipped lowering as `Option (BaseCom dim)` equations; §4 (state)
never mentions `Circ`; §5 is the only place where a `Circ` and a state appear together; §6 registers
the language defects the exercise exposed (D1-D9), each with its witness or marked as a reading of
the source. No new semantics is defined: the only `Circ`-consuming functions used are `elabAt` and
`Circ.toBaseCom`, and the one piece of single-wire quantum content reused is `f_to_vec_H_proved`.

At `n = 0` the loop makes zero trips (`elab_hLayer_zero_trip`), the lowering is `Com.cskip` and
`uniformBand_zero` gives `zeroKet dim`, so the `n = 0` instance of the gadget theorem is computed on
both sides rather than omitted. A misspelled width parameter also gives zero trips (D1,
`elab_hLayer_unbound_width`), so a vacuous success is one typo away.
-/

-- Same hygiene as `FormalRV/QParam/Elab.lean`: an auto-bound implicit in a theorem statement is a
-- vacuity hazard (a mistyped identifier silently becomes a fresh universal variable).
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.Ex1

open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.Core.BaseCom (c_eval c_eval_embedU)
open FormalRV.QParam
open FormalRV.QParam.Ex1W

-- `sqrt_two_pow` / `sqrt2_half_eq_inv` / `sqrt2_half_pow` live in `Ex1W` so the wire-family
--   band can use them.  `export` makes `FormalRV.QParam.Ex1.<name>` resolve for callers
--   that cite it fully qualified.
export FormalRV.QParam.Ex1W (sqrt_two_pow sqrt2_half_eq_inv sqrt2_half_pow)

/-! ## §1. The gadget — syntax only

The gadget with its three identifiers left abstract. Writing
`hLayer "base" "n" "i"` recovers the specified program exactly (`hLayer_owner`); keeping the names
as parameters is what lets §6 state the capture defect as a theorem rather than a remark. -/

/-- A parametric layer of Hadamards: `for iv in 0 ..< nv do H (bv + iv)`. -/
def hLayer (bv nv iv : String) : Circ :=
  .forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv)))

/-- The gadget at the specified identifiers. -/
theorem hLayer_owner :
    hLayer "base" "n" "i"
      = Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.add (.var "base") (.var "i"))) := rfl

/-! ### Environment lookup — the two facts the binder discipline needs -/

-- the three variable-lookup facts every loop-body proof needs are stated once on the carrier
-- (`Core/Symbolic/EvalSimpEnvSet.lean`, members of `nexpr_env`)
export FormalRV.Core.Symbolic.NExpr (eval_var_cons_ne eval_var_cons_self eval_var_unbound)

/-! ## §2. Layer 1 — elaboration

Every statement in this section is an equation between `Circ`s. Nothing here knows what a qubit
is; `dim` does not appear, and could not. -/

/-- The layer-1 theorem. Elaborating `hLayer` gives the composition
`((skip ⨾ H base) ⨾ H (base+1)) ⨾ … ⨾ H (base + n - 1)`, where `base` and `n` are the values of the
two parameters in the environment. Environments, fuel and identifiers are arbitrary, and no loop is
unrolled at a number.

The hypothesis `iv ≠ bv` is needed: `elab_hLayer_capture` shows what happens without it. -/
theorem elab_hLayer (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) :
    elabAt genv aenv (f + 2) env (hLayer bv nv iv)
      = unrollAsc (fun k => Circ.H (.lit ((GExpr.var bv).eval env aenv + k)))
          ((GExpr.var nv).eval env aenv) := by
  rw [hLayer, elab_forRange]
  simp only [nexpr_eval, Nat.sub_zero]
  congr 1
  funext k
  rw [elab_H]
  congr 2
  show (GExpr.add (.var bv) (.var iv)).eval ((iv, 0 + k) :: env) aenv = _
  simp [nexpr_eval, nexpr_env, hne]

/-- **Zero trip, layer 1.** Width `0` elaborates to `skip` — not to a failure, not to an `Option`.
    Stated at an abstract environment via the hypothesis, so it is not a toy instance. -/
theorem elab_hLayer_zero_trip (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false)
    (h0 : (GExpr.var nv).eval env aenv = 0) :
    elabAt genv aenv (f + 2) env (hLayer bv nv iv) = Circ.skip := by
  rw [elab_hLayer genv aenv f env bv nv iv hne, h0, unrollAsc_zero]

/-- **The peel rule, layer 1.** One more wire appends exactly one more `H` at the end, and the
    rest of the elaboration is untouched. Abstract `n`; this is the induction step every
    "for all widths" argument over this gadget uses. -/
theorem elab_hLayer_peel (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env env' : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb  : (GExpr.var bv).eval env  aenv = base) (hn  : (GExpr.var nv).eval env  aenv = n)
    (hb' : (GExpr.var bv).eval env' aenv = base) (hn' : (GExpr.var nv).eval env' aenv = n + 1) :
    elabAt genv aenv (f + 2) env' (hLayer bv nv iv)
      = (elabAt genv aenv (f + 2) env (hLayer bv nv iv) ⨾ Circ.H (.lit (base + n))) := by
  rw [elab_hLayer genv aenv f env bv nv iv hne, elab_hLayer genv aenv f env' bv nv iv hne,
    hb, hn, hb', hn', unrollAsc_succ]

/-! ## §3. The shipped lowering — `Circ` to the repo's `BaseCom`

Still structure: these are `Option (BaseCom dim)` equations. `Circ.toBaseCom` is the repo's own
lowering (`Circ.toBaseCom` in `FormalRV/Shor/Program/GateLangLower.lean`); this file does not define
a second one. -/

/-- The `BaseCom` a band of Hadamards lowers to. A `Nat → BaseCom dim`: it never sees a `Circ`. -/
noncomputable def hBandCom (dim base : Nat) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (hBandCom dim base k) (Com.embedU (BaseUCom.H (base + k)))

/-- **The lowering bridge.** The elaborated band lowers, at an arbitrary `off`, to `hBandCom` at
    the shifted base. Note the `off` accumulator: elaboration did not push offsets into the leaves
    (`Elab.elab_embed_is_not_flattened`), so the shift happens here, in Layer 2's entry point.
    Abstract `n`, abstract `off`, abstract `dim`. -/
theorem toBaseCom_unrollAsc_H (aenv : ArrEnv) (dim b : Nat) (env : VarEnv) (off : Nat) :
    ∀ n, Circ.toBaseCom aenv dim (unrollAsc (fun k => Circ.H (.lit (b + k))) n) env off
        = some (hBandCom dim (off + b) n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [unrollAsc_succ]
      show (match Circ.toBaseCom aenv dim _ env off, Circ.toBaseCom aenv dim _ env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
      rw [ih]
      show (match (some (Com.embedU (BaseUCom.H (off + (b + n)))) : Option (BaseCom dim)) with
            | some y => some (Com.useq (hBandCom dim (off + b) n) y) | _ => none) = _
      rw [show off + (b + n) = (off + b) + n from (Nat.add_assoc off b n).symm]
      rfl

/-- §2 ∘ §3: the gadget, elaborated and then lowered by the shipped lowering. Still no state. -/
theorem hLayer_lowers (genv : GadgetEnv) (aenv : ArrEnv) (f dim : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (hn : (GExpr.var nv).eval env aenv = n) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 2) env (hLayer bv nv iv)) env 0
      = some (hBandCom dim base n) := by
  rw [elab_hLayer genv aenv f env bv nv iv hne, hb, hn,
    toBaseCom_unrollAsc_H aenv dim base env 0 n, Nat.zero_add]

/-! ## §4. Layer 2 — the state

Ordinary quantum linear algebra on the target. Nothing in this section mentions `Circ`, `elabAt`,
`GExpr` or an environment: delete §1-§3 and §4 still compiles. -/

/-- The wire assignment that writes the `n` bits of `x` onto the band `[base, base+n)` and leaves
    every other wire at `false`.

    `x` is an index, not "the integer stored in the band": bit `i` of `x` lands on wire
    `base + i`, and `f_to_vec` reads wire `0` as the most significant, so the correspondence is
    bit-reversed inside the band. That is irrelevant to the claim below, because
    `bandAssign_inj` shows `x ↦ bandAssign base n x` is injective on `x < 2^n`, and
    `f_to_vec_bandAssign_inj` upgrades that to injectivity into basis states: the sum really does
    range over all `2^n` distinct band configurations, once each. -/
def bandAssign (base n x : Nat) : Nat → Bool :=
  fun j => if base ≤ j ∧ j < base + n then Nat.testBit x (j - base) else false

/-- `bandUpd base n g y` overwrites the band `[base, base+n)` of `g` with the bits of `y`, leaving
    every wire outside the band at `g`; `bandAssign base n x` is
    `bandUpd base n (fun _ => false) x`. -/
def bandUpd (base n : Nat) (g : Nat → Bool) (y : Nat) : Nat → Bool :=
  fun j => if base ≤ j ∧ j < base + n then Nat.testBit y (j - base) else g j

/-- **Anti-collapse.** Distinct indices give distinct wire assignments, so the `2^n`-term sum below
    is a sum over `2^n` distinct band configurations and cannot secretly be a shorter sum. -/
theorem bandAssign_inj (base n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : bandAssign base n x = bandAssign base n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hc := congrFun h (base + i)
    simp only [bandAssign] at hc
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show base + i - base = i by omega] at hc
    exact hc
  · rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ### The summands are distinct basis states, not merely distinct assignments

`bandAssign_inj` says the wire assignments differ. That is not yet enough: `f_to_vec` reads only
wires `[0, dim)`, so two different assignments could still name the same basis vector if they
differed only outside the register. The three lemmas below close that gap, so "uniform
superposition over `2^n` states" is a claim about `2^n` distinct computational basis states. -/

/-- Distinct indices below the dimension name distinct basis vectors. -/
theorem basis_vector_inj (n j k : Nat) (hj : j < n) (h : basis_vector n j = basis_vector n k) :
    j = k := by
  by_contra hne
  have hc := congrFun (congrFun h ⟨j, hj⟩) 0
  rw [basis_vector_apply, basis_vector_apply, ite_eq_left rfl, ite_eq_right hne] at hc
  exact one_ne_zero hc

/-- Different values below `2^n` on the band give different basis states, so the sum in
`uniformBand` is over `2^n` distinct states of equal weight. Needs `base + n ≤ dim`. -/
theorem f_to_vec_bandAssign_inj (dim base n x y : Nat) (hfit : base + n ≤ dim)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : f_to_vec dim (bandAssign base n x) = f_to_vec dim (bandAssign base n y)) : x = y := by
  have hnat : funbool_to_nat dim (bandAssign base n x)
            = funbool_to_nat dim (bandAssign base n y) := by
    unfold f_to_vec at h
    exact basis_vector_inj (2 ^ dim) _ _ (funbool_to_nat_lt dim _) h
  have hbits := funbool_to_nat_agree dim _ _ hnat
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hc := hbits (base + i) (by omega)
    simp only [bandAssign] at hc
    rw [ite_eq_left (by omega), ite_eq_left (by omega), show base + i - base = i by omega] at hc
    exact hc
  · rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem bandAssign_zero (base x : Nat) : bandAssign base 0 x = (fun _ => false) := by
  funext j; simp only [bandAssign]; rw [ite_eq_right]; omega

/-- A band assignment is `false` off the band. -/
theorem bandAssign_off_band_zero (base n y : Nat) :
    ∀ w, ¬ (base ≤ w ∧ w < base + n) → bandAssign base n y w = false := by
  intro w hw
  simp only [bandAssign]
  rw [ite_eq_right hw]

/-- On the band, wire `base + i` of a band assignment holds bit `i` of its value. -/
theorem bandAssign_band_bit (base n y i : Nat) (hi : i < n) :
    bandAssign base n y (base + i) = Nat.testBit y i := by
  simp only [bandAssign]
  rw [ite_eq_left (by omega), show base + i - base = i by omega]

/-- The wire just above the band is untouched — this is what makes the Hadamard sign `+1`. -/
theorem bandAssign_at_top (base n x : Nat) : bandAssign base n x (base + n) = false := by
  simp only [bandAssign]; rw [ite_eq_right]; omega

theorem bandAssign_snoc_false (base n x : Nat) (hx : x < 2 ^ n) :
    update (bandAssign base n x) (base + n) false = bandAssign base (n + 1) x := by
  funext j
  by_cases hj : j = base + n
  · subst hj
    rw [update_eq]
    simp only [bandAssign]
    rw [ite_eq_left (by omega), show base + n - base = n by omega]
    exact (Nat.testBit_lt_two_pow hx).symm
  · rw [update_neq _ _ _ _ hj]
    simp only [bandAssign]
    by_cases hb : base ≤ j ∧ j < base + n
    · rw [ite_eq_left hb, ite_eq_left (by omega)]
    · rw [ite_eq_right hb, ite_eq_right (by omega)]

theorem bandAssign_snoc_true (base n x : Nat) (hx : x < 2 ^ n) :
    update (bandAssign base n x) (base + n) true = bandAssign base (n + 1) (2 ^ n + x) := by
  funext j
  by_cases hj : j = base + n
  · subst hj
    rw [update_eq]
    simp only [bandAssign]
    rw [ite_eq_left (by omega), show base + n - base = n by omega,
      Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
    rfl
  · rw [update_neq _ _ _ _ hj]
    simp only [bandAssign]
    by_cases hb : base ≤ j ∧ j < base + n
    · rw [ite_eq_left hb, ite_eq_left (by omega),
        Nat.testBit_two_pow_add_gt (by omega : j - base < n)]
    · rw [ite_eq_right hb, ite_eq_right (by omega)]

/-! ### The band's unitary -/

/-- The matrix of a band of Hadamards. Defined recursively rather than as `uc_eval (npar …)` for
    one reason, recorded as defect D5 in §6: `npar 0 = SKIP = app1 U_I 0`, whose matrix is
    `pad_u dim 0 σi`, which is the identity only when `0 < dim`. `bandMat dim base 0 = 1`
    unconditionally, matching `Com.cskip` — which is what the language's zero-trip loop actually
    lowers to. `bandMat_eq_npar` proves the two agree whenever `0 < dim`. -/
noncomputable def bandMat (dim base : Nat) : Nat → Square dim
  | 0     => 1
  | k + 1 => pad_u dim (base + k) hMatrix * bandMat dim base k

theorem bandMat_zero (dim base : Nat) : bandMat dim base 0 = 1 := rfl

theorem bandMat_succ (dim base k : Nat) :
    bandMat dim base (k + 1) = pad_u dim (base + k) hMatrix * bandMat dim base k := rfl

/-- **Reuse link.** `bandMat` is the repo's existing `npar` column, not a fork of it. -/
theorem bandMat_eq_npar (dim base : Nat) (hd : 0 < dim) :
    ∀ n, bandMat dim base n
        = uc_eval (BaseUCom.npar n (fun k => BaseUCom.H (base + k)) : BaseUCom dim) := by
  intro n
  induction n with
  | zero =>
      show (1 : Square dim) = uc_eval (BaseUCom.SKIP : BaseUCom dim)
      exact (BaseUCom.uc_eval_npar_H_zero_eq_one hd).symm
  | succ n ih =>
      rw [bandMat_succ, ih, BaseUCom.uc_eval_npar_succ, uc_eval_H_eq]

/-- At `base = 0` the band is the repo's `npar_H`. -/
theorem bandMat_zero_base_eq_npar_H (dim : Nat) (hd : 0 < dim) (n : Nat) :
    bandMat dim 0 n = uc_eval (BaseUCom.npar_H n : BaseUCom dim) := by
  rw [bandMat_eq_npar dim 0 hd n]
  congr 1
  show BaseUCom.npar n (fun k => BaseUCom.H (0 + k)) = BaseUCom.npar n (fun k => BaseUCom.H k)
  congr 1
  funext k
  rw [Nat.zero_add]

/-- Negative control for the side condition, for every `n`. If the band starts at or past the
register width, the circuit's matrix is `0`, because `pad_u` returns `0` out of range
(`pad_u_ill_typed`). So the theorems below are false without `base + n ≤ dim`. `Circ` itself cannot
state this hypothesis (D3 in §6). -/
theorem bandMat_out_of_range (dim base : Nat) (h : dim ≤ base) (n : Nat) :
    bandMat dim base (n + 1) = 0 := by
  rw [bandMat_succ, pad_u_ill_typed hMatrix (Nat.le_trans h (Nat.le_add_right base n)),
    Matrix.zero_mul]

/-! ### The all-zero input and the uniform output -/

/-- |0…0⟩ on `dim` wires. -/
noncomputable def zeroKet (dim : Nat) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  f_to_vec dim (fun _ => false)

/-- Reuse check: this is the repo's `kron_zeros`. -/
theorem zeroKet_eq_kron_zeros (dim : Nat) : zeroKet dim = kron_zeros dim :=
  (kron_zeros_eq_f_to_vec_false dim).symm

/-- `2^(-n/2) · Σ_x |x⟩` over the band `[base, base+n)`, the rest of the register held at |0⟩. -/
noncomputable def uniformBand (dim base n : Nat) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)) •
    ∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssign base n x)

/-- **Zero trip, layer 2.** A zero-width band's "uniform superposition" is |0…0⟩ itself: the
    normalisation is `2^0 = 1` and the sum has exactly one term. Not vacuous, and true. -/
theorem uniformBand_zero (dim base : Nat) : uniformBand dim base 0 = zeroKet dim := by
  simp only [uniformBand, zeroKet, pow_zero, Real.sqrt_one, Finset.sum_range_one, bandAssign_zero]
  norm_num

/-! ### Normalisation -/

-- the three normalisation lemmas are in `Ex1W` §4 and are `export`ed above.

/-! ### §4a The contiguous band is the family at `wire i = base + i`

**The inductions are proved once, for an arbitrary wire family.**  `Ex1_HBandWires` proves them
for an arbitrary distinct-wire family; the three bridges identify this file's contiguous objects
with that family's, and the two headline theorems are quotations.  `Gidney2025.prog` lays its
registers out at stride three, so a `base + i` rail could not reach its `scatterBand`. -/

theorem bandAssign_eq_bandAssignW (base : Nat) :
    ∀ n x, bandAssign base n x = Ex1W.bandAssignW (fun i => base + i) n x := by
  intro n
  induction n with
  | zero => intro x; exact bandAssign_zero base x
  | succ k ih =>
      intro x
      rw [Ex1W.bandAssignW_succ, ← ih]
      funext j
      by_cases hj : j = base + k
      · subst hj
        rw [update_eq]
        simp only [bandAssign]
        rw [ite_eq_left (by omega), show base + k - base = k from by omega]
      · rw [update_neq _ _ _ _ hj]
        simp only [bandAssign]
        by_cases hb : base ≤ j ∧ j < base + k
        · rw [ite_eq_left (by omega), ite_eq_left hb]
        · rw [ite_eq_right (by omega), ite_eq_right hb]

theorem bandMat_eq_bandMatW (dim base : Nat) :
    ∀ n, bandMat dim base n = Ex1W.bandMatW dim (fun i => base + i) n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [bandMat_succ, Ex1W.bandMatW_succ, ih]

theorem hBandCom_eq_hBandComW (dim base : Nat) :
    ∀ n, hBandCom dim base n = Ex1W.hBandComW dim (fun i => base + i) n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => show Com.useq (hBandCom dim base k) _ = _; rw [ih]; rfl

/-! ### The layer-2 fact -/

/-- **H^⊗n on |0…0⟩ is the uniform superposition over the band.** Abstract `dim`, abstract `base`,
    abstract `n`. Induction on `n`, peeling the top wire of the band — which is the end the
    accumulate (`forRange`) shape peels; see defect D4 in §6.

    The only quantum input is Core's `f_to_vec_H_proved`; everything else is the bit-indexing
    bookkeeping in `bandAssign_snoc_*` and `Finset.sum_range_add`. -/
theorem bandMat_on_zeros (dim base : Nat) :
    ∀ n, base + n ≤ dim →
      bandMat dim base n * zeroKet dim
        = ((Real.sqrt 2 / 2 : ℂ)) ^ n •
            ∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssign base n x) := by
  intro n hn
  have hsum : (∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (bandAssign base n x))
      = ∑ x ∈ Finset.range (2 ^ n), f_to_vec dim (Ex1W.bandAssignW (fun i => base + i) n x) :=
    Finset.sum_congr rfl (fun x _ => by rw [bandAssign_eq_bandAssignW])
  rw [bandMat_eq_bandMatW, hsum]
  simp only [zeroKet]
  exact Ex1W.bandMatW_on_zeros dim (fun i => base + i) n
    (fun i hi => show base + i < dim from by omega)
    (fun a b _ _ h => Nat.add_left_cancel h)

theorem bandMat_on_zeros_norm (dim base n : Nat) (hfit : base + n ≤ dim) :
    bandMat dim base n * zeroKet dim = uniformBand dim base n := by
  rw [bandMat_on_zeros dim base n hfit, uniformBand, sqrt2_half_pow]

/-! ### The band on an arbitrary background

A real program's Hadamard layer does not act on `|0…0⟩`: `Shor.prog`'s `nparH(m, 0)` runs on
a register whose data band already holds `rev(bits,1)`.  These two are `Ex1W`'s
`bandMatW_on_band_zero` at the contiguous family — the layer only needs the wires it opens to be
`false`, and carries the rest of the register through. -/

theorem bandMat_on_band_zero (dim base : Nat) (bg : Nat → Bool) (n : Nat)
    (hfit : base + n ≤ dim) (hbg : ∀ i, i < n → bg (base + i) = false) :
    bandMat dim base n * f_to_vec dim bg
      = ((Real.sqrt 2 / 2 : ℂ)) ^ n •
          ∑ x ∈ Finset.range (2 ^ n),
            f_to_vec dim (Ex1W.bandOverW bg (fun i => base + i) n x) := by
  rw [bandMat_eq_bandMatW]
  exact Ex1W.bandMatW_on_band_zero dim bg (fun i => base + i) n
    (fun i hi => show base + i < dim from by omega)
    (fun a b _ _ h => Nat.add_left_cancel h) hbg

/-! ### From the lowered `BaseCom` to the matrix -/

/-- The lowered band is a unitary conjugation by `bandMat`. -/
theorem c_eval_hBandCom (dim base : Nat) :
    ∀ (n : Nat) (ρ : DensityMat dim),
      c_eval (hBandCom dim base n) ρ
        = bandMat dim base n * ρ * (bandMat dim base n).conjTranspose := by
  intro n ρ
  rw [hBandCom_eq_hBandComW, bandMat_eq_bandMatW, Ex1W.c_eval_hBandComW]

/-- **The layer-2 statement about the lowered object.** -/
theorem hBandCom_makes_uniform (dim base n : Nat) (hfit : base + n ≤ dim) :
    c_eval (hBandCom dim base n) (zeroKet dim * (zeroKet dim).conjTranspose)
      = uniformBand dim base n * (uniformBand dim base n).conjTranspose := by
  rw [c_eval_hBandCom dim base n, FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
    bandMat_on_zeros_norm dim base n hfit]

/-- **The lowered layer, on an arbitrary background.**  This is the `nparH` prefix of a
    program whose other bands are already loaded — the shape `Shor.prog` actually presents. -/
theorem hBandCom_makes_uniform_over (dim base : Nat) (bg : Nat → Bool) (n : Nat)
    (hfit : base + n ≤ dim) (hbg : ∀ i, i < n → bg (base + i) = false) :
    c_eval (hBandCom dim base n) (f_to_vec dim bg * (f_to_vec dim bg).conjTranspose)
      = (((Real.sqrt 2 / 2 : ℂ)) ^ n •
            ∑ x ∈ Finset.range (2 ^ n),
              f_to_vec dim (Ex1W.bandOverW bg (fun i => base + i) n x))
        * (((Real.sqrt 2 / 2 : ℂ)) ^ n •
            ∑ y ∈ Finset.range (2 ^ n),
              f_to_vec dim (Ex1W.bandOverW bg (fun i => base + i) n y)).conjTranspose := by
  rw [c_eval_hBandCom dim base n, FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
    bandMat_on_band_zero dim base bg n hfit hbg]

/-! ## §5. The gadget theorem — the composition

Layer 1 (§2) says which circuit the parametric term denotes. Layer 3 (§3) sends it through the
shipped lowering. Layer 2 (§4) says what that circuit does to |0…0⟩. Here they meet — and nowhere
else in this file do a `Circ` and a state appear in the same statement. -/

/-- **Exercise 1, closed.** For every register width `dim`, every band base, every band width `n`
    with `base + n ≤ dim`, every gadget environment, every array environment, every fuel `≥ 2` and
    every choice of the three identifiers with the binder distinct from the base parameter:

      (1) the gadget elaborates and lowers to the `n`-gate Hadamard band at `base`, and
      (2) that band takes |0…0⟩⟨0…0| to |ψ⟩⟨ψ| with `ψ = 2^(-n/2) Σ_x |x⟩` over the band —
          `2^n` distinct basis states, each with equal weight (`f_to_vec_bandAssign_inj`).

    Nothing is instantiated: `n` is a variable, and the proof never unrolls a loop at a number. -/
theorem hLayer_uniform_superposition
    (genv : GadgetEnv) (aenv : ArrEnv) (f dim : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (hn : (GExpr.var nv).eval env aenv = n)
    (hfit : base + n ≤ dim) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 2) env (hLayer bv nv iv)) env 0
        = some (hBandCom dim base n)
      ∧ c_eval (hBandCom dim base n) (zeroKet dim * (zeroKet dim).conjTranspose)
        = uniformBand dim base n * (uniformBand dim base n).conjTranspose :=
  ⟨hLayer_lowers genv aenv f dim env bv nv iv hne base n hb hn,
   hBandCom_makes_uniform dim base n hfit⟩

/-- The same theorem at the specified identifiers. -/
theorem hLayer_uniform_superposition_owner
    (genv : GadgetEnv) (aenv : ArrEnv) (f dim : Nat) (env : VarEnv) (base n : Nat)
    (hb : (GExpr.var "base").eval env aenv = base) (hn : (GExpr.var "n").eval env aenv = n)
    (hfit : base + n ≤ dim) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 2) env (hLayer "base" "n" "i")) env 0
        = some (hBandCom dim base n)
      ∧ c_eval (hBandCom dim base n) (zeroKet dim * (zeroKet dim).conjTranspose)
        = uniformBand dim base n * (uniformBand dim base n).conjTranspose :=
  hLayer_uniform_superposition genv aenv f dim env "base" "n" "i" rfl base n hb hn hfit

/-- **Zero trip, end to end.** At `n = 0` the gadget lowers to `Com.cskip` and the claimed output
    state is |0…0⟩⟨0…0| itself. Both sides are computed; nothing is omitted. -/
theorem hLayer_zero_trip
    (genv : GadgetEnv) (aenv : ArrEnv) (f dim : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base : Nat)
    (hb : (GExpr.var bv).eval env aenv = base) (h0 : (GExpr.var nv).eval env aenv = 0) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 2) env (hLayer bv nv iv)) env 0
        = some (Com.cskip : BaseCom dim)
      ∧ c_eval (hBandCom dim base 0) (zeroKet dim * (zeroKet dim).conjTranspose)
        = zeroKet dim * (zeroKet dim).conjTranspose := by
  refine ⟨hLayer_lowers genv aenv f dim env bv nv iv hne base 0 hb h0, ?_⟩
  rw [c_eval_hBandCom dim base 0, FormalRV.Shor.MeasuredANDUncompute.conj_outer_product,
    bandMat_zero, Matrix.one_mul]

/-! ## §6. Limitations of the language met in this file

* **D1.** `GExpr.eval` gives an unbound name the value `0`. A loop whose upper bound is misspelled
  makes no trips, and the gadget elaborates to `Circ.skip` without an error
  (`elab_hLayer_unbound_width`). A range with `lo > hi` is empty as well, because `hi - lo` is `Nat`
  subtraction.
* **D2.** A loop binder that has the name of a parameter captures it: `hLayer bv nv bv` elaborates
  to `H (k + k)` at trip `k` (`elab_hLayer_capture`). The hypothesis `iv ≠ bv` of `elab_hLayer`
  excludes this; elaboration does not check it.
* **D3.** `Circ` carries no register width, so `base + n ≤ dim` is a hypothesis of every layer-2
  theorem. When the band starts at or past the register width, the circuit's matrix is `0`
  (`bandMat_out_of_range`).
* **D4.** `forRange` and `forRangeH` have the same meaning but unroll to different terms
  (`Elab.unrollAsc_ne_unrollHead`), so the theorems here do not apply to the `forRangeH` spelling.
  `unrollAsc` peels the last cell, so the induction in `bandMat_on_zeros` peels the top wire of the
  band and splits off the bit `2^n` (`Nat.testBit_two_pow_add_eq`).
* **D5.** `Circ.skip` lowers to `Com.cskip`, the identity for every `dim`. The matrix of
  `npar 0 = SKIP` is the identity only for `0 < dim`. Hence the hypothesis `0 < dim` of
  `bandMat_eq_npar`, and the recursive definition of `bandMat` with base case `1`.
* **D6.** `Circ.toBaseCom` targets `BaseCom`, whose semantics `c_eval` acts on density matrices, so
  `c_eval_hBandCom` derives the conjugation `M ρ M†` for this gadget. `FormalRV/QParam/Unitary.lean`
  extracts the unitary of any measurement-free lowering.
* **D7.** Elaboration does not flatten `embed` (`elab_embed_is_not_flattened`), so
  `toBaseCom_unrollAsc_H` is stated at an arbitrary offset `off`.
* **D8.** `npar_H_kron_zeros_pure_eq_uniform_sum` (`FormalRV/QPE/PhaseKickback`) states the uniform
  superposition in `kron` coordinates for a band at `base = 0`. This file proves it for a band
  anywhere in a wider register, from the single-wire fact `f_to_vec_H_proved`.
* **D9.** `elab_hLayer` needs fuel `f + 2`, which is `Elab.depth (hLayer …)`. With too little fuel
  elaboration stops early and reports no error (`Elab.elab_fuel_zero`); `Elab.elab_saturates` bounds
  the fuel only for call-free circuits. -/

/-- **D1, witnessed.** An unbound width parameter elaborates the whole gadget to `skip`. -/
theorem elab_hLayer_unbound_width (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (h : env.find? (fun p => p.1 == nv) = none) :
    elabAt genv aenv (f + 2) env (hLayer bv nv iv) = Circ.skip := by
  rw [hLayer, elab_forRange]
  simp only [nexpr_eval, h, Option.map_none, Option.getD_none, Nat.sub_zero]
  rfl

/-- **D2, witnessed — binder capture.** Give the loop binder the same name as the base parameter
    and the base parameter disappears: the gadget elaborates to `H (k + k)` at trip `k`, i.e. the
    band base has been silently replaced by the loop index. Stated at an abstract `bv`, an
    abstract environment and an abstract trip count — this is not a toy instance, it is what the
    language does for every parameter whose name a binder happens to reuse. -/
theorem elab_hLayer_capture (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv : String) :
    elabAt genv aenv (f + 2) env (hLayer bv nv bv)
      = unrollAsc (fun k => Circ.H (.lit (k + k))) ((GExpr.var nv).eval env aenv) := by
  rw [hLayer, elab_forRange]
  simp only [nexpr_eval, Nat.sub_zero]
  congr 1
  funext k
  rw [elab_H]
  congr 2
  show (GExpr.add (.var bv) (.var bv)).eval ((bv, 0 + k) :: env) aenv = _
  simp [nexpr_eval, nexpr_env]

end FormalRV.QParam.Ex1

/-! ## §7. Verifier gate -/

#verify_clean FormalRV.QParam.Ex1.hLayer_owner
#verify_clean FormalRV.Core.Symbolic.NExpr.eval_var_cons_ne
#verify_clean FormalRV.Core.Symbolic.NExpr.eval_var_cons_self
#verify_clean FormalRV.Core.Symbolic.NExpr.eval_var_unbound
#verify_clean FormalRV.QParam.Ex1.elab_hLayer
#verify_clean FormalRV.QParam.Ex1.elab_hLayer_zero_trip
#verify_clean FormalRV.QParam.Ex1.elab_hLayer_peel
#verify_clean FormalRV.QParam.Ex1.elab_hLayer_unbound_width
#verify_clean FormalRV.QParam.Ex1.elab_hLayer_capture
#verify_clean FormalRV.QParam.Ex1.toBaseCom_unrollAsc_H
#verify_clean FormalRV.QParam.Ex1.hLayer_lowers
#verify_clean FormalRV.QParam.Ex1.bandAssign_inj
#verify_clean FormalRV.QParam.Ex1.basis_vector_inj
#verify_clean FormalRV.QParam.Ex1.f_to_vec_bandAssign_inj
#verify_clean FormalRV.QParam.Ex1.bandAssign_zero
#verify_clean FormalRV.QParam.Ex1.bandAssign_at_top
#verify_clean FormalRV.QParam.Ex1.bandAssign_snoc_false
#verify_clean FormalRV.QParam.Ex1.bandAssign_snoc_true
#verify_clean FormalRV.QParam.Ex1.bandMat_zero
#verify_clean FormalRV.QParam.Ex1.bandMat_succ
#verify_clean FormalRV.QParam.Ex1.bandMat_eq_npar
#verify_clean FormalRV.QParam.Ex1.bandMat_zero_base_eq_npar_H
#verify_clean FormalRV.QParam.Ex1.bandMat_out_of_range
#verify_clean FormalRV.QParam.Ex1.zeroKet_eq_kron_zeros
#verify_clean FormalRV.QParam.Ex1.uniformBand_zero
#verify_clean FormalRV.QParam.Ex1.sqrt_two_pow
#verify_clean FormalRV.QParam.Ex1.sqrt2_half_eq_inv
#verify_clean FormalRV.QParam.Ex1.sqrt2_half_pow
#verify_clean FormalRV.QParam.Ex1.bandMat_on_zeros
#verify_clean FormalRV.QParam.Ex1.bandMat_on_zeros_norm
#verify_clean FormalRV.QParam.Ex1.c_eval_hBandCom
#verify_clean FormalRV.QParam.Ex1.hBandCom_makes_uniform
#verify_clean FormalRV.QParam.Ex1.hLayer_uniform_superposition
#verify_clean FormalRV.QParam.Ex1.hLayer_uniform_superposition_owner
#verify_clean FormalRV.QParam.Ex1.hLayer_zero_trip
