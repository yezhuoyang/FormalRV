/-
  FormalRV.QParam.Ex1_ParallelH — **EXERCISE 1: THE PARALLEL HADAMARD LAYER.**

  The reference worked example for the two-layer discipline. One parametric gadget — a band of
  Hadamards written as a `forRange` — carried from syntax to a state claim, with the two layers
  kept in physically separate sections and never mixed:

    §2  LAYER 1 (STRUCTURE).  `elabAt` of the loop = the n-fold sequential composition of
        `H (base + k)`.  Every statement in §2 has type `Circ = Circ`.  No state, no matrix, no
        ket appears — it is impossible to write one, because nothing in §2 mentions a `dim`.

    §3  THE SHIPPED LOWERING.  `Circ.toBaseCom` (the repo's own, not a new interpretation) sends
        that ground circuit to a `BaseCom dim`.  Still structure: `Option (BaseCom dim)` equations.

    §4  LAYER 2 (STATE).  What that circuit does to |0…0⟩.  Every statement in §4 is about
        `pad_u` / `uc_eval` / `c_eval` / `f_to_vec` and **says nothing about `Circ`** — §4 would
        still typecheck if `Circ` did not exist.

    §5  THE GADGET THEOREM = §2 ∘ §3 ∘ §4, at ABSTRACT `base`, ABSTRACT `n`, ABSTRACT `dim`.

  ## WE DO NOT ADD A SEVENTEENTH SEMANTICS

  There is no function from `Circ` to anything quantum in this file. The only `Circ`-consuming
  functions used are `FormalRV.QParam.elabAt` (= the shipped `Circ.instantiate`, Layer 1) and the
  shipped `Circ.toBaseCom` (Layer 2's entry point). `bandMat` and `bandAssign` (§4) are
  `Nat → Square dim` and `Nat → (Nat → Bool)`: they never see a `Circ`.

  ## REUSE (searched first, as required)

    * `f_to_vec_H_proved` (Core/PadAction) — the single-wire Hadamard action on a basis state.
      This is the ONE piece of quantum content in the file; everything else is bookkeeping.
    * `npar` / `npar_H` (Core/UnitaryOps) — the repo's existing Hadamard column.  `bandMat` is
      proved EQUAL to `uc_eval (npar …)` and, at `base = 0`, to `uc_eval (npar_H …)`
      (`bandMat_eq_npar`, `bandMat_zero_base_eq_npar_H`), so this file does not fork the
      definition; it reuses it, modulo the `0 < dim` proviso recorded in §6.
    * The assembled statement "H^⊗n on |0…0⟩ = uniform superposition" DOES already exist in the
      repo, as `npar_H_kron_zeros_pure_eq_uniform_sum`
      (`FormalRV/QPE/PhaseKickback/UniformSuperpositionEigenstate.lean`) — but it is UNREACHABLE
      from here: that module's import chain runs
        UniformSuperpositionEigenstate → ControlSideLinearity → PadEquivBridge → ShiftedCascade
                                       → FormalRV.Shor.MainAlgorithm,
      i.e. the reusable Layer-2 fact is trapped behind the Shor column.  It is also stated only in
      `kron` coordinates at `base = 0`, so it could not have carried an arbitrary band
      `[base, base+n)` inside a `dim`-qubit register anyway.  Recorded as defect D8 in §6.

  ## ZERO TRIP — stated up front, because it is where this kind of theorem usually dies

  At `n = 0` the loop makes ZERO trips and `elabAt` returns `Circ.skip` (`elab_hLayer_zero_trip`).
  The gadget theorem at `n = 0` therefore says: the lowering is `Com.cskip`, and
  `uniformBand dim base 0 = zeroKet dim` (`uniformBand_zero`) — i.e. "the empty layer leaves
  |0…0⟩ alone". TRUE, and NOT vacuous: it is the `n = 0` instance of the same equation, with both
  sides computed, not an omitted case.  The hazard the exercise warns about is real and is
  witnessed here as `elab_hLayer_unbound_width` (§6, D1): a *misspelled* width parameter also
  yields zero trips, so a vacuous "success" is one typo away.
-/
-- ★ §4's band development, over an ARBITRARY wire family.  This file's §4 IS that
--   development at `wire i = base + i`, and says so below rather than repeating it.
import FormalRV.QParam.Ex1_HBandWires
import FormalRV.QParam.Elab
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Core.DensitySem

-- Same hygiene as `Lang/Elab.lean`: an auto-bound implicit in a THEOREM STATEMENT is a vacuity
-- hazard (a mistyped identifier silently becomes a fresh universal variable).
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.Ex1

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_embedU)
open FormalRV.QParam
open FormalRV.QParam.Ex1W

-- ⚠ `sqrt_two_pow` / `sqrt2_half_eq_inv` / `sqrt2_half_pow` MOVED to `Ex1W` (2026-08-26) so
--   the wire-family band could use them.  `export` keeps `FormalRV.QParam.Ex1.<name>`
--   resolving for the two callers outside this file, which cite it fully qualified.
export FormalRV.QParam.Ex1W (sqrt_two_pow sqrt2_half_eq_inv sqrt2_half_pow)

/-! ## §1. THE GADGET — syntax only

The owner's gadget, with the three IDENTIFIERS left abstract. Writing
`hLayer "base" "n" "i"` recovers the specified program exactly (`hLayer_owner`); keeping the names
as parameters is what lets §6 state the capture defect as a THEOREM rather than a remark. -/

/-- A parametric layer of Hadamards: `for iv in 0 ..< nv do H (bv + iv)`. -/
def hLayer (bv nv iv : String) : Circ :=
  .forRange iv (.lit 0) (.var nv) (Circ.H (.add (.var bv) (.var iv)))

/-- The gadget at the owner-specified identifiers. -/
theorem hLayer_owner :
    hLayer "base" "n" "i"
      = Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.add (.var "base") (.var "i"))) := rfl

/-! ### Environment lookup — the two facts the binder discipline needs -/

/-- A `cons` under a DIFFERENT name is transparent. -/
theorem eval_var_cons_ne {v w : String} (h : (v == w) = false) (m : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var w).eval ((v, m) :: env) aenv = (GExpr.var w).eval env aenv := by
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?, h]

/-- A `cons` under the SAME name shadows whatever was there. -/
theorem eval_var_cons_self (v : String) (m : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var v).eval ((v, m) :: env) aenv = m := by
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?]

/-- **AN UNBOUND PARAMETER EVALUATES TO `0`.** `GExpr.eval` ends its `var` arm in `.getD 0`
    (`GateLang.lean:57`), so a name that is not in the environment is not an error — it is zero. -/
theorem eval_var_unbound (nv : String) (env : VarEnv) (aenv : ArrEnv)
    (h : env.find? (fun p => p.1 == nv) = none) :
    (GExpr.var nv).eval env aenv = 0 := by
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, h]

/-! ## §2. LAYER 1 — ELABORATION

Every statement in this section is an equation between `Circ`s. Nothing here knows what a qubit
is; `dim` does not appear, and could not. -/

/-- **THE LAYER-1 THEOREM.** Elaborating `hLayer` gives the ACCUMULATE composition
    `((skip ⨾ H base) ⨾ H (base+1)) ⨾ … ⨾ H (base + n - 1)`, where `base` and `n` are whatever the
    ambient environment says. Proved at an ABSTRACT `env`, ABSTRACT `aenv`, ABSTRACT `genv`,
    ABSTRACT fuel and ABSTRACT identifiers — nothing is instantiated, no loop is unrolled at a
    number. It is `Elab.elab_forRange` (the core loop rule) composed with `Elab.elab_H`.

    The hypothesis `iv ≠ bv` is not decoration: see `elab_hLayer_capture`. -/
theorem elab_hLayer (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) :
    elabAt genv aenv (f + 2) env (hLayer bv nv iv)
      = unrollAsc (fun k => Circ.H (.lit ((GExpr.var bv).eval env aenv + k)))
          ((GExpr.var nv).eval env aenv) := by
  rw [hLayer, elab_forRange]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero]
  congr 1
  funext k
  rw [elab_H]
  congr 2
  show (GExpr.add (.var bv) (.var iv)).eval ((iv, 0 + k) :: env) aenv = _
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?, hne]

/-- **ZERO TRIP, LAYER 1.** Width `0` elaborates to `skip` — not to a failure, not to an `Option`.
    Stated at an abstract environment via the hypothesis, so it is not a toy instance. -/
theorem elab_hLayer_zero_trip (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false)
    (h0 : (GExpr.var nv).eval env aenv = 0) :
    elabAt genv aenv (f + 2) env (hLayer bv nv iv) = Circ.skip := by
  rw [elab_hLayer genv aenv f env bv nv iv hne, h0, unrollAsc_zero]

/-- **THE PEEL RULE, LAYER 1.** One more wire appends exactly one more `H` at the END, and the
    rest of the elaboration is untouched. ABSTRACT `n`; this is the induction step every
    "for all widths" argument over this gadget uses. -/
theorem elab_hLayer_peel (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env env' : VarEnv)
    (bv nv iv : String) (hne : (iv == bv) = false) (base n : Nat)
    (hb  : (GExpr.var bv).eval env  aenv = base) (hn  : (GExpr.var nv).eval env  aenv = n)
    (hb' : (GExpr.var bv).eval env' aenv = base) (hn' : (GExpr.var nv).eval env' aenv = n + 1) :
    elabAt genv aenv (f + 2) env' (hLayer bv nv iv)
      = (elabAt genv aenv (f + 2) env (hLayer bv nv iv) ⨾ Circ.H (.lit (base + n))) := by
  rw [elab_hLayer genv aenv f env bv nv iv hne, elab_hLayer genv aenv f env' bv nv iv hne,
    hb, hn, hb', hn', unrollAsc_succ]

/-! ## §3. THE SHIPPED LOWERING — `Circ` to the repo's `BaseCom`

Still structure: these are `Option (BaseCom dim)` equations. `Circ.toBaseCom` is the repo's own
lowering (`GateLangLower.lean:64`); this file does not define a second one. -/

/-- The `BaseCom` a band of Hadamards lowers to. A `Nat → BaseCom dim`: it never sees a `Circ`. -/
noncomputable def hBandCom (dim base : Nat) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (hBandCom dim base k) (Com.embedU (BaseUCom.H (base + k)))

/-- **THE LOWERING BRIDGE.** The elaborated band lowers, at an ARBITRARY `off`, to `hBandCom` at
    the shifted base. Note the `off` accumulator: elaboration did NOT push offsets into the leaves
    (`Elab.elab_embed_is_not_flattened`), so the shift happens here, in Layer 2's entry point.
    ABSTRACT `n`, ABSTRACT `off`, ABSTRACT `dim`. -/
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

/-! ## §4. LAYER 2 — THE STATE

Ordinary quantum linear algebra on the target. NOTHING in this section mentions `Circ`, `elabAt`,
`GExpr` or an environment: delete §1-§3 and §4 still compiles. -/

/-- The wire assignment that writes the `n` bits of `x` onto the band `[base, base+n)` and leaves
    every other wire at `false`.

    ⚠ `x` is an INDEX, not "the integer stored in the band": bit `i` of `x` lands on wire
    `base + i`, and `f_to_vec` reads wire `0` as the most significant, so the correspondence is
    bit-reversed inside the band. That is irrelevant to the claim below, because
    `bandAssign_inj` shows `x ↦ bandAssign base n x` is INJECTIVE on `x < 2^n`, and
    `f_to_vec_bandAssign_inj` upgrades that to injectivity into BASIS STATES: the sum really does
    range over all `2^n` distinct band configurations, once each. -/
def bandAssign (base n x : Nat) : Nat → Bool :=
  fun j => if base ≤ j ∧ j < base + n then Nat.testBit x (j - base) else false

/-- **ANTI-COLLAPSE.** Distinct indices give distinct wire assignments, so the `2^n`-term sum below
    is a sum over `2^n` DISTINCT band configurations and cannot secretly be a shorter sum. -/
theorem bandAssign_inj (base n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : bandAssign base n x = bandAssign base n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hc := congrFun h (base + i)
    simp only [bandAssign] at hc
    rw [if_pos (by omega), if_pos (by omega), show base + i - base = i by omega] at hc
    exact hc
  · rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ### The summands are distinct BASIS STATES, not merely distinct assignments

`bandAssign_inj` says the wire ASSIGNMENTS differ. That is not yet enough: `f_to_vec` reads only
wires `[0, dim)`, so two different assignments could still name the same basis vector if they
differed only outside the register. The three lemmas below close that gap, so "uniform
superposition over `2^n` states" is a claim about `2^n` DISTINCT computational basis states. -/

/-- `funbool_to_nat n` is injective on the wires it reads. (The converse of Core's
    `funbool_to_nat_congr`, which the repo has but the injective direction of which it does not.) -/
theorem funbool_to_nat_inj_lt : ∀ (n : Nat) (f g : Nat → Bool),
    funbool_to_nat n f = funbool_to_nat n g → ∀ i, i < n → f i = g i := by
  intro n
  induction n with
  | zero => intro f g _ i hi; omega
  | succ k ih =>
      intro f g h i hi
      rw [funbool_to_nat_succ, funbool_to_nat_succ] at h
      have hfk : f k = g k := by
        cases hf : f k <;> cases hg : g k <;> rw [hf, hg] at h <;>
          simp only [if_true, if_false, Bool.false_eq_true] at h <;> first | rfl | (exfalso; omega)
      have hrest : funbool_to_nat k f = funbool_to_nat k g := by
        rw [hfk] at h; omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
      · exact ih f g hrest i hi'
      · subst hi'; exact hfk

/-- Distinct indices below the dimension name distinct basis vectors. -/
theorem basis_vector_inj (n j k : Nat) (hj : j < n) (h : basis_vector n j = basis_vector n k) :
    j = k := by
  by_contra hne
  have hc := congrFun (congrFun h ⟨j, hj⟩) 0
  rw [basis_vector_apply, basis_vector_apply, if_pos rfl, if_neg hne] at hc
  exact one_ne_zero hc

/-- **THE SUM IS OVER `2^n` DISTINCT BASIS STATES.** Together with the `2^(-n/2)` coefficient this
    is what makes `uniformBand` deserve the name: `2^n` states, each with equal weight. Needs
    `base + n ≤ dim` — the same load-bearing hypothesis as everywhere else. -/
theorem f_to_vec_bandAssign_inj (dim base n x y : Nat) (hfit : base + n ≤ dim)
    (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : f_to_vec dim (bandAssign base n x) = f_to_vec dim (bandAssign base n y)) : x = y := by
  have hnat : funbool_to_nat dim (bandAssign base n x)
            = funbool_to_nat dim (bandAssign base n y) := by
    unfold f_to_vec at h
    exact basis_vector_inj (2 ^ dim) _ _ (funbool_to_nat_lt dim _) h
  have hbits := funbool_to_nat_inj_lt dim _ _ hnat
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hc := hbits (base + i) (by omega)
    simp only [bandAssign] at hc
    rw [if_pos (by omega), if_pos (by omega), show base + i - base = i by omega] at hc
    exact hc
  · rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem bandAssign_zero (base x : Nat) : bandAssign base 0 x = (fun _ => false) := by
  funext j; simp only [bandAssign]; rw [if_neg]; omega

/-- The wire just above the band is untouched — this is what makes the Hadamard sign `+1`. -/
theorem bandAssign_at_top (base n x : Nat) : bandAssign base n x (base + n) = false := by
  simp only [bandAssign]; rw [if_neg]; omega

theorem bandAssign_snoc_false (base n x : Nat) (hx : x < 2 ^ n) :
    update (bandAssign base n x) (base + n) false = bandAssign base (n + 1) x := by
  funext j
  by_cases hj : j = base + n
  · subst hj
    rw [update_eq]
    simp only [bandAssign]
    rw [if_pos (by omega), show base + n - base = n by omega]
    exact (Nat.testBit_lt_two_pow hx).symm
  · rw [update_neq _ _ _ _ hj]
    simp only [bandAssign]
    by_cases hb : base ≤ j ∧ j < base + n
    · rw [if_pos hb, if_pos (by omega)]
    · rw [if_neg hb, if_neg (by omega)]

theorem bandAssign_snoc_true (base n x : Nat) (hx : x < 2 ^ n) :
    update (bandAssign base n x) (base + n) true = bandAssign base (n + 1) (2 ^ n + x) := by
  funext j
  by_cases hj : j = base + n
  · subst hj
    rw [update_eq]
    simp only [bandAssign]
    rw [if_pos (by omega), show base + n - base = n by omega,
      Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
    rfl
  · rw [update_neq _ _ _ _ hj]
    simp only [bandAssign]
    by_cases hb : base ≤ j ∧ j < base + n
    · rw [if_pos hb, if_pos (by omega),
        Nat.testBit_two_pow_add_gt (by omega : j - base < n)]
    · rw [if_neg hb, if_neg (by omega)]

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

theorem uc_eval_H_eq_pad (dim q : Nat) :
    uc_eval (BaseUCom.H q : BaseUCom dim) = pad_u dim q hMatrix :=
  Ex1W.uc_eval_H_eq_padW dim q

/-- **REUSE LINK.** `bandMat` is the repo's existing `npar` column, not a fork of it. -/
theorem bandMat_eq_npar (dim base : Nat) (hd : 0 < dim) :
    ∀ n, bandMat dim base n
        = uc_eval (BaseUCom.npar n (fun k => BaseUCom.H (base + k)) : BaseUCom dim) := by
  intro n
  induction n with
  | zero =>
      show (1 : Square dim) = uc_eval (BaseUCom.SKIP : BaseUCom dim)
      exact (BaseUCom.uc_eval_npar_H_zero_eq_one hd).symm
  | succ n ih =>
      rw [bandMat_succ, ih, BaseUCom.uc_eval_npar_succ, uc_eval_H_eq_pad]

/-- At `base = 0` the band IS the repo's `npar_H`. -/
theorem bandMat_zero_base_eq_npar_H (dim : Nat) (hd : 0 < dim) (n : Nat) :
    bandMat dim 0 n = uc_eval (BaseUCom.npar_H n : BaseUCom dim) := by
  rw [bandMat_eq_npar dim 0 hd n]
  congr 1
  show BaseUCom.npar n (fun k => BaseUCom.H (0 + k)) = BaseUCom.npar n (fun k => BaseUCom.H k)
  congr 1
  funext k
  rw [Nat.zero_add]

/-- **THE SIDE CONDITION IS NOT DECORATION — NEGATIVE CONTROL, PARAMETRIC IN `n`.** If the band
    starts at or past the register width, the circuit's matrix is literally `0`, because
    `pad_u` returns `0` out of range (`pad_u_ill_typed`). So `base + n ≤ dim` in the theorems below
    is load-bearing, and dropping it makes them FALSE, not vacuous. `Circ` cannot express this
    hypothesis at all — see defect D3 in §6. -/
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

/-- **ZERO TRIP, LAYER 2.** A zero-width band's "uniform superposition" is |0…0⟩ itself: the
    normalisation is `2^0 = 1` and the sum has exactly one term. Not vacuous, and true. -/
theorem uniformBand_zero (dim base : Nat) : uniformBand dim base 0 = zeroKet dim := by
  simp only [uniformBand, zeroKet, pow_zero, Real.sqrt_one, Finset.sum_range_one, bandAssign_zero]
  norm_num

/-! ### Normalisation -/

-- ★ the three normalisation lemmas moved to `Ex1W` §4 and are `export`ed above.

/-! ### §4a THE CONTIGUOUS BAND IS THE FAMILY AT `wire i = base + i`

★★ **THE INDUCTIONS BELOW USED TO LIVE HERE, ONCE PER SHAPE.**  `Ex1_HBandWires` proves them for an
arbitrary DISTINCT-wire family; the three bridges identify this file's contiguous objects with that
family's, and the two headline theorems become quotations.  `70_Gidney2025.prog` lays its registers
out at STRIDE THREE, so a `base + i` rail could never have reached its `scatterBand`. -/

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
        rw [if_pos (by omega), show base + k - base = k from by omega]
      · rw [update_neq _ _ _ _ hj]
        simp only [bandAssign]
        by_cases hb : base ≤ j ∧ j < base + k
        · rw [if_pos (by omega), if_pos hb]
        · rw [if_neg (by omega), if_neg hb]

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

/-! ### THE LAYER-2 FACT -/

/-- **H^⊗n ON |0…0⟩ IS THE UNIFORM SUPERPOSITION OVER THE BAND.** ABSTRACT `dim`, ABSTRACT `base`,
    ABSTRACT `n`. Induction on `n`, peeling the TOP wire of the band — which is the end the
    ACCUMULATE (`forRange`) shape peels; see defect D4 in §6.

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

/-! ### ★★★★★★ THE BAND ON AN ARBITRARY BACKGROUND

⚠ A real program's Hadamard layer does not act on `|0…0⟩`: `50_Shor.prog`'s `nparH(m, 0)` runs on
a register whose DATA band already holds `rev(bits,1)`.  These two are `Ex1W`'s
`bandMatW_on_band_zero` at the contiguous family — the layer only needs the wires IT opens to be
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

/-- A pure state stays pure under conjugation. -/
theorem conj_pure (dim : Nat) (M : Square dim) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    M * (v * v.conjTranspose) * M.conjTranspose = (M * v) * (M * v).conjTranspose := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **THE LAYER-2 STATEMENT ABOUT THE LOWERED OBJECT.** -/
theorem hBandCom_makes_uniform (dim base n : Nat) (hfit : base + n ≤ dim) :
    c_eval (hBandCom dim base n) (zeroKet dim * (zeroKet dim).conjTranspose)
      = uniformBand dim base n * (uniformBand dim base n).conjTranspose := by
  rw [c_eval_hBandCom dim base n, conj_pure, bandMat_on_zeros_norm dim base n hfit]

/-- ★★★★★★★ **THE LOWERED LAYER, ON AN ARBITRARY BACKGROUND.**  This is the `nparH` prefix of a
    program whose other bands are already loaded — the shape `50_Shor.prog` actually presents. -/
theorem hBandCom_makes_uniform_over (dim base : Nat) (bg : Nat → Bool) (n : Nat)
    (hfit : base + n ≤ dim) (hbg : ∀ i, i < n → bg (base + i) = false) :
    c_eval (hBandCom dim base n) (f_to_vec dim bg * (f_to_vec dim bg).conjTranspose)
      = (((Real.sqrt 2 / 2 : ℂ)) ^ n •
            ∑ x ∈ Finset.range (2 ^ n),
              f_to_vec dim (Ex1W.bandOverW bg (fun i => base + i) n x))
        * (((Real.sqrt 2 / 2 : ℂ)) ^ n •
            ∑ y ∈ Finset.range (2 ^ n),
              f_to_vec dim (Ex1W.bandOverW bg (fun i => base + i) n y)).conjTranspose := by
  rw [c_eval_hBandCom dim base n, conj_pure, bandMat_on_band_zero dim base bg n hfit hbg]

/-! ## §5. THE GADGET THEOREM — the composition

Layer 1 (§2) says which circuit the parametric term denotes. Layer 3 (§3) sends it through the
shipped lowering. Layer 2 (§4) says what that circuit does to |0…0⟩. Here they meet — and NOWHERE
ELSE in this file do a `Circ` and a state appear in the same statement. -/

/-- **EXERCISE 1, CLOSED.** For EVERY register width `dim`, EVERY band base, EVERY band width `n`
    with `base + n ≤ dim`, EVERY gadget environment, EVERY array environment, EVERY fuel `≥ 2` and
    EVERY choice of the three identifiers with the binder distinct from the base parameter:

      (1) the gadget elaborates and lowers to the `n`-gate Hadamard band at `base`, and
      (2) that band takes |0…0⟩⟨0…0| to |ψ⟩⟨ψ| with `ψ = 2^(-n/2) Σ_x |x⟩` over the band —
          `2^n` DISTINCT basis states, each with equal weight (`f_to_vec_bandAssign_inj`).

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

/-- The same theorem at the owner's identifiers. A one-line SPECIALISATION of the parametric
    theorem — not a second proof, and not a `decide`/`rfl` on an instantiated program. -/
theorem hLayer_uniform_superposition_owner
    (genv : GadgetEnv) (aenv : ArrEnv) (f dim : Nat) (env : VarEnv) (base n : Nat)
    (hb : (GExpr.var "base").eval env aenv = base) (hn : (GExpr.var "n").eval env aenv = n)
    (hfit : base + n ≤ dim) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 2) env (hLayer "base" "n" "i")) env 0
        = some (hBandCom dim base n)
      ∧ c_eval (hBandCom dim base n) (zeroKet dim * (zeroKet dim).conjTranspose)
        = uniformBand dim base n * (uniformBand dim base n).conjTranspose :=
  hLayer_uniform_superposition genv aenv f dim env "base" "n" "i" rfl base n hb hn hfit

/-- **ZERO TRIP, END TO END.** At `n = 0` the gadget lowers to `Com.cskip` and the claimed output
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
  rw [c_eval_hBandCom dim base 0, conj_pure, bandMat_zero, Matrix.one_mul]

/-! ## §6. THE DEFECT REGISTER — what this exercise EXPOSED

Each entry names the theorem in this file that witnesses it, or says explicitly that it is a
reading of the source rather than a proof.

* **D1 — A MISSPELLED WIDTH PARAMETER SILENTLY GIVES THE EMPTY CIRCUIT.**
  `GExpr.eval`'s `var` arm ends in `.getD 0`, so an unbound name is `0`, not an error. A loop whose
  upper bound is an unbound name therefore makes ZERO trips and elaborates to `Circ.skip` —
  a fully "successful" elaboration of nothing. Witnessed by `elab_hLayer_unbound_width` below.
  Combined with the fact that `hi - lo` is TRUNCATED `Nat` subtraction, a backwards range
  (`lo > hi`) is equally invisible. This is the vacuity hazard the zero-trip warning is about, and
  it is a LANGUAGE defect: the environment lookup cannot fail.

* **D2 — THE LOOP BINDER CAPTURES A PARAMETER OF THE SAME NAME, SILENTLY.**
  `instantiate` conses `(v, lo + k)` onto the environment before elaborating the body
  (`GateLang.lean:1222`), so if the binder name equals a parameter name, the parameter is
  SHADOWED and the gadget quietly means something else. Witnessed by `elab_hLayer_capture`:
  `hLayer bv nv bv` elaborates to `H (k + k)` — the base parameter has been replaced by the loop
  index, and nothing anywhere reports it. `elab_hLayer`'s `iv ≠ bv` hypothesis is exactly this
  hazard made explicit; the language provides no such check.

* **D3 — THE WIRE-RANGE SIDE CONDITION CANNOT BE STATED IN `Circ` AT ALL.**
  Nothing in `Circ` carries a register width, so `base + n ≤ dim` is unstatable at Layer 1 and has
  to be carried as an external hypothesis into every Layer-2 theorem. It is load-bearing:
  `bandMat_out_of_range` proves the circuit's matrix is literally `0` when the band starts past
  the register, so a gadget theorem that forgot the hypothesis would be FALSE. `pad_u`'s
  out-of-range convention (return `0`) means the failure is silent at the matrix level too.

* **D4 — TWO LOOP CONSTRUCTORS THAT ARE "IDENTICAL IN ACTION" FORCE TWO DIFFERENT PROOFS.**
  `GateLang.lean:180-181` documents `forRange` and `forRangeH` as identical in action, and at
  Layer 2 they are. At Layer 1 they are NOT (`Elab.unrollAsc_ne_unrollHead`), so no theorem in
  this file transfers to the `forRangeH` spelling of the same gadget. Worse, the shapes dictate
  the Layer-2 combinatorics: `unrollAsc` peels the LAST cell, which forced the induction in
  `bandMat_on_zeros` to peel the TOP wire of the band and therefore to use the `2^n + x` bit
  split (`Nat.testBit_two_pow_add_eq`). The `forRangeH` version would peel the BOTTOM wire and
  need a different bit split. A purely presentational choice at Layer 1 propagates into the
  arithmetic of the Layer-2 proof.

* **D5 — THE LANGUAGE'S EMPTY LOOP AND THE CORE LIBRARY'S EMPTY COLUMN DISAGREE.**
  `Circ.skip` lowers to `Com.cskip`, whose `c_eval` is the identity superoperator for every `dim`.
  Core's `npar 0 = SKIP = UCom.app1 U_I 0`, whose matrix is `pad_u dim 0 σi` — the identity only
  when `0 < dim`, and the ZERO matrix at `dim = 0`. So the reuse link `bandMat_eq_npar` needs a
  `0 < dim` hypothesis that the language-side statement does not, and `bandMat` had to be defined
  recursively (base case `1`) rather than as `uc_eval (npar …)` to keep the zero-trip case
  unconditional. A degenerate corner, but it is exactly the corner the zero-trip audit lives in.

* **D6 — THE SHIPPED LOWERING HAS NO UNITARY-FRAGMENT TARGET.**
  This gadget is purely unitary, but `Circ.toBaseCom` emits `Com.useq` of `Com.embedU`, i.e. a
  `BaseCom`, so the only semantics reachable from the shipped path is the DENSITY semantics
  `c_eval`. A `uc_eval` statement about the band is not directly reachable: `c_eval_hBandCom` had
  to re-derive the conjugation `M ρ M†` by hand, and the pure-state form needed `conj_pure`.
  Core does have a two-at-a-time fusion (`DensitySem.lean:171`), but no `n`-ary one, so a
  unitary gadget of `n` gates cannot be handed to the unitary layer without a bespoke induction.
  Consequence for the layer discipline: Layer 2 for ANY unitary gadget is forced through density
  matrices, or through a hand-written second lowering — which is how seventeen semantics happen.

* **D7 — ELABORATION DOES NOT FLATTEN `embed`, SO THE LOWERING'S `off` IS LOAD-BEARING.**
  Already recorded in `Lang/Elab.lean` (`elab_embed_is_not_flattened`); this file shows the
  downstream cost. `toBaseCom_unrollAsc_H` has to be stated at an ARBITRARY `off` and lands on
  `hBandCom dim (off + b) n`, so the "ground" circuit's wire numbers are not the wires it acts on.
  The `Nat.zero_add` at the end of `hLayer_lowers` is that seam.

* **D8 — THE REUSABLE LAYER-2 FACT IS TRAPPED BEHIND THE SHOR COLUMN.**
  `npar_H_kron_zeros_pure_eq_uniform_sum` (QPE/PhaseKickback) is exactly "H^⊗n on |0…0⟩ = uniform
  superposition", but its module transitively imports `FormalRV.Shor.MainAlgorithm`, so a clean
  language-layer file cannot use it; and it is stated in `kron` coordinates at `base = 0` only, so
  it could not express an arbitrary band inside a wider register in any case. The genuinely
  reusable piece turned out to be the SINGLE-WIRE fact `f_to_vec_H_proved`, which is in `Core`.
  This is a packaging defect, not a mathematical one — but it is why this file contains an
  induction that the repo had, in a weaker form, already done.

* **D9 — FUEL IS INVISIBLE AT THE CALL SITE.** `elab_hLayer` needs `f + 2` and would silently
  return the UN-elaborated `forRange` term at fuel `0` or `1` (`Elab.elab_fuel_zero`), with no
  error. The `+ 2` here is `Elab.depth (hLayer …)`; there is no way to ask the language for it at
  a call site, and `Elab.elab_saturates` shows a `depth` bound exists only for the call-free
  fragment. -/

/-- **D1, WITNESSED.** An unbound width parameter elaborates the whole gadget to `skip`. -/
theorem elab_hLayer_unbound_width (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv iv : String) (h : env.find? (fun p => p.1 == nv) = none) :
    elabAt genv aenv (f + 2) env (hLayer bv nv iv) = Circ.skip := by
  rw [hLayer, elab_forRange]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, h, Option.map_none, Option.getD_none, Nat.sub_zero]
  rfl

/-- **D2, WITNESSED — BINDER CAPTURE.** Give the loop binder the same name as the base parameter
    and the base parameter DISAPPEARS: the gadget elaborates to `H (k + k)` at trip `k`, i.e. the
    band base has been silently replaced by the loop index. Stated at an ABSTRACT `bv`, an
    ABSTRACT environment and an ABSTRACT trip count — this is not a toy instance, it is what the
    language does for every parameter whose name a binder happens to reuse. -/
theorem elab_hLayer_capture (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (bv nv : String) :
    elabAt genv aenv (f + 2) env (hLayer bv nv bv)
      = unrollAsc (fun k => Circ.H (.lit (k + k))) ((GExpr.var nv).eval env aenv) := by
  rw [hLayer, elab_forRange]
  simp only [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, Nat.sub_zero]
  congr 1
  funext k
  rw [elab_H]
  congr 2
  show (GExpr.add (.var bv) (.var bv)).eval ((bv, 0 + k) :: env) aenv = _
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?]

end FormalRV.QParam.Ex1

/-! ## §7. Verifier gate -/

#verify_clean FormalRV.QParam.Ex1.hLayer_owner
#verify_clean FormalRV.QParam.Ex1.eval_var_cons_ne
#verify_clean FormalRV.QParam.Ex1.eval_var_cons_self
#verify_clean FormalRV.QParam.Ex1.eval_var_unbound
#verify_clean FormalRV.QParam.Ex1.elab_hLayer
#verify_clean FormalRV.QParam.Ex1.elab_hLayer_zero_trip
#verify_clean FormalRV.QParam.Ex1.elab_hLayer_peel
#verify_clean FormalRV.QParam.Ex1.elab_hLayer_unbound_width
#verify_clean FormalRV.QParam.Ex1.elab_hLayer_capture
#verify_clean FormalRV.QParam.Ex1.toBaseCom_unrollAsc_H
#verify_clean FormalRV.QParam.Ex1.hLayer_lowers
#verify_clean FormalRV.QParam.Ex1.bandAssign_inj
#verify_clean FormalRV.QParam.Ex1.funbool_to_nat_inj_lt
#verify_clean FormalRV.QParam.Ex1.basis_vector_inj
#verify_clean FormalRV.QParam.Ex1.f_to_vec_bandAssign_inj
#verify_clean FormalRV.QParam.Ex1.bandAssign_zero
#verify_clean FormalRV.QParam.Ex1.bandAssign_at_top
#verify_clean FormalRV.QParam.Ex1.bandAssign_snoc_false
#verify_clean FormalRV.QParam.Ex1.bandAssign_snoc_true
#verify_clean FormalRV.QParam.Ex1.bandMat_zero
#verify_clean FormalRV.QParam.Ex1.bandMat_succ
#verify_clean FormalRV.QParam.Ex1.uc_eval_H_eq_pad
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
#verify_clean FormalRV.QParam.Ex1.conj_pure
#verify_clean FormalRV.QParam.Ex1.hBandCom_makes_uniform
#verify_clean FormalRV.QParam.Ex1.hLayer_uniform_superposition
#verify_clean FormalRV.QParam.Ex1.hLayer_uniform_superposition_owner
#verify_clean FormalRV.QParam.Ex1.hLayer_zero_trip
