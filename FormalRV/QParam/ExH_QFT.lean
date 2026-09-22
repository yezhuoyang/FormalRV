/-
  FormalRV.QParam.ExH_QFT — **EXERCISE H1 of `FormalRV/QParam/SPECS.md`: `QFT_n` / `IQFT_n`.**

  ## What is proved, and against which spec

  `SPECS.md` §H1 fixes the contract in advance:

      W.  band fits; n ≥ 1.
      S.  QFT_n : |x⟩ ↦ 2^(−n/2) Σ_{y<2^n} e^(2πi·xy/2^n)|y⟩;  IQFT_n ∘ QFT_n = id.
          ⚠ STATE THE BIT REVERSAL EXPLICITLY — `Circ` has no swap constructor, so the gadget
          realises the transform *up to bit reversal*; a spec omitting it is FALSE.
      A.  none borrowed.
      R.  count: n H + n(n−1)/2 controlled phase rotations | depth: O(n) under the standard
          schedule | space: n, no reuse.
      N.  moves: |0…0⟩ ↦ uniform | false at: omitting bit reversal, refutable at n = 2.

  Everything below is on the canonical path and nothing else:

      Circ  --elabAt (= Circ.instantiate)-->  Circ  --Circ.toBaseCom-->  BaseCom
            --comUnitary-->  BaseUCom  --uc_eval-->  matrix

  the first three arrows being exactly `FormalRV.QParam.circUnitary?` (`Lang/Unitary.lean`). No
  legacy rail (`denote`, `applyNat`, `dSem`, `runAt`, `toEGate`, `toGate`, `toBaseCom!`, `nd_eval`,
  `flatC`, `denoteU`) appears in any proof; `uc_eval` is the TARGET's own semantics, which `NORM.md`
  §1 names as the endpoint of the one path.

  ## THE THREE HEADLINE RESULTS

  1. **C-spec (§5).** `qft_S_entry`: for every width `n ≥ 1`, every basis input `f` and every
     output index `y`,

         (uc_eval U_n * f_to_vec n f) y 0 = (1/√2ⁿ) · exp(−2πi · x' · y / 2ⁿ),
         where  x' = funbool_to_nat n (bitRev n f)   is the BIT-REVERSED input index

     with `U_n` the unitary the canonical path extracts from the gadget. The bit reversal is
     `bitRev`, defined here and *in the statement*: it is not hidden in a helper.

  2. **THE SPEC'S OWN FALSIFYING CONFIGURATION (§8), PROVED.** `qft_N_bitRev_required`: at `n = 2`
     the same gadget does NOT satisfy the bit-reversal-free reading of `S`. So `S` without the
     bit-reversal clause is not merely unproved here — it is FALSE, exactly as `SPECS.md` says.

  3. **R-spec, and a SPEC DEFECT (§7, §9).** The count is proved as a closed form. The DEPTH clause of
     `R` is **refuted**: `qft_R_depth_eq_gateCount` proves the gadget's ASAP depth equals its gate
     count `n(n+1)/2` — the standard schedule extracts NO parallelism at all, because consecutive
     operations always share a wire. `depth: O(n)` is true only for a *reordered* schedule, which
     is a different circuit ORDER from the one the R-count is stated about.

  ## WHAT IS **NOT** PROVED, STATED PLAINLY (see §8)

  * `IQFT_n ∘ QFT_n = id`, the second half of `S`, is **not provable for two `Circ` gadgets**: the
    language's only rotation is `Rz q k` with the fixed NEGATIVE angle `−π/2^k` (`GateLang.lean:150`,
    `GateLangLower.lean:75`), and `Circ.reverse` is the IDENTITY on `Rz` (`GateLang.lean:854`) —
    `Circ.reverseOk` correctly refuses `Rz` (`:593`), so `.inv` cannot conjugate a phase. §10
    records this as a PATH GAP, proves the two syntactic obstructions
    (`inv_does_not_conjugate_Rz`, `rz_angle_neg`) and supplies the ARITHMETIC half of the merge
    that would close it (`rz_chain_angle_sum`). What is still missing is a target-side `2π`
    periodicity lemma for `uc_eval (Rz …)`, which exists nowhere in the tree.
  * The C-spec is proved at `dim = n`, `off = 0` (the band IS the register). The elaboration and
    the lowering are proved at an ARBITRARY `off` (`toBaseCom_downFrom`), so only the Layer-2 step
    is pinned: transporting `iqft_correct` to a band inside a larger register needs the framework's
    `pad_u` theory, which this exercise does not develop. That is PATH GAP 2, recorded in §10.
  * `SPECS.md` §H1's `R` says `depth: O(n)`. §9 REFUTES it. The spec is wrong, not the proof.
-/
import FormalRV.Core.FoldMax
import FormalRV.QParam.Unitary
import FormalRV.QFT.IQFTCorrectness
import FormalRV.QFT.ControlledRzCommute
import FormalRV.Shor.Program.Layering
import FormalRV.Shor.Program.WiresFootprint
import FormalRV.Verifier.ProofGate

-- Same hygiene as `Lang/Elab.lean`: an auto-bound implicit in a THEOREM STATEMENT is a vacuity
-- hazard (a mistyped identifier silently becomes a fresh universal variable).
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam.ExH

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment (measFreeB flattenU)
open FormalRV.QParam
open Matrix

-- ⚠ `open FormalRV.SQIRPort` is DELIBERATELY not used: that namespace has its own `uc_eval` and
-- its own `BaseUCom`, and opening it alongside `FormalRV.Framework` makes both names ambiguous —
-- the exact "two rails, one name" hazard `NORM.md` §4 is about. Every SQIRPort object below is
-- named in full, so which `uc_eval` a statement is about is never in doubt.
open FormalRV.SQIRPort (IQFT_matrix IQFT applySwapsFrom applySwapsFrom_apply_region
  real_QFTinv_layer real_QFTinv_layer_acts inverse_qft_phase_ladder
  bit_reversal_swaps_acts_on_f_to_vec countdown_zero countdown_succ iqft_correct
  IQFT_matrix_mul_basis_apply)

/-! ## §1. THE GADGET — syntax only

The textbook inverse-QFT phase ladder, written once, parametrically, in `Circ`:

    for t = n-1 down to 0:
      for j = t+1 .. n-1:  cphase j t (j - t)      -- controlled phase −π/2^(j−t)
      H t

⚠ **THE BIT REVERSAL IS ABSENT AND CANNOT BE PRESENT.** `Circ`'s eighteen constructors
(`GateLang.lean:142`) contain no SWAP, and a swap is not derivable: `CX a b ⨾ CX b a ⨾ CX a b`
would do it, but the ladder's register is in superposition and the exercise's point is that the
gadget realises the transform *up to* the permutation, which §5 states and §7 proves is not
optional. -/

/-- The IQFT phase-ladder gadget, at the three identifiers `nv` (width), `tv` (target binder),
    `jv` (control binder). Nothing is instantiated: `nv` is read from the ambient environment. -/
def iqftLadder (nv tv jv : String) : Circ :=
  .forRangeDown tv (.var nv)
    ((.forRange jv (.add (.var tv) (.lit 1)) (.var nv)
        (Circ.cphase (.var jv) (.var tv) (.sub (.var jv) (.var tv))))
      ⨾ Circ.H (.var tv))

/-- The gadget at the canonical identifiers, written out — so the object under test is visible. -/
theorem iqftLadder_unfold :
    iqftLadder "n" "t" "j"
      = Circ.forRangeDown "t" (.var "n")
          ((Circ.forRange "j" (.add (.var "t") (.lit 1)) (.var "n")
              (Circ.ctrl (.var "j") (Circ.Rz (.var "t") (.sub (.var "j") (.var "t")))))
            ⨾ Circ.H (.var "t")) := rfl

/-! ### Environment lookup — the two facts the binder discipline needs.

Restated locally (two lines each) rather than imported: `Lang/Ex1_ParallelH.lean` proves the same
two facts for its own gadget, and importing a whole exercise for them would couple two independent
exercises. These are lemmas about `GExpr.eval`, not a spec, so `SPEC_NORM` rule 4 does not apply. -/

/-- A `cons` under a DIFFERENT name is transparent. -/
private theorem eval_var_cons_ne {v w : String} (h : (v == w) = false) (m : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var w).eval ((v, m) :: env) aenv = (GExpr.var w).eval env aenv := by
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?, h]

/-- A `cons` under the SAME name shadows whatever was there. -/
private theorem eval_var_cons_self (v : String) (m : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var v).eval ((v, m) :: env) aenv = m := by
  simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?]

/-! ## §2. LAYER 1 — ELABORATION

Every statement in this section is an equation between `Circ`s. `dim` does not appear and could
not; no matrix, no state, no ket. -/

/-- One rung of the ladder for target `t`: the `k`-th control is `t+1+k`, at phase index `k+1`. -/
def rungCell (t k : Nat) : Circ := Circ.cphase (.lit (t + 1 + k)) (.lit t) (.lit (k + 1))

/-- One ladder: the rung chain for target `t`, then `H t`. `n` is the register width. -/
def ladderCell (n t : Nat) : Circ := unrollAsc (rungCell t) (n - (t + 1)) ⨾ Circ.H (.lit t)

/-- **THE LAYER-1 THEOREM.** Elaborating the gadget gives the DESCENDING composition of the
    ladders, each of which is the ACCUMULATE composition of its rungs. Proved at an ABSTRACT
    `env`, `aenv`, `genv`, ABSTRACT fuel and ABSTRACT identifiers, by the Layer-1 rules of
    `Lang/Elab.lean` (`elab_forRangeDown`, `elab_seq`, `elab_forRange`, `elab_ctrl`, `elab_Rz`,
    `elab_H`) — no loop is unrolled at a number and no `GExpr` is evaluated at a constant.

    The two binder hypotheses are load-bearing, not decoration: §7 refutes the theorem at
    `tv = nv`. -/
theorem elab_iqftLadder (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false) :
    elabAt genv aenv (f + 5) env (iqftLadder nv tv jv)
      = unrollDown (ladderCell ((GExpr.var nv).eval env aenv))
          ((GExpr.var nv).eval env aenv) := by
  rw [iqftLadder, elab_forRangeDown]
  congr 1
  funext t
  rw [elab_seq]
  have hn : (GExpr.var nv).eval ((tv, t) :: env) aenv = (GExpr.var nv).eval env aenv :=
    eval_var_cons_ne htn t env aenv
  have ht : (GExpr.var tv).eval ((tv, t) :: env) aenv = t := eval_var_cons_self tv t env aenv
  rw [ladderCell]
  congr 1
  · rw [elab_forRange]
    have hlo : (GExpr.add (GExpr.var tv) (GExpr.lit 1)).eval ((tv, t) :: env) aenv = t + 1 := by
      show (GExpr.var tv).eval ((tv, t) :: env) aenv + 1 = t + 1
      rw [ht]
    rw [hlo, hn]
    congr 1
    funext k
    simp only [rungCell, Circ.cphase]
    rw [elab_ctrl, elab_Rz]
    have hj : (GExpr.var jv).eval ((jv, t + 1 + k) :: (tv, t) :: env) aenv = t + 1 + k :=
      eval_var_cons_self jv (t + 1 + k) ((tv, t) :: env) aenv
    have ht' : (GExpr.var tv).eval ((jv, t + 1 + k) :: (tv, t) :: env) aenv = t :=
      (eval_var_cons_ne hjt (t + 1 + k) ((tv, t) :: env) aenv).trans ht
    have hd : (GExpr.sub (GExpr.var jv) (GExpr.var tv)).eval
        ((jv, t + 1 + k) :: (tv, t) :: env) aenv = k + 1 := by
      show (GExpr.var jv).eval ((jv, t + 1 + k) :: (tv, t) :: env) aenv
            - (GExpr.var tv).eval ((jv, t + 1 + k) :: (tv, t) :: env) aenv = k + 1
      rw [hj, ht']; omega
    rw [hj, ht', hd]
  · rw [elab_H, ht]

/-- **ZERO TRIP, LAYER 1.** Width `0` elaborates to `skip`. Stated at an abstract environment. -/
theorem elab_iqftLadder_zero (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (h0 : (GExpr.var nv).eval env aenv = 0) :
    elabAt genv aenv (f + 5) env (iqftLadder nv tv jv) = Circ.skip := by
  rw [elab_iqftLadder genv aenv f env nv tv jv htn hjt, h0, unrollDown_zero]

/-- ⚠★★★★ **THE `W` CONDITION IS LOAD-BEARING — AND ITS FAILURE IS SILENT.** Drop the binder
    condition `tv ≠ nv` and the gadget still elaborates, still lowers, still costs — but every rung
    has VANISHED: the inner loop's upper bound `nv` now reads the loop BINDER, so its trip count is
    `t − (t+1) = 0` at every target. The captured gadget is exactly `SPECS.md` §B1's Hadamard layer,
    and it satisfies §B1's uniform-superposition claim, so nothing downstream notices.

    ∀ n, ∀ env — this is not a witness at one width. -/
theorem elab_iqftLadder_capture (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv jv : String) (hjn : (jv == nv) = false) :
    elabAt genv aenv (f + 5) env (iqftLadder nv nv jv)
      = unrollDown (fun t => Circ.skip ⨾ Circ.H (.lit t)) ((GExpr.var nv).eval env aenv) := by
  rw [iqftLadder, elab_forRangeDown]
  congr 1
  funext t
  rw [elab_seq]
  have ht : (GExpr.var nv).eval ((nv, t) :: env) aenv = t := eval_var_cons_self nv t env aenv
  congr 1
  · rw [elab_forRange]
    have hlo : (GExpr.add (GExpr.var nv) (GExpr.lit 1)).eval ((nv, t) :: env) aenv = t + 1 := by
      show (GExpr.var nv).eval ((nv, t) :: env) aenv + 1 = t + 1
      rw [ht]
    rw [hlo, ht, show t - (t + 1) = 0 from by omega, unrollAsc_zero]
  · rw [elab_H, ht]

/-! ## §3. THE SHIPPED LOWERING — `Circ` to the repo's `BaseCom`

Still structure: `Option (BaseCom dim)` equations. `Circ.toBaseCom` (`GateLangLower.lean:64`) is
the repo's own single lowering; this file does not define a second one. The mirrors below are
`BaseCom`-valued functions of NUMBERS — they never see a `Circ`. -/

/-- The `BaseCom` a rung chain for target `t` lowers to, at base `base`. -/
noncomputable def rungCom (dim base t : Nat) : Nat → BaseCom dim
  | 0 => Com.cskip
  | m + 1 =>
      Com.useq (rungCom dim base t m)
        (Com.embedU (BaseUCom.controlled_Rz (base + (t + 1 + m)) (base + t)
          (-(Real.pi / (2 : ℝ) ^ (m + 1)))))

/-- The `BaseCom` one ladder lowers to. -/
noncomputable def ladderCom (dim base n t : Nat) : BaseCom dim :=
  Com.useq (rungCom dim base t (n - (t + 1))) (Com.embedU (BaseUCom.H (base + t)))

/-- The `BaseCom` the DESCENDING loop lowers to, from an explicit seed — the descending shape has
    no seed-independent peel rule (`Elab.unrollDown_succ`), so the seed must be carried. -/
noncomputable def downCom (dim base n : Nat) : BaseCom dim → Nat → BaseCom dim
  | seed, 0 => seed
  | seed, k + 1 => downCom dim base n (Com.useq seed (ladderCom dim base n k)) k

/-- **THE RUNG-CHAIN LOWERING.** ⚠ This is the arm that makes the exercise possible at all:
    `Circ.cphase = ctrl _ (Rz _ _)` hits `toBaseCom`'s dedicated controlled-phase arm
    (`GateLangLower.lean:96-118`), whose emitted term is DEFINITIONALLY
    `Framework.BaseUCom.controlled_Rz` — the very constant `FormalRV/QFT` proves the IQFT about.
    The general `.ctrl` arm would have returned `none` (it routes through `toGate?`, which has no
    `Rz`). ABSTRACT `m`, `off`, `dim`, `env`. -/
theorem toBaseCom_rungChain (aenv : ArrEnv) (dim t : Nat) (env : VarEnv) (off : Nat) :
    ∀ m, Circ.toBaseCom aenv dim (unrollAsc (rungCell t) m) env off
        = some (rungCom dim off t m) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [unrollAsc_succ]
      show (match Circ.toBaseCom aenv dim _ env off, Circ.toBaseCom aenv dim _ env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
      rw [ih]
      rfl

/-- **THE LADDER LOWERING.** -/
theorem toBaseCom_ladderCell (aenv : ArrEnv) (dim n t : Nat) (env : VarEnv) (off : Nat) :
    Circ.toBaseCom aenv dim (ladderCell n t) env off = some (ladderCom dim off n t) := by
  rw [ladderCell]
  show (match Circ.toBaseCom aenv dim _ env off, Circ.toBaseCom aenv dim _ env off with
        | some x, some y => some (Com.useq x y) | _, _ => none) = _
  rw [toBaseCom_rungChain aenv dim t env off (n - (t + 1))]
  rfl

/-- **THE DESCENDING-LOOP LOWERING**, seed-generalised. -/
theorem toBaseCom_downFrom (aenv : ArrEnv) (dim n : Nat) (env : VarEnv) (off : Nat) :
    ∀ (k : Nat) (seed : Circ) (S : BaseCom dim),
      Circ.toBaseCom aenv dim seed env off = some S →
      Circ.toBaseCom aenv dim (downFrom (ladderCell n) seed k) env off
        = some (downCom dim off n S k) := by
  intro k
  induction k with
  | zero => intro seed S h; exact h
  | succ k ih =>
      intro seed S h
      rw [downFrom_succ]
      refine ih (seed ⨾ ladderCell n k) (Com.useq S (ladderCom dim off n k)) ?_
      show (match Circ.toBaseCom aenv dim seed env off,
                  Circ.toBaseCom aenv dim (ladderCell n k) env off with
            | some x, some y => some (Com.useq x y) | _, _ => none) = _
      rw [h, toBaseCom_ladderCell aenv dim n k env off]

/-- **§2 ∘ §3 — THE GADGET, ELABORATED AND LOWERED.** Still no state anywhere. -/
theorem iqftLadder_lowers (genv : GadgetEnv) (aenv : ArrEnv) (f dim : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (off n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    Circ.toBaseCom aenv dim (elabAt genv aenv (f + 5) env (iqftLadder nv tv jv)) env off
      = some (downCom dim off n Com.cskip n) := by
  rw [elab_iqftLadder genv aenv f env nv tv jv htn hjt, hn, unrollDown]
  exact toBaseCom_downFrom aenv dim n env off n Circ.skip Com.cskip rfl

/-! ## §4. LAYER 2 — THE TARGET

Ordinary linear algebra on the repo's `BaseCom` / `BaseUCom` / matrices. **NOTHING in this section
mentions `Circ`, `elabAt`, `GExpr` or an environment**: delete §1-§3 and §4 still compiles. The
IQFT facts are the repo's own (`FormalRV/QFT`), reused, not re-derived. -/

/-- **THE BIT REVERSAL, EXPLICIT.** `bitRev n f` is the assignment `f` with the band `[0,n)`
    reversed: wire `i` reads what wire `n-1-i` read. This is the permutation `Circ` cannot express,
    and it appears in the STATEMENT of the C-spec, not in a helper. -/
def bitRev (n : Nat) (f : Nat → Bool) : Nat → Bool := fun i => if i < n then f (n - 1 - i) else f i

/-- `bitRev` IS the repo's swap-cascade permutation `applySwapsFrom n 0` — proved, not assumed, so
    the C-spec may be stated with the readable form while the proof uses the repo's. -/
theorem bitRev_eq_applySwapsFrom (n : Nat) (f : Nat → Bool) :
    bitRev n f = applySwapsFrom n 0 f := by
  funext i
  show (if i < n then f (n - 1 - i) else f i) = applySwapsFrom n 0 f i
  rw [applySwapsFrom_apply_region n (n - 2 * 0) 0 rfl f i]
  by_cases h : i < n
  · rw [if_pos h, if_pos (⟨Nat.zero_le i, by omega⟩ : 0 ≤ i ∧ i ≤ n - 1 - 0)]
  · rw [if_neg h]
    by_cases hc : 0 ≤ i ∧ i ≤ n - 1 - 0
    · rw [if_pos hc]; congr 1; omega
    · rw [if_neg hc]

/-- **THE BIT REVERSAL IS AN INVOLUTION** — so the C-spec may be read in either direction. -/
theorem bitRev_bitRev (n : Nat) (f : Nat → Bool) : bitRev n (bitRev n f) = f := by
  funext i
  show (if i < n then (bitRev n f) (n - 1 - i) else (bitRev n f) i) = f i
  by_cases h : i < n
  · rw [if_pos h]
    show (if n - 1 - i < n then f (n - 1 - (n - 1 - i)) else f (n - 1 - i)) = f i
    rw [if_pos (by omega : n - 1 - i < n), show n - 1 - (n - 1 - i) = i from by omega]
  · rw [if_neg h]
    show (if i < n then f (n - 1 - i) else f i) = f i
    rw [if_neg h]

/-- The extracted unitary of a rung chain is the repo's own `controlled_Rz` fold. Induction on the
    chain length; the fold peels at the END, matching the ACCUMULATE shape the lowering emits. -/
theorem uc_eval_rungCom (dim : Nat) (hd : 0 < dim) (t : Nat) :
    ∀ m, uc_eval (flattenU (rungCom dim 0 t m))
        = ((List.range' (t + 1) m).foldl
            (fun (M : Square dim) k =>
              uc_eval (BaseUCom.controlled_Rz k t
                (-(Real.pi / (2 ^ (k - t) : ℝ))) : BaseUCom dim) * M) 1) := by
  intro m
  induction m with
  | zero =>
      show uc_eval (BaseUCom.ID 0 : BaseUCom dim) = 1
      exact uc_eval_ID_eq_one hd
  | succ m ih =>
      have hsplit : List.range' (t + 1) (m + 1) = List.range' (t + 1) m ++ [t + 1 + m] := by
        rw [List.range'_concat]; simp
      show uc_eval (UCom.seq (flattenU (rungCom dim 0 t m))
            (BaseUCom.controlled_Rz (0 + (t + 1 + m)) (0 + t)
              (-(Real.pi / (2 : ℝ) ^ (m + 1))))) = _
      rw [uc_eval_seq, ih, hsplit, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
      rw [show t + 1 + m - t = m + 1 from by omega]

/-- ⚠ **THE TREE HAS TWO `controlled_Rz`s.** `FormalRV.SQIRPort.controlled_Rz`
    (`QPE/ControlledGates.lean:129`) and `FormalRV.Framework.BaseUCom.controlled_Rz`
    (`QPE/QPE.lean:50`) are separate constants with identical bodies — the QFT column's fold lemma
    is stated about the first, and `Circ.toBaseCom`'s controlled-phase arm emits the second. They
    are `rfl`-equal, and this is the bridge; it is recorded rather than papered over, because a
    duplicated definition is how two provably-different objects usually start. -/
private theorem controlled_Rz_bridge {dim : Nat} (q t : Nat) (lam : ℝ) :
    (FormalRV.SQIRPort.controlled_Rz q t lam : BaseUCom dim)
      = BaseUCom.controlled_Rz q t lam := rfl

/-- **THE LADDER IS THE REPO'S LADDER.** The unitary extracted from `ladderCom` is, as a matrix,
    exactly `inverse_qft_phase_ladder n t` — the object `FormalRV/QFT` proves the IQFT about.
    REUSE: `QFT.ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold`, unchanged. -/
theorem uc_eval_ladderCom (n : Nat) (hn : 0 < n) (t : Nat) :
    uc_eval (flattenU (ladderCom n 0 n t))
      = uc_eval (inverse_qft_phase_ladder n t : BaseUCom n) := by
  rw [FormalRV.QFT.ControlledRzCommute.inverse_qft_phase_ladder_uc_eval_fold n t]
  show uc_eval (UCom.seq (flattenU (rungCom n 0 t (n - (t + 1))))
        (BaseUCom.H (0 + t) : BaseUCom n)) = _
  rw [uc_eval_seq, uc_eval_rungCom n hn t (n - (t + 1)), Nat.zero_add]
  simp only [controlled_Rz_bridge]

/-- **THE DESCENDING CHAIN IS THE REPO'S COUNTDOWN**, seed-generalised. -/
theorem uc_eval_downCom (n : Nat) (hn : 0 < n) :
    ∀ (k : Nat) (seed : BaseCom n),
      uc_eval (flattenU (downCom n 0 n seed k))
        = uc_eval (FormalRV.SQIRPort.real_QFTinv_layer.countdown n k : BaseUCom n) * uc_eval (flattenU seed) := by
  intro k
  induction k with
  | zero =>
      intro seed
      rw [countdown_zero, show (BaseUCom.SKIP : BaseUCom n) = BaseUCom.ID 0 from rfl,
        uc_eval_ID_eq_one hn, Matrix.one_mul]
      rfl
  | succ k ih =>
      intro seed
      show uc_eval (flattenU (downCom n 0 n (Com.useq seed (ladderCom n 0 n k)) k)) = _
      rw [ih (Com.useq seed (ladderCom n 0 n k))]
      show _ = uc_eval (FormalRV.SQIRPort.real_QFTinv_layer.countdown n (k + 1) : BaseUCom n) * _
      rw [countdown_succ, uc_eval_seq]
      show uc_eval (FormalRV.SQIRPort.real_QFTinv_layer.countdown n k : BaseUCom n)
            * uc_eval (UCom.seq (flattenU seed) (flattenU (ladderCom n 0 n k))) = _
      rw [uc_eval_seq, uc_eval_ladderCom n hn k, Matrix.mul_assoc]

/-- **★★★★★ THE LAYER-2 FACT — THE LADDER IS THE IQFT, UP TO BIT REVERSAL.**

    On the basis state `|f⟩` the bit-reversal-free chain acts as the ideal inverse Fourier
    transform applied to the BIT-REVERSED input. Both halves of `SPECS.md` §H1's `S` warning are
    visible in the statement: the transform is exact, and the permutation is explicit.

    REUSE: `iqft_correct` (the repo's headline), `real_QFTinv_layer_acts`,
    `bit_reversal_swaps_acts_on_f_to_vec`. Nothing about the Fourier transform is re-derived. -/
theorem downCom_acts (n : Nat) (hn : 0 < n) (f : Nat → Bool) :
    uc_eval (flattenU (downCom n 0 n Com.cskip n)) * f_to_vec n f
      = IQFT_matrix n * f_to_vec n (bitRev n f) := by
  have hseed : uc_eval (flattenU (Com.cskip : BaseCom n)) = 1 := by
    show uc_eval (BaseUCom.ID 0 : BaseUCom n) = 1
    exact uc_eval_ID_eq_one hn
  rw [uc_eval_downCom n hn n Com.cskip, hseed, Matrix.mul_one]
  -- the repo's own decomposition `layer = countdown ∘ swaps`, applied at the REVERSED input
  have key := real_QFTinv_layer_acts n (f_to_vec n (bitRev n f))
  rw [bit_reversal_swaps_acts_on_f_to_vec n hn (bitRev n f),
    ← bitRev_eq_applySwapsFrom, bitRev_bitRev] at key
  have hI : uc_eval (real_QFTinv_layer n : BaseUCom n) = IQFT_matrix n := iqft_correct n hn
  rw [← key, hI]

/-! ## §5. COMPOSITION — THE C-SPEC

One theorem joining §1-§3 (structure) to §4 (state), through the canonical one-call entry point
`Lang.circUnitary?` = `comUnitary ∘ toBaseCom ∘ elabAt`. -/

/-- The gadget is measurement-free after lowering, so the extractor succeeds. -/
theorem measFreeB_rungCom (dim base t : Nat) : ∀ m, measFreeB (rungCom dim base t m) = true := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => show (measFreeB (rungCom dim base t m) && true) = true; rw [ih]; rfl

theorem measFreeB_downCom (dim base n : Nat) :
    ∀ (k : Nat) (seed : BaseCom dim), measFreeB seed = true →
      measFreeB (downCom dim base n seed k) = true := by
  intro k
  induction k with
  | zero => intro seed h; exact h
  | succ k ih =>
      intro seed h
      refine ih (Com.useq seed (ladderCom dim base n k)) ?_
      show (measFreeB seed && (measFreeB (rungCom dim base k (n - (k + 1))) && true)) = true
      rw [h, measFreeB_rungCom dim base k (n - (k + 1))]
      rfl

/-- **THE CANONICAL PATH SUCCEEDS ON THE GADGET.** `elab → lower → extract`, in one call, returns
    a NAMED unitary — so the C-spec below is about an object the path actually produced, not about
    a hypothesis. -/
theorem circUnitary_iqftLadder (genv : GadgetEnv) (aenv : ArrEnv) (f dim : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    circUnitary? dim (iqftLadder nv tv jv) env 0 genv aenv (f + 5)
      = some (flattenU (downCom dim 0 n Com.cskip n)) := by
  rw [circUnitary?_eq, iqftLadder_lowers genv aenv f dim env nv tv jv htn hjt 0 n hn]
  exact comUnitary_of_measFreeB _ (measFreeB_downCom dim 0 n n Com.cskip rfl)

/-- **★★★★★★ THE C-SPEC (`SPECS.md` §H1 `S`), IN VECTOR FORM.**

    For every width `n ≥ 1`, at every basis input `f`, the unitary that the canonical path extracts
    from the gadget maps `|f⟩` to the ideal inverse-Fourier transform of the BIT-REVERSED input.

    ∀ n, ∀ f, ∀ genv, ∀ aenv, ∀ env, ∀ fuel ≥ 5 — nothing is instantiated. -/
theorem qft_S (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn0 : 0 < n) (hn : (GExpr.var nv).eval env aenv = n) (U : BaseUCom n)
    (hU : circUnitary? n (iqftLadder nv tv jv) env 0 genv aenv (f + 5) = some U)
    (g : Nat → Bool) :
    uc_eval U * f_to_vec n g = IQFT_matrix n * f_to_vec n (bitRev n g) := by
  rw [circUnitary_iqftLadder genv aenv f n env nv tv jv htn hjt n hn] at hU
  rw [(Option.some.inj hU).symm]
  exact downCom_acts n hn0 g

/-- **★★★★★★ THE C-SPEC, IN THE SPEC'S OWN ENTRY FORM.**

        (U · |x⟩)_y  =  2^(−n/2) · exp(−2πi · x' · y / 2ⁿ),   x' = bitRev n x

    which is `SPECS.md` §H1's `|x⟩ ↦ 2^(−n/2) Σ_y e^(2πi·xy/2ⁿ)|y⟩` at the repo's sign convention
    (`IQFT_matrix`, the INVERSE transform — see §8 on why the forward one is not expressible), with
    the bit reversal written into the exponent where it cannot be overlooked. -/
theorem qft_S_entry (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn0 : 0 < n) (hn : (GExpr.var nv).eval env aenv = n) (U : BaseUCom n)
    (hU : circUnitary? n (iqftLadder nv tv jv) env 0 genv aenv (f + 5) = some U)
    (g : Nat → Bool) (y : Fin (2 ^ n)) :
    (uc_eval U * f_to_vec n g) y 0
      = ((1 : ℂ) / Real.sqrt (2 ^ n : ℝ))
        * Complex.exp (-(2 * Real.pi * Complex.I)
            * ((funbool_to_nat n (bitRev n g) : ℕ) : ℂ) * (y.val : ℂ) / (2 ^ n : ℂ)) := by
  rw [qft_S genv aenv f env nv tv jv htn hjt n hn0 hn U hU g]
  have hx : funbool_to_nat n (bitRev n g) < 2 ^ n := funbool_to_nat_lt n _
  have := IQFT_matrix_mul_basis_apply n ⟨funbool_to_nat n (bitRev n g), hx⟩ y
  rw [show f_to_vec n (bitRev n g)
        = FormalRV.Framework.basis_vector (2 ^ n) (funbool_to_nat n (bitRev n g)) from rfl]
  rw [this]
  rfl

/-- ⚠★★ **NON-VACUITY OF §5: THE HYPOTHESIS `hU` IS SATISFIABLE, AND THE DEFAULT ENTRY POINT
    DISCHARGES IT.** `Elab.depth (iqftLadder …) = 5`, which is exactly the fuel `circUnitary?`
    supplies by default — so `circUnitary? n (iqftLadder nv tv jv) env` with every optional argument
    left alone is the call this exercise's C-spec is about. -/
theorem depth_iqftLadder (nv tv jv : String) : depth (iqftLadder nv tv jv) = 5 := rfl

/-- **★★★★ THE C-SPEC WITH NO HYPOTHESIS ON `U` AT ALL.** The path RETURNS a unitary, and that
    unitary is the inverse Fourier transform of the bit-reversed input. Nothing is assumed: a
    vacuous reading of §5 is impossible. -/
theorem qft_S_total (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn0 : 0 < n) (hn : (GExpr.var nv).eval env aenv = n) :
    ∃ U : BaseUCom n, circUnitary? n (iqftLadder nv tv jv) env 0 genv aenv (f + 5) = some U
      ∧ ∀ g : Nat → Bool,
          uc_eval U * f_to_vec n g = IQFT_matrix n * f_to_vec n (bitRev n g) := by
  refine ⟨flattenU (downCom n 0 n Com.cskip n),
    circUnitary_iqftLadder genv aenv f n env nv tv jv htn hjt n hn, ?_⟩
  intro g
  exact downCom_acts n hn0 g

/-- **THE DENSITY FORM.** The same claim through `c_eval`, the target's own channel semantics — so
    a caller who works with density operators gets the C-spec without leaving the path.
    REUSE: `Lang.Unitary.circUnitary?_sound`. -/
theorem qft_S_density (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn0 : 0 < n) (hn : (GExpr.var nv).eval env aenv = n) (U : BaseUCom n)
    (hU : circUnitary? n (iqftLadder nv tv jv) env 0 genv aenv (f + 5) = some U)
    (g : Nat → Bool) :
    ∃ C : BaseCom n,
      (elabAt genv aenv (f + 5) env (iqftLadder nv tv jv)).toBaseCom aenv n env 0 = some C
      ∧ c_eval C (f_to_vec n g * (f_to_vec n g)ᴴ)
          = (IQFT_matrix n * f_to_vec n (bitRev n g))
            * (IQFT_matrix n * f_to_vec n (bitRev n g))ᴴ := by
  obtain ⟨C, hC, _, hpure⟩ := circUnitary?_sound hn0 (iqftLadder nv tv jv) env 0 genv aenv (f + 5) U hU
  refine ⟨C, hC, ?_⟩
  rw [hpure (f_to_vec n g), qft_S genv aenv f env nv tv jv htn hjt n hn0 hn U hU g]

/-! ## §6. THE A-SPEC — `none borrowed`, and the `space` half of `R`

`SPEC_NORM` makes this its own category because no value proof detects its failure. Here it is a
CONFINEMENT statement on the resource path: every wire the elaborated gadget touches is `< n`, so
there is no ancilla, nothing outside the band is written, and the qubit count is `n` — the `space:
n, no reuse` clause of `R`. Proved by the shipped fold lemma `Circ.mem_wires_foldl_seq_iff`
(`WiresFootprint.lean:118`), not re-derived. -/

/-- A rung touches exactly its control and its target — `Circ.wires` on `ctrl`/`Rz`, definitional. -/
theorem wires_rungCell (env : VarEnv) (aenv : ArrEnv) (t k : Nat) :
    Circ.wires env aenv (rungCell t k) = [t + 1 + k, t] := rfl

/-- **THE A-SPEC (`SPECS.md` §H1 `A`) AND THE `space` CLAUSE OF `R`.** Every wire the elaborated
    gadget touches lies in the band `[0, n)`: no ancilla is borrowed, and the width is exactly the
    register. ∀ n, ∀ env, ∀ aenv. -/
theorem qft_A (env : VarEnv) (aenv : ArrEnv) (n : Nat) :
    ∀ x ∈ Circ.wires env aenv (unrollDown (ladderCell n) n), x < n := by
  intro x hx
  rw [unrollDown, downFrom] at hx
  rcases (Circ.mem_wires_foldl_seq_iff env aenv (ladderCell n) x
      (List.range n).reverse Circ.skip).mp hx with h | ⟨t, ht, hxt⟩
  · exact absurd h (by simp [Circ.wires])
  · have htn : t < n := List.mem_range.mp (List.mem_reverse.mp ht)
    rw [ladderCell, Circ.wires_seq] at hxt
    rcases List.mem_append.mp hxt with h1 | h2
    · rw [unrollAsc] at h1
      rcases (Circ.mem_wires_foldl_seq_iff env aenv (rungCell t) x
          (List.range (n - (t + 1))) Circ.skip).mp h1 with h | ⟨k, hk, hxk⟩
      · exact absurd h (by simp [Circ.wires])
      · have hkn : k < n - (t + 1) := List.mem_range.mp hk
        rw [wires_rungCell] at hxk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxk
        omega
    · have : x = t := by
        simpa [Circ.wires] using h2
      omega

/-- **THE A-SPEC AT THE GADGET**, i.e. after elaboration of the parametric term itself. -/
theorem qft_A_gadget (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    ∀ x ∈ Circ.wires env aenv (elabAt genv aenv (f + 5) env (iqftLadder nv tv jv)), x < n := by
  rw [elab_iqftLadder genv aenv f env nv tv jv htn hjt, hn]
  exact qft_A env aenv n

/-! ## §7. THE R-SPEC, PART 1 — THE COUNT

The RESOURCE path. It shares only elaboration with §4-§5: nothing below mentions a matrix, a state
or `uc_eval`, and nothing above mentions `Cost`. `Circ.cost?` (`GateLang.lean:1187`) is the repo's
own cost walk; this file does not define a second one.

⚠ `Cost` has no algebraic instances in the repo, so the four monoid facts the loop's accumulator
needs are proved here, field-wise, once. -/

private theorem cost_add_assoc (a b c : Cost) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  show Cost.add (Cost.add _ _) _ = Cost.add _ (Cost.add _ _)
  simp only [Cost.add, Cost.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem cost_add_zero (a : Cost) : a + ({} : Cost) = a := by
  cases a
  show Cost.add _ _ = _
  simp only [Cost.add, Cost.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem cost_zero_add (a : Cost) : ({} : Cost) + a = a := by
  cases a
  show Cost.add _ _ = _
  simp only [Cost.add, Cost.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The rearrangement the descending accumulator needs, once. -/
private theorem cost_rearrange (S A B : Cost) (k : Nat) :
    (S + (A + { cliff := 1 })) + ({ cliff := k } + B)
      = S + ({ cliff := k + 1 } + (A + B)) := by
  cases S; cases A; cases B
  show Cost.add (Cost.add _ (Cost.add _ _)) (Cost.add _ _)
      = Cost.add _ (Cost.add _ (Cost.add _ _))
  simp only [Cost.add, Cost.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- `Σ_{k<m} crzCost (k+1)` — the cost of one rung chain, as a fold, before any closed form. -/
def rungSum : Nat → Cost
  | 0 => {}
  | m + 1 => rungSum m + crzCost (m + 1)

/-- `Σ_{i<b} rungSum (a+i)`, peeling at the LOW end — the shape the descending outer loop
    produces, and the reason the closed form below is reachable by a single induction. -/
def rsum (a : Nat) : Nat → Cost
  | 0 => {}
  | b + 1 => rungSum a + rsum (a + 1) b

/-- **THE RUNG CHAIN'S COST.** ABSTRACT `m`, `t`, `env`, `aenv`. -/
theorem cost_unrollAsc_rung (env : VarEnv) (aenv : ArrEnv) (t : Nat) :
    ∀ m, Circ.cost? env aenv (unrollAsc (rungCell t) m) = some (rungSum m) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [unrollAsc_succ]
      show (match Circ.costN? 0 env aenv _, Circ.costN? 0 env aenv _ with
            | some x, some y => some (x + y) | _, _ => none) = _
      rw [show Circ.costN? 0 env aenv (unrollAsc (rungCell t) m) = some (rungSum m) from ih]
      rfl

/-- **ONE LADDER'S COST** — the rung chain plus one Hadamard (`cliff := 1`). -/
theorem cost_ladderCell (env : VarEnv) (aenv : ArrEnv) (n t : Nat) :
    Circ.cost? env aenv (ladderCell n t)
      = some (rungSum (n - (t + 1)) + { cliff := 1 }) := by
  rw [ladderCell]
  show (match Circ.costN? 0 env aenv _, Circ.costN? 0 env aenv _ with
        | some x, some y => some (x + y) | _, _ => none) = _
  rw [show Circ.costN? 0 env aenv (unrollAsc (rungCell t) (n - (t + 1)))
        = some (rungSum (n - (t + 1))) from cost_unrollAsc_rung env aenv t (n - (t + 1))]
  rfl

/-- **THE DESCENDING LOOP'S COST**, seed-generalised — the same induction shape as the lowering. -/
theorem cost_downFrom (env : VarEnv) (aenv : ArrEnv) (n : Nat) :
    ∀ (k : Nat), k ≤ n → ∀ (seed : Circ) (S : Cost), Circ.cost? env aenv seed = some S →
      Circ.cost? env aenv (downFrom (ladderCell n) seed k)
        = some (S + ({ cliff := k } + rsum (n - k) k)) := by
  intro k
  induction k with
  | zero =>
      intro _ seed S h
      rw [downFrom]
      simp only [List.range_zero, List.reverse_nil, List.foldl_nil]
      rw [h]
      show some S = some (S + ({} + ({} : Cost)))
      rw [cost_zero_add, cost_add_zero]
  | succ k ih =>
      intro hk seed S h
      rw [downFrom_succ]
      have hcell : Circ.cost? env aenv (seed ⨾ ladderCell n k)
          = some (S + (rungSum (n - (k + 1)) + { cliff := 1 })) := by
        show (match Circ.costN? 0 env aenv _, Circ.costN? 0 env aenv _ with
              | some x, some y => some (x + y) | _, _ => none) = _
        rw [show Circ.costN? 0 env aenv seed = some S from h,
          show Circ.costN? 0 env aenv (ladderCell n k)
            = some (rungSum (n - (k + 1)) + { cliff := 1 }) from cost_ladderCell env aenv n k]
      rw [ih (by omega) (seed ⨾ ladderCell n k) _ hcell]
      rw [cost_rearrange S (rungSum (n - (k + 1))) (rsum (n - k) k) k]
      congr 2
      show { cliff := k + 1 } + (rungSum (n - (k + 1)) + rsum (n - k) k) = _
      rw [show rsum (n - (k + 1)) (k + 1)
            = rungSum (n - (k + 1)) + rsum (n - (k + 1) + 1) k from rfl,
        show n - (k + 1) + 1 = n - k from by omega]

/-- **§2 ∘ §7 — THE ELABORATED GADGET'S COST, as a fold.** -/
theorem cost_iqftLadder (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    Circ.cost? env aenv (elabAt genv aenv (f + 5) env (iqftLadder nv tv jv))
      = some ({ cliff := n } + rsum 0 n) := by
  rw [elab_iqftLadder genv aenv f env nv tv jv htn hjt, hn, unrollDown]
  rw [cost_downFrom env aenv n n (le_refl n) Circ.skip {} rfl, Nat.sub_self, cost_zero_add]

/-! ### The closed forms -/

/-- One rung chain of length `m`: `2m` Cliffords, one `T` pair (the `k = 1` rung is a controlled-`S`,
    whose halves are `T`s), and `2(m−1)` genuine rotations. -/
theorem rungSum_closed (m : Nat) :
    rungSum m = { cliff := 2 * m, t := 2 * (min m 1), rot := 2 * (m - 1) } := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [rungSum, ih]
      match m with
      | 0 => rfl
      | m + 1 =>
          show Cost.add _ (crzCost (m + 2)) = _
          rw [show crzCost (m + 2) = { cliff := 2, rot := 2 } from by
            rw [crzCost, if_neg (by omega)]
            show rzCost (m + 3) + rzCost (m + 3) + _ = _
            rw [show rzCost (m + 3) = { rot := 1 } from rfl]
            rfl]
          simp only [Cost.add, Cost.mk.injEq]
          refine ⟨by omega, trivial, by omega, by omega, trivial⟩

/-- `rsum` peels at the HIGH end too — the step the closed form induction uses. -/
theorem rsum_tail (b : Nat) : ∀ a, rsum a (b + 1) = rsum a b + rungSum (a + b) := by
  induction b with
  | zero =>
      intro a
      show rungSum a + rsum (a + 1) 0 = ({} : Cost) + rungSum (a + 0)
      rw [show rsum (a + 1) 0 = ({} : Cost) from rfl, cost_add_zero, cost_zero_add, Nat.add_zero]
  | succ b ih =>
      intro a
      show rungSum a + rsum (a + 1) (b + 1) = (rungSum a + rsum (a + 1) b) + rungSum (a + (b + 1))
      rw [ih (a + 1), cost_add_assoc, show a + 1 + b = a + (b + 1) from by omega]

/-- **THE TOTAL RUNG COST, IN CLOSED FORM.** `Σ_{m<n} rungSum m`. -/
theorem rsum_zero_closed (n : Nat) :
    rsum 0 n = { cliff := n * (n - 1), t := 2 * (n - 1), rot := (n - 1) * (n - 2) } := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [rsum_tail n 0, ih, Nat.zero_add, rungSum_closed n]
      show Cost.add _ _ = _
      simp only [Cost.add, Cost.mk.injEq]
      refine ⟨by omega, trivial, ?_, ?_, trivial⟩
      · -- cliff:  n(n−1) + 2n = (n+1)n
        match n with
        | 0 => rfl
        | m + 1 =>
            have e1 : m + 1 - 1 = m := by omega
            have e2 : m + 1 + 1 - 1 = m + 1 := by omega
            rw [e1, e2]; ring
      · -- rot:  (n−1)(n−2) + 2(n−1) = n(n−1)
        match n with
        | 0 => rfl
        | 1 => rfl
        | m + 2 =>
            have e1 : m + 2 - 1 = m + 1 := by omega
            have e2 : m + 2 - 2 = m := by omega
            have e3 : m + 2 + 1 - 1 = m + 2 := by omega
            have e4 : m + 2 + 1 - 2 = m + 1 := by omega
            rw [e1, e2, e3, e4]; ring

/-- **THE R-SPEC COST VECTOR.** `n` Hadamards and `n(n−1)/2` controlled phases, in the repo's
    decomposed basis: each controlled phase is `Rz(λ/2)·CX·Rz(−λ/2)·CX·Rz(λ/2)`, i.e. **2 Cliffords
    plus 2 charged rotations**, and the `j = t+1` rung's halves land at index `2` (a `T`) while
    every deeper rung's halves land at index `≥ 3` (a synthesised rotation). -/
def qftCost (n : Nat) : Cost :=
  { cliff := n + n * (n - 1), t := 2 * (n - 1), rot := (n - 1) * (n - 2) }

/-- **★★★★★ THE R-SPEC, COUNT (`SPECS.md` §H1 `R`).** ∀ n, ∀ env, ∀ aenv, ∀ genv, ∀ fuel ≥ 5. -/
theorem qft_R_count (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    Circ.cost? env aenv (elabAt genv aenv (f + 5) env (iqftLadder nv tv jv))
      = some (qftCost n) := by
  rw [cost_iqftLadder genv aenv f env nv tv jv htn hjt n hn, rsum_zero_closed n, qftCost]
  show some (Cost.add _ _) = _
  simp only [Cost.add, Nat.zero_add, Nat.add_zero]

/-- **THE SPEC'S OWN TWO NUMBERS, READ BACK OUT.** Every controlled phase contributes exactly `2`
    to `cliff` and exactly `2` to `t + rot`; every Hadamard contributes exactly `1` to `cliff` and
    `0` to `t + rot`. So `t + rot = 2·#cphase` and `cliff − (t+rot) = #H`, and the cost vector says

        #H = n      and      #cphase = n(n−1)/2

    which is `SPECS.md` §H1's `count: n H + n(n−1)/2 controlled phase rotations`, exactly. -/
theorem qft_R_count_reading (n : Nat) :
    (qftCost n).cliff - ((qftCost n).t + (qftCost n).rot) = n
      ∧ (qftCost n).t + (qftCost n).rot = n * (n - 1)
      ∧ 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have hmul : ∀ m : Nat, (qftCost (m + 2)).t + (qftCost (m + 2)).rot = (m + 2) * (m + 1) := by
    intro m
    show 2 * (m + 2 - 1) + (m + 2 - 1) * (m + 2 - 2) = (m + 2) * (m + 1)
    have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : m + 2 - 2 = m := by omega
    rw [e1, e2]; ring
  refine ⟨?_, ?_, ?_⟩
  · match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
        rw [hmul m]
        show m + 2 + (m + 2) * (m + 2 - 1) - (m + 2) * (m + 1) = m + 2
        rw [show m + 2 - 1 = m + 1 from by omega]
        omega
  · match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
        rw [hmul m]
        show (m + 2) * (m + 1) = (m + 2) * (m + 2 - 1)
        rw [show m + 2 - 1 = m + 1 from by omega]
  · match n with
    | 0 => rfl
    | m + 1 =>
        have h : (m + 1) * (m + 1 - 1) = m * (m + 1) := by
          rw [show m + 1 - 1 = m from by omega]; ring
        rw [h]
        obtain ⟨r, hr⟩ := Nat.even_mul_succ_self m
        rw [hr]; omega

/-! ## §8. NON-VACUITY — a state it MOVES, and the configuration where the spec is FALSE -/

/-- ⚠★ **N, "moves": `|0…0⟩ ↦` UNIFORM.** At the all-zero input every output amplitude is
    `1/√2ⁿ` — so the gadget contains `SPECS.md` §B1's parallel-Hadamard claim as the `x = 0` case,
    exactly as `N` says. ∀ n ≥ 1, ∀ y. -/
theorem qft_N_moves (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn0 : 0 < n) (hn : (GExpr.var nv).eval env aenv = n) (U : BaseUCom n)
    (hU : circUnitary? n (iqftLadder nv tv jv) env 0 genv aenv (f + 5) = some U)
    (y : Fin (2 ^ n)) :
    (uc_eval U * f_to_vec n (fun _ => false)) y 0
      = (1 : ℂ) / Real.sqrt (2 ^ n : ℝ) := by
  rw [qft_S_entry genv aenv f env nv tv jv htn hjt n hn0 hn U hU (fun _ => false) y]
  have hz : funbool_to_nat n (bitRev n (fun _ => false)) = 0 := by
    have : bitRev n (fun _ => false) = (fun _ => false) := by
      funext i; show (if i < n then false else false) = false; split <;> rfl
    rw [this]
    exact funbool_to_nat_const_false n
  rw [hz]
  norm_num

/-- ⚠★★ …and the output is **not** the input: at `y = 1` the gadget's output amplitude is nonzero
    while `|0…0⟩`'s is zero. So the gadget is not the identity and not `skip` — the claim has
    content. -/
theorem qft_N_not_identity (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn0 : 0 < n) (hn : (GExpr.var nv).eval env aenv = n) (U : BaseUCom n)
    (hU : circUnitary? n (iqftLadder nv tv jv) env 0 genv aenv (f + 5) = some U) :
    uc_eval U * f_to_vec n (fun _ => false) ≠ f_to_vec n (fun _ => false) := by
  intro hcontra
  have h1 : (1 : Nat) < 2 ^ n := by
    calc (1 : Nat) < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn0
  have hval := qft_N_moves genv aenv f env nv tv jv htn hjt n hn0 hn U hU ⟨1, h1⟩
  rw [hcontra] at hval
  have hzero : f_to_vec n (fun _ => false) (⟨1, h1⟩ : Fin (2 ^ n)) 0 = 0 := by
    refine f_to_vec_apply_ne n _ _ _ ?_
    rw [funbool_to_nat_const_false n]
    exact Nat.one_ne_zero
  rw [hzero] at hval
  have hpos : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := by
    have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact ne_of_gt (Real.sqrt_pos.mpr this)
  exact (one_div_ne_zero (by exact_mod_cast hpos)) hval.symm

/-! ### N, "false at": OMITTING THE BIT REVERSAL, REFUTED AT `n = 2`

⚠ The three `rfl`s below evaluate `funbool_to_nat` at a CLOSED assignment. That is deliberate and
unavoidable: `SPECS.md` §H1's `N` demands a *named configuration where the spec is false*, and a
refutation of a ∀-statement IS a concrete witness. Everything the file CLAIMS is ∀-parametric
(§5, §6, §7); only this counterexample is concrete, and it is a `¬`, so no vacuity can hide in it. -/

/-- The witness input at `n = 2`: wire 0 clear, wire 1 set. Its index is `1`; its bit reversal's
    index is `2`. Those two differ, and that is the whole content of the refutation. -/
def gWit : Nat → Bool := fun i => i == 1

theorem funbool_gWit : funbool_to_nat 2 gWit = 1 := rfl

theorem funbool_bitRev_gWit : funbool_to_nat 2 (bitRev 2 gWit) = 2 := rfl

/-- ⚠★★★★ **N, "false at" (`SPECS.md` §H1): THE BIT-REVERSAL-FREE READING OF `S` IS FALSE.**

    At `n = 2` the canonical path's own unitary does NOT satisfy

        uc_eval U * |x⟩ = IQFT_matrix 2 * |x⟩     (i.e. `S` with the bit reversal dropped)

    So the ⚠ in `SPECS.md` is not a stylistic warning: a spec omitting the permutation is refuted,
    not merely unproved. The two sides are the Fourier columns at `x = 1` and `x = 2`, which differ
    already at output index `y = 2` (`−1` against `+1`, after the common normalisation). -/
theorem qft_N_bitRev_required (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (U : BaseUCom 2)
    (hU : circUnitary? 2 (iqftLadder "n" "t" "j") [("n", 2)] 0 genv aenv (f + 5) = some U) :
    ¬ (∀ g : Nat → Bool, uc_eval U * f_to_vec 2 g = IQFT_matrix 2 * f_to_vec 2 g) := by
  intro hbad
  have hn : (GExpr.var "n").eval [("n", 2)] aenv = 2 := rfl
  have hS := qft_S genv aenv f [("n", 2)] "n" "t" "j" rfl rfl 2 (by norm_num) hn U hU gWit
  have hcols : IQFT_matrix 2 * f_to_vec 2 gWit = IQFT_matrix 2 * f_to_vec 2 (bitRev 2 gWit) :=
    (hbad gWit).symm.trans hS
  have h1 : (1 : Nat) < 2 ^ 2 := by norm_num
  have h2 : (2 : Nat) < 2 ^ 2 := by norm_num
  have hg : f_to_vec 2 gWit
      = FormalRV.Framework.basis_vector (2 ^ 2) ((⟨1, h1⟩ : Fin (2 ^ 2)) : Fin (2 ^ 2)).val := by
    show FormalRV.Framework.basis_vector (2 ^ 2) (funbool_to_nat 2 gWit) = _
    rw [funbool_gWit]
  have hr : f_to_vec 2 (bitRev 2 gWit)
      = FormalRV.Framework.basis_vector (2 ^ 2) ((⟨2, h2⟩ : Fin (2 ^ 2)) : Fin (2 ^ 2)).val := by
    show FormalRV.Framework.basis_vector (2 ^ 2) (funbool_to_nat 2 (bitRev 2 gWit)) = _
    rw [funbool_bitRev_gWit]
  rw [hg, hr] at hcols
  have e := congrFun (congrFun hcols (⟨2, h2⟩ : Fin (2 ^ 2))) 0
  rw [IQFT_matrix_mul_basis_apply 2 ⟨1, h1⟩ ⟨2, h2⟩,
    IQFT_matrix_mul_basis_apply 2 ⟨2, h2⟩ ⟨2, h2⟩] at e
  -- both entries carry the same normalisation; cancel it and compare the two exponentials
  have hc : ((1 : ℂ) / Real.sqrt ((2 : ℝ) ^ 2)) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    exact one_div_ne_zero (by exact_mod_cast ne_of_gt hpos)
  have eexp := mul_left_cancel₀ hc e
  rw [show (-(2 * (Real.pi : ℂ) * Complex.I) * ((1 : ℕ) : ℂ) * ((2 : ℕ) : ℂ) / ((2 : ℂ) ^ 2))
        = -((Real.pi : ℂ) * Complex.I) from by push_cast; ring,
    show (-(2 * (Real.pi : ℂ) * Complex.I) * ((2 : ℕ) : ℂ) * ((2 : ℕ) : ℂ) / ((2 : ℂ) ^ 2))
        = -(2 * (Real.pi : ℂ) * Complex.I) from by push_cast; ring,
    Complex.exp_neg, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I] at eexp
  norm_num at eexp

/-- ⚠★★★★ **THE REFUTATION, WITH NOTHING ASSUMED.** The same statement as
    `qft_N_bitRev_required` with its hypothesis discharged: the path DOES return a unitary at
    `n = 2`, and that unitary refutes the bit-reversal-free reading. A vacuous reading of the
    refutation is therefore impossible. -/
theorem qft_N_bitRev_required_total (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) :
    ∃ U : BaseUCom 2,
      circUnitary? 2 (iqftLadder "n" "t" "j") [("n", 2)] 0 genv aenv (f + 5) = some U
      ∧ ¬ (∀ g : Nat → Bool, uc_eval U * f_to_vec 2 g = IQFT_matrix 2 * f_to_vec 2 g) := by
  have hex := circUnitary_iqftLadder genv aenv f 2 [("n", 2)] "n" "t" "j" rfl rfl 2 rfl
  exact ⟨_, hex, qft_N_bitRev_required genv aenv f _ hex⟩

/-! ## §9. THE R-SPEC, PART 2 — DEPTH, AND THE REFUTATION OF THE SPEC'S DEPTH CLAUSE

⚠ **The shipped depth analysis cannot see this circuit.** `Layering.toffoliDepth` counts TOFFOLI
layers (`Layering.lean:180`) and the QFT ladder contains no Toffoli, so it reports `0` for every
width — true, and useless. The ASAP schedule below is the SAME greedy rule over the SAME shipped
supports walk `Layering.opSupports` (which already carries the accumulated `ctrl` wires, so a
controlled phase correctly occupies BOTH its wires), with every operation occupying a layer. It is
`Nat`-valued static analysis of the syntax — not a semantics (`NORM.md` §2) — and it is the merge
the depth clause of `R` requires. -/

/-- Scheduler state: when each wire next becomes free, and the depth so far. -/
structure Sched where
  ready : Nat → Nat
  depth : Nat

/-- One operation runs one tick after the latest wire in its support becomes free. -/
def stepAll (st : Sched) (s : List Nat) : Sched :=
  { ready := fun q => if s.contains q then 1 + s.foldl (fun a r => max a (st.ready r)) 0
                      else st.ready q
  , depth := max st.depth (1 + s.foldl (fun a r => max a (st.ready r)) 0) }

def schedAll (st : Sched) (ops : List (List Nat)) : Sched := ops.foldl stepAll st

/-- The supports of a circuit's operations, in program order — the shipped walk, wires only. -/
def opWires (env : VarEnv) (aenv : ArrEnv) (c : Circ) : List (List Nat) :=
  (FormalRV.Shor.Program.Layering.supportsOf env aenv c).map Prod.snd

/-- **ASAP DEPTH over ALL operations.** -/
def circDepth (env : VarEnv) (aenv : ArrEnv) (c : Circ) : Nat :=
  (schedAll ⟨fun _ => 0, 0⟩ (opWires env aenv c)).depth

/-! ### The three fold facts the scheduler needs -/

private theorem init_le_foldl_max (g : Nat → Nat) :
    ∀ (s : List Nat) (init : Nat), init ≤ s.foldl (fun a q => max a (g q)) init := by
  intro s
  induction s with
  | nil => intro init; exact le_refl _
  | cons a t ih =>
      intro init
      exact le_trans (le_max_left init (g a)) (ih (max init (g a)))

-- foldl_max_le: the ONE copy is FormalRV.Core.foldl_max_le (Core/FoldMax.lean); the globally-bounded shape is foldl_max_le_of_forall.

private theorem le_foldl_max (g : Nat → Nat) :
    ∀ (s : List Nat) (w : Nat), w ∈ s → ∀ init, g w ≤ s.foldl (fun a q => max a (g q)) init := by
  intro s
  induction s with
  | nil => intro w hw; exact absurd hw (List.not_mem_nil)
  | cons a t ih =>
      intro w hw init
      rcases List.mem_cons.mp hw with rfl | h
      · exact le_trans (le_max_right init (g w)) (init_le_foldl_max g t (max init (g w)))
      · exact ih w h _

/-- **THE SCHEDULER STEP, UNDER THE CHAIN INVARIANT.** If every wire is free by `D` and the
    operation's support contains a wire that is free only at `D`, then the operation runs at
    `D+1` — it cannot share a layer with anything already scheduled. -/
theorem stepAll_chain (st : Sched) (s : List Nat) (w : Nat)
    (hb : ∀ q, st.ready q ≤ st.depth) (hw : w ∈ s) (hwr : st.ready w = st.depth) :
    (stepAll st s).depth = st.depth + 1
      ∧ (∀ q, (stepAll st s).ready q ≤ st.depth + 1)
      ∧ (∀ q ∈ s, (stepAll st s).ready q = st.depth + 1) := by
  have hm : s.foldl (fun a q => max a (st.ready q)) 0 = st.depth :=
    le_antisymm (FormalRV.Core.foldl_max_le st.ready s 0 st.depth (Nat.zero_le _) (fun q _ => hb q))
      (by rw [← hwr]; exact le_foldl_max st.ready s w hw 0)
  refine ⟨?_, ?_, ?_⟩
  · show max st.depth (1 + _) = st.depth + 1
    rw [hm]; omega
  · intro q
    show (if s.contains q then 1 + _ else st.ready q) ≤ st.depth + 1
    rw [hm]
    split
    · omega
    · have := hb q; omega
  · intro q hq
    show (if s.contains q then 1 + _ else st.ready q) = st.depth + 1
    rw [hm, if_pos (by simpa using hq)]
    omega

/-! ### The gadget's operation list — the shipped supports walk, unrolled -/

private def tagged (l : List (List Nat)) : List (Bool × List Nat) := l.map (fun s => (false, s))

private theorem map_snd_tagged (l : List (List Nat)) : (tagged l).map Prod.snd = l := by
  induction l with
  | nil => rfl
  | cons a t ih => show (false, a).2 :: (tagged t).map Prod.snd = a :: t; rw [ih]

/-- The rung chain's operation supports: rung `k` touches its target `t` AND its control `t+1+k`. -/
def rungWires (t : Nat) : Nat → List (List Nat)
  | 0 => []
  | m + 1 => rungWires t m ++ [[t, t + 1 + m]]

/-- One ladder: the rungs, then the Hadamard on the target. -/
def ladderWires (n t : Nat) : List (List Nat) := rungWires t (n - (t + 1)) ++ [[t]]

/-- The descending loop, targets `k-1 … 0` — the shape `downFrom` builds. -/
def downWires (n : Nat) : Nat → List (List Nat)
  | 0 => []
  | k + 1 => ladderWires n k ++ downWires n k

theorem opSupports_rungChain (env : VarEnv) (aenv : ArrEnv) (t : Nat) : ∀ m,
    FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] (unrollAsc (rungCell t) m)
      = some (tagged (rungWires t m)) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [unrollAsc_succ]
      show (match FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] _,
                  FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] _ with
            | some x, some y => some (x ++ y) | _, _ => none) = _
      rw [ih]
      show some (tagged (rungWires t m) ++ [(false, [0 + t, 0 + (t + 1 + m)])]) = _
      rw [Nat.zero_add, Nat.zero_add]
      show _ = some (tagged (rungWires t m ++ [[t, t + 1 + m]]))
      simp only [tagged, List.map_append]
      rfl

theorem opSupports_ladderCell (env : VarEnv) (aenv : ArrEnv) (n t : Nat) :
    FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] (ladderCell n t)
      = some (tagged (ladderWires n t)) := by
  rw [ladderCell]
  show (match FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] _,
              FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] _ with
        | some x, some y => some (x ++ y) | _, _ => none) = _
  rw [opSupports_rungChain env aenv t (n - (t + 1))]
  show some (tagged (rungWires t (n - (t + 1))) ++ [(false, [0 + t])]) = _
  rw [Nat.zero_add]
  show _ = some (tagged (rungWires t (n - (t + 1)) ++ [[t]]))
  simp only [tagged, List.map_append]
  rfl

theorem opSupports_downFrom (env : VarEnv) (aenv : ArrEnv) (n : Nat) :
    ∀ (k : Nat) (seed : Circ) (L : List (List Nat)),
      FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] seed = some (tagged L) →
      FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] []
          (downFrom (ladderCell n) seed k)
        = some (tagged (L ++ downWires n k)) := by
  intro k
  induction k with
  | zero =>
      intro seed L h
      show FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] seed
          = some (tagged (L ++ []))
      rw [List.append_nil]; exact h
  | succ k ih =>
      intro seed L h
      rw [downFrom_succ]
      refine (ih (seed ⨾ ladderCell n k) (L ++ ladderWires n k) ?_).trans ?_
      · show (match FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] seed,
                    FormalRV.Shor.Program.Layering.opSupports env aenv 0 [] [] (ladderCell n k) with
              | some x, some y => some (x ++ y) | _, _ => none) = _
        rw [h, opSupports_ladderCell env aenv n k]
        simp only [tagged, List.map_append]
      · rw [List.append_assoc]
        rfl

/-- **THE GADGET'S OPERATION LIST.** ∀ n, ∀ env, ∀ aenv, ∀ genv, ∀ fuel ≥ 5. -/
theorem opWires_iqftLadder (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    opWires env aenv (elabAt genv aenv (f + 5) env (iqftLadder nv tv jv)) = downWires n n := by
  rw [opWires, elab_iqftLadder genv aenv f env nv tv jv htn hjt, hn, unrollDown,
    FormalRV.Shor.Program.Layering.supportsOf,
    opSupports_downFrom env aenv n n Circ.skip [] rfl]
  show ((tagged ([] ++ downWires n n))).map Prod.snd = _
  rw [List.nil_append, map_snd_tagged]

/-! ### The schedule — and why it has NO parallelism -/

/-- **ONE RUNG CHAIN COSTS ITS LENGTH IN LAYERS.** Every rung touches the target `t`, so no two of
    them can share a layer: `m` rungs, `m` layers. The entry condition is the chain hypothesis —
    either the target or the first control is the busiest wire. -/
theorem sched_rungWires (t : Nat) : ∀ (m : Nat) (st : Sched),
    (∀ q, st.ready q ≤ st.depth) →
    (st.ready t = st.depth ∨ (0 < m ∧ st.ready (t + 1) = st.depth)) →
      (schedAll st (rungWires t m)).depth = st.depth + m
      ∧ (∀ q, (schedAll st (rungWires t m)).ready q ≤ st.depth + m)
      ∧ (schedAll st (rungWires t m)).ready t = st.depth + m := by
  intro m
  induction m with
  | zero =>
      intro st hb h
      rcases h with h | ⟨hc, _⟩
      · exact ⟨by simp [schedAll, rungWires], by simpa [schedAll, rungWires] using hb,
          by simpa [schedAll, rungWires] using h⟩
      · exact absurd hc (by omega)
  | succ m ih =>
      intro st hb h
      have hsplit : schedAll st (rungWires t (m + 1))
          = stepAll (schedAll st (rungWires t m)) [t, t + 1 + m] := by
        show (rungWires t m ++ [[t, t + 1 + m]]).foldl stepAll st = _
        rw [List.foldl_append]
        rfl
      match m with
      | 0 =>
          rw [hsplit]
          have hst : schedAll st (rungWires t 0) = st := rfl
          rw [hst]
          have hw : ∃ w ∈ [t, t + 1 + 0], st.ready w = st.depth := by
            rcases h with h | ⟨_, h⟩
            · exact ⟨t, by simp, h⟩
            · exact ⟨t + 1, by simp, by simpa using h⟩
          obtain ⟨w, hwm, hwr⟩ := hw
          obtain ⟨h1, h2, h3⟩ := stepAll_chain st [t, t + 1 + 0] w hb hwm hwr
          exact ⟨by omega, fun q => by have := h2 q; omega, by
            have := h3 t (by simp); omega⟩
      | m + 1 =>
          have hIH := ih st hb (by
            rcases h with h | ⟨_, h⟩
            · exact Or.inl h
            · exact Or.inr ⟨by omega, h⟩)
          rw [hsplit]
          obtain ⟨h1, h2, h3⟩ := hIH
          obtain ⟨g1, g2, g3⟩ := stepAll_chain (schedAll st (rungWires t (m + 1)))
            [t, t + 1 + (m + 1)] t (fun q => by rw [h1]; exact h2 q) (by simp)
            (h3.trans h1.symm)
          exact ⟨by omega, fun q => by have := g2 q; omega, by have := g3 t (by simp); omega⟩

/-- **ONE LADDER COSTS `n − t` LAYERS** — its rungs plus its Hadamard, all sharing wire `t`. -/
theorem sched_ladderWires (n t : Nat) (ht : t < n) (st : Sched)
    (hb : ∀ q, st.ready q ≤ st.depth)
    (h : st.ready t = st.depth ∨ (0 < n - (t + 1) ∧ st.ready (t + 1) = st.depth)) :
    (schedAll st (ladderWires n t)).depth = st.depth + (n - t)
      ∧ (∀ q, (schedAll st (ladderWires n t)).ready q ≤ st.depth + (n - t))
      ∧ (schedAll st (ladderWires n t)).ready t = st.depth + (n - t) := by
  have hsplit : schedAll st (ladderWires n t)
      = stepAll (schedAll st (rungWires t (n - (t + 1)))) [t] := by
    show (rungWires t (n - (t + 1)) ++ [[t]]).foldl stepAll st = _
    rw [List.foldl_append]
    rfl
  obtain ⟨h1, h2, h3⟩ := sched_rungWires t (n - (t + 1)) st hb h
  rw [hsplit]
  obtain ⟨g1, g2, g3⟩ := stepAll_chain (schedAll st (rungWires t (n - (t + 1)))) [t] t
    (fun q => by rw [h1]; exact h2 q) (by simp) (h3.trans h1.symm)
  refine ⟨by omega, fun q => by have := g2 q; omega, by have := g3 t (by simp); omega⟩

/-- **THE DESCENDING LOOP IS A CHAIN TOO.** After ladder `t`, wire `t` is the busiest wire — and
    ladder `t−1`'s first rung touches exactly `t−1` and `t`. So consecutive ladders cannot overlap
    either, and the whole program is one chain. -/
theorem sched_downWires (n : Nat) : ∀ (k : Nat), k ≤ n → ∀ (st : Sched),
    (∀ q, st.ready q ≤ st.depth) →
    (∀ j, k = j + 1 →
       (st.ready j = st.depth ∨ (0 < n - (j + 1) ∧ st.ready (j + 1) = st.depth))) →
      (schedAll st (downWires n k)).depth
        = st.depth + ((List.range k).foldl (fun acc t => acc + (n - t)) 0) := by
  intro k
  induction k with
  | zero => intro _ st _ _; rfl
  | succ k ih =>
      intro hk st hb hstart
      have hsplit : schedAll st (downWires n (k + 1))
          = schedAll (schedAll st (ladderWires n k)) (downWires n k) := by
        show (ladderWires n k ++ downWires n k).foldl stepAll st = _
        rw [List.foldl_append]
        rfl
      obtain ⟨g1, g2, g3⟩ := sched_ladderWires n k (by omega) st hb (hstart k rfl)
      rw [hsplit, ih (by omega) (schedAll st (ladderWires n k))
            (fun q => by have := g2 q; omega)
            (fun j hj => Or.inr ⟨by omega, by rw [← hj, g3, g1]⟩)]
      rw [g1, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      omega

/-- The number of operations, as the same sum — one per rung, one Hadamard per ladder. -/
theorem length_downWires (n : Nat) : ∀ k, k ≤ n →
    (downWires n k).length = (List.range k).foldl (fun acc t => acc + (n - t)) 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      show (ladderWires n k ++ downWires n k).length = _
      rw [List.length_append, ih (by omega), List.range_succ, List.foldl_append]
      show (rungWires k (n - (k + 1)) ++ [[k]]).length + _ = _
      rw [List.length_append]
      have hlen : ∀ m, (rungWires k m).length = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
            show (rungWires k m ++ [[k, k + 1 + m]]).length = m + 1
            rw [List.length_append, ihm]
            simp
      rw [hlen (n - (k + 1))]
      simp only [List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil]
      omega

/-- The sum in subtraction-free closed form: `2 · Σ_{t<k} (n − t) + k² = 2kn + k`. -/
theorem foldSum_closed (n : Nat) : ∀ k, k ≤ n →
    2 * ((List.range k).foldl (fun acc t => acc + (n - t)) 0) + k * k = 2 * k * n + k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have expand : ∀ F : Nat, 2 * (F + (n - k)) + (k + 1) * (k + 1)
          = (2 * F + k * k) + (2 * (n - k) + 2 * k + 1) := by intro F; ring
      rw [expand, ih (by omega)]
      ring_nf
      omega

/-- **★★★★★ THE R-SPEC, DEPTH — AND THE SPEC'S DEPTH CLAUSE IS FALSE.**

    The ASAP depth of the gadget under the standard schedule is `Σ_{t<n} (n − t)`, and

    ⚠ **that is exactly its operation count**: the schedule extracts NO parallelism whatsoever.
    Every consecutive pair of operations shares a wire — the rungs of one ladder all touch their
    target, the ladder's `H` touches it too, and the next ladder's first rung touches BOTH the old
    target and the new one — so the whole program is a single chain.

    `SPECS.md` §H1 claims `depth: O(n) under the standard schedule`. That is **refuted**: with
    `2·depth = n(n+1)` the depth is Θ(n²), equal to the gate count. `O(n)` is achievable only by
    REORDERING the commuting phase rotations, which is a different circuit order from the one the
    `count` clause is stated about; the spec conflates the two. -/
theorem qft_R_depth (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    circDepth env aenv (elabAt genv aenv (f + 5) env (iqftLadder nv tv jv))
      = (List.range n).foldl (fun acc t => acc + (n - t)) 0 := by
  rw [circDepth, opWires_iqftLadder genv aenv f env nv tv jv htn hjt n hn]
  exact (sched_downWires n n (le_refl n) ⟨fun _ => 0, 0⟩ (fun _ => le_refl 0)
    (fun j _ => Or.inl rfl)).trans (Nat.zero_add _)

/-- **DEPTH = GATE COUNT.** The refutation, in the form that needs no arithmetic: the gadget's
    ASAP depth equals the number of operations it has. -/
theorem qft_R_depth_eq_gateCount (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    circDepth env aenv (elabAt genv aenv (f + 5) env (iqftLadder nv tv jv))
      = (opWires env aenv (elabAt genv aenv (f + 5) env (iqftLadder nv tv jv))).length := by
  rw [qft_R_depth genv aenv f env nv tv jv htn hjt n hn,
    opWires_iqftLadder genv aenv f env nv tv jv htn hjt n hn,
    length_downWires n n (le_refl n)]

/-- **…AND IT IS QUADRATIC.** `2 · depth = n(n+1)`. -/
theorem qft_R_depth_closed (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (nv tv jv : String) (htn : (tv == nv) = false) (hjt : (jv == tv) = false)
    (n : Nat) (hn : (GExpr.var nv).eval env aenv = n) :
    2 * circDepth env aenv (elabAt genv aenv (f + 5) env (iqftLadder nv tv jv)) = n * (n + 1) := by
  rw [qft_R_depth genv aenv f env nv tv jv htn hjt n hn]
  have h := foldSum_closed n n (le_refl n)
  have hr : 2 * n * n + n = n * (n + 1) + n * n := by ring
  omega

/-! ## §10. THE PATH GAPS — what the canonical path cannot express, stated precisely

`NORM.md` §3: anything the path cannot reach is a **merge to be made**, never a second rail. Two
gaps are open after this exercise, and neither is worked around anywhere above. -/

/-- ⚠★★★★ **PATH GAP 1 — `Circ` CANNOT WRITE THE FORWARD QFT, AND `.inv` DOES NOT HELP.**

    `SPECS.md` §H1's `S` also asks for `IQFT_n ∘ QFT_n = id`. The obstruction is exact and is
    proved here, not asserted:

    * `Circ.reverse` is the IDENTITY on `Rz` — reversal does not conjugate a phase; and
    * `Circ.reverseOk` REFUSES `Rz`, so the language itself records `Rz` as outside the fragment
      `.inv` is sound on.

    So `elabAt … (.inv gadget)` reverses the ORDER of the ladder while leaving every phase index
    unchanged: it is not the adjoint. -/
theorem inv_does_not_conjugate_Rz (q k : GExpr) :
    Circ.reverse (Circ.Rz q k) = Circ.Rz q k ∧ Circ.reverseOk (Circ.Rz q k) = false :=
  ⟨rfl, rfl⟩

/-- ⚠★★★ **…AND THE ANGLE SET IS ONE-SIDED.** Every angle `Circ.toBaseCom` can emit for an `Rz`
    leaf is `−π/2^k`, which is STRICTLY NEGATIVE at every `k`. The adjoint of the ladder needs
    `+π/2^k`. So no single `Rz` leaf, at any parameter, is the adjoint of another. -/
theorem rz_angle_neg (k : Nat) : -(Real.pi / (2 : ℝ) ^ k) < 0 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have : (0 : ℝ) < Real.pi / (2 : ℝ) ^ k := div_pos Real.pi_pos h2
  linarith

/-- ★★★ **THE CONSTRUCTIVE HALF OF THE MERGE.** The gap is closable without a new constructor,
    because `Rz` is `diag(1, e^{iλ})` (`U_Rz λ = R 0 0 λ`, `QuantumGate.lean:106`) and therefore
    `2π`-periodic: chaining the phases `−π/2^j` for `j = 0 … k` gives total angle
    `−2π + π/2^k`, which is `+π/2^k` modulo `2π`. This is that arithmetic identity — the piece a
    merge would rest on. What is still MISSING, and is not proved anywhere in this file or the
    tree, is the target-side periodicity lemma `uc_eval (Rz (θ + 2π) q) = uc_eval (Rz θ q)`. -/
theorem rz_chain_angle_sum (k : Nat) :
    ((List.range (k + 1)).foldl (fun acc j => acc + Real.pi / (2 : ℝ) ^ j) 0)
      = 2 * Real.pi - Real.pi / (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num; ring
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih]
      have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      simp only [List.foldl_cons, List.foldl_nil, pow_succ]
      field_simp
      ring

/-! ## §11. VERIFIER GATE

Every public declaration of this module, through the repo's own proof gate: no `sorry`, no
`native_decide`, no new axiom. (`#verify_clean` prints the axiom set it accepted; the build log is
the receipt, and an EXIT code is reported alongside it — a clean print alone is not a build.)

⚠ Gate 1 of the exercise brief also forbids `decide`. There is none: the only closed evaluations in
this file are the two `funbool_to_nat` `rfl`s of §8's counterexample, which are kernel reductions,
not a decision procedure. -/

#verify_clean FormalRV.QParam.ExH.iqftLadder_unfold
#verify_clean FormalRV.QParam.ExH.elab_iqftLadder
#verify_clean FormalRV.QParam.ExH.elab_iqftLadder_zero
#verify_clean FormalRV.QParam.ExH.elab_iqftLadder_capture
#verify_clean FormalRV.QParam.ExH.toBaseCom_rungChain
#verify_clean FormalRV.QParam.ExH.toBaseCom_ladderCell
#verify_clean FormalRV.QParam.ExH.toBaseCom_downFrom
#verify_clean FormalRV.QParam.ExH.iqftLadder_lowers
#verify_clean FormalRV.QParam.ExH.bitRev_eq_applySwapsFrom
#verify_clean FormalRV.QParam.ExH.bitRev_bitRev
#verify_clean FormalRV.QParam.ExH.uc_eval_rungCom
#verify_clean FormalRV.QParam.ExH.uc_eval_ladderCom
#verify_clean FormalRV.QParam.ExH.uc_eval_downCom
#verify_clean FormalRV.QParam.ExH.downCom_acts
#verify_clean FormalRV.QParam.ExH.measFreeB_rungCom
#verify_clean FormalRV.QParam.ExH.measFreeB_downCom
#verify_clean FormalRV.QParam.ExH.circUnitary_iqftLadder
#verify_clean FormalRV.QParam.ExH.qft_S
#verify_clean FormalRV.QParam.ExH.qft_S_entry
#verify_clean FormalRV.QParam.ExH.qft_S_density
#verify_clean FormalRV.QParam.ExH.qft_S_total
#verify_clean FormalRV.QParam.ExH.depth_iqftLadder
#verify_clean FormalRV.QParam.ExH.wires_rungCell
#verify_clean FormalRV.QParam.ExH.qft_A
#verify_clean FormalRV.QParam.ExH.qft_A_gadget
#verify_clean FormalRV.QParam.ExH.cost_unrollAsc_rung
#verify_clean FormalRV.QParam.ExH.cost_ladderCell
#verify_clean FormalRV.QParam.ExH.cost_downFrom
#verify_clean FormalRV.QParam.ExH.cost_iqftLadder
#verify_clean FormalRV.QParam.ExH.rungSum_closed
#verify_clean FormalRV.QParam.ExH.rsum_tail
#verify_clean FormalRV.QParam.ExH.rsum_zero_closed
#verify_clean FormalRV.QParam.ExH.qft_R_count
#verify_clean FormalRV.QParam.ExH.qft_R_count_reading
#verify_clean FormalRV.QParam.ExH.qft_N_moves
#verify_clean FormalRV.QParam.ExH.qft_N_not_identity
#verify_clean FormalRV.QParam.ExH.funbool_gWit
#verify_clean FormalRV.QParam.ExH.funbool_bitRev_gWit
#verify_clean FormalRV.QParam.ExH.qft_N_bitRev_required
#verify_clean FormalRV.QParam.ExH.qft_N_bitRev_required_total
#verify_clean FormalRV.QParam.ExH.stepAll_chain
#verify_clean FormalRV.QParam.ExH.opSupports_rungChain
#verify_clean FormalRV.QParam.ExH.opSupports_ladderCell
#verify_clean FormalRV.QParam.ExH.opSupports_downFrom
#verify_clean FormalRV.QParam.ExH.opWires_iqftLadder
#verify_clean FormalRV.QParam.ExH.sched_rungWires
#verify_clean FormalRV.QParam.ExH.sched_ladderWires
#verify_clean FormalRV.QParam.ExH.sched_downWires
#verify_clean FormalRV.QParam.ExH.length_downWires
#verify_clean FormalRV.QParam.ExH.foldSum_closed
#verify_clean FormalRV.QParam.ExH.qft_R_depth
#verify_clean FormalRV.QParam.ExH.qft_R_depth_eq_gateCount
#verify_clean FormalRV.QParam.ExH.qft_R_depth_closed
#verify_clean FormalRV.QParam.ExH.inv_does_not_conjugate_Rz
#verify_clean FormalRV.QParam.ExH.rz_angle_neg
#verify_clean FormalRV.QParam.ExH.rz_chain_angle_sum

end FormalRV.QParam.ExH
