/-
  FormalRV.QParamSpec.Basis.ConstPrepBasis — ★★★★★ **THE CONSTANT-MASK PREP, SHARED.**

  ⚠⚠ `cPrepConst` and `cPrepMasked` are BYTE-IDENTICAL in `CainXu2026.prog` and
  `GE2021.prog`, and BOTH papers' `mulInPlaceConst` / `mulFromLowConst` reach `cPrepMasked`
  through `ctrlAddConst`.  A paper lane must never import another paper lane, so the part that does
  not mention a gadget table lives here.

  ★ WHAT IS HERE: the two FOLD identities (`m` trips of a masked flip xor in the mask's low `m`
  bits — unconditional, and control-gated), the CELL lowering (which mentions no gadget table at
  all: the cell is an `ite` over two leaves), and the LOOP lowering over an arbitrary `genv` with
  the one call-unfolding `rfl` as a hypothesis.

  ⚠ THE `if` MUST BE SPLIT BEFORE `elab_ite`.  `(if p then a else b).toBaseCom` is NOT `rfl`-equal
  to `if p then a.toBaseCom else b.toBaseCom` at a symbolic `p`; do the `by_cases` FIRST.  That is
  quoted from the row that discovered it, not rediscovered.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Basis.Rail

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisConstPrep

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

/-! ## §1 THE TWO FOLD IDENTITIES -/

/-- ★★★★★ **`m` TRIPS OF A CONSTANT-MASKED FLIP XOR IN THE MASK'S LOW `m` BITS.**

★ `notB_fold_eq` is the `cst = 2^n - 1` case of this, but NOT an instance of it: there the cell is
an unconditional `update` and here it is an `if`, so the two `act` functions differ as TERMS and
`c_eval_loop_basis` needs the one the circuit actually produces.  Kept apart deliberately. -/
theorem constFlip_fold_eq (a st n cst : Nat) (hst : 0 < st) (y : Nat) :
    ∀ m, m ≤ n →
      (List.range m).foldl
          (fun g k => if Nat.testBit cst k then update g (a + st * k) (!g (a + st * k)) else g)
          (writeBits (strideWires a st n) y (fun _ => false))
        = writeBits (strideWires a st n) (Nat.xor y (cst % 2^m)) (fun _ => false) := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.mod_one, nat_xor_eq, Nat.xor_zero]
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      -- the two masks differ ONLY at bit `M`, and the cell fires exactly when `cst` has it set.
      have hb : ∀ i, i ≠ M → Nat.testBit (cst % 2^(M+1)) i = Nat.testBit (cst % 2^M) i := by
        intro i hi
        simp only [Nat.testBit_mod_two_pow]
        have : (decide (i < M + 1)) = (decide (i < M)) := by
          simp only [decide_eq_decide]; omega
        rw [this]
      have hbM : Nat.testBit (cst % 2^(M+1)) M = Nat.testBit cst M := by
        simp [Nat.testBit_mod_two_pow]
      have hbM' : Nat.testBit (cst % 2^M) M = false := by
        simp [Nat.testBit_mod_two_pow]
      by_cases hc : Nat.testBit cst M
      · rw [if_pos hc]
        funext x
        by_cases hx : ∃ i, i < n ∧ x = a + st * i
        · obtain ⟨i, hi, rfl⟩ := hx
          rw [writeBits_stride_at a st _ hst n _ i hi]
          by_cases hiM : i = M
          · subst hiM
            rw [update_eq, writeBits_stride_at a st _ hst n _ i hi,
                nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hbM', hbM, hc]
            simp
          · have hne : a + st * i ≠ a + st * M := by
              intro he; exact hiM (Nat.eq_of_mul_eq_mul_left hst (by omega))
            rw [update_neq _ _ _ _ hne, writeBits_stride_at a st _ hst n _ i hi,
                nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hb i hiM]
        · simp only [not_exists, not_and] at hx
          rw [update_neq _ _ _ _ (fun he => absurd he (hx M (by omega))),
              writeBits_stride_off a st _ n _ x (fun i hi he => absurd he (hx i hi)),
              writeBits_stride_off a st _ n _ x (fun i hi he => absurd he (hx i hi))]
      · rw [if_neg hc]
        refine writeBits_stride_congr a st n hst _ _ _ ?_
        intro j hj
        rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor]
        by_cases hjM : j = M
        · -- ⚠ `rw [hjM]`, NOT `subst`: `subst` eliminates `M` in favour of `j`, and then every
          --   `hbM`/`hbM'` in scope is about a name that no longer exists.
          rw [hjM, hbM', hbM, (by simpa using hc : Nat.testBit cst M = false)]
        · rw [hb j hjM]

/-- ★★★★★ **`m` TRIPS OF A CONTROL-GATED, CONSTANT-MASKED FLIP.**  The band ends up xored with
`(if d then cst else 0)`'s low `m` bits — the control multiplies the whole mask, which is exactly
what the `.prog`'s `f*cst` says. -/
theorem ctrlFlip_fold_eq (a n cst ctl : Nat) (hctl : ∀ i, i < n → ctl ≠ a + 1 * i)
    (d : Bool) (y : Nat) :
    ∀ m, m ≤ n →
      (List.range m).foldl
          (fun g k => if Nat.testBit cst k
                      then update g (a + 1 * k) (xor (g (a + 1 * k)) (g ctl)) else g)
          (writeBits (strideWires a 1 n) y (update (fun _ => false) ctl d))
        = writeBits (strideWires a 1 n) (Nat.xor y ((if d then cst else 0) % 2^m))
            (update (fun _ => false) ctl d) := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.mod_one, nat_xor_eq, Nat.xor_zero]
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      -- ★ the CONTROL survives the band write, on every trip — this is what `hctl` buys.
      have hctlv : ∀ V : Nat, writeBits (strideWires a 1 n) V
            (update (fun _ => false) ctl d) ctl = d := by
        intro V
        rw [writeBits_stride_off a 1 V n _ ctl (fun i hi he => hctl i hi he), update_eq]
      have hb : ∀ i, i ≠ M →
          Nat.testBit ((if d then cst else 0) % 2^(M+1)) i
            = Nat.testBit ((if d then cst else 0) % 2^M) i := by
        intro i hi
        simp only [Nat.testBit_mod_two_pow]
        have : (decide (i < M + 1)) = (decide (i < M)) := by
          simp only [decide_eq_decide]; omega
        rw [this]
      have hbM : Nat.testBit ((if d then cst else 0) % 2^(M+1)) M
          = Nat.testBit (if d then cst else 0) M := by
        simp [Nat.testBit_mod_two_pow]
      have hbM' : Nat.testBit ((if d then cst else 0) % 2^M) M = false := by
        simp [Nat.testBit_mod_two_pow]
      by_cases hc : Nat.testBit cst M
      · rw [if_pos hc, hctlv]
        funext x
        by_cases hx : ∃ i, i < n ∧ x = a + 1 * i
        · obtain ⟨i, hi, rfl⟩ := hx
          rw [writeBits_stride_at a 1 _ (by omega) n _ i hi]
          by_cases hiM : i = M
          · rw [hiM, update_eq, writeBits_stride_at a 1 _ (by omega) n _ M (by omega),
                nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hbM', hbM]
            cases d <;> simp [hc]
          · have hne : a + 1 * i ≠ a + 1 * M := by omega
            rw [update_neq _ _ _ _ hne, writeBits_stride_at a 1 _ (by omega) n _ i hi,
                nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, hb i hiM]
        · simp only [not_exists, not_and] at hx
          rw [update_neq _ _ _ _ (fun he => absurd he (hx M (by omega))),
              writeBits_stride_off a 1 _ n _ x (fun i hi he => absurd he (hx i hi)),
              writeBits_stride_off a 1 _ n _ x (fun i hi he => absurd he (hx i hi))]
      · rw [if_neg hc]
        refine writeBits_stride_congr a 1 n (by omega) _ _ _ ?_
        intro j hj
        rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor]
        by_cases hjM : j = M
        · rw [hjM, hbM', hbM]
          cases d <;> simp [(by simpa using hc : Nat.testBit cst M = false)]
        · rw [hb j hjM]

/-! ## §2 THE LOWERINGS

★ The CELL lowering mentions no gadget table — the cell is an `ite` over two leaves — so it is
stated once, unconditionally.  The LOOP lowering does need one `rfl` about a particular table (that
`genv` really defines this gadget with this body), and that is its `hcall` hypothesis. -/

theorem cPrepConst_cell_lower_gen {aenv : ArrEnv} (genv : GadgetEnv) (dim addBase cst k F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt genv aenv (F+2) (("i", 0+k) :: env)
        (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
          (Circ.X (GExpr.add (GExpr.lit addBase) (GExpr.var "i"))) Circ.skip)).toBaseCom
        aenv dim venv 0
      = some (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k)) else Com.cskip) := by
  rw [Nat.zero_add]
  by_cases hbit : Nat.testBit cst k
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) aenv = true :=
      hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    show some (Com.embedU (BaseUCom.X (0 + (addBase + k)))) = _
    simp only [Nat.zero_add]
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) aenv = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem cPrepMasked_cell_lower_gen {aenv : ArrEnv} (genv : GadgetEnv) (dim ctrlIdx addBase cst k F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt genv aenv (F+2) (("i", 0+k) :: env)
        (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
          (Circ.CX (GExpr.lit ctrlIdx) (GExpr.add (GExpr.lit addBase) (GExpr.var "i")))
          Circ.skip)).toBaseCom aenv dim venv 0
      = some (if Nat.testBit cst k
              then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k)) else Com.cskip) := by
  rw [Nat.zero_add]
  by_cases hbit : Nat.testBit cst k
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) aenv = true :=
      hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    show some (Com.embedU (BaseUCom.CNOT (0 + ctrlIdx) (0 + (addBase + k)))) = _
    simp only [Nat.zero_add]
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) aenv = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

/-- ★ the constant-mask prep, lowered.  ⚠ FUEL `F+4`: `.call` (1) + `elab_forRange` (1) + the
`ite` (1) + the leaf (1).  The conditional is a term the elaborator must step through. -/
theorem cPrepConst_lower_gen {aenv : ArrEnv} (genv : GadgetEnv) (dim addBase cst n F : Nat)
    (env venv : List (String × Nat))
    (hcall : elabAt genv aenv (F+4) env
        (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit n] MapExpr.idM)
      = FormalRV.QParam.unrollAsc
          (fun k => elabAt genv aenv (F+2) (("i", 0+k) :: env)
            (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
              (Circ.X (GExpr.add (GExpr.lit addBase) (GExpr.var "i"))) Circ.skip))
          (n - 0)) :
    (elabAt genv aenv (F+4) env
        (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit n]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k))
                   else Com.cskip)) Com.cskip) := by
  rw [hcall, Nat.sub_zero]
  exact toBaseCom_unrollAsc aenv dim venv 0 _ _
    (fun k => cPrepConst_cell_lower_gen genv dim addBase cst k F env venv) n

/-- ★ the control-gated mask prep, lowered. -/
theorem cPrepMasked_lower_gen {aenv : ArrEnv} (genv : GadgetEnv) (dim ctrlIdx addBase cst n F : Nat)
    (env venv : List (String × Nat))
    (hcall : elabAt genv aenv (F+4) env
        (Circ.call "cPrepMasked"
          [GExpr.lit ctrlIdx, GExpr.lit addBase, GExpr.lit cst, GExpr.lit n] MapExpr.idM)
      = FormalRV.QParam.unrollAsc
          (fun k => elabAt genv aenv (F+2) (("i", 0+k) :: env)
            (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
              (Circ.CX (GExpr.lit ctrlIdx) (GExpr.add (GExpr.lit addBase) (GExpr.var "i")))
              Circ.skip))
          (n - 0)) :
    (elabAt genv aenv (F+4) env
        (Circ.call "cPrepMasked" [GExpr.lit ctrlIdx, GExpr.lit addBase, GExpr.lit cst,
          GExpr.lit n] MapExpr.idM)).toBaseCom aenv dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k))
                   else Com.cskip)) Com.cskip) := by
  rw [hcall, Nat.sub_zero]
  exact toBaseCom_unrollAsc aenv dim venv 0 _ _
    (fun k => cPrepMasked_cell_lower_gen genv dim ctrlIdx addBase cst k F env venv) n

end FormalRV.QParamSpec.BasisConstPrep

-- reparse-2026-08-29
