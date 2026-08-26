/-
  FormalRV.Audit.CainXu2026.Semantic.Prep — the two `if`-celled rows: `cPrepConst` and `cPrepMasked`.
-/
import FormalRV.Audit.CainXu2026.Semantic.QclaBands

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxPrepConstReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cPrepConst"
qparmspec_def cxPrepMaskedReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "cPrepMasked"

/-! ## §6 `cPrepConst` — THE FIRST ROW WHOSE CELL IS AN `if`

    gadget cPrepConst[q: addBase + n](addBase, cst, n):
      for 0 ≤ i < n:
        if (cst >> i) % 2 = 1:
          X(addBase + i)

    spec cPrepConst:
      ∀ y < 2^n .
        requires  addBase + n ≤ dim
        assumes   {{ |y⟩_q[addBase, addBase + n) }}
        ensures   {{ |xorN(n, y, cst)⟩_q[addBase, addBase + n) }}

★★ **THE PREVIOUS DESIGN ALREADY SOLVED THE HARD PART OF THIS ROW, AND IT IS THE `if`.**
`FormalRV/Arithmetic/Corpus/CorpusArithCuccaro.ccPcCell_lower` is the same cell over
`cuccaro.prog`'s `ccPrepareConstRead`, and its docstring states the trap outright:

  ⚠ `(if p then a else b).toBaseCom` is NOT `rfl`-equal to `if p then a.toBaseCom else b.toBaseCom`
    at a symbolic `p` — do the `by_cases` FIRST, then `elab_ite`.

That is quoted, not rediscovered.  ★ The two `ensures` are also the same shape — `xorN(bits, u, cst)`
there, `xorN(n, y, cst)` here — which is the tell that `80_CainXu2026.prog` was transcribed from the
same family.

⚠ WHAT IS **NOT** REUSABLE: `ccPrepareConstRead`'s row goes through §12c's `gateCom` TRANSPLANT
because a `cuccaro_prepareConstRead` GATE exists to transplant from.  Cain–Xu's `cPrepConst` has no
`Gate`-level twin (`FormalRV/Shor/Program/QCLA.lean` validates by `#guard`, not by theorem), so this
row goes through §4 + §5 directly.  The `if` handling transfers; the transplant does not. -/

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

/-! ### §6a THE CIRCUIT — ⚠ the `if` must be split BEFORE `elab_ite`

⚠ FUEL `F+4`: `.call` (1) + `elab_forRange` (1) + the `ite` (1) + the leaf (1).  One more level
than `qclaNotB` and for exactly one reason — the conditional is a term the elaborator must step
through. -/

theorem cPrepConst_cell_lower (dim addBase cst k F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+2) (("i", 0+k) :: env)
        (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
          (Circ.X (GExpr.add (GExpr.lit addBase) (GExpr.var "i"))) Circ.skip)).toBaseCom
        [] dim venv 0
      = some (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k)) else Com.cskip) := by
  rw [Nat.zero_add]
  by_cases hbit : Nat.testBit cst k
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) [] = true :=
      hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    show some (Com.embedU (BaseUCom.X (0 + (addBase + k)))) = _
    simp only [Nat.zero_add]
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) [] = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem cPrepConst_lower (dim addBase cst n F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit n]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k))
                   else Com.cskip)) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => elabAt cxGadgets [] (F+2) (("i", 0+k) :: env)
            (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
              (Circ.X (GExpr.add (GExpr.lit addBase) (GExpr.var "i"))) Circ.skip))
          (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => cPrepConst_cell_lower dim addBase cst k F env venv) n

/-! ### §6b THE ROW -/

/-- ★★★★★★ **`cPrepConst` MEETS ITS PARSED `assumes`/`ensures`.** -/
theorem cPrepConst_correct (F dim addBase cst n : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hab : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hcs : c.lookupVar "cst" = ((cst : ℕ) : ℂ))
    (hdim : addBase + n ≤ dim) :
    specTriple cxPrepConstReq cxDefs (F + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k))
           else Com.cskip)) Com.cskip) := by
  refine specTriple_of_basis_relabel cxPrepConstReq cxDefs (F + (n+1)) c dim _ _ _
    (fun c' => writeBits (strideWires addBase 1 n)
      (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "y"))) (cst % 2^n))
      (fun _ => false))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F + (n+1))
    [("y", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))] c _
  intro jy hjy
  dsimp only
  set cc : Ctx := c.withVar "y" ((jy : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hAB : cc.lookupVar "addBase" = ((addBase : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCS : cc.lookupVar "cst" = ((cst : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hYY : cc.lookupVar "y" = ((jy : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "addBase") = ((addBase : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hAB
  have hEc : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "cst") = ((cst : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCS
  have hEy : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "y") = ((jy : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hYY
  have hw : Band.wires cxDefs (F + (n+1)) cc
      (Band.range Space.q (.var "addBase") (.add (.var "addBase") (.var "n")))
      = strideWires addBase 1 n := by
    rw [wires_range_q cxDefs (F + (n+1)) cc _ _ addBase (addBase + n) (hEa _)
          (valN_add _ _ _ _ _ addBase n (hEa _) (hEn _)),
        show addBase + n - addBase = n by omega]
  have hxorN : toN (SExpr.evalF cxDefs (F + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "y", .var "cst"])) = xorNN n jy cst :=
    valN_toN (xorN_value_gen cxDefs cx_xorN_lookup cx_bit_lookup jy cst n F cc _ _ _
      hEn hEy hEc)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hw, hxorN] at hp
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
    obtain ⟨hlt, hval⟩ := stride_zipIdx_mem addBase 1 n q hq
    subst hqe
    refine ⟨by rw [hval]; exact stride_lt_dim addBase 1 n q.2 dim (by omega) hlt (by omega), ?_⟩
    show writeBits (strideWires addBase 1 n)
        (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "y"))) (cst % 2^n))
        (fun _ => false) q.1 = _
    rw [hval, valN_toN (hEy (F + (n+1))),
        writeBits_stride_at addBase 1 _ (by omega) n _ q.2 hlt,
        testBit_xorNN jy cst n q.2 hlt, nat_xor_eq, Nat.testBit_xor,
        show Nat.testBit (cst % 2^n) q.2 = Nat.testBit cst q.2 by
          simp [Nat.testBit_mod_two_pow, hlt]]
  · have hbasis : basisOf cxDefs (F + (n+1)) cc
        (.ketE (.var "y") (Band.range Space.q (.var "addBase")
          (.add (.var "addBase") (.var "n")))) (fun _ => false)
        = writeBits (strideWires addBase 1 n) jy (fun _ => false) := by
      simp only [basisOf, hw, valN_toN (hEy (F + (n+1)))]
    rw [hbasis, valN_toN (hEy (F + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => if Nat.testBit cst k then update g (addBase + 1 * k) (!g (addBase + 1 * k))
                  else g)
      (List.range n)
      (fun k hk g => by
        have hk' := List.mem_range.mp hk
        show c_eval (if Nat.testBit cst k then Com.embedU (BaseUCom.X (addBase + k))
                     else Com.cskip) (pureOf dim g)
            = pureOf dim (if Nat.testBit cst k
                          then update g (addBase + 1 * k) (!g (addBase + 1 * k)) else g)
        rw [show addBase + 1 * k = addBase + k from by omega]
        by_cases hc : Nat.testBit cst k
        · rw [if_pos hc, if_pos hc]
          exact c_eval_x_basis dim (addBase + k)
            (by have := stride_lt_dim addBase 1 n k dim (by omega) hk' (by omega : addBase + 1 * n ≤ dim)
                omega) g
        · rw [if_neg hc, if_neg hc]; rfl) _]
    rw [constFlip_fold_eq addBase 1 n cst (by omega) jy n (le_refl n)]

theorem cPrepConst_spec_is_about_the_parsed_call (F dim addBase cst n : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hab : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hcs : c.lookupVar "cst" = ((cst : ℕ) : ℂ)) (hdim : addBase + n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+4) env
          (Circ.call "cPrepConst" [GExpr.lit addBase, GExpr.lit cst, GExpr.lit n]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxPrepConstReq cxDefs (F + (n+1)) c dim C :=
  ⟨_, cPrepConst_lower dim addBase cst n G env venv,
     cPrepConst_correct F dim addBase cst n c hn hab hcs hdim⟩

/-- ⚠⚠ ANTI-VACUITY at a mask that is neither all-zeros nor all-ones: `cst = 5 = 0b101` over three
wires, so the `if` genuinely fires on two trips and genuinely does not on the third.  A witness at
`cst = 0` or `cst = 2^n-1` would exercise only one branch of the cell. -/
theorem cPrepConst_is_satisfiable :
    ∃ C : BaseCom 8,
      (elabAt cxGadgets [] 4 [] (Circ.call "cPrepConst"
          [GExpr.lit 1, GExpr.lit 5, GExpr.lit 3] MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple cxPrepConstReq cxDefs (0 + (3+1))
          (ctxOf cxPrepConstReq 8 [("addBase",1),("cst",5),("n",3)]) 8 C :=
  cPrepConst_spec_is_about_the_parsed_call 0 8 1 5 3 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega) 0 [] []

/-! ## §7 `cPrepMasked` — the `if` CELL, NOW WITH A CONTROL WIRE

    gadget cPrepMasked[q: addBase + n](ctrlIdx, addBase, cst, n):
      for 0 ≤ i < n:
        if (cst >> i) % 2 = 1:
          CX(ctrlIdx, addBase + i)

    spec cPrepMasked:
      ∀ y < 2^n . ∀ f < 2 .
        requires  (∀ i < n . ctrlIdx ≠ addBase + i)
                  ∧  addBase + n ≤ dim  ∧  ctrlIdx < dim
        assumes   {{ |f⟩_q[ctrlIdx] ⊗ |y⟩_q[addBase, addBase + n) }}
        ensures   {{ |f⟩_q[ctrlIdx] ⊗ |xorN(n, y, f*cst)⟩_q[addBase, addBase + n) }}

★ `§6`'s cell with the flip made CONDITIONAL on a wire instead of unconditional.  The `assumes` is
a TENSOR whose FIRST factor is a single wire, so the band write sits ON TOP of the control — which
is exactly the shape Rail §9e's `update_writeBits_stride` docstring records
(*"the base state is ARBITRARY, not `fun _ => false`"*).

⚠ THE CONTROL IS READ ON EVERY TRIP, THROUGH THE BAND WRITE.  `ctrlIdx ≠ addBase + i` is what makes
that read stable; without it the `k`-th trip could read a wire an earlier trip had flipped. -/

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

/-! ### §7a THE CIRCUIT -/

theorem cPrepMasked_cell_lower (dim ctrlIdx addBase cst k F : Nat)
    (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+2) (("i", 0+k) :: env)
        (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
          (Circ.CX (GExpr.lit ctrlIdx) (GExpr.add (GExpr.lit addBase) (GExpr.var "i")))
          Circ.skip)).toBaseCom [] dim venv 0
      = some (if Nat.testBit cst k
              then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k)) else Com.cskip) := by
  rw [Nat.zero_add]
  by_cases hbit : Nat.testBit cst k
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) [] = true :=
      hbit
    rw [if_pos hbit, FormalRV.QParam.elab_ite, hp]
    show some (Com.embedU (BaseUCom.CNOT (0 + ctrlIdx) (0 + (addBase + k)))) = _
    simp only [Nat.zero_add]
  · have hp : (GPred.testBit (GExpr.lit cst) (GExpr.var "i")).eval (("i", k) :: env) [] = false := by
      simpa using hbit
    rw [if_neg hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem cPrepMasked_lower (dim ctrlIdx addBase cst n F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "cPrepMasked" [GExpr.lit ctrlIdx, GExpr.lit addBase, GExpr.lit cst,
          GExpr.lit n] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k))
                   else Com.cskip)) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => elabAt cxGadgets [] (F+2) (("i", 0+k) :: env)
            (Circ.ite (GPred.testBit (GExpr.lit cst) (GExpr.var "i"))
              (Circ.CX (GExpr.lit ctrlIdx) (GExpr.add (GExpr.lit addBase) (GExpr.var "i")))
              Circ.skip))
          (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => cPrepMasked_cell_lower dim ctrlIdx addBase cst k F env venv) n

/-! ### §7b THE ROW -/

/-- ★★★★★★ **`cPrepMasked` MEETS ITS PARSED `assumes`/`ensures`.**

⚠ THE `f*cst` IN THE `ensures` IS WHERE THE CONTROL ENTERS THE VALUE, and the binder `∀ f < 2` is
what makes it a MASK rather than a multiplication: at `f ∈ {0,1}` the product is `0` or `cst`, which
is what the circuit computes.  The two instances are discharged by `interval_cases`, and that is
the whole claim — the block is about a single control bit. -/
theorem cPrepMasked_correct (F dim ctrlIdx addBase cst n : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hab : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hcs : c.lookupVar "cst" = ((cst : ℕ) : ℂ))
    (hci : c.lookupVar "ctrlIdx" = ((ctrlIdx : ℕ) : ℂ))
    (hctl : ∀ i, i < n → ctrlIdx ≠ addBase + i)
    (hdim : addBase + n ≤ dim) (hcd : ctrlIdx < dim) :
    specTriple cxPrepMaskedReq cxDefs (F + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k))
           else Com.cskip)) Com.cskip) := by
  have hctl' : ∀ i, i < n → ctrlIdx ≠ addBase + 1 * i := by
    intro i hi; have := hctl i hi; omega
  refine specTriple_of_basis_relabel cxPrepMaskedReq cxDefs (F + (n+1)) c dim _ _ _
    (fun c' => writeBits (strideWires addBase 1 n)
      (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "y")))
        ((if Nat.testBit (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "f"))) 0
          then cst else 0) % 2^n))
      (update (fun _ => false) ctrlIdx
        (Nat.testBit (toN (SExpr.evalF cxDefs (F + (n+1)) c' (SExpr.var "f"))) 0)))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F + (n+1))
    [("y", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))), ("f", some (SExpr.lit 2))] c _
  intro jy hjy jf hjf
  rw [cc_bound] at hjf
  dsimp only
  set cc : Ctx := (c.withVar "y" ((jy : ℕ) : ℂ)).withVar "f" ((jf : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hAB : cc.lookupVar "addBase" = ((addBase : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCS : cc.lookupVar "cst" = ((cst : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCI : cc.lookupVar "ctrlIdx" = ((ctrlIdx : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hYY : cc.lookupVar "y" = ((jy : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hFF : cc.lookupVar "f" = ((jf : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "addBase") = ((addBase : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hAB
  have hEc : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "cst") = ((cst : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCS
  have hEi : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "ctrlIdx") = ((ctrlIdx : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCI
  have hEy : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "y") = ((jy : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hYY
  have hEf : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "f") = ((jf : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hFF
  have hw : Band.wires cxDefs (F + (n+1)) cc
      (Band.range Space.q (.var "addBase") (.add (.var "addBase") (.var "n")))
      = strideWires addBase 1 n := by
    rw [wires_range_q cxDefs (F + (n+1)) cc _ _ addBase (addBase + n) (hEa _)
          (valN_add _ _ _ _ _ addBase n (hEa _) (hEn _)),
        show addBase + n - addBase = n by omega]
  have hwc : Band.wires cxDefs (F + (n+1)) cc (Band.one Space.q (.var "ctrlIdx")) = [ctrlIdx] :=
    wires_one_q cxDefs (F + (n+1)) cc (SExpr.var "ctrlIdx") ctrlIdx (hEi _)
  have hxorN : toN (SExpr.evalF cxDefs (F + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "y", .mul (.var "f") (.var "cst")]))
        = xorNN n jy (jf * cst) :=
    valN_toN (xorN_value_gen cxDefs cx_xorN_lookup cx_bit_lookup jy (jf * cst) n F cc _ _ _
      hEn hEy (fun f => valN_mul _ _ _ _ _ _ _ (hEf f) (hEc f)))
  -- ★ THE MASK IDENTITY, and it is the whole content of the row: at `f < 2` the `.prog`'s
  --   `f*cst` IS the circuit's "flip the whole mask, or nothing".
  have hmask : ∀ j, (if Nat.testBit jf 0 then cst else 0).testBit j = (jf * cst).testBit j := by
    intro j; interval_cases jf <;> simp
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hw, hwc, hxorN, valN_toN (hEf (F + (n+1))), List.mem_append] at hp
    rcases hp with hp | hp
    · -- the CONTROL wire, preserved
      simp only [List.zipIdx, List.map_cons, List.map_nil, List.mem_cons,
                 List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hcd, ?_⟩
      show writeBits (strideWires addBase 1 n) _
          (update (fun _ => false) ctrlIdx
            (Nat.testBit (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "f"))) 0)) ctrlIdx = _
      rw [valN_toN (hEf (F + (n+1))),
          writeBits_stride_off addBase 1 _ n _ ctrlIdx (fun i hi he => hctl' i hi he), update_eq]
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem addBase 1 n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim addBase 1 n q.2 dim (by omega) hlt (by omega), ?_⟩
      show writeBits (strideWires addBase 1 n)
          (Nat.xor (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "y")))
            ((if Nat.testBit (toN (SExpr.evalF cxDefs (F + (n+1)) cc (SExpr.var "f"))) 0
              then cst else 0) % 2^n)) _ q.1 = _
      rw [hval, valN_toN (hEy (F + (n+1))), valN_toN (hEf (F + (n+1))),
          writeBits_stride_at addBase 1 _ (by omega) n _ q.2 hlt,
          testBit_xorNN jy (jf * cst) n q.2 hlt, nat_xor_eq, Nat.testBit_xor,
          show Nat.testBit ((if Nat.testBit jf 0 then cst else 0) % 2^n) q.2
              = Nat.testBit (jf * cst) q.2 by
            rw [Nat.testBit_mod_two_pow, hmask q.2]; simp [hlt]]
  · have hbasis : basisOf cxDefs (F + (n+1)) cc
        (.tensor (.ketE (.var "f") (Band.one Space.q (.var "ctrlIdx")))
                 (.ketE (.var "y") (Band.range Space.q (.var "addBase")
                    (.add (.var "addBase") (.var "n"))))) (fun _ => false)
        = writeBits (strideWires addBase 1 n) jy
            (update (fun _ => false) ctrlIdx (Nat.testBit jf 0)) := by
      simp only [basisOf, hw, hwc, valN_toN (hEy (F + (n+1))), valN_toN (hEf (F + (n+1))),
                 writeBits_one]
    rw [hbasis, valN_toN (hEy (F + (n+1))), valN_toN (hEf (F + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => if Nat.testBit cst k
                  then update g (addBase + 1 * k) (xor (g (addBase + 1 * k)) (g ctrlIdx)) else g)
      (List.range n)
      (fun k hk g => by
        have hk' := List.mem_range.mp hk
        show c_eval (if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctrlIdx (addBase + k))
                     else Com.cskip) (pureOf dim g)
            = pureOf dim (if Nat.testBit cst k
                          then update g (addBase + 1 * k) (xor (g (addBase + 1 * k)) (g ctrlIdx))
                          else g)
        rw [show addBase + 1 * k = addBase + k from by omega]
        by_cases hc : Nat.testBit cst k
        · rw [if_pos hc, if_pos hc]
          exact c_eval_cx_basis dim ctrlIdx (addBase + k) hcd
            (by have := stride_lt_dim addBase 1 n k dim (by omega) hk'
                          (by omega : addBase + 1 * n ≤ dim)
                omega)
            (by have := hctl k hk'; omega) g
        · rw [if_neg hc, if_neg hc]; rfl) _]
    rw [ctrlFlip_fold_eq addBase n cst ctrlIdx hctl' (Nat.testBit jf 0) jy n (le_refl n)]

theorem cPrepMasked_spec_is_about_the_parsed_call (F dim ctrlIdx addBase cst n : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hab : c.lookupVar "addBase" = ((addBase : ℕ) : ℂ))
    (hcs : c.lookupVar "cst" = ((cst : ℕ) : ℂ))
    (hci : c.lookupVar "ctrlIdx" = ((ctrlIdx : ℕ) : ℂ))
    (hctl : ∀ i, i < n → ctrlIdx ≠ addBase + i)
    (hdim : addBase + n ≤ dim) (hcd : ctrlIdx < dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+4) env
          (Circ.call "cPrepMasked" [GExpr.lit ctrlIdx, GExpr.lit addBase, GExpr.lit cst,
            GExpr.lit n] MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxPrepMaskedReq cxDefs (F + (n+1)) c dim C :=
  ⟨_, cPrepMasked_lower dim ctrlIdx addBase cst n G env venv,
     cPrepMasked_correct F dim ctrlIdx addBase cst n c hn hab hcs hci hctl hdim hcd⟩

/-- ⚠⚠ ANTI-VACUITY, again at a mask that fires on some trips and not others (`cst = 5`), and with
the control BELOW the band (`ctrlIdx = 0`, band at `1..3`) so `hctl` is met by a real separation. -/
theorem cPrepMasked_is_satisfiable :
    ∃ C : BaseCom 8,
      (elabAt cxGadgets [] 4 [] (Circ.call "cPrepMasked"
          [GExpr.lit 0, GExpr.lit 1, GExpr.lit 5, GExpr.lit 3] MapExpr.idM)).toBaseCom
          [] 8 [] 0 = some C
      ∧ specTriple cxPrepMaskedReq cxDefs (0 + (3+1))
          (ctxOf cxPrepMaskedReq 8 [("ctrlIdx",0),("addBase",1),("cst",5),("n",3)]) 8 C :=
  cPrepMasked_spec_is_about_the_parsed_call 0 8 0 1 5 3 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by intro i hi; omega) (by omega) (by omega) 0 [] []

end FormalRV.Audit.CainXu2026.SemanticProof
