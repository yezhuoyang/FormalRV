import FormalRV.Audit.Textbook.Semantic.Composition.Proof.ChainRows

/-!
# `prepConst`, `prepMasked` and the first composite `condAdd`

The `prepConst` row `prepConst_correct`, the first consumer of the transplant driver; the
`prepMasked` row `prepMasked_correct`, whose `assumes` is a tensor, with its fold stated pointwise
for composites; the locality of the Cuccaro chains to their block; and the composite lowering
`condAdd = prepMasked ⨾ adder ⨾ prepMasked` with its row `condAdd_correct`.
-/

open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §N.10 The `prepConst` row — the first consumer of §12c, the transplant driver

```
gadget prepConst[q: base + 2*bits + 1](bits, base, cst):
  for 0 <= b < bits:
    if (cst >> b) % 2 = 1:
      X(base+2*b+2)
```

The predicate parses to a dedicated `GPred.testBit (var "cst") (var "b")`, and `GPred.eval`
makes it literally `Nat.testBit C k`.  At a symbolic `cst` it does not reduce, so unlike
`gidneyLast` / `gidneyForwardProp`, no `cases` on the index helps.  The cell is instead defined with
the same `if`, and `hg` goes through by `by_cases` + `elab_ite`.  That is the general recipe for a
compile-time branch on a parameter rather than on the loop index.

`(if p then a else b).toBaseCom` is not `rfl`-equal to `if p then a.toBaseCom else b.toBaseCom`
at a symbolic `p`: pushing a function through an `ite` needs the case split, so the `by_cases`
comes first, then `elab_ite`.

The row goes through `specTriple_of_gate_transplant` (§12c), so it needs no loop induction: the
`ensures` value `xorN bits u C` is false at every intermediate step (`xorN k` zeroes the bits above
`k`; the partial state does not), and a hand-rolled proof would need the partial-value invariant
`xorLow`.  Instead the loop is lowered to one `Gate` by `pcFold_eq_gateCom`, and
`cuccaro_prepareConstRead_at_read` (`CuccaroAddConst.lean`) is read per cell; the cell `pcCell` and
`pcFold_eq_gateCom` are in `Arithmetic/Corpus/CorpusArithCuccaroRail`.  What the row owes
is `TRANSPLANT.md`'s two obligations:
  (A) the encoding bridge, `simp only [basisOf, wires_pc]`, one line, because `basisOf`'s `.ketE`
      arm is a `writeBits` of the same value;
  (B) the existing theorem per cell, 5 lines, of which 4 are index arithmetic.
`Gate.WellTyped` is `cuccaro_prepareConstRead_wellTyped`, and no `c_eval` step appears in this
file.  `xorLow`/`testBit_xorLow` remain because `prepMasked` (§N.11) states its fold with them. -/

/-! ## the value the `ensures` names

`xorLow` and `testBit_xorLow` are NOT `prepConst`'s.  `prepMasked` (§N.11) runs the SAME loop
under an external control and states its fold with them (`pm_fold`, `:2867`), so they stay here
even though `prepConst` itself no longer needs them. -/

theorem testBit_xorLow (u C : Nat) :
    ∀ (k j : Nat), Nat.testBit (xorLow k u C) j
      = (Nat.testBit u j ^^ (if j < k then Nat.testBit C j else false)) := by
  intro k
  induction k with
  | zero => intro j; simp [xorLow]
  | succ m ih =>
      intro j
      show Nat.testBit (if Nat.testBit C m then (xorLow m u C) ^^^ 2^m else xorLow m u C) j = _
      by_cases hb : Nat.testBit C m
      · rw [ite_eq_left hb, Nat.testBit_xor, Nat.testBit_two_pow, ih j]
        by_cases hjm : j = m
        · subst hjm; simp [hb]
        · have h1 : ¬ (m = j) := by omega
          rw [decide_eq_false h1]
          by_cases hlt : j < m
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]; simp
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]; simp
      · rw [ite_eq_right hb, ih j]
        by_cases hjm : j = m
        · subst hjm
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          simp only [Bool.not_eq_true] at hb
          rw [hb]
        · by_cases hlt : j < m
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]

abbrev pcBody : Circ :=
  Circ.ite (GPred.testBit (GExpr.var "cst") (GExpr.var "b"))
    (Circ.X (GExpr.add (GExpr.add (GExpr.var "base") (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
              (GExpr.lit 2)))
    Circ.skip

theorem pcCell_lower_F (dim bits B C k F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6) [("b", 0+k), ("bits", bits), ("base", B), ("cst", C)]
        pcBody).toBaseCom [] dim [("bits", bits), ("base", B), ("cst", C)] 0
      = some (pcCell dim 0 B C k) := by
  rw [Nat.zero_add]
  unfold pcCell
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.var "cst") (GExpr.var "b")).eval
        [("b", k), ("bits", bits), ("base", B), ("cst", C)] [] = true := hbit
    rw [ite_eq_left hbit, FormalRV.QParam.elab_ite, hp]
    rfl
  · have hp : (GPred.testBit (GExpr.var "cst") (GExpr.var "b")).eval
        [("b", k), ("bits", bits), ("base", B), ("cst", C)] [] = false := by
      simpa using! hbit
    rw [ite_eq_right hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem pcCell_lower_G (dim B C k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
        (pcBodyL B C)).toBaseCom [] dim venv 0
      = some (pcCell dim 0 B C k) := by
  rw [Nat.zero_add]
  unfold pcCell
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = true := hbit
    rw [ite_eq_left hbit, FormalRV.QParam.elab_ite, hp]
    rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = false := by
      simpa using! hbit
    rw [ite_eq_right hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem prepConst_lower_G (dim bits B C F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "prepConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit C]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pcCell dim 0 B C k)) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
            (pcBodyL B C)) bits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => pcCell_lower_G dim B C k F env venv) bits

theorem prepConst_lower_F (dim bits B C F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) [("bits", bits), ("base", B), ("cst", C)]
        (Circ.call "prepConst" [GExpr.var "bits", GExpr.var "base", GExpr.var "cst"]
          MapExpr.idM)).toBaseCom [] dim [("bits", bits), ("base", B), ("cst", C)] 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pcCell dim 0 B C k)) Com.cskip) :=
  prepConst_lower_G dim bits B C F _ _

theorem prepConst_lower (dim bits B C : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("bits", bits), ("base", B), ("cst", C)]
        (Circ.call "prepConst" [GExpr.var "bits", GExpr.var "base", GExpr.var "cst"]
          MapExpr.idM)).toBaseCom [] dim [("bits", bits), ("base", B), ("cst", C)] 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pcCell dim 0 B C k)) Com.cskip) :=
  prepConst_lower_F dim bits B C 0

theorem prepConst_binders : shPrepConstReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits")))] := rfl

theorem prepConst_assumes : shPrepConstReq.assumes
    = some { ket := .w (Writer.ketE (.var "u")
        (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
          (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits"))) (.lit 1))
          (.lit 2))) } := rfl

theorem prepConst_ensures : shPrepConstReq.ensures
    = some { ket := .w (Writer.ketE (SExpr.app "xorN" [.var "bits", .var "u", .var "cst"])
        (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
          (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits"))) (.lit 1))
          (.lit 2))) } := rfl

set_option maxHeartbeats 4000000 in
theorem prepConst_correct (F : Nat) (c : Ctx) (dim bits B C : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hdim : B + 2*bits + 1 ≤ dim) :
    specTriple shPrepConstReq shDefs (F + (bits+1)) c dim
      (gateCom dim (cuccaro_prepareConstRead bits B C)) := by
  refine specTriple_of_gate_transplant shPrepConstReq shDefs (F + (bits+1)) c dim
    (cuccaro_prepareConstRead bits B C) _ _
    (fun c' => writeBits (strideWires (B+2) 2 bits)
        (toN (SExpr.evalF shDefs (F + (bits+1)) c' (.var "u"))) (fun _ => false))
    prepConst_assumes prepConst_ensures rfl rfl
    (cuccaro_prepareConstRead_wellTyped bits B C dim (by omega)) ?_
  rw [prepConst_binders]
  intro ju hju
  set cc := c.withVar "u" ((ju : Nat) : ℂ) with hccx
  have hb : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "base") = (B : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hbc)
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)
  have hC : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "cst") = (C : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hcc)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hXN : toN (SExpr.evalF shDefs (F + (bits+1)) cc
      (SExpr.app "xorN" [.var "bits", .var "u", .var "cst"])) = xorNN bits ju C :=
    valN_toN (sh_xorN_value ju C bits F cc _ _ _ hn hu hC)
  refine ⟨?_, ?_⟩
  · -- (A) THE ENCODING BRIDGE.  `basisOf`'s `.ketE` arm IS a `writeBits` of exactly this value
    --     (`QParamMeaning.lean:90`), so the bridge is the BAND rewrite and nothing else.
    simp only [basisOf, wires_pc shDefs (F + (bits+1)) cc B bits (hb _) (hn _)]
  · -- (B) THE OLD THEOREM, PER CELL.  `cuccaro_prepareConstRead_at_read` (`CuccaroAddConst.lean:82`)
    --     IS the content; the corpus supplies only the band index and the `define` value.
    intro p hp
    simp only [writerCells, wires_pc shDefs (F + (bits+1)) cc B bits (hb _) (hn _), hXN,
               List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
    refine ⟨by simp only [hqe]; omega, ?_⟩
    -- the two shelves index the SAME wire in two spellings: `cuccaro_prepareConstRead_at_read`
    --   wants `B + 2*j + 2` (the prior design's read position) and `writeBits_stride_at` wants
    --   `(B+2) + 2*j` (a stride band from `B+2`).  Both `rw`s are needed, in this order.
    simp only [hqe, valN_toN (hu _)]
    rw [show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega,
        cuccaro_prepareConstRead_at_read bits B C q.2 hlt,
        show B + 2 * q.2 + 2 = B + 2 + 2 * q.2 by omega,
        writeBits_stride_at (B+2) 2 ju (by omega) bits (fun _ => false) q.2 hlt,
        testBit_xorNN ju C bits q.2 hlt]

theorem prepConst_meets_its_spec (F : Nat) (c : Ctx) (dim bits B C : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hdim : B + 2*bits + 1 ≤ dim) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] 8 [("bits", bits), ("base", B), ("cst", C)]
            (Circ.call "prepConst" [GExpr.var "bits", GExpr.var "base", GExpr.var "cst"]
              MapExpr.idM)).toBaseCom [] dim [("bits", bits), ("base", B), ("cst", C)] 0
              = some Cm) :
    specTriple shPrepConstReq shDefs (F + (bits+1)) c dim Cm := by
  rw [prepConst_lower, pcFold_eq_gateCom] at hC2
  cases hC2
  exact prepConst_correct F c dim bits B C hnc hbc hcc hdim

/-- ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering. -/
theorem prepConst_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((3 : Nat) : ℂ)) :
    specTriple shPrepConstReq shDefs (F + (2+1)) c 5
      (gateCom 5 (cuccaro_prepareConstRead 2 0 3)) :=
  prepConst_meets_its_spec F c 5 2 0 3 hnc hbc hcc (by omega) _
    (by rw [prepConst_lower 5 2 0 3, pcFold_eq_gateCom])

/-! ## §N.11 The `prepMasked` row, whose `assumes` is a tensor

```
gadget prepMasked[q: base + 2*bits + 1](bits, base, cst, flag):
  for 0 <= b < bits:
    if (cst >> b) % 2 = 1:
      CX(flag, base+2*b+2)
```

`prepConst` (§N.10) with the `X` replaced by a `CX` off an external control.  Three things differ,
and all three are the general shape of a controlled gadget:

1. The base state is not `fun _ => false`.  The `assumes` is `|f⟩_q[flag] ⊗ |u⟩_band` and
   `basisOf (.tensor l r) = basisOf r ∘ basisOf l`, so the band write sits on top of the control
   write; §9e's `update_writeBits_stride` is stated at an arbitrary base.
2. The control value is invariant.  Every cell writes a band wire, and `flag` is off the band by
   the block's own `requires` (`∀ i < bits . flag ≠ base + 2*i + 2`), so `writeBits_stride_off`
   carries `init flag` through the whole fold.  Without that `requires` the row is false, not
   merely unprovable: a `flag` inside the band would be flipped by its own cascade.
3. The loop's constant is the product `f * cst`, not `cst`.  Rather than case-split the whole row
   on `f`, `pm_fold` takes the constant abstractly with
   `hCm : ∀ k, Nat.testBit Cm k = (Nat.testBit C k && init flag)` — one hypothesis that says
   "the branch fires iff the control is set".  The caller discharges it at `Cm := f * cst` by
   `interval_cases f` (the binder gives `f < 2`), and the loop value is then literally the
   `xorN(bits, u, f * cst)` the spec asks for, with no second bridge. -/

/-! ## the cell and its action -/

noncomputable def pmCell (dim off B C FL : Nat) (k : Nat) : BaseCom dim :=
  if Nat.testBit C k then Com.embedU (BaseUCom.CNOT (off + FL) (off + (B + 2*k + 2)))
  else Com.cskip

def pmAct (B C FL : Nat) (k : Nat) (f : BasisFn) : BasisFn :=
  if Nat.testBit C k then update f (B + 2*k + 2) (xor (f (B + 2*k + 2)) (f FL)) else f

theorem pmCell_basis (dim B C FL k : Nat) (ht : B + 2*k + 2 < dim) (hf : FL < dim)
    (hne : FL ≠ B + 2*k + 2) (f : BasisFn) :
    c_eval (pmCell dim 0 B C FL k) (pureOf dim f) = pureOf dim (pmAct B C FL k f) := by
  unfold pmCell pmAct
  by_cases hb : Nat.testBit C k
  · rw [ite_eq_left hb, ite_eq_left hb]
    have e1 : (0 : Nat) + FL = FL := by omega
    have e2 : (0 : Nat) + (B + 2*k + 2) = B + 2*k + 2 := by omega
    rw [e1, e2]
    exact c_eval_cx_basis dim FL (B + 2*k + 2) hf ht hne f
  · rw [ite_eq_right hb, ite_eq_right hb]
    exact c_eval_cskip_pure f

/-! ### the fold, pointwise — the form a composite needs

The band form below says what the loop does to a state that IS a band write.  A composite's
mid-state is not: after `condAdd`'s adder runs, the `a` register holds `f * cst` but the whole
state is `Gate.applyNat …`, not a `writeBits`.  So the primitive characterisation has to be
POINTWISE — what the loop does at ONE wire, from ANY state — and the band form is then a
corollary of it rather than the other way round. -/

/-- ONE cell, at its own wire. -/
theorem pmAct_at (B C FL m : Nat) (X : BasisFn) :
    pmAct B C FL m X (B + 2*m + 2) = xor (X (B + 2*m + 2)) (Nat.testBit C m && X FL) := by
  unfold pmAct
  by_cases hb : Nat.testBit C m
  · rw [ite_eq_left hb, update_eq, hb]; simp
  · rw [ite_eq_right hb]
    simp only [Bool.not_eq_true] at hb
    rw [hb]; simp

/-- ONE cell, anywhere else. -/
theorem pmAct_off (B C FL m : Nat) (X : BasisFn) (w : Nat) (h : w ≠ B + 2*m + 2) :
    pmAct B C FL m X w = X w := by
  unfold pmAct
  by_cases hb : Nat.testBit C m
  · rw [ite_eq_left hb, update_neq _ _ _ _ h]
  · rw [ite_eq_right hb]

theorem pm_fold_off (B C FL : Nat) (g : BasisFn) (w : Nat) :
    ∀ k, (∀ i, i < k → w ≠ B + 2*i + 2) →
      ((List.range k).foldl (fun h i => pmAct B C FL i h) g) w = g w := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
      intro hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show (pmAct B C FL m _) w = g w
      rw [pmAct_off B C FL m _ w (hw m (by omega))]
      exact ih (fun i hi => hw i (by omega))

theorem pm_fold_at (B C FL : Nat) (g : BasisFn) :
    ∀ k j, j < k → (∀ i, i < k → FL ≠ B + 2*i + 2) →
      ((List.range k).foldl (fun h i => pmAct B C FL i h) g) (B + 2*j + 2)
        = xor (g (B + 2*j + 2)) (Nat.testBit C j && g FL) := by
  intro k
  induction k with
  | zero => intro j hj _; omega
  | succ m ih =>
      intro j hj hFL
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show (pmAct B C FL m _) (B + 2*j + 2) = _
      by_cases hjm : j = m
      · subst hjm
        rw [pmAct_at B C FL j _,
            pm_fold_off B C FL g _ j (fun i hi => by omega),
            pm_fold_off B C FL g FL j (fun i hi => hFL i (by omega))]
      · rw [pmAct_off B C FL m _ _ (by omega)]
        exact ih j (by omega) (fun i hi => hFL i (by omega))

/-- the BAND form, now a COROLLARY of the pointwise pair. -/
theorem pm_fold (B C FL bits u : Nat) (init : BasisFn) (Cm : Nat)
    (hCm : ∀ k, Nat.testBit Cm k = (Nat.testBit C k && init FL))
    (hoff : ∀ i, i < bits → FL ≠ (B+2) + 2*i) :
    ∀ k, k ≤ bits →
      (List.range k).foldl (fun g i => pmAct B C FL i g)
          (writeBits (strideWires (B+2) 2 bits) u init)
        = writeBits (strideWires (B+2) 2 bits) (xorLow k u Cm) init := by
  intro k hk
  funext w
  have hFLk : ∀ i, i < k → FL ≠ B + 2*i + 2 := fun i hi => by
    have := hoff i (by omega); omega
  have hbaseFL : writeBits (strideWires (B+2) 2 bits) u init FL = init FL :=
    writeBits_stride_off (B+2) 2 u bits init FL hoff
  by_cases hw : ∃ j, j < bits ∧ w = B + 2*j + 2
  · obtain ⟨j, hj, rfl⟩ := hw
    have e : B + 2*j + 2 = (B+2) + 2*j := by omega
    have hbase : writeBits (strideWires (B+2) 2 bits) u init (B + 2*j + 2) = Nat.testBit u j := by
      rw [e]; exact writeBits_stride_at (B+2) 2 u (by omega) bits init j hj
    have hrhs : writeBits (strideWires (B+2) 2 bits) (xorLow k u Cm) init (B + 2*j + 2)
        = Nat.testBit (xorLow k u Cm) j := by
      rw [e]; exact writeBits_stride_at (B+2) 2 _ (by omega) bits init j hj
    rw [hrhs, testBit_xorLow]
    by_cases hjk : j < k
    · rw [pm_fold_at B C FL _ k j hjk hFLk, hbase, hbaseFL, ite_eq_left hjk, hCm j]
    · rw [pm_fold_off B C FL _ _ k (fun i hi => by omega), hbase, ite_eq_right hjk]
      simp
  · push_neg at hw
    rw [pm_fold_off B C FL _ w k (fun i hi => hw i (by omega)),
        writeBits_stride_off (B+2) 2 u bits init w (fun i hi => by have := hw i hi; omega),
        writeBits_stride_off (B+2) 2 _ bits init w (fun i hi => by have := hw i hi; omega)]

abbrev pmBody : Circ :=
  Circ.ite (GPred.testBit (GExpr.var "cst") (GExpr.var "b"))
    (Circ.CX (GExpr.var "flag")
      (GExpr.add (GExpr.add (GExpr.var "base") (GExpr.mul (GExpr.lit 2) (GExpr.var "b")))
        (GExpr.lit 2)))
    Circ.skip

theorem pmCell_lower_F (dim bits B C FL k F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6)
        [("b", 0+k), ("bits", bits), ("base", B), ("cst", C), ("flag", FL)]
        pmBody).toBaseCom [] dim
          [("bits", bits), ("base", B), ("cst", C), ("flag", FL)] 0
      = some (pmCell dim 0 B C FL k) := by
  rw [Nat.zero_add]
  unfold pmCell
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.var "cst") (GExpr.var "b")).eval
        [("b", k), ("bits", bits), ("base", B), ("cst", C), ("flag", FL)] [] = true := hbit
    rw [ite_eq_left hbit, FormalRV.QParam.elab_ite, hp]
    rfl
  · have hp : (GPred.testBit (GExpr.var "cst") (GExpr.var "b")).eval
        [("b", k), ("bits", bits), ("base", B), ("cst", C), ("flag", FL)] [] = false := by
      simpa using! hbit
    rw [ite_eq_right hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem pmCell_lower_G (dim B C FL k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
        (pmBodyL B C FL)).toBaseCom [] dim venv 0
      = some (pmCell dim 0 B C FL k) := by
  rw [Nat.zero_add]
  unfold pmCell
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = true := hbit
    rw [ite_eq_left hbit, FormalRV.QParam.elab_ite, hp]
    rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env) [] = false := by
      simpa using! hbit
    rw [ite_eq_right hbit, FormalRV.QParam.elab_ite, hp]
    rfl

theorem prepMasked_lower_G (dim bits B C FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "prepMasked"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
            (pmBodyL B C FL)) bits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => pmCell_lower_G dim B C FL k F env venv) bits

theorem prepMasked_lower_F (dim bits B C FL F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8)
        [("bits", bits), ("base", B), ("cst", C), ("flag", FL)]
        (Circ.call "prepMasked"
          [GExpr.var "bits", GExpr.var "base", GExpr.var "cst", GExpr.var "flag"]
          MapExpr.idM)).toBaseCom [] dim
            [("bits", bits), ("base", B), ("cst", C), ("flag", FL)] 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip) :=
  prepMasked_lower_G dim bits B C FL F _ _

theorem prepMasked_lower (dim bits B C FL : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8
        [("bits", bits), ("base", B), ("cst", C), ("flag", FL)]
        (Circ.call "prepMasked"
          [GExpr.var "bits", GExpr.var "base", GExpr.var "cst", GExpr.var "flag"]
          MapExpr.idM)).toBaseCom [] dim
            [("bits", bits), ("base", B), ("cst", C), ("flag", FL)] 0
      = some ((List.range bits).foldl
          (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip) :=
  prepMasked_lower_F dim bits B C FL 0

/-! ## the three pins -/

theorem prepMasked_binders : shPrepMaskedReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))] := rfl

abbrev pmBand : Band :=
  Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
    (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits"))) (.lit 1)) (.lit 2)

theorem prepMasked_assumes : shPrepMaskedReq.assumes
    = some { ket := .w ((Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))).tensor
        (Writer.ketE (.var "u") pmBand)) } := rfl

theorem prepMasked_ensures : shPrepMaskedReq.ensures
    = some { ket := .w ((Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))).tensor
        (Writer.ketE (SExpr.app "xorN" [.var "bits", .var "u", SExpr.mul (.var "f") (.var "cst")])
          pmBand)) } := rfl

/-! ## the row -/

set_option maxHeartbeats 4000000 in
theorem prepMasked_correct (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hoff : ∀ i, i < bits → FL ≠ (B+2) + 2*i)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple shPrepMaskedReq shDefs (F + (bits+1)) c dim
      ((List.range bits).foldl (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip) := by
  refine specTriple_of_basis_relabel shPrepMaskedReq shDefs (F + (bits+1)) c dim _ _ _
    (fun c' => (List.range bits).foldl (fun g i => pmAct B C FL i g)
        (basisOf shDefs (F + (bits+1)) c'
          ((Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))).tensor
            (Writer.ketE (.var "u") pmBand)) (fun _ => false)))
    prepMasked_assumes prepMasked_ensures rfl rfl ?_
  rw [prepMasked_binders]
  intro ju hju jf hjf
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hccx
  have hb : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "base") = (B : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hbc)
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)
  have hC : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "cst") = (C : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hcc)
  have hFL : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "flag") = (FL : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hfc)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hf : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "f") = ((jf : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjf2 : jf < 2 := by simpa [valN_toN (evalF_lit_any shDefs (F + (bits+1))
    (c.withVar "u" ((ju : Nat) : ℂ)) 2)] using! hjf
  -- the ASSUMES state, named
  have hpre : basisOf shDefs (F + (bits+1)) cc
      ((Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))).tensor
        (Writer.ketE (.var "u") pmBand)) (fun _ => false)
      = writeBits (strideWires (B+2) 2 bits) ju
          (update (fun _ => false) FL (Nat.testBit jf 0)) := by
    show basisOf shDefs (F + (bits+1)) cc (Writer.ketE (.var "u") pmBand)
        (basisOf shDefs (F + (bits+1)) cc
          (Writer.ketE (.var "f") (Band.one Space.q (.var "flag"))) (fun _ => false)) = _
    simp only [basisOf, wires_one_q shDefs (F + (bits+1)) cc _ FL (hFL _),
               wires_pc shDefs (F + (bits+1)) cc B bits (hb _) (hn _),
               valN_toN (hu _), valN_toN (hf _), writeBits_one]
  have hinitFL : (update (fun _ => false) FL (Nat.testBit jf 0)) FL = Nat.testBit jf 0 := by
    simp [update]
  have hCm : ∀ k, Nat.testBit (jf * C) k
      = (Nat.testBit C k && (update (fun (_ : Nat) => false) FL (Nat.testBit jf 0)) FL) := by
    intro k
    rw [hinitFL]
    interval_cases jf <;> simp
  have hXN : toN (SExpr.evalF shDefs (F + (bits+1)) cc
      (SExpr.app "xorN" [.var "bits", .var "u", SExpr.mul (.var "f") (.var "cst")]))
      = xorNN bits ju (jf * C) :=
    valN_toN (sh_xorN_value ju (jf*C) bits F cc _ _ _ hn hu
      (fun f => evalF_mul_nat _ _ _ _ _ jf C (hf f) (hC f)))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_one_q shDefs (F + (bits+1)) cc _ FL (hFL _),
               wires_pc shDefs (F + (bits+1)) cc B bits (hb _) (hn _),
               hXN, valN_toN (hf _), List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hfd, ?_⟩
      simp only [hpre, pm_fold B C FL bits ju _ (jf*C) hCm hoff bits (le_refl bits)]
      rw [writeBits_stride_off (B+2) 2 _ bits _ FL hoff, hinitFL]
    · simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hpre, pm_fold B C FL bits ju _ (jf*C) hCm hoff bits (le_refl bits)]
      rw [writeBits_stride_at (B+2) 2 (xorLow bits ju (jf*C)) (by omega) bits _ q.2 hlt,
          testBit_xorLow, ite_eq_left hlt, testBit_xorNN ju (jf*C) bits q.2 hlt]
  · simp only [hpre]
    exact c_eval_loop_basis (dim := dim) (pmCell dim 0 B C FL) (pmAct B C FL)
      (List.range bits)
      (fun k hk f => by
        have hk2 := List.mem_range.mp hk
        exact pmCell_basis dim B C FL k (by omega) hfd
          (by have := hoff k hk2; omega) f)
      (writeBits (strideWires (B+2) 2 bits) ju (update (fun _ => false) FL (Nat.testBit jf 0)))

theorem prepMasked_meets_its_spec (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hoff : ∀ i, i < bits → FL ≠ (B+2) + 2*i)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] 8
            [("bits", bits), ("base", B), ("cst", C), ("flag", FL)]
            (Circ.call "prepMasked"
              [GExpr.var "bits", GExpr.var "base", GExpr.var "cst", GExpr.var "flag"]
              MapExpr.idM)).toBaseCom [] dim
              [("bits", bits), ("base", B), ("cst", C), ("flag", FL)] 0 = some Cm) :
    specTriple shPrepMaskedReq shDefs (F + (bits+1)) c dim Cm := by
  rw [prepMasked_lower] at hC2
  cases hC2
  exact prepMasked_correct F c dim bits B C FL hnc hbc hcc hfc hoff hdim hfd

/-- ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering.  `flag = 5` is OFF the
    band `q[2, 5 : 2)` = wires 2, 4 — the side condition is DISCHARGED, not assumed. -/
theorem prepMasked_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((3 : Nat) : ℂ)) (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shPrepMaskedReq shDefs (F + (2+1)) c 6
      ((List.range 2).foldl (fun acc k => Com.useq acc (pmCell 6 0 0 3 5 k)) Com.cskip) :=
  prepMasked_meets_its_spec F c 6 2 0 3 5 hnc hbc hcc hfc
    (fun i hi => by interval_cases i <;> omega) (by omega) (by omega) _
    (prepMasked_lower 6 2 0 3 5)

/-! ### the Cuccaro chains are local to their block — §12d's hypothesis, discharged

`[base, base + 2n + 1)` is exactly the window the gadget headers declare, so this is the
`q: base + 2*n + 1` of the `.prog` read as a THEOREM about the prior design's gate. -/

theorem cuccaro_MAJ_within (lo hi q : Nat) (h1 : lo ≤ q) (h2 : q + 2 < hi) :
    gWithin lo hi (cuccaro_MAJ q (q+1) (q+2)) :=
  ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
   ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
   ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩

theorem cuccaro_UMA_within (lo hi q : Nat) (h1 : lo ≤ q) (h2 : q + 2 < hi) :
    gWithin lo hi (cuccaro_UMA q (q+1) (q+2)) :=
  ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
   ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩

theorem cuccaro_MAJ_inv_within (lo hi q : Nat) (h1 : lo ≤ q) (h2 : q + 2 < hi) :
    gWithin lo hi (cuccaro_MAJ_inv q (q+1) (q+2)) :=
  ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
   ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩

theorem cuccaro_maj_chain_within : ∀ (n q lo hi : Nat), lo ≤ q → q + 2*n + 1 ≤ hi →
    gWithin lo hi (cuccaro_maj_chain n q) := by
  intro n
  induction n with
  | zero => intro q lo hi _ _; trivial
  | succ m ih =>
      intro q lo hi h1 h2
      exact ⟨cuccaro_MAJ_within lo hi q h1 (by omega), ih (q+2) lo hi (by omega) (by omega)⟩

theorem cuccaro_uma_chain_reverse_within : ∀ (n q lo hi : Nat), lo ≤ q → q + 2*n + 1 ≤ hi →
    gWithin lo hi (cuccaro_uma_chain_reverse n q) := by
  intro n
  induction n with
  | zero => intro q lo hi _ _; trivial
  | succ m ih =>
      intro q lo hi h1 h2
      exact ⟨ih (q+2) lo hi (by omega) (by omega), cuccaro_UMA_within lo hi q h1 (by omega)⟩

theorem cuccaro_maj_chain_inv_within : ∀ (n q lo hi : Nat), lo ≤ q → q + 2*n + 1 ≤ hi →
    gWithin lo hi (cuccaro_maj_chain_inv n q) := by
  intro n
  induction n with
  | zero => intro q lo hi _ _; trivial
  | succ m ih =>
      intro q lo hi h1 h2
      exact ⟨ih (q+2) lo hi (by omega) (by omega), cuccaro_MAJ_inv_within lo hi q h1 (by omega)⟩

theorem cuccaro_adder_within (n q lo hi : Nat) (h1 : lo ≤ q) (h2 : q + 2*n + 1 ≤ hi) :
    gWithin lo hi (cuccaro_n_bit_adder_full n q) :=
  ⟨cuccaro_maj_chain_within n q lo hi h1 h2,
   cuccaro_uma_chain_reverse_within n q lo hi h1 h2⟩

/-! ## §N.12 The first composite lowering — `condAdd` = `prepMasked ⨾ adder ⨾ prepMasked`

```
gadget condAdd[q: base + 2*bits + 1](bits, base, cst, flag):
  prepMasked(bits, base, cst, flag) @ id()
  adder(bits, base) @ id()
  prepMasked(bits, base, cst, flag) @ id()
```

Three quotes of an env-general pin and two uses of §13's `toBaseCom_seq`.  No `rfl` over the
composite, no re-derivation of either child.

**THE THREE STATEMENTS DO NOT ELABORATE AT THE SAME FUEL.**  `instantiate`'s `.seq` arm
DECREMENTS (`elab_seq` is a homomorphism `f+1 ↦ f`, not at a fixed fuel), and the body is parsed
RIGHT-nested as `s₁ ⨾ (s₂ ⨾ s₃)`.  So from an outer `F+11`: the body is at `F+10`, `s₁` at `F+9`,
and `s₂`/`s₃` at `F+8`.  A pin fixed at one fuel cannot serve all three positions — which is the
whole reason the pins had to open in `F` first. -/

theorem condAdd_lower_G (dim bits B C FL F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+11) env
        (Circ.call "condAdd"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq
          ((List.range bits).foldl
            (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip)
          (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
            ((List.range bits).foldl
              (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip))) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt shGadgets [] (F+9) env
            (Circ.call "prepMasked"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt shGadgets [] (F+8) env
              (Circ.call "adder" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
            (FormalRV.QParam.elabAt shGadgets [] (F+8) env
              (Circ.call "prepMasked"
                [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
                MapExpr.idM)))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (prepMasked_lower_G dim bits B C FL (F+1) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (adder_lower_G dim bits B F env venv)
      (prepMasked_lower_G dim bits B C FL F env venv))

/-! ## §N.13 The `condAdd` row — the corpus's first composite, and what it cost

The whole row is: the parse (§N.12), §13's `c_eval_useq_basis` applied twice, and THREE state
facts.  No new mathematics about addition — `cuccaro_adder_correct_full` is quoted verbatim.

    s₀  the parsed `assumes`      = `cuccaro_input_F B false 0 u` with the CONTROL written on top
    s₁  after the first `prepMasked`  = the same with `a := f * cst`   — `input_F_a_congr`
    s₂  after the adder             = `update A flag (f)`             — §12d `applyNat_update_out`
    s₃  after the second `prepMasked` — the `a` register XORs BACK TO ZERO

**THE UNCOMPUTE IS WHY THE `Cm`-ABSTRACT `pm_fold` MATTERED.**  Both `prepMasked` calls run the
SAME loop, but the first sees `a = 0` and loads `f*cst`, and the second sees `a = f*cst` and clears
it.  Reading the loop as "writes `xorN(bits, a, f*cst)`" covers both only because the constant is
taken abstractly; a lemma phrased as "loads `f*cst`" would have needed a second, different lemma
for the uncompute.

**`f * cst` IS THE REASON THE BINDER BOUND IS LOAD-BEARING, AGAIN.**  `input_F_a_congr` says the
encoding does not depend on `a` off the `a`-band — but ONLY because both candidates (`0` and
`f * cst`) fit in `2^bits`, which needs `cst < 2^bits` from `requires` and `f < 2` from the binder.
Drop either and the bridge is FALSE past the band, not merely unprovable. -/

abbrev pmF (B C FL bits : Nat) (g : BasisFn) : BasisFn :=
  (List.range bits).foldl (fun h i => pmAct B C FL i h) g

abbrev caBand (lo hi : SExpr) : Band := Band.strided Space.q lo hi (SExpr.lit 2)

/-- §N.13 uses the pointwise pair through `pmF`; `abbrev` is reducible but `rw` still needs the
    syntactic shape, so these two are the shape it needs. -/
theorem pmF_off (B C FL bits : Nat) (g : BasisFn) (w : Nat)
    (h : ∀ i, i < bits → w ≠ B + 2*i + 2) : pmF B C FL bits g w = g w :=
  pm_fold_off B C FL g w bits h

theorem pmF_at (B C FL bits : Nat) (g : BasisFn) (j : Nat) (hj : j < bits)
    (h : ∀ i, i < bits → FL ≠ B + 2*i + 2) :
    pmF B C FL bits g (B + 2*j + 2) = xor (g (B + 2*j + 2)) (Nat.testBit C j && g FL) :=
  pm_fold_at B C FL g bits j hj h

theorem condAdd_binders : shCondAddReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))] := rfl

abbrev caOdd : Band :=
  caBand (SExpr.add (.var "base") (.lit 1))
    (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits")))

abbrev caEven : Band :=
  caBand (SExpr.add (.var "base") (.lit 2))
    (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "bits"))) (.lit 1))

abbrev caAssumesW : Writer :=
  (((Writer.ketConst false (Band.one Space.q (.var "base"))).tensor
      (Writer.ketE (.var "u") caOdd)).tensor
    (Writer.ketConst false caEven)).tensor
    (Writer.ketE (.var "f") (Band.one Space.q (.var "flag")))

/-- the `condAdd` ensures writer, OPEN IN THE `cst` SLOT.
    `condSub`'s parsed `assumes` is BYTE-IDENTICAL to `condAdd`'s and its `ensures` differs in
    exactly this one sub-expression (`2^bits - N` instead of `cst`).  The row is therefore a
    PARAMETERISATION, not a second proof — which is the general move for any gadget that is another
    gadget at a different argument. -/
abbrev caEnsuresWG (Ce : SExpr) : Writer :=
  (((Writer.ketConst false (Band.one Space.q (.var "base"))).tensor
      (Writer.ketE
        (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "f") Ce))
          (SExpr.pow (.lit 2) (.var "bits"))) caOdd)).tensor
    (Writer.ketConst false caEven)).tensor
    (Writer.ketE (.var "f") (Band.one Space.q (.var "flag")))

abbrev caEnsuresW : Writer := caEnsuresWG (.var "cst")

theorem condAdd_assumes : shCondAddReq.assumes = some { ket := Ket.w caAssumesW } := rfl

theorem condAdd_ensures : shCondAddReq.ensures = some { ket := Ket.w caEnsuresW } := rfl

theorem wires_ca_odd (de : DefEnv) (F : Nat) (c : Ctx) (B bits : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c caOdd = strideWires (B+1) 2 bits := by
  rw [wires_strided_q de F c _ _ _ (B+1) (B+2*bits) 2
        (evalF_add_nat _ _ _ _ _ B 1 hb (evalF_lit_any _ _ _ _))
        (evalF_add_nat _ _ _ _ _ B (2*bits) hb
          (evalF_mul_nat _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn))
        (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

/-- the `a` register is the ONLY place `cuccaro_input_F` reads its first argument, and only on
    wires `B + 2*i + 2`.  Off that band the encoding does not depend on `a` at all — provided both
    candidates fit in `2^bits`, which is where the binder/`requires` bounds earn their keep. -/
theorem input_F_a_congr (B bits a a' b w : Nat) (ha : a < 2^bits) (ha' : a' < 2^bits)
    (hne : ∀ i, i < bits → w ≠ B + 2*i + 2) :
    cuccaro_input_F B false a b w = cuccaro_input_F B false a' b w := by
  by_cases h1 : w < B
  · simp [cuccaro_input_F, h1]
  · by_cases h2 : w - B = 0
    · simp [cuccaro_input_F, h1, h2]
    · by_cases h3 : (w - B) % 2 = 1
      · simp [cuccaro_input_F, h1, h2, h3]
      · have hm : bits ≤ (w - B - 2) / 2 := by
          by_contra hc
          exact hne ((w - B - 2) / 2) (by omega) (by omega)
        simp only [cuccaro_input_F, ite_eq_right h1, h2, ite_false, ite_eq_right h3,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hm)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by omega) hm))]

/-- the ASSUMES state of `condAdd` IS Cuccaro's encoding with the `a` register CLEARED and
    the control qubit written on top. -/
theorem condAdd_basisOf (F : Nat) (c : Ctx) (B bits FL ju jf : Nat)
    (hb : SExpr.evalF shDefs F c (SExpr.var "base") = (B : ℂ))
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ))
    (hu : SExpr.evalF shDefs F c (SExpr.var "u") = ((ju : Nat) : ℂ))
    (hf : SExpr.evalF shDefs F c (SExpr.var "f") = ((jf : Nat) : ℂ))
    (hfl : SExpr.evalF shDefs F c (SExpr.var "flag") = (FL : ℂ))
    (hju : ju < 2^bits) :
    basisOf shDefs F c caAssumesW (fun _ => false)
      = update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0) := by
  show writeBits (Band.wires shDefs F c (Band.one Space.q (.var "flag")))
        (toN (SExpr.evalF shDefs F c (SExpr.var "f")))
        ((Band.wires shDefs F c caEven).foldl (fun g q => setAt g q false)
          (writeBits (Band.wires shDefs F c caOdd)
            (toN (SExpr.evalF shDefs F c (SExpr.var "u")))
            ((Band.wires shDefs F c (Band.one Space.q (.var "base"))).foldl
              (fun g q => setAt g q false) (fun _ => false)))) = _
  rw [wires_one_q shDefs F c _ FL hfl, wires_one_q shDefs F c _ B hb,
      wires_ca_odd shDefs F c B bits hb hn, wires_pc shDefs F c B bits hb hn,
      valN_toN hu, valN_toN hf, writeBits_one]
  have hz1 : ([B].foldl (fun g q => setAt g q false) (fun _ => false)) = (fun _ => false) := by
    funext x; simp [setAt]
  rw [hz1]
  funext w
  by_cases hwFL : w = FL
  · subst hwFL; rw [update_eq, update_eq]
  · rw [update_neq _ _ _ _ hwFL, update_neq _ _ _ _ hwFL]
    by_cases hev : ∃ i, i < bits ∧ w = B + 2*i + 2
    · obtain ⟨i, hi, rfl⟩ := hev
      rw [foldl_setAtBit_mem false _ _ _
            (by have : B + 2*i + 2 = (B+2) + 2*i := by omega
                rw [this]
                exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩),
          cuccaro_input_F_at_a B i false 0 ju]
      simp
    · push_neg at hev
      rw [foldl_setAtC_notMem false _ _ _
            (by intro q hq hqw
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
                exact hev i (List.mem_range.mp hi) (by omega))]
      by_cases hod : ∃ i, i < bits ∧ w = B + 2*i + 1
      · obtain ⟨i, hi, rfl⟩ := hod
        rw [show B + 2*i + 1 = (B+1) + 2*i by omega,
            writeBits_stride_at (B+1) 2 ju (by omega) bits _ i hi,
            show (B+1) + 2*i = B + 2*i + 1 by omega,
            cuccaro_input_F_at_b B i false 0 ju]
      · push_neg at hod
        rw [writeBits_stride_off (B+1) 2 ju bits _ w
              (fun i hi => by have := hod i hi; omega)]
        -- off every band: both sides are `false`
        unfold cuccaro_input_F
        by_cases h1 : w < B
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1]
          by_cases h2 : w - B = 0
          · simp [h2]
          · simp only [h2, ite_false]
            by_cases h3 : (w - B) % 2 = 1
            · rw [ite_eq_left h3]
              have hm : bits ≤ (w - B - 1) / 2 := by
                by_contra hc
                exact hod ((w - B - 1) / 2) (by omega) (by omega)
              exact (Nat.testBit_lt_two_pow
                (lt_of_lt_of_le hju (Nat.pow_le_pow_right (by omega) hm))).symm
            · rw [ite_eq_right h3]
              simp

noncomputable abbrev caPM (dim B C FL bits : Nat) : BaseCom dim :=
  (List.range bits).foldl (fun acc k => Com.useq acc (pmCell dim 0 B C FL k)) Com.cskip

set_option maxHeartbeats 4000000 in
/-- **THE `condAdd` SHAPE**, stated once for every block that HAS it.  The `cst` slot is an
    arbitrary `SExpr`; everything else — binders, `assumes`, the three bands, the control — is pinned
    by the caller's own `rfl`s.  `condAdd` and `condSub` are both instances. -/
theorem condAdd_shape_correct (b : SpecBlock) (Ce : SExpr)
    (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hBin : b.binders
      = [("u", some (SExpr.pow (.lit 2) (.var "bits"))), ("f", some (SExpr.lit 2))])
    (hA : b.assumes = some { ket := Ket.w caAssumesW })
    (hE : b.ensures = some { ket := Ket.w (caEnsuresWG Ce) })
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hCe : ∀ x y : ℂ, SExpr.evalF shDefs F ((c.withVar "u" x).withVar "f" y) Ce = (C : ℂ))
    (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hCb : C < 2^bits) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple b shDefs F c dim
      (Com.useq (caPM dim B C FL bits)
        (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
          (caPM dim B C FL bits))) := by
  have hoffb : ∀ i, i < bits → FL ≠ B + 2*i + 2 := fun i hi => by omega
  refine specTriple_of_basis_relabel b shDefs F c dim _ _ _
    (fun c' => pmF B C FL bits (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
        (pmF B C FL bits (basisOf shDefs F c' caAssumesW (fun _ => false)))))
    hA hE rfl rfl ?_
  rw [hBin]
  intro ju hju jf hjf
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "f" ((jf : Nat) : ℂ) with hccx
  have hb : SExpr.evalF shDefs F cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hbc)
  have hn : SExpr.evalF shDefs F cc (SExpr.var "bits") = (bits : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)
  have hCeq : SExpr.evalF shDefs F cc Ce = (C : ℂ) := by rw [hccx]; exact hCe _ _
  have hFLe : SExpr.evalF shDefs F cc (SExpr.var "flag") = (FL : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hfc)
  have hu : SExpr.evalF shDefs F cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hfv : SExpr.evalF shDefs F cc (SExpr.var "f") = ((jf : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < 2^bits := by
    rw [valN_toN (valN_pow shDefs F c _ _ 2 bits (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hnc))] at hju
    exact hju
  have hjf2 : jf < 2 := by
    simpa [valN_toN (evalF_lit_any shDefs F (c.withVar "u" ((ju : Nat) : ℂ)) 2)] using! hjf
  have hfCb : jf * C < 2^bits := by
    interval_cases jf
    · simpa using! Nat.two_pow_pos bits
    · simpa using! hCb
  have hbitJC : ∀ k, Nat.testBit (jf * C) k = (Nat.testBit C k && Nat.testBit jf 0) := by
    intro k; interval_cases jf <;> simp
  -- STATE 0: the parsed `assumes`
  have hs0 := condAdd_basisOf F cc B bits FL ju jf hb hn hu hfv hFLe hjuN
  -- STATE 1: the first `prepMasked` LOADS `f * cst` into the `a` register
  have hs1 : pmF B C FL bits (update (cuccaro_input_F B false 0 ju) FL (Nat.testBit jf 0))
      = update (cuccaro_input_F B false (jf*C) ju) FL (Nat.testBit jf 0) := by
    funext w
    by_cases hwFL : w = FL
    · rw [hwFL, pmF_off B C FL bits _ FL (fun i hi => hoffb i hi), update_eq, update_eq]
    · by_cases hev : ∃ j, j < bits ∧ w = B + 2*j + 2
      · obtain ⟨j, hj, rfl⟩ := hev
        rw [pmF_at B C FL bits _ j hj (fun i hi => hoffb i hi),
            update_neq _ _ _ _ hwFL, update_neq _ _ _ _ hwFL, update_eq,
            cuccaro_input_F_at_a B j false 0 ju, cuccaro_input_F_at_a B j false (jf*C) ju,
            hbitJC j]
        simp
      · push_neg at hev
        rw [pmF_off B C FL bits _ w (fun i hi => hev i hi),
            update_neq _ _ _ _ hwFL, update_neq _ _ _ _ hwFL]
        exact input_F_a_congr B bits 0 (jf*C) ju w (Nat.two_pow_pos bits) hfCb hev
  -- the PRIOR theorem, and the LOCALITY that lets the flag ride through it
  have hfull := cuccaro_adder_correct_full bits B (jf*C) ju hfCb hjuN
  have hwt : Gate.WellTyped dim (cuccaro_n_bit_adder_full bits B) :=
    Gate.WellTyped.mono hfull.1 (by omega)
  have hs2 : Gate.applyNat (cuccaro_n_bit_adder_full bits B)
        (update (cuccaro_input_F B false (jf*C) ju) FL (Nat.testBit jf 0))
      = update (Gate.applyNat (cuccaro_n_bit_adder_full bits B)
          (cuccaro_input_F B false (jf*C) ju)) FL (Nat.testBit jf 0) :=
    applyNat_update_out B (B + 2*bits + 1) _
      (cuccaro_adder_within bits B B (B + 2*bits + 1) (le_refl B) (by omega)) _ FL _ hFLout
  set A := Gate.applyNat (cuccaro_n_bit_adder_full bits B) (cuccaro_input_F B false (jf*C) ju)
    with hA
  have hV : toN (SExpr.evalF shDefs F cc
      (SExpr.mod (SExpr.add (.var "u") (SExpr.mul (.var "f") Ce))
        (SExpr.pow (.lit 2) (.var "bits")))) = (ju + jf*C) % 2^bits :=
    valN_toN (valN_mod _ _ _ _ _ (ju + jf*C) (2^bits)
      (evalF_add_nat _ _ _ _ _ ju (jf*C) hu (evalF_mul_nat _ _ _ _ _ jf C hfv hCeq))
      (valN_pow _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn) (Nat.two_pow_pos bits))
  have hpm : ∀ f, c_eval (caPM dim B C FL bits) (pureOf dim f)
      = pureOf dim (pmF B C FL bits f) := fun f =>
    c_eval_loop_basis (dim := dim) (pmCell dim 0 B C FL) (pmAct B C FL) (List.range bits)
      (fun k hk g => pmCell_basis dim B C FL k
        (by have := List.mem_range.mp hk; omega) hfd
        (by have := hoffb k (List.mem_range.mp hk); omega) g) f
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, wires_one_q shDefs F cc _ B hb,
               wires_one_q shDefs F cc _ FL hFLe,
               wires_ca_odd shDefs F cc B bits hb hn,
               wires_pc shDefs F cc B bits hb hn,
               hV, valN_toN hfv, List.mem_append] at hp
    simp only [hs0, hs1, hs2, ← hA]
    rcases hp with ((hp | hp) | hp) | hp
    · -- the CARRY wire, restored to 0
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨by omega, ?_⟩
      rw [pmF_off B C FL bits _ B (fun i hi => by omega),
          update_neq _ _ _ _ (by omega : B ≠ FL)]
      exact hfull.2.2.2
    · -- the SUM band
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega]
      rw [pmF_off B C FL bits _ (B + 2*q.2 + 1) (fun i hi => by omega),
          update_neq _ _ _ _ (by omega : B + 2*q.2 + 1 ≠ FL)]
      have h := cuccaro_target_val_testBit bits B A q.2 hlt
      rw [hfull.2.1] at h
      rw [← h, Nat.add_comm (jf*C) ju]
    · -- the `a` register, UNCOMPUTED by the second `prepMasked`
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega]
      rw [pmF_at B C FL bits _ q.2 hlt (fun i hi => hoffb i hi), update_eq,
          update_neq _ _ _ _ (by omega : B + 2*q.2 + 2 ≠ FL)]
      have h := cuccaro_read_val_testBit bits B A q.2 hlt
      rw [hfull.2.2.1] at h
      rw [← h, hbitJC q.2]
      cases Nat.testBit C q.2 <;> cases Nat.testBit jf 0 <;> simp
    · -- the CONTROL, untouched throughout
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hfd, ?_⟩
      rw [pmF_off B C FL bits _ FL (fun i hi => hoffb i hi), update_eq]
  · -- the CHANNEL: §13, twice
    simp only [hs0]
    exact c_eval_useq_basis _ _ _ _ hpm
      (fun g => c_eval_useq_basis _ _ _ _ (c_eval_gateCom _ hwt) hpm g) _

/-- `condAdd` is the shape at `Ce = cst`. -/
theorem condAdd_correct (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hCb : C < 2^bits) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim) :
    specTriple shCondAddReq shDefs F c dim
      (Com.useq (caPM dim B C FL bits)
        (Com.useq (gateCom dim (cuccaro_n_bit_adder_full bits B))
          (caPM dim B C FL bits))) :=
  condAdd_shape_correct shCondAddReq (.var "cst") F c dim bits B C FL
    condAdd_binders condAdd_assumes condAdd_ensures hnc hbc
    (fun _ _ => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hcc))
    hfc hCb hFLout hdim hfd

/-- **THE TWO HALVES MEET** for `condAdd` — the corpus's first COMPOSITE row.
    `G` (the elaboration fuel) and `F` (the spec fuel) are INDEPENDENT: the parse needs enough
    fuel to inline three statements, the obligation needs none at all because `condAdd`'s value
    expression calls no `define`. -/
theorem condAdd_meets_its_spec (F : Nat) (c : Ctx) (dim bits B C FL : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hcc : c.lookupVar "cst" = (C : ℂ)) (hfc : c.lookupVar "flag" = (FL : ℂ))
    (hCb : C < 2^bits) (hFLout : FL < B ∨ B + 2*bits + 1 ≤ FL)
    (hdim : B + 2*bits + 1 ≤ dim) (hfd : FL < dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+11) env
            (Circ.call "condAdd"
              [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shCondAddReq shDefs F c dim Cm := by
  rw [condAdd_lower_G] at hC2
  cases hC2
  exact condAdd_correct F c dim bits B C FL hnc hbc hcc hfc hCb hFLout hdim hfd

/-- ANTI-VACUITY at a real setting, with `hC` taken from the corpus's own lowering.
    `bits = 2`, `base = 0`, `cst = 3`, `flag = 5`: the control is ABOVE the block `[0, 5)`, so
    `hFLout` is DISCHARGED rather than assumed, and `cst = 3 < 4 = 2^bits`. -/
theorem condAdd_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((3 : Nat) : ℂ)) (hfc : c.lookupVar "flag" = ((5 : Nat) : ℂ)) :
    specTriple shCondAddReq shDefs F c 6
      (Com.useq (caPM 6 0 3 5 2)
        (Com.useq (gateCom 6 (cuccaro_n_bit_adder_full 2 0)) (caPM 6 0 3 5 2))) :=
  condAdd_meets_its_spec F c 6 2 0 3 5 hnc hbc hcc hfc (by norm_num) (Or.inr (by omega))
    (by omega) (by omega) 0 [] [] _ (condAdd_lower_G 6 2 0 3 5 0 [] [])

end FormalRV.QParamSpec.CorpusShor
