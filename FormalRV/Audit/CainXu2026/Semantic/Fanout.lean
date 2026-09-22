/-
  FormalRV.Audit.CainXu2026.Semantic.Fanout — the binary tree, forward and reverse: `qclaFanout` and `qclaFanoutInv`.
-/
import FormalRV.Audit.CainXu2026.Semantic.QclaCcx

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxFanoutReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaFanout"
qparmspec_def cxFanoutInvReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaFanoutInv"

/-! ## §10 `qclaFanout` — A **BINARY TREE**, AND THE FIRST ROW WHOSE CELL READS A CELL

    gadget qclaFanout[q: max(qc + 1, qcat + n)](n, qc, qcat):
      CX(qc, qcat)
      for 1 ≤ k < n:
        CX(qcat + (k - 1)//2, qcat + k)

    spec qclaFanout:
      ∀ d < 2 .
        requires  0 < n ∧ (∀ i < n . qc ≠ qcat + i) ∧ qc < dim ∧ qcat + n ≤ dim
        assumes   {{ |d⟩_q[qc] ⊗ |0⟩_q[qcat, qcat + n) }}
        ensures   {{ |d⟩_q[qc] ⊗ |d*(2^n - 1)⟩_q[qcat, qcat + n) }}

★★ EVERY EARLIER ROW'S CELL READ WIRES THE LOOP NEVER WRITES — a source band, a control, a
constant.  **This one reads a wire an EARLIER TRIP WROTE**: trip `k` copies cell `k/2` into cell
`k+1`, and `k/2 ≤ k`, so the source is inside the already-filled prefix.  The invariant is
therefore a PREFIX property, not a per-cell one:

    after `m` trips, cells `0 … m` hold `d` and cells `m+1 … n-1` hold `0`

which as a band value is `if d then 2^(m+1) - 1 else 0`.  At `m = n-1` that is `d*(2^n - 1)`, the
`.prog`'s own `ensures`.

⚠ THE LOOP STARTS AT `1`, so `elab_forRange` binds `lo + k = 1 + k` and the trip count is `n - 1`.
Cell `k` is therefore `CX(qcat + k/2, qcat + 1 + k)` — measured off the elaborator at `n = 4`
(`CX(1,2)`, `CX(1,3)`, `CX(2,4)` at `qcat = 1`), not read off the surface syntax.

★ THE `assumes` BAND IS A `ketConst`, NOT A `ketE` — `|0⟩` parses to `Writer.ketConst false`.  Rail
§11b's `basisOf_tensor_ketConst_of_agrees` peels it: the control write is already `false` on every
band wire (that IS the disjointness `requires`), so the clean band contributes nothing to the
`assumes` assignment. -/

/-- ★★★★★ **THE TREE INVARIANT.**  `m` trips fill the prefix `0 … m`.

⚠ `m + 1 ≤ n` is load-bearing at BOTH ends: trip `M` writes cell `M+1` (needs `M+1 < n`) and reads
cell `M/2` (needs `M/2 < n`), and only the bound gives both. -/
theorem fanout_fold_eq (a n : Nat) (d : Bool) (B : BasisFn) :
    ∀ m, m + 1 ≤ n →
      (List.range m).foldl
          (fun g k => update g (a + 1 * (k+1))
            (xor (g (a + 1 * (k+1))) (g (a + 1 * (k/2)))))
          (writeBits (strideWires a 1 n) (if d then 1 else 0) B)
        = writeBits (strideWires a 1 n) (if d then 2^(m+1) - 1 else 0) B := by
  intro m
  induction m with
  | zero => intro _; norm_num
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have htgt : M + 1 < n := by omega
      have hsrc : M / 2 < n := by omega
      -- the SOURCE cell is inside the filled prefix, the TARGET is the first one outside it.
      have hS : writeBits (strideWires a 1 n) (if d then 2^(M+1) - 1 else 0) B (a + 1 * (M/2))
          = d := by
        rw [writeBits_stride_at a 1 _ (by omega) n B (M/2) hsrc]
        cases d <;> simp [Nat.testBit_two_pow_sub_one] <;> omega
      have hT : writeBits (strideWires a 1 n) (if d then 2^(M+1) - 1 else 0) B (a + 1 * (M+1))
          = false := by
        rw [writeBits_stride_at a 1 _ (by omega) n B (M+1) htgt]
        cases d <;> simp [Nat.testBit_two_pow_sub_one]
      rw [hS, hT, Bool.false_xor]
      funext x
      by_cases hx : ∃ i, i < n ∧ x = a + 1 * i
      · obtain ⟨i, hi, rfl⟩ := hx
        rw [writeBits_stride_at a 1 _ (by omega) n B i hi]
        by_cases hiM : i = M + 1
        · rw [hiM, update_eq]
          cases d <;> simp [Nat.testBit_two_pow_sub_one]
        · have hne : a + 1 * i ≠ a + 1 * (M+1) := by omega
          rw [update_neq _ _ _ _ hne, writeBits_stride_at a 1 _ (by omega) n B i hi]
          cases d <;> simp only [if_pos, if_neg, Nat.testBit_two_pow_sub_one, Bool.false_eq_true]
          · simp
          · simp only [decide_eq_decide]; omega
      · simp only [not_exists, not_and] at hx
        rw [update_neq _ _ _ _ (fun he => absurd he (hx (M+1) htgt)),
            writeBits_stride_off a 1 _ n B x (fun i hi he => absurd he (hx i hi)),
            writeBits_stride_off a 1 _ n B x (fun i hi he => absurd he (hx i hi))]

/-- ★ …and the SEED: the leading `CX(qc, qcat)` puts `d` into cell `0` and nothing else. -/
theorem fanout_seed (a n qc : Nat) (d : Bool) (hn : 0 < n)
    (hqc : ∀ i, i < n → qc ≠ a + 1 * i) :
    update (update (fun _ => false) qc d) a
        (xor ((update (fun _ => false) qc d) a) ((update (fun _ => false) qc d) qc))
      = writeBits (strideWires a 1 n) (if d then 1 else 0)
          (update (fun _ => false) qc d) := by
  have hqa : qc ≠ a := by have := hqc 0 hn; omega
  have hval : xor ((update (fun _ => false) qc d) a) ((update (fun _ => false) qc d) qc) = d := by
    simp [update, Ne.symm hqa]
  rw [hval]
  funext x
  by_cases hx : ∃ i, i < n ∧ x = a + 1 * i
  · obtain ⟨i, hi, rfl⟩ := hx
    rw [writeBits_stride_at a 1 _ (by omega) n _ i hi]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.mul_zero, Nat.add_zero, update_eq]
      cases d <;> simp
    · have hne : ¬ (a + 1 * i = a) := by omega
      have hne2 : ¬ (a + 1 * i = qc) := fun he => (hqc i hi) he.symm
      simp only [update, if_neg hne, if_neg hne2]
      -- ⚠ `Nat.testBit 1 i` at `i ≠ 0`: read `1` as `2^0` and use `Nat.testBit_two_pow`.
      have h1 : Nat.testBit 1 i = false := by
        rw [show (1:Nat) = 2^0 from rfl, Nat.testBit_two_pow]
        simp only [decide_eq_false_iff_not]
        omega
      cases d <;> simp [h1]
  · simp only [not_exists, not_and] at hx
    have hne : ¬ (x = a) := fun he => absurd he (by simpa using hx 0 hn)
    rw [writeBits_stride_off a 1 _ n _ x (fun i hi he => absurd he (hx i hi))]
    simp only [update, if_neg hne]

/-! ### §10a THE CIRCUIT — a `seq` of a LEAF and a LOOP

⚠ FUEL `F+4`: `.call` (1) + `.seq` (1) + `elab_forRange` (1) + the leaf (1).  The leading `CX` is
elaborated at the same level as the loop, so it has fuel to spare; the LOOP's cell is what sets
the bound. -/

theorem qclaFanout_lower (dim n qc qcat F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+4) env
        (Circ.call "qclaFanout" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CNOT qc qcat))
                ((List.range (n-1)).foldl
                  (fun acc k => Com.useq acc
                    (Com.embedU (BaseUCom.CNOT (qcat + k/2) (qcat + (1 + k)))))
                  Com.cskip)) := by
  have hleaf : (Circ.X (GExpr.lit 0)).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.X (0 + 0))) := rfl
  show ((Circ.seq (Circ.CX (GExpr.lit qc) (GExpr.lit qcat))
          (FormalRV.QParam.unrollAsc
            (fun k => Circ.CX (GExpr.lit (qcat + (1 + k - 1) / 2))
              (GExpr.lit (qcat + (1 + k)))) (n - 1)))).toBaseCom [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ ?_ ?_
  · show some (Com.embedU (BaseUCom.CNOT (0 + qc) (0 + qcat))) = _
    simp only [Nat.zero_add]
  · refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ (n-1)
    intro k
    show some (Com.embedU (BaseUCom.CNOT (0 + (qcat + (1 + k - 1) / 2))
      (0 + (qcat + (1 + k))))) = _
    simp only [Nat.zero_add, show 1 + k - 1 = k from by omega]

/-! ### §10b THE ROW -/

/-- ★★★★★★ **`qclaFanout` MEETS ITS PARSED `assumes`/`ensures`.** -/
theorem qclaFanout_correct (F dim n qc qcat : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qc" = ((qc : ℕ) : ℂ))
    (hqt : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hn0 : 0 < n) (hsep : ∀ i, i < n → qc ≠ qcat + i)
    (hcd : qc < dim) (hdim : qcat + n ≤ dim) :
    specTriple cxFanoutReq cxDefs (F + 1) c dim
      (Com.useq (Com.embedU (BaseUCom.CNOT qc qcat))
        ((List.range (n-1)).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.CNOT (qcat + k/2) (qcat + (1 + k))))) Com.cskip)) := by
  have hsep' : ∀ i, i < n → qc ≠ qcat + 1 * i := by intro i hi; have := hsep i hi; omega
  refine specTriple_of_basis_relabel cxFanoutReq cxDefs (F + 1) c dim _ _ _
    (fun c' => writeBits (strideWires qcat 1 n)
      (if Nat.testBit (toN (SExpr.evalF cxDefs (F+1) c' (SExpr.var "d"))) 0
       then 2^n - 1 else 0)
      (update (fun _ => false) qc
        (Nat.testBit (toN (SExpr.evalF cxDefs (F+1) c' (SExpr.var "d"))) 0)))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F+1) [("d", some (SExpr.lit 2))] c _
  intro jd hjd
  rw [cc_bound] at hjd
  dsimp only
  set cc : Ctx := c.withVar "d" ((jd : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCC : cc.lookupVar "qc" = ((qc : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hTT : cc.lookupVar "qcat" = ((qcat : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hDD : cc.lookupVar "d" = ((jd : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEc : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qc") = ((qc : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCC
  have hEt : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qcat") = ((qcat : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hTT
  have hEd : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "d") = ((jd : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hDD
  have hwt : Band.wires cxDefs (F+1) cc
      (Band.range Space.q (.var "qcat") (.add (.var "qcat") (.var "n")))
      = strideWires qcat 1 n := by
    rw [wires_range_q cxDefs (F+1) cc _ _ qcat (qcat + n) (hEt _)
          (valN_add _ _ _ _ _ qcat n (hEt _) (hEn _)),
        show qcat + n - qcat = n by omega]
  have hwc : Band.wires cxDefs (F+1) cc (Band.one Space.q (.var "qc")) = [qc] :=
    wires_one_q cxDefs (F+1) cc (SExpr.var "qc") qc (hEc _)
  have hEns : toN (SExpr.evalF cxDefs (F+1) cc
      (SExpr.mul (.var "d") (SExpr.sub (SExpr.pow (SExpr.lit 2) (.var "n")) (SExpr.lit 1))))
        = jd * (2^n - 1) :=
    valN_toN (valN_mul _ _ _ _ _ _ _ (hEd _)
      (valN_sub _ _ _ _ _ (2^n) 1 (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hEn _))
        (valN_lit _ _ _ _) Nat.one_le_two_pow))
  -- ★ THE MASK IDENTITY: at `d < 2` the `.prog`'s `d*(2^n-1)` IS "all ones, or nothing".
  have hmask : ∀ j, (if Nat.testBit jd 0 then 2^n - 1 else 0).testBit j
      = (jd * (2^n - 1)).testBit j := by
    intro j; interval_cases jd <;> simp
  -- ★ the `assumes` assignment: Rail §11b peels the clean `ketConst` band.
  have hinner : basisOf cxDefs (F+1) cc (.ketE (.var "d") (Band.one Space.q (.var "qc")))
      (fun _ => false) = update (fun _ => false) qc (Nat.testBit jd 0) := by
    simp only [basisOf, hwc, valN_toN (hEd (F+1)), writeBits_one]
  have hagree : ∀ w ∈ Band.wires cxDefs (F+1) cc
      (Band.range Space.q (.var "qcat") (.add (.var "qcat") (.var "n"))),
      basisOf cxDefs (F+1) cc (.ketE (.var "d") (Band.one Space.q (.var "qc")))
        (fun _ => false) w = false := by
    intro w hw
    rw [hwt] at hw
    simp only [strideWires, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, he⟩ := hw
    have hne : ¬ (w = qc) := by rw [← he]; exact fun hh => (hsep' i hi) hh.symm
    rw [hinner]
    simp only [update, if_neg hne]
  have hbasis : basisOf cxDefs (F+1) cc
      (.tensor (.ketE (.var "d") (Band.one Space.q (.var "qc")))
               (.ketConst false (Band.range Space.q (.var "qcat")
                  (.add (.var "qcat") (.var "n"))))) (fun _ => false)
      = update (fun _ => false) qc (Nat.testBit jd 0) :=
    (basisOf_tensor_ketConst_of_agrees cxDefs (F+1) cc _ false _ _ hagree).trans hinner
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwc, hwt, hEns, valN_toN (hEd (F+1)), List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [List.zipIdx, List.map_cons, List.map_nil, List.mem_cons,
                 List.not_mem_nil, or_false] at hp
      subst hp
      refine ⟨hcd, ?_⟩
      show writeBits (strideWires qcat 1 n) _ (update (fun _ => false) qc
          (Nat.testBit (toN (SExpr.evalF cxDefs (F+1) cc (SExpr.var "d"))) 0)) qc = _
      rw [valN_toN (hEd (F+1)),
          writeBits_stride_off qcat 1 _ n _ qc (fun i hi he => hsep' i hi he), update_eq]
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qcat 1 n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qcat 1 n q.2 dim (by omega) hlt (by omega), ?_⟩
      show writeBits (strideWires qcat 1 n)
          (if Nat.testBit (toN (SExpr.evalF cxDefs (F+1) cc (SExpr.var "d"))) 0
           then 2^n - 1 else 0) _ q.1 = _
      rw [hval, valN_toN (hEd (F+1)),
          writeBits_stride_at qcat 1 _ (by omega) n _ q.2 hlt, hmask q.2]
  · -- ⚠ the ACT still names `toN (evalF … "d")`; normalise it to `jd` before anything matches.
    rw [hbasis, valN_toN (hEd (F+1))]
    -- ★ SEED then TREE INVARIANT, as an ASSIGNMENT identity FIRST.  ⚠ `congr 1` on a
    --   `pureOf dim _ = pureOf dim _` digs into `f_to_vec`'s argument and leaves an `e_f` goal;
    --   rewriting the argument BEFORE the composition rule avoids that entirely.
    have hfinal :
        (List.range (n-1)).foldl
            (fun h k => update h (qcat + 1 * (k+1))
              (xor (h (qcat + 1 * (k+1))) (h (qcat + 1 * (k/2)))))
            (update (update (fun _ => false) qc (Nat.testBit jd 0)) qcat
              (xor ((update (fun _ => false) qc (Nat.testBit jd 0)) qcat)
                   ((update (fun _ => false) qc (Nat.testBit jd 0)) qc)))
          = writeBits (strideWires qcat 1 n)
              (if Nat.testBit jd 0 then 2^n - 1 else 0)
              (update (fun _ => false) qc (Nat.testBit jd 0)) := by
      rw [fanout_seed qcat n qc (Nat.testBit jd 0) hn0 hsep',
          fanout_fold_eq qcat n (Nat.testBit jd 0) _ (n-1) (by omega),
          show n - 1 + 1 = n from by omega]
    rw [← hfinal]
    exact c_eval_useq_basis _ _
      (fun g => update g qcat (xor (g qcat) (g qc)))
      (fun g => (List.range (n-1)).foldl
        (fun h k => update h (qcat + 1 * (k+1))
          (xor (h (qcat + 1 * (k+1))) (h (qcat + 1 * (k/2))))) g)
      (fun g => c_eval_cx_basis dim qc qcat hcd (by omega) (by have := hsep 0 hn0; omega) g)
      (fun g => c_eval_loop_basis _
        (fun k h => update h (qcat + 1 * (k+1))
          (xor (h (qcat + 1 * (k+1))) (h (qcat + 1 * (k/2)))))
        (List.range (n-1))
        (fun k hk h => by
          have hk' := List.mem_range.mp hk
          show c_eval (Com.embedU (BaseUCom.CNOT (qcat + k/2) (qcat + (1 + k)))) (pureOf dim h)
              = pureOf dim (update h (qcat + 1 * (k+1))
                  (xor (h (qcat + 1 * (k+1))) (h (qcat + 1 * (k/2)))))
          rw [show qcat + 1 * (k+1) = qcat + (1 + k) from by omega,
              show qcat + 1 * (k/2) = qcat + k/2 from by omega]
          exact c_eval_cx_basis dim (qcat + k/2) (qcat + (1 + k)) (by omega) (by omega)
            (by omega) h) g) _

theorem qclaFanout_spec_is_about_the_parsed_call (F dim n qc qcat : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qc" = ((qc : ℕ) : ℂ))
    (hqt : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hn0 : 0 < n) (hsep : ∀ i, i < n → qc ≠ qcat + i)
    (hcd : qc < dim) (hdim : qcat + n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+4) env
          (Circ.call "qclaFanout" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxFanoutReq cxDefs (F + 1) c dim C :=
  ⟨_, qclaFanout_lower dim n qc qcat G env venv,
     qclaFanout_correct F dim n qc qcat c hn hqc hqt hn0 hsep hcd hdim⟩

/-- ⚠⚠ ANTI-VACUITY at `n = 4`, the smallest width where the tree is genuinely a TREE: cell 3 is
copied from cell 1, which was itself written by an earlier trip rather than by the seed.  At
`n ≤ 3` every source is cell 0 or 1 and the prefix invariant would never be exercised. -/
theorem qclaFanout_is_satisfiable :
    ∃ C : BaseCom 8,
      (elabAt cxGadgets [] 4 [] (Circ.call "qclaFanout"
          [GExpr.lit 4, GExpr.lit 0, GExpr.lit 1] MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple cxFanoutReq cxDefs (0 + 1)
          (ctxOf cxFanoutReq 8 [("n",4),("qc",0),("qcat",1)]) 8 C :=
  qclaFanout_spec_is_about_the_parsed_call 0 8 4 0 1 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega) (by intro i hi; omega)
    (by omega) (by omega) 0 [] []

/-! ## §11 `qclaFanoutInv` — THE SAME TREE, RUN BACKWARDS

    gadget qclaFanoutInv[q: max(qc + 1, qcat + n)](n, qc, qcat):
      for n > k ≥ 0:
        if k ≠ 0:
          CX(qcat + (k - 1)//2, qcat + k)
      CX(qc, qcat)

    spec qclaFanoutInv:
      ∀ d < 2 .
        assumes {{ |d⟩_q[qc] ⊗ |d*(2^n - 1)⟩_q[qcat, qcat + n) }}
        ensures {{ |d⟩_q[qc] ⊗ |0⟩_q[qcat, qcat + n) }}

★★ THIS IS THE ROW THAT NEEDED RAIL §10b.  It is a `for hi > k ≥ lo` — a DESCENDING loop — and the
only descending lowering in the tree concluded at `gateCom dim (downGate …)`, usable only by a row
TRANSPLANTING from an existing `Gate` tree.  This one has no `Gate` twin, so the plain-`Com`
`toBaseCom_unrollDown` / `c_eval_forRangeDown_basis` had to exist first.

⚠ THE CELL INDEX IS `k` ITSELF, not `lo + k`: `elab_forRangeDown` binds the variable directly.
Measured at `n = 4` (`CX(2,4)`, `CX(1,3)`, `CX(1,2)`, `skip`) — the `k = 0` trip is a genuine
`Circ.skip`, which is what makes cell 0 survive the loop for the trailing `CX(qc, qcat)` to clear.

★ THE INVARIANT RUNS THE OTHER WAY from §10's: trip `k` reads cell `(k-1)/2 < k`, which the
descending order has NOT yet cleared, and clears cell `k`. So after the trips `n-1 … m+1` the band
holds `if d then 2^(m+1) - 1 else 0` — the same family of values as the forward row, traversed in
the opposite direction. -/

/-- ★★★★★ the descending tree invariant.  ⚠ Stated at `m+1` rather than `m` because the `k = 0`
trip is the identity: at `m = 0` the list is `[0]` and the fold must be a NO-OP, which a statement
starting from `2^m - 1` could not express uniformly. -/
theorem fanoutInv_fold_eq (a n : Nat) (d : Bool) (B : BasisFn) :
    ∀ m, m + 1 ≤ n →
      ((List.range (m+1)).reverse).foldl
          (fun g k => if k ≠ 0
                      then update g (a + 1 * k)
                        (xor (g (a + 1 * k)) (g (a + 1 * ((k-1)/2))))
                      else g)
          (writeBits (strideWires a 1 n) (if d then 2^(m+1) - 1 else 0) B)
        = writeBits (strideWires a 1 n) (if d then 1 else 0) B := by
  intro m
  induction m with
  | zero => intro _; norm_num
  | succ M ih =>
      intro hM
      rw [show List.range (M+1+1) = List.range (M+1) ++ [M+1] from List.range_succ,
          List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
                 List.foldl_cons]
      have hne0 : (M+1) ≠ 0 := by omega
      rw [if_pos hne0]
      have htgt : M + 1 < n := by omega
      have hsrc : (M+1-1)/2 < n := by omega
      have hS : writeBits (strideWires a 1 n) (if d then 2^(M+1+1) - 1 else 0) B
            (a + 1 * ((M+1-1)/2)) = d := by
        rw [writeBits_stride_at a 1 _ (by omega) n B _ hsrc]
        cases d <;> simp [Nat.testBit_two_pow_sub_one] <;> omega
      have hT : writeBits (strideWires a 1 n) (if d then 2^(M+1+1) - 1 else 0) B (a + 1 * (M+1))
          = d := by
        rw [writeBits_stride_at a 1 _ (by omega) n B (M+1) htgt]
        cases d <;> simp [Nat.testBit_two_pow_sub_one] <;> omega
      rw [hS, hT, Bool.xor_self]
      -- one cleared cell turns `2^(M+2)-1` into `2^(M+1)-1`; then the IH finishes descending.
      rw [show update (writeBits (strideWires a 1 n) (if d then 2^(M+1+1) - 1 else 0) B)
              (a + 1 * (M+1)) false
            = writeBits (strideWires a 1 n) (if d then 2^(M+1) - 1 else 0) B from by
            funext x
            by_cases hx : ∃ i, i < n ∧ x = a + 1 * i
            · obtain ⟨i, hi, rfl⟩ := hx
              rw [writeBits_stride_at a 1 _ (by omega) n B i hi]
              by_cases hiM : i = M + 1
              · rw [hiM, update_eq]
                cases d <;> simp [Nat.testBit_two_pow_sub_one]
              · have hnex : a + 1 * i ≠ a + 1 * (M+1) := by omega
                rw [update_neq _ _ _ _ hnex, writeBits_stride_at a 1 _ (by omega) n B i hi]
                cases d
                · simp
                · simp only [if_pos, Nat.testBit_two_pow_sub_one, decide_eq_decide]
                  omega
            · simp only [not_exists, not_and] at hx
              rw [update_neq _ _ _ _ (fun he => absurd he (hx (M+1) htgt)),
                  writeBits_stride_off a 1 _ n B x (fun i hi he => absurd he (hx i hi)),
                  writeBits_stride_off a 1 _ n B x (fun i hi he => absurd he (hx i hi))]]
      exact ih (by omega)

/-- ★ …and the trailing `CX(qc, qcat)` clears the last cell, returning the band to the state the
control write alone describes.  ⚠ `B` is `update (fun _ => false) qc d`, which is already `false`
on every band wire — so the result is `B` itself and no third value is needed. -/
theorem fanoutInv_final (a n qc : Nat) (d : Bool) (hn : 0 < n)
    (hqc : ∀ i, i < n → qc ≠ a + 1 * i) :
    update (writeBits (strideWires a 1 n) (if d then 1 else 0)
        (update (fun _ => false) qc d)) a
      (xor (writeBits (strideWires a 1 n) (if d then 1 else 0)
              (update (fun _ => false) qc d) a)
           (writeBits (strideWires a 1 n) (if d then 1 else 0)
              (update (fun _ => false) qc d) qc))
      = update (fun _ => false) qc d := by
  have hqa : qc ≠ a := by have := hqc 0 hn; omega
  have hc : writeBits (strideWires a 1 n) (if d then 1 else 0)
      (update (fun _ => false) qc d) qc = d := by
    rw [writeBits_stride_off a 1 _ n _ qc (fun i hi he => hqc i hi he), update_eq]
  have ha : writeBits (strideWires a 1 n) (if d then 1 else 0)
      (update (fun _ => false) qc d) a = d := by
    -- ⚠ do NOT `rw` `a = a + 1*0`: it fires inside `strideWires a 1 n` too and the pattern
    --   for `writeBits_stride_at` then no longer matches.  Normalise the LEMMA, not the goal.
    have hstep := writeBits_stride_at a 1 (if d then 1 else 0) (by omega) n
      (update (fun _ => false) qc d) 0 hn
    rw [show a + 1 * 0 = a from by omega] at hstep
    rw [hstep]
    cases d <;> simp
  rw [ha, hc, Bool.xor_self]
  funext x
  by_cases hx : ∃ i, i < n ∧ x = a + 1 * i
  · obtain ⟨i, hi, rfl⟩ := hx
    have hne2 : ¬ (a + 1 * i = qc) := fun he => (hqc i hi) he.symm
    by_cases hi0 : i = 0
    · subst hi0
      rw [show a + 1 * 0 = a from by omega, update_eq]
      simp only [update, if_neg (show ¬ (a = qc) from fun he => hqa he.symm)]
    · have hnex : ¬ (a + 1 * i = a) := by omega
      rw [update_neq _ _ _ _ hnex, writeBits_stride_at a 1 _ (by omega) n _ i hi]
      have h1 : Nat.testBit 1 i = false := by
        rw [show (1:Nat) = 2^0 from rfl, Nat.testBit_two_pow]
        simp only [decide_eq_false_iff_not]
        omega
      simp only [update, if_neg hne2]
      cases d <;> simp [h1]
  · simp only [not_exists, not_and] at hx
    have hnex : ¬ (x = a) := fun he => absurd he (by simpa using hx 0 hn)
    rw [update_neq _ _ _ _ hnex,
        writeBits_stride_off a 1 _ n _ x (fun i hi he => absurd he (hx i hi))]

/-! ### §11a THE CIRCUIT — ⚠ FUEL `F+5`: call, seq, forRangeDown, ite, leaf -/

theorem qclaFanoutInv_lower (dim n qc qcat F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+5) env
        (Circ.call "qclaFanoutInv" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq
                (((List.range n).reverse).foldl
                  (fun acc k => Com.useq acc
                    (if k ≠ 0 then Com.embedU (BaseUCom.CNOT (qcat + (k-1)/2) (qcat + k))
                     else Com.cskip))
                  Com.cskip)
                (Com.embedU (BaseUCom.CNOT qc qcat))) := by
  show ((Circ.seq
          (FormalRV.QParam.unrollDown
            (fun k => elabAt cxGadgets [] (F+2) (("k", k) :: env)
              (Circ.ite (GPred.nonzero (GExpr.var "k"))
                (Circ.CX (GExpr.add (GExpr.lit qcat)
                    (GExpr.div (GExpr.sub (GExpr.var "k") (GExpr.lit 1)) (GExpr.lit 2)))
                  (GExpr.add (GExpr.lit qcat) (GExpr.var "k")))
                Circ.skip)) n)
          (Circ.CX (GExpr.lit qc) (GExpr.lit qcat)))).toBaseCom [] dim venv 0 = _
  have hcell : ∀ k, (elabAt cxGadgets [] (F+2) (("k", k) :: env)
        (Circ.ite (GPred.nonzero (GExpr.var "k"))
          (Circ.CX (GExpr.add (GExpr.lit qcat)
              (GExpr.div (GExpr.sub (GExpr.var "k") (GExpr.lit 1)) (GExpr.lit 2)))
            (GExpr.add (GExpr.lit qcat) (GExpr.var "k")))
          Circ.skip)).toBaseCom [] dim venv 0
      = some (if k ≠ 0 then Com.embedU (BaseUCom.CNOT (qcat + (k-1)/2) (qcat + k))
              else Com.cskip) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [if_neg (show ¬ ((0:Nat) ≠ 0) from by simp)]
      have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", 0) :: env) [] = false := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
      rw [FormalRV.QParam.elab_ite, hp]
      rfl
    · rw [if_pos hk]
      have hp : (GPred.nonzero (GExpr.var "k")).eval (("k", k) :: env) [] = true := by
        simp [GPred.eval, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hk]
      rw [FormalRV.QParam.elab_ite, hp]
      show some (Com.embedU (BaseUCom.CNOT (0 + (qcat + (k-1)/2)) (0 + (qcat + k)))) = _
      simp only [Nat.zero_add]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (toBaseCom_unrollDown [] venv 0 _ _ hcell n) ?_
  show some (Com.embedU (BaseUCom.CNOT (0 + qc) (0 + qcat))) = _
  simp only [Nat.zero_add]

/-! ### §11b THE ROW -/

/-- ★★★★★★ **`qclaFanoutInv` MEETS ITS PARSED `assumes`/`ensures`.** -/
theorem qclaFanoutInv_correct (F dim n qc qcat : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qc" = ((qc : ℕ) : ℂ))
    (hqt : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hn0 : 0 < n) (hsep : ∀ i, i < n → qc ≠ qcat + i)
    (hcd : qc < dim) (hdim : qcat + n ≤ dim) :
    specTriple cxFanoutInvReq cxDefs (F + 1) c dim
      (Com.useq
        (((List.range n).reverse).foldl
          (fun acc k => Com.useq acc
            (if k ≠ 0 then Com.embedU (BaseUCom.CNOT (qcat + (k-1)/2) (qcat + k))
             else Com.cskip)) Com.cskip)
        (Com.embedU (BaseUCom.CNOT qc qcat))) := by
  have hsep' : ∀ i, i < n → qc ≠ qcat + 1 * i := by intro i hi; have := hsep i hi; omega
  refine specTriple_of_basis_relabel cxFanoutInvReq cxDefs (F + 1) c dim _ _ _
    (fun c' => update (fun _ => false) qc
      (Nat.testBit (toN (SExpr.evalF cxDefs (F+1) c' (SExpr.var "d"))) 0))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs (F+1) [("d", some (SExpr.lit 2))] c _
  intro jd hjd
  rw [cc_bound] at hjd
  dsimp only
  set cc : Ctx := c.withVar "d" ((jd : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCC : cc.lookupVar "qc" = ((qc : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hTT : cc.lookupVar "qcat" = ((qcat : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hDD : cc.lookupVar "d" = ((jd : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEc : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qc") = ((qc : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCC
  have hEt : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qcat") = ((qcat : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hTT
  have hEd : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "d") = ((jd : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hDD
  have hwt : Band.wires cxDefs (F+1) cc
      (Band.range Space.q (.var "qcat") (.add (.var "qcat") (.var "n")))
      = strideWires qcat 1 n := by
    rw [wires_range_q cxDefs (F+1) cc _ _ qcat (qcat + n) (hEt _)
          (valN_add _ _ _ _ _ qcat n (hEt _) (hEn _)),
        show qcat + n - qcat = n by omega]
  have hwc : Band.wires cxDefs (F+1) cc (Band.one Space.q (.var "qc")) = [qc] :=
    wires_one_q cxDefs (F+1) cc (SExpr.var "qc") qc (hEc _)
  have hAss : toN (SExpr.evalF cxDefs (F+1) cc
      (SExpr.mul (.var "d") (SExpr.sub (SExpr.pow (SExpr.lit 2) (.var "n")) (SExpr.lit 1))))
        = jd * (2^n - 1) :=
    valN_toN (valN_mul _ _ _ _ _ _ _ (hEd _)
      (valN_sub _ _ _ _ _ (2^n) 1 (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hEn _))
        (valN_lit _ _ _ _) Nat.one_le_two_pow))
  have hmask : jd * (2^n - 1) = (if Nat.testBit jd 0 then 2^n - 1 else 0) := by
    interval_cases jd <;> simp
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwc, hwt, valN_toN (hEd (F+1)), List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [List.zipIdx, List.map_cons, List.map_nil, List.mem_cons,
                 List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨hcd, by simp only [valN_toN (hEd (F+1)), update_eq]⟩
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qcat 1 n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qcat 1 n q.2 dim (by omega) hlt (by omega), ?_⟩
      show update (fun _ => false) qc
          (Nat.testBit (toN (SExpr.evalF cxDefs (F+1) cc (SExpr.var "d"))) 0) q.1 = _
      rw [hval]
      have hne : ¬ (qcat + 1 * q.2 = qc) := fun he => (hsep' q.2 hlt) he.symm
      simp only [update, if_neg hne]
  · have hbasis : basisOf cxDefs (F+1) cc
        (.tensor (.ketE (.var "d") (Band.one Space.q (.var "qc")))
                 (.ketE (SExpr.mul (.var "d")
                    (SExpr.sub (SExpr.pow (SExpr.lit 2) (.var "n")) (SExpr.lit 1)))
                   (Band.range Space.q (.var "qcat") (.add (.var "qcat") (.var "n")))))
          (fun _ => false)
        = writeBits (strideWires qcat 1 n) (if Nat.testBit jd 0 then 2^n - 1 else 0)
            (update (fun _ => false) qc (Nat.testBit jd 0)) := by
      simp only [basisOf, hwc, hwt, valN_toN (hEd (F+1)), hAss, writeBits_one, hmask]
    rw [hbasis, valN_toN (hEd (F+1))]
    -- ★ LOOP then the trailing CX, as an ASSIGNMENT identity first (the §10 lesson).
    have hfinal :
        (fun g => update g qcat (xor (g qcat) (g qc)))
          (((List.range n).reverse).foldl
            (fun g k => if k ≠ 0
                        then update g (qcat + 1 * k)
                          (xor (g (qcat + 1 * k)) (g (qcat + 1 * ((k-1)/2))))
                        else g)
            (writeBits (strideWires qcat 1 n) (if Nat.testBit jd 0 then 2^n - 1 else 0)
              (update (fun _ => false) qc (Nat.testBit jd 0))))
          = update (fun _ => false) qc (Nat.testBit jd 0) := by
      have hn1 : n = (n-1) + 1 := by omega
      rw [show ((List.range n).reverse) = ((List.range ((n-1)+1)).reverse) from by rw [← hn1],
          show (if Nat.testBit jd 0 then 2^n - 1 else 0)
             = (if Nat.testBit jd 0 then 2^((n-1)+1) - 1 else 0) from by rw [← hn1],
          fanoutInv_fold_eq qcat n (Nat.testBit jd 0) _ (n-1) (by omega)]
      exact fanoutInv_final qcat n qc (Nat.testBit jd 0) hn0 hsep'
    -- ⚠ STATE THE LOOP HALF AS A TYPED `have`.  Left to `exact`, `cell` and `act` stay
    --   metavariables and the composition rule fails to unify with a message about `dim`.
    have hloop : ∀ g : BasisFn,
        c_eval (((List.range n).reverse).foldl
            (fun acc k => Com.useq acc
              (if k ≠ 0 then Com.embedU (BaseUCom.CNOT (qcat + (k-1)/2) (qcat + k))
               else Com.cskip)) (Com.cskip : BaseCom dim)) (pureOf dim g)
          = pureOf dim (((List.range n).reverse).foldl
              (fun h k => if k ≠ 0
                          then update h (qcat + 1 * k)
                            (xor (h (qcat + 1 * k)) (h (qcat + 1 * ((k-1)/2))))
                          else h) g) := by
      intro g
      refine c_eval_foldl_basis _ _ ((List.range n).reverse) ?_ Com.cskip g g rfl
      intro k hk h
      have hk' : k < n := List.mem_range.mp (List.mem_reverse.mp hk)
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_neg (show ¬ ((0:Nat) ≠ 0) from by simp),
            if_neg (show ¬ ((0:Nat) ≠ 0) from by simp)]
        rfl
      · rw [if_pos hk0, if_pos hk0,
            show qcat + 1 * k = qcat + k from by omega,
            show qcat + 1 * ((k-1)/2) = qcat + (k-1)/2 from by omega]
        exact c_eval_cx_basis dim (qcat + (k-1)/2) (qcat + k) (by omega) (by omega)
          (by omega) h
    -- ⚠⚠ `conv_rhs`, NOT a bare `rw`: here the ACT *is* the base assignment
    --   (`update (fun _ => false) qc d`), so `rw [← hfinal]` also fires on the LEFT side and
    --   nests the whole circuit inside its own input.  `qclaFanout` did not hit this because its
    --   act was a `writeBits` that did not contain the base.
    conv_rhs => rw [← hfinal]
    exact c_eval_useq_basis _ _ _ _ hloop
      (fun g => c_eval_cx_basis dim qc qcat hcd (by omega) (by have := hsep 0 hn0; omega) g) _

theorem qclaFanoutInv_spec_is_about_the_parsed_call (F dim n qc qcat : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qc" = ((qc : ℕ) : ℂ))
    (hqt : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hn0 : 0 < n) (hsep : ∀ i, i < n → qc ≠ qcat + i)
    (hcd : qc < dim) (hdim : qcat + n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+5) env
          (Circ.call "qclaFanoutInv" [GExpr.lit n, GExpr.lit qc, GExpr.lit qcat]
            MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxFanoutInvReq cxDefs (F + 1) c dim C :=
  ⟨_, qclaFanoutInv_lower dim n qc qcat G env venv,
     qclaFanoutInv_correct F dim n qc qcat c hn hqc hqt hn0 hsep hcd hdim⟩

/-- ⚠⚠ ANTI-VACUITY at `n = 4`, again the smallest genuinely-branching width. -/
theorem qclaFanoutInv_is_satisfiable :
    ∃ C : BaseCom 8,
      (elabAt cxGadgets [] 5 [] (Circ.call "qclaFanoutInv"
          [GExpr.lit 4, GExpr.lit 0, GExpr.lit 1] MapExpr.idM)).toBaseCom [] 8 [] 0 = some C
      ∧ specTriple cxFanoutInvReq cxDefs (0 + 1)
          (ctxOf cxFanoutInvReq 8 [("n",4),("qc",0),("qcat",1)]) 8 C :=
  qclaFanoutInv_spec_is_about_the_parsed_call 0 8 4 0 1 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega) (by intro i hi; omega)
    (by omega) (by omega) 0 [] []

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
