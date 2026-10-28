import FormalRV.Audit.Textbook.Semantic.Composition.Proof.CompareRows

/-!
# The reversing swaps and `swapAccMult`

The `rev` value chain over `shDefs`, the reversing-swap shape `revSwap_shape_correct` stated once for
every block that has it, and its instances `revRegSwap_correct` and `encodeAdapter_correct`; then
`swapAccMult_correct`, the swap fold at a strided and a contiguous wire band.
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

/-! ## §N.17 `revRegSwap` — `rev` and `BitReverseVal`'s bit-reversal

```
gadget revRegSwap[q: oA + oB + n](n, oA, oB):
  for 0 ≤ r < n:
    qubitSwap(oA+r, oB+(n-1-r)) @ id()
```

The circuit half is §S's `swapFold` at `wa r = oA+r`, `wb r = oB+(n-1-r)`; the `requires`
(`0 < n`, and the two registers disjoint) is exactly `swapFold_at`'s hypothesis set.

The value half reuses `FormalRV/Arithmetic/BitReverseVal.lean`: `bitReverseVal_testBit` says bit
`j` of the reversal is bit `n-1-j` of the input.  The two recursions differ: the corpus's `revBits`
adds `bit(x,k) * 2^(w-1-k)` at a descending exponent while `funbool_to_nat` doubles and appends at
the bottom.  They agree only up to a factor, and the bridge that makes the induction go is

    revBitsN k n x = 2^(n-k) * funbool_to_nat k (fun j => x.testBit j)      (for k ≤ n)

— without the `2^(n-k)` the statement fails at every step.  At `k = n` the factor is `1` and
`revN n x = bitReverseVal n x`, so `testBit_revN` is the existing lemma, unchanged.

The two bands are read at `oA + 1*j` (`strideWires _ 1 _`), and `1 * j` does not reduce to `j`
at a symbolic `j`, so every band access needs an `omega`-backed `show`. -/

/-! ## §R The `rev` value chain -/

theorem sh_revBits_lookup : shDefs.find? (fun p => p.1 == "revBits")
    = some ("revBits",
        { params := ["k","w","x"],
          body :=
            SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
              (SExpr.add (SExpr.app "revBits" [SExpr.sub (.var "k") (.lit 1), .var "w", .var "x"])
                (SExpr.mul (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
                  (SExpr.pow (.lit 2)
                    (SExpr.sub (SExpr.sub (.var "w") (.lit 1))
                      (SExpr.sub (.var "k") (.lit 1)))))) }) := rfl

theorem sh_revBits_unfold (F : Nat) (c : Ctx) (K W X : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "revBits" [K, W, X])
      = SExpr.evalF shDefs F
          { c with vars := [("k", SExpr.evalF shDefs F c K),
                            ("w", SExpr.evalF shDefs F c W),
                            ("x", SExpr.evalF shDefs F c X)] ++ c.vars }
          (SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
            (SExpr.add (SExpr.app "revBits" [SExpr.sub (.var "k") (.lit 1), .var "w", .var "x"])
              (SExpr.mul (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
                (SExpr.pow (.lit 2)
                  (SExpr.sub (SExpr.sub (.var "w") (.lit 1))
                    (SExpr.sub (.var "k") (.lit 1))))))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [sh_revBits_lookup]
  rfl

set_option maxHeartbeats 1000000 in
theorem sh_revBits_value (w x : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke We Xe : SExpr), k ≤ w →
      (∀ f, SExpr.evalF shDefs f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c We = (w : ℂ)) →
      (∀ f, SExpr.evalF shDefs f c Xe = (x : ℂ)) →
      SExpr.evalF shDefs (F + (k+1)) c (SExpr.app "revBits" [Ke, We, Xe])
        = ((revBitsN k w x : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke We Xe _ hK _ _
      have hf : F + (0+1) = F + 1 := by omega
      rw [hf, sh_revBits_unfold F c Ke We Xe, hK F]
      refine valN_iteCmp_eq shDefs F _ _ _ _ _ 0 0 (revBitsN 0 w x)
        (valN_var _ _ _ _ _ rfl) (evalF_lit_any _ _ _ _) ?_ ?_
      · intro _; exact evalF_lit_any _ _ _ _
      · intro hne; exact absurd rfl hne
  | succ K ih =>
      intro F c Ke We Xe hkw hK hW hX
      have hf : F + (K+1+1) = (F + (K+1)) + 1 := by omega
      rw [hf, sh_revBits_unfold (F + (K+1)) c Ke We Xe, hK (F+(K+1)), hW (F+(K+1)),
          hX (F+(K+1))]
      set c' : Ctx := { c with vars := [("k", ((K+1:Nat):ℂ)), ("w", (w:ℂ)), ("x", (x:ℂ))]
                              ++ c.vars } with hc'
      have hvk : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "k") = ((K+1:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvw : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "w") = ((w:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hvx : ∀ f, SExpr.evalF shDefs f c' (SExpr.var "x") = ((x:Nat):ℂ) :=
        fun f => valN_var _ _ _ _ _ rfl
      have hpred : ∀ f, SExpr.evalF shDefs f c' (SExpr.sub (.var "k") (.lit 1)) = ((K:Nat):ℂ) := by
        intro f
        have h := valN_sub shDefs f c' (.var "k") (.lit 1) (K+1) 1 (hvk f)
          (evalF_lit_any _ _ _ _) (by omega)
        simpa using h
      have hwpred : ∀ f, SExpr.evalF shDefs f c' (SExpr.sub (.var "w") (.lit 1))
          = ((w-1:Nat):ℂ) :=
        fun f => valN_sub shDefs f c' (.var "w") (.lit 1) w 1 (hvw f)
          (evalF_lit_any _ _ _ _) (by omega)
      have hexp : ∀ f, SExpr.evalF shDefs f c'
          (SExpr.sub (SExpr.sub (.var "w") (.lit 1)) (SExpr.sub (.var "k") (.lit 1)))
          = ((w - 1 - K : Nat) : ℂ) :=
        fun f => valN_sub shDefs f c' _ _ (w-1) K (hwpred f) (hpred f) (by omega)
      have hrec : SExpr.evalF shDefs (F + (K+1)) c'
          (SExpr.app "revBits" [SExpr.sub (.var "k") (.lit 1), .var "w", .var "x"])
          = ((revBitsN K w x : Nat) : ℂ) := ih F c' _ _ _ (by omega) hpred hvw hvx
      have hbx : SExpr.evalF shDefs (F + (K+1)) c'
          (SExpr.app "bit" [.var "x", SExpr.sub (.var "k") (.lit 1)])
          = ((bitN x K : Nat) : ℂ) := by
        have e : F + (K+1) = (F+K) + 1 := by omega
        rw [e]; exact sh_bit_value (F+K) c' _ _ x K (hvx _) (hpred _)
      refine valN_iteCmp_eq shDefs (F+(K+1)) c' _ _ _ _ (K+1) 0 (revBitsN (K+1) w x)
        (hvk _) (evalF_lit_any _ _ _ _) (fun h => absurd h (by omega)) ?_
      intro _
      show SExpr.evalF shDefs (F+(K+1)) c' (SExpr.add _ _) = _
      exact evalF_add_nat _ _ _ _ _ (revBitsN K w x) (bitN x K * 2^(w-1-K)) hrec
        (evalF_mul_nat _ _ _ _ _ (bitN x K) (2^(w-1-K)) hbx
          (valN_pow _ _ _ _ _ 2 (w-1-K) (evalF_lit_any _ _ _ _) (hexp _)))

theorem sh_rev_lookup : shDefs.find? (fun p => p.1 == "rev")
    = some ("rev", { params := ["w","x"],
                     body := SExpr.app "revBits" [.var "w", .var "w", .var "x"] }) := rfl

theorem sh_rev_unfold (F : Nat) (c : Ctx) (W X : SExpr) :
    SExpr.evalF shDefs (F+1) c (SExpr.app "rev" [W, X])
      = SExpr.evalF shDefs F
          { c with vars := [("w", SExpr.evalF shDefs F c W),
                            ("x", SExpr.evalF shDefs F c X)] ++ c.vars }
          (SExpr.app "revBits" [.var "w", .var "w", .var "x"]) := by
  conv_lhs => rw [SExpr.evalF]
  rw [sh_rev_lookup]
  rfl

theorem sh_rev_value (F : Nat) (c : Ctx) (W X : SExpr) (w x : Nat)
    (hW : SExpr.evalF shDefs (F + (w+1)) c W = (w : ℂ))
    (hX : SExpr.evalF shDefs (F + (w+1)) c X = (x : ℂ)) :
    SExpr.evalF shDefs (F + (w+2)) c (SExpr.app "rev" [W, X])
      = ((revN w x : Nat) : ℂ) := by
  have hf : F + (w+2) = (F + (w+1)) + 1 := by omega
  rw [hf, sh_rev_unfold (F + (w+1)) c W X, hW, hX]
  exact sh_revBits_value w x w F _ _ _ _ (le_refl w)
    (fun f => valN_var _ _ _ _ _ rfl) (fun f => valN_var _ _ _ _ _ rfl)
    (fun f => valN_var _ _ _ _ _ rfl)

/-! ## The lowering -/

noncomputable abbrev swapCom (dim A B : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT A B))
    (Com.useq (Com.embedU (BaseUCom.CNOT B A)) (Com.embedU (BaseUCom.CNOT A B)))

theorem qubitSwap_lower_G (dim A B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "qubitSwap" [GExpr.lit A, GExpr.lit B] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (swapCom dim A B) := by
  show some (Com.useq (Com.embedU (BaseUCom.CNOT (0+A) (0+B)))
             (Com.useq (Com.embedU (BaseUCom.CNOT (0+B) (0+A)))
               (Com.embedU (BaseUCom.CNOT (0+A) (0+B))))) = _
  simp only [Nat.zero_add]

theorem revRegSwap_lower_G (dim n oA oB F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+10) env
        (Circ.call "revRegSwap" [GExpr.lit n, GExpr.lit oA, GExpr.lit oB]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
          (fun acc r => Com.useq acc (swapCom dim (oA + r) (oB + (n-1-r)))) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun r => FormalRV.QParam.elabAt shGadgets [] (F+8) (("r", 0+r) :: env)
            (Circ.call "qubitSwap"
              [GExpr.lit (oA + (0+r)), GExpr.lit (oB + (n-1-(0+r)))] MapExpr.idM))
          n).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun r => by simpa using qubitSwap_lower_G dim (oA + (0+r)) (oB + (n-1-(0+r))) F _ venv) n

/-! ## the PINS -/

abbrev rrA : Band := Band.range Space.q (.var "oA") (SExpr.add (.var "oA") (.var "n"))
abbrev rrB : Band := Band.range Space.q (.var "oB") (SExpr.add (.var "oB") (.var "n"))

theorem revRegSwap_binders : shRevRegSwapReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "n"))),
       ("v", some (SExpr.pow (.lit 2) (.var "n")))] := rfl

abbrev rsAssumesW (loA hiA loB hiB : SExpr) : Writer :=
  (Writer.ketE (.var "u") (Band.range Space.q loA hiA)).tensor
    (Writer.ketE (.var "v") (Band.range Space.q loB hiB))

abbrev rsEnsuresW (loA hiA loB hiB We : SExpr) : Writer :=
  (Writer.ketE (SExpr.app "rev" [We, .var "v"]) (Band.range Space.q loA hiA)).tensor
    (Writer.ketE (SExpr.app "rev" [We, .var "u"]) (Band.range Space.q loB hiB))

theorem revRegSwap_assumes : shRevRegSwapReq.assumes
    = some { ket := Ket.w (rsAssumesW (.var "oA") (SExpr.add (.var "oA") (.var "n"))
        (.var "oB") (SExpr.add (.var "oB") (.var "n"))) } := rfl

theorem revRegSwap_ensures : shRevRegSwapReq.ensures
    = some { ket := Ket.w (rsEnsuresW (.var "oA") (SExpr.add (.var "oA") (.var "n"))
        (.var "oB") (SExpr.add (.var "oB") (.var "n")) (.var "n")) } := rfl

/-! ### THE REVERSING-SWAP SHAPE, stated once for every block that has it

`encodeAdapter` is `revRegSwap` at CONCRETE offsets: same two `Band.range` writers holding
`u`/`v` and then `rev(w,v)`/`rev(w,u)`, but with `q[0,bits)` and `q[3*bits+3, 4*bits+3)` in place of
`q[oA,oA+n)`.  Opening the four endpoint expressions AND the width expression turns the second row
into an instance — the same move that made `condSub` free.

`We` occurs in the `rev` calls only; the binder bounds `u,v < 2^We` are NEVER USED, because a
swap does not care how large the values are — it moves whole wires.  So the shape needs no
hypothesis about them, which is why one `hWe` at the fully-extended context suffices. -/
set_option maxHeartbeats 4000000 in
theorem revSwap_shape_correct (b : SpecBlock) (loA hiA loB hiB We : SExpr)
    (F : Nat) (c : Ctx) (dim n oA oB : Nat)
    (hBin : b.binders = [("u", some (SExpr.pow (.lit 2) We)),
                         ("v", some (SExpr.pow (.lit 2) We))])
    (hA : b.assumes = some { ket := Ket.w (rsAssumesW loA hiA loB hiB) })
    (hE : b.ensures = some { ket := Ket.w (rsEnsuresW loA hiA loB hiB We) })
    (hloA : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) loA = (oA : ℂ))
    (hhiA : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) hiA = ((oA + n : Nat) : ℂ))
    (hloB : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) loB = (oB : ℂ))
    (hhiB : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) hiB = ((oB + n : Nat) : ℂ))
    (hWe : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) We = (n : ℂ))
    (hn0 : 0 < n) (hdisj : oA + n ≤ oB ∨ oB + n ≤ oA)
    (hdA : oA + n ≤ dim) (hdB : oB + n ≤ dim) :
    specTriple b shDefs (F + (n+2)) c dim
      ((List.range n).foldl
        (fun acc r => Com.useq acc (swapCom dim (oA + r) (oB + (n-1-r)))) Com.cskip) := by
  have hwaI : ∀ i j, i < n → j < n → oA + i = oA + j → i = j := by intro i j _ _ h; omega
  have hwbI : ∀ i j, i < n → j < n → oB + (n-1-i) = oB + (n-1-j) → i = j := by
    intro i j hi hj h; omega
  have hab : ∀ i j, i < n → j < n → oA + i ≠ oB + (n-1-j) := by intro i j hi hj; omega
  refine specTriple_of_basis_relabel b shDefs (F + (n+2)) c dim _ _ _
    (fun c' => swapFold (fun r => oA + r) (fun r => oB + (n-1-r)) n
        (basisOf shDefs (F + (n+2)) c' (rsAssumesW loA hiA loB hiB) (fun _ => false)))
    hA hE rfl rfl ?_
  rw [hBin]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hccx
  have hu : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hwA : Band.wires shDefs (F + (n+2)) cc (Band.range Space.q loA hiA)
      = strideWires oA 1 n :=
    wires_range2 shDefs _ cc loA hiA oA n (by rw [hccx]; exact hloA _ _ _)
      (by rw [hccx]; exact hhiA _ _ _)
  have hwB : Band.wires shDefs (F + (n+2)) cc (Band.range Space.q loB hiB)
      = strideWires oB 1 n :=
    wires_range2 shDefs _ cc loB hiB oB n (by rw [hccx]; exact hloB _ _ _)
      (by rw [hccx]; exact hhiB _ _ _)
  have hs0 : basisOf shDefs (F + (n+2)) cc (rsAssumesW loA hiA loB hiB) (fun _ => false)
      = writeBits (strideWires oB 1 n) jv
          (writeBits (strideWires oA 1 n) ju (fun _ => false)) := by
    show writeBits (Band.wires shDefs (F + (n+2)) cc (Band.range Space.q loB hiB))
          (toN (SExpr.evalF shDefs (F + (n+2)) cc (SExpr.var "v")))
          (writeBits (Band.wires shDefs (F + (n+2)) cc (Band.range Space.q loA hiA))
            (toN (SExpr.evalF shDefs (F + (n+2)) cc (SExpr.var "u"))) (fun _ => false)) = _
    rw [hwA, hwB, valN_toN (hu _), valN_toN (hv _)]
  have hA' : ∀ i, i < n →
      writeBits (strideWires oB 1 n) jv (writeBits (strideWires oA 1 n) ju (fun _ => false))
        (oA + i) = Nat.testBit ju i := by
    intro i hi
    rw [writeBits_stride_off oB 1 jv n _ (oA + i) (fun p hp => by omega),
        show oA + i = oA + 1*i by omega,
        writeBits_stride_at oA 1 ju (by omega) n _ i hi]
  have hB' : ∀ i, i < n →
      writeBits (strideWires oB 1 n) jv (writeBits (strideWires oA 1 n) ju (fun _ => false))
        (oB + i) = Nat.testBit jv i := by
    intro i hi
    rw [show oB + i = oB + 1*i by omega,
        writeBits_stride_at oB 1 jv (by omega) n _ i hi]
  have hVu : toN (SExpr.evalF shDefs (F + (n+2)) cc (SExpr.app "rev" [We, .var "u"]))
      = revN n ju :=
    valN_toN (sh_rev_value F cc _ _ n ju (by rw [hccx]; exact hWe _ _ _) (hu _))
  have hVv : toN (SExpr.evalF shDefs (F + (n+2)) cc (SExpr.app "rev" [We, .var "v"]))
      = revN n jv :=
    valN_toN (sh_rev_value F cc _ _ n jv (by rw [hccx]; exact hWe _ _ _) (hv _))
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwA, hwB, hVu, hVv, List.mem_append, List.mem_map] at hp
    simp only [hs0]
    rcases hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem oA 1 n q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show oA + 1*q.2 = oA + q.2 by omega]
      rw [(swapFold_at (fun r => oA + r) (fun r => oB + (n-1-r)) _ n hwaI hwbI hab n
            (le_refl n) q.2 hlt).1, hB' (n-1-q.2) (by omega), testBit_revN n jv q.2 hlt]
    · obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem oB 1 n q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show oB + 1*q.2 = oB + (n-1-(n-1-q.2)) by omega]
      rw [(swapFold_at (fun r => oA + r) (fun r => oB + (n-1-r)) _ n hwaI hwbI hab n
            (le_refl n) (n-1-q.2) (by omega)).2, hA' (n-1-q.2) (by omega),
          testBit_revN n ju q.2 hlt]
  · simp only [hs0]
    exact c_eval_loop_basis (dim := dim)
      (fun r => swapCom dim (oA + r) (oB + (n-1-r)))
      (fun r => swapAct (oA + r) (oB + (n-1-r))) (List.range n)
      (fun r hr g => by
        have hrn := List.mem_range.mp hr
        exact swapCell_basis dim (oA + r) (oB + (n-1-r)) (by omega) (by omega)
          (hab r r hrn hrn) g) _

/-- `revRegSwap` is the shape at its own four endpoint expressions. -/
theorem revRegSwap_correct (F : Nat) (c : Ctx) (dim n oA oB : Nat)
    (hnc : c.lookupVar "n" = (n : ℂ)) (hac : c.lookupVar "oA" = (oA : ℂ))
    (hbc : c.lookupVar "oB" = (oB : ℂ))
    (hn0 : 0 < n) (hdisj : oA + n ≤ oB ∨ oB + n ≤ oA)
    (hdA : oA + n ≤ dim) (hdB : oB + n ≤ dim) :
    specTriple shRevRegSwapReq shDefs (F + (n+2)) c dim
      ((List.range n).foldl
        (fun acc r => Com.useq acc (swapCom dim (oA + r) (oB + (n-1-r)))) Com.cskip) := by
  have hn : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) (SExpr.var "n") = (n : ℂ) :=
    fun g x y => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have ha : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) (SExpr.var "oA") = (oA : ℂ) :=
    fun g x y => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hac)
  have hb : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) (SExpr.var "oB") = (oB : ℂ) :=
    fun g x y => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  exact revSwap_shape_correct shRevRegSwapReq _ _ _ _ _ F c dim n oA oB
    revRegSwap_binders revRegSwap_assumes revRegSwap_ensures
    ha (fun g x y => evalF_add_nat _ _ _ _ _ oA n (ha g x y) (hn g x y)) hb
    (fun g x y => evalF_add_nat _ _ _ _ _ oB n (hb g x y) (hn g x y)) hn hn0 hdisj hdA hdB

theorem revRegSwap_meets_its_spec (F : Nat) (c : Ctx) (dim n oA oB : Nat)
    (hnc : c.lookupVar "n" = (n : ℂ)) (hac : c.lookupVar "oA" = (oA : ℂ))
    (hbc : c.lookupVar "oB" = (oB : ℂ))
    (hn0 : 0 < n) (hdisj : oA + n ≤ oB ∨ oB + n ≤ oA)
    (hdA : oA + n ≤ dim) (hdB : oB + n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+10) env
            (Circ.call "revRegSwap" [GExpr.lit n, GExpr.lit oA, GExpr.lit oB]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shRevRegSwapReq shDefs (F + (n+2)) c dim Cm := by
  rw [revRegSwap_lower_G] at hC2
  cases hC2
  exact revRegSwap_correct F c dim n oA oB hnc hac hbc hn0 hdisj hdA hdB

theorem revRegSwap_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hac : c.lookupVar "oA" = ((0 : Nat) : ℂ))
    (hbc : c.lookupVar "oB" = ((2 : Nat) : ℂ)) :
    specTriple shRevRegSwapReq shDefs (F + (2+2)) c 4
      ((List.range 2).foldl
        (fun acc r => Com.useq acc (swapCom 4 (0 + r) (2 + (2-1-r)))) Com.cskip) :=
  revRegSwap_meets_its_spec F c 4 2 0 2 hnc hac hbc (by omega) (Or.inl (by omega))
    (by omega) (by omega) 0 [] [] _ (revRegSwap_lower_G 4 2 0 2 0 [] [])

/-! ## §N.18 **`encodeAdapter`** — the SECOND instance of the reversing-swap shape

```
gadget encodeAdapter[q: 4*bits + 3](bits):
  revRegSwap(bits, 0, bits+(2+(2*bits+1)+0)) @ id()
```

No proof: `revSwap_shape_correct` at `(loA,hiA,loB,hiB,We) = (0, bits, 3*bits+3, 4*bits+3, bits)`.
Second time the SLOT-generalisation has paid for a whole row (after `condSub`).

The LOWERING will NOT go through by rewriting the offset first.  `elabAt` literalises the
argument by EVALUATING it, so `lit (bits + (2 + (2*bits+1) + 0))` and `lit (3*bits+3)` elaborate to
DIFFERENT terms at a symbolic `bits` — they are propositionally but not definitionally equal.
Rewrite the GOAL's right-hand side into the raw form and quote `revRegSwap_lower_G` unrewritten;
rewriting the pin instead breaks the defeq that makes the `exact` work. -/

theorem encodeAdapter_binders : shEncodeAdapterReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))),
       ("v", some (SExpr.pow (.lit 2) (.var "bits")))] := rfl

theorem encodeAdapter_assumes : shEncodeAdapterReq.assumes
    = some { ket := Ket.w (rsAssumesW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3))) } := rfl

theorem encodeAdapter_ensures : shEncodeAdapterReq.ensures
    = some { ket := Ket.w (rsEnsuresW (.lit 0) (.var "bits")
        (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))
        (SExpr.add (SExpr.mul (.lit 4) (.var "bits")) (.lit 3)) (.var "bits")) } := rfl

theorem encodeAdapter_lower_G (dim bits F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+11) env
        (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range bits).foldl
          (fun acc r => Com.useq acc (swapCom dim (0 + r) ((3*bits+3) + (bits-1-r))))
          Com.cskip) := by
  rw [show (3*bits+3) = bits + (2 + (2*bits+1) + 0) from by omega]
  exact revRegSwap_lower_G dim bits 0 (bits + (2 + (2*bits+1) + 0)) F env venv

set_option maxHeartbeats 4000000 in
theorem encodeAdapter_correct (F : Nat) (c : Ctx) (dim bits : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ))
    (hb0 : 0 < bits) (hdim : 4*bits + 3 ≤ dim) :
    specTriple shEncodeAdapterReq shDefs (F + (bits+2)) c dim
      ((List.range bits).foldl
        (fun acc r => Com.useq acc (swapCom dim (0 + r) ((3*bits+3) + (bits-1-r))))
        Com.cskip) := by
  have hbe : ∀ (g : Nat) (x y : ℂ),
      SExpr.evalF shDefs g ((c.withVar "u" x).withVar "v" y) (SExpr.var "bits") = (bits : ℂ) :=
    fun g x y => valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  exact revSwap_shape_correct shEncodeAdapterReq _ _ _ _ _ F c dim bits 0 (3*bits+3)
    encodeAdapter_binders encodeAdapter_assumes encodeAdapter_ensures
    (fun g x y => evalF_lit_any _ _ _ _)
    (fun g x y => by rw [show 0 + bits = bits from by omega]; exact hbe g x y)
    (fun g x y => evalF_add_nat _ _ _ _ _ (3*bits) 3
      (evalF_mul_nat _ _ _ _ _ 3 bits (evalF_lit_any _ _ _ _) (hbe g x y)) (evalF_lit_any _ _ _ _))
    (fun g x y => by
      rw [show (3*bits+3) + bits = 4*bits + 3 from by omega]
      exact evalF_add_nat _ _ _ _ _ (4*bits) 3
        (evalF_mul_nat _ _ _ _ _ 4 bits (evalF_lit_any _ _ _ _) (hbe g x y)) (evalF_lit_any _ _ _ _))
    hbe hb0 (Or.inl (by omega)) (by omega) (by omega)

theorem encodeAdapter_meets_its_spec (F : Nat) (c : Ctx) (dim bits : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ))
    (hb0 : 0 < bits) (hdim : 4*bits + 3 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+11) env
            (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple shEncodeAdapterReq shDefs (F + (bits+2)) c dim Cm := by
  rw [encodeAdapter_lower_G] at hC2
  cases hC2
  exact encodeAdapter_correct F c dim bits hnc hb0 hdim

theorem encodeAdapter_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) :
    specTriple shEncodeAdapterReq shDefs (F + (2+2)) c 11
      ((List.range 2).foldl
        (fun acc r => Com.useq acc (swapCom 11 (0 + r) ((3*2+3) + (2-1-r)))) Com.cskip) :=
  encodeAdapter_meets_its_spec F c 11 2 hnc (by omega) (by omega) 0 [] [] _
    (encodeAdapter_lower_G 11 2 0 [] [])

/-! ## §N.19 **`swapAccMult`** — §S's fold at a STRIDED/CONTIGUOUS wire pair

```
gadget swapAccMult[q: 4*bits + 3](bits):
  for 0 ≤ s < bits:
    qubitSwap(2+2*s+1, 2+(2*bits+1)+s) @ id()
```

Third and last user of §S.  The point of stating `swapFold_at` over ARBITRARY maps is visible
here: `revRegSwap` pairs contiguous-with-reversed-contiguous, this one pairs a STRIDED odd band
with a CONTIGUOUS accumulator, and the fold lemma is quoted unchanged.  Injectivity and
disjointness are pure `omega` at these maps.

The `assumes` is a SIX-factor tensor and three of the factors are never touched — wires 0,1,2
and the whole EVEN band.  Those cost four `z`-reads, and the even band is disjoint from the swap
only because the swapped wires are ODD (`2+2s+1`); nothing in the `requires` says so, it is forced
by the wire ARITHMETIC.

Do NOT put `List.mem_map` in the outer `simp only … at hp`: it rewrites the three SINGLETON
bands' membership into an existential too, and the `subst` for those branches then fails.  Split
it per branch. -/

abbrev saA (s : Nat) : Nat := 2 + 2*s + 1
abbrev saB (bits s : Nat) : Nat := 2 + (2*bits + 1) + s

abbrev saOdd : Band :=
  Band.strided Space.q (.lit 3) (SExpr.add (SExpr.mul (.lit 2) (.var "bits")) (.lit 2)) (.lit 2)
abbrev saEven : Band :=
  Band.strided Space.q (.lit 4) (SExpr.add (SExpr.mul (.lit 2) (.var "bits")) (.lit 3)) (.lit 2)
abbrev saAcc : Band :=
  Band.range Space.q (SExpr.add (SExpr.mul (.lit 2) (.var "bits")) (.lit 3))
    (SExpr.add (SExpr.mul (.lit 3) (.var "bits")) (.lit 3))

abbrev saW (x y : SExpr) : Writer :=
  (((((Writer.ketConst false (Band.one Space.q (.lit 0))).tensor
        (Writer.ketConst false (Band.one Space.q (.lit 1)))).tensor
      (Writer.ketConst false (Band.one Space.q (.lit 2)))).tensor
    (Writer.ketE x saOdd)).tensor
    (Writer.ketConst false saEven)).tensor
    (Writer.ketE y saAcc)

theorem swapAccMult_binders : shSwapAccMultReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "bits"))),
       ("v", some (SExpr.pow (.lit 2) (.var "bits")))] := rfl

theorem swapAccMult_assumes : shSwapAccMultReq.assumes
    = some { ket := Ket.w (saW (.var "v") (.var "u")) } := rfl

theorem swapAccMult_ensures : shSwapAccMultReq.ensures
    = some { ket := Ket.w (saW (.var "u") (.var "v")) } := rfl

theorem wires_saOdd (F : Nat) (c : Ctx) (bits : Nat) (hb0 : 0 < bits)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires shDefs F c saOdd = strideWires 3 2 bits := by
  rw [wires_strided_q shDefs F c _ _ _ 3 (2*bits+2) 2 (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ (2*bits) 2 (evalF_mul_nat _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn)
          (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_saEven (F : Nat) (c : Ctx) (bits : Nat) (hb0 : 0 < bits)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires shDefs F c saEven = strideWires 4 2 bits := by
  rw [wires_strided_q shDefs F c _ _ _ 4 (2*bits+3) 2 (evalF_lit_any _ _ _ _)
        (evalF_add_nat _ _ _ _ _ (2*bits) 3 (evalF_mul_nat _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn)
          (evalF_lit_any _ _ _ _)) (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_saAcc (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF shDefs F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires shDefs F c saAcc = strideWires (2*bits+3) 1 bits :=
  wires_range2 shDefs F c _ _ (2*bits+3) bits
    (evalF_add_nat _ _ _ _ _ (2*bits) 3 (evalF_mul_nat _ _ _ _ _ 2 bits (evalF_lit_any _ _ _ _) hn)
      (evalF_lit_any _ _ _ _))
    (by rw [show 2*bits+3+bits = 3*bits+3 from by omega]
        exact evalF_add_nat _ _ _ _ _ (3*bits) 3
          (evalF_mul_nat _ _ _ _ _ 3 bits (evalF_lit_any _ _ _ _) hn) (evalF_lit_any _ _ _ _))

theorem swapAccMult_lower_G (dim bits F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+10) env
        (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range bits).foldl
          (fun acc s => Com.useq acc (swapCom dim (saA s) (saB bits s))) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun s => FormalRV.QParam.elabAt shGadgets [] (F+8) (("s", 0+s) :: env)
            (Circ.call "qubitSwap"
              [GExpr.lit (2 + 2*(0+s) + 1), GExpr.lit (2 + (2*bits+1) + (0+s))]
              MapExpr.idM)) bits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun s => by
      simpa using qubitSwap_lower_G dim (2 + 2*(0+s) + 1) (2 + (2*bits+1) + (0+s)) F _ venv) bits

set_option maxHeartbeats 4000000 in
theorem swapAccMult_correct (F : Nat) (c : Ctx) (dim bits : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ))
    (hb0 : 0 < bits) (hdim : 4*bits + 3 ≤ dim) :
    specTriple shSwapAccMultReq shDefs F c dim
      ((List.range bits).foldl
        (fun acc s => Com.useq acc (swapCom dim (saA s) (saB bits s))) Com.cskip) := by
  have hwaI : ∀ i j, i < bits → j < bits → saA i = saA j → i = j := by
    intro i j _ _ h; simp only [saA] at h; omega
  have hwbI : ∀ i j, i < bits → j < bits → saB bits i = saB bits j → i = j := by
    intro i j _ _ h; simp only [saB] at h; omega
  have hab : ∀ i j, i < bits → j < bits → saA i ≠ saB bits j := by
    intro i j hi hj; simp only [saA, saB]; omega
  refine specTriple_of_basis_relabel shSwapAccMultReq shDefs F c dim _ _ _
    (fun c' => swapFold saA (saB bits) bits
        (basisOf shDefs F c' (saW (.var "v") (.var "u")) (fun _ => false)))
    swapAccMult_assumes swapAccMult_ensures rfl rfl ?_
  rw [swapAccMult_binders]
  intro ju hju jv hjv
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hccx
  have hn : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "bits") = (bits : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have hu : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : ∀ g, SExpr.evalF shDefs g cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun g => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hw1 : Band.wires shDefs F cc (Band.one Space.q (.lit 0)) = [0] :=
    wires_one_q shDefs F cc _ 0 (evalF_lit_any _ _ _ _)
  have hw2 : Band.wires shDefs F cc (Band.one Space.q (.lit 1)) = [1] :=
    wires_one_q shDefs F cc _ 1 (evalF_lit_any _ _ _ _)
  have hw3 : Band.wires shDefs F cc (Band.one Space.q (.lit 2)) = [2] :=
    wires_one_q shDefs F cc _ 2 (evalF_lit_any _ _ _ _)
  have hwO := wires_saOdd F cc bits hb0 (hn _)
  have hwE := wires_saEven F cc bits hb0 (hn _)
  have hwA := wires_saAcc F cc bits (hn _)
  -- the ASSUMES state, named
  set z : BasisFn :=
    writeBits (strideWires (2*bits+3) 1 bits) ju
      ((strideWires 4 2 bits).foldl (fun g q => setAt g q false)
        (writeBits (strideWires 3 2 bits) jv
          ([2].foldl (fun g q => setAt g q false)
            ([1].foldl (fun g q => setAt g q false)
              ([0].foldl (fun g q => setAt g q false) (fun _ => false)))))) with hzd
  have hs0 : basisOf shDefs F cc (saW (.var "v") (.var "u")) (fun _ => false) = z := by
    show writeBits (Band.wires shDefs F cc saAcc) (toN (SExpr.evalF shDefs F cc (.var "u")))
          ((Band.wires shDefs F cc saEven).foldl (fun g q => setAt g q false)
            (writeBits (Band.wires shDefs F cc saOdd)
              (toN (SExpr.evalF shDefs F cc (.var "v")))
              ((Band.wires shDefs F cc (Band.one Space.q (.lit 2))).foldl
                (fun g q => setAt g q false)
                ((Band.wires shDefs F cc (Band.one Space.q (.lit 1))).foldl
                  (fun g q => setAt g q false)
                  ((Band.wires shDefs F cc (Band.one Space.q (.lit 0))).foldl
                    (fun g q => setAt g q false) (fun _ => false)))))) = _
    rw [hw1, hw2, hw3, hwO, hwE, hwA, valN_toN (hu _), valN_toN (hv _), hzd]
  -- the four reads of `z`
  have hzB : ∀ j, j < bits → z (saB bits j) = Nat.testBit ju j := by
    intro j hj
    rw [hzd, show saB bits j = (2*bits+3) + 1*j from by simp only [saB]; omega,
        writeBits_stride_at (2*bits+3) 1 ju (by omega) bits _ j hj]
  have hzA : ∀ j, j < bits → z (saA j) = Nat.testBit jv j := by
    intro j hj
    rw [hzd, writeBits_stride_off (2*bits+3) 1 ju bits _ (saA j)
          (fun i hi => by simp only [saA]; omega),
        foldl_setAtC_notMem false _ _ _ (by
          intro q hq
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
          have := List.mem_range.mp hi
          simp only [saA]; omega),
        show saA j = 3 + 2*j from by simp only [saA]; omega,
        writeBits_stride_at 3 2 jv (by omega) bits _ j hj]
  have hzE : ∀ j, j < bits → z (4 + 2*j) = false := by
    intro j hj
    rw [hzd, writeBits_stride_off (2*bits+3) 1 ju bits _ (4 + 2*j) (fun i hi => by omega),
        foldl_setAtBit_mem false (strideWires 4 2 bits) _ (4 + 2*j)
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
  have hzL : ∀ w, w < 3 → z w = false := by
    intro w hw
    rw [hzd, writeBits_stride_off (2*bits+3) 1 ju bits _ w (fun i hi => by omega),
        foldl_setAtC_notMem false _ _ _ (by
          intro q hq
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
          omega),
        writeBits_stride_off 3 2 jv bits _ w (fun i hi => by omega)]
    interval_cases w
    · rw [foldl_setAtC_notMem false [2] _ _ (by intro q hq; simp at hq; omega),
          foldl_setAtC_notMem false [1] _ _ (by intro q hq; simp at hq; omega),
          foldl_setAtBit_mem false [0] _ _ (by simp)]
    · rw [foldl_setAtC_notMem false [2] _ _ (by intro q hq; simp at hq; omega),
          foldl_setAtBit_mem false [1] _ _ (by simp)]
    · rw [foldl_setAtBit_mem false [2] _ _ (by simp)]
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hw1, hw2, hw3, hwO, hwE, hwA, valN_toN (hu _), valN_toN (hv _),
               List.mem_append] at hp
    simp only [hs0]
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp)
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [swapFold_off saA (saB bits) z 0 bits (fun i hi => by
              simp only [saA, saB]; exact ⟨by omega, by omega⟩), hzL 0 (by omega)]⟩
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [swapFold_off saA (saB bits) z 1 bits (fun i hi => by
              simp only [saA, saB]; exact ⟨by omega, by omega⟩), hzL 1 (by omega)]⟩
    · simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by
        rw [swapFold_off saA (saB bits) z 2 bits (fun i hi => by
              simp only [saA, saB]; exact ⟨by omega, by omega⟩), hzL 2 (by omega)]⟩
    · -- the ODD band now holds `u`
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 3 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show 3 + 2*q.2 = saA q.2 from by simp only [saA]; omega]
      rw [(swapFold_at saA (saB bits) z bits hwaI hwbI hab bits (le_refl bits) q.2 hlt).1,
          hzB q.2 hlt]
    · -- the ZERO band, untouched
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 4 2 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe]
      rw [swapFold_off saA (saB bits) z (4 + 2*q.2) bits (fun i hi => by
            simp only [saA, saB]; exact ⟨by omega, by omega⟩), hzE q.2 hlt]
    · -- the ACCUMULATOR now holds `v`
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (2*bits+3) 1 bits q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, show (2*bits+3) + 1*q.2 = saB bits q.2 from by simp only [saB]; omega]
      rw [(swapFold_at saA (saB bits) z bits hwaI hwbI hab bits (le_refl bits) q.2 hlt).2,
          hzA q.2 hlt]
  · simp only [hs0]
    exact c_eval_loop_basis (dim := dim)
      (fun s => swapCom dim (saA s) (saB bits s))
      (fun s => swapAct (saA s) (saB bits s)) (List.range bits)
      (fun s hs g => by
        have hsn := List.mem_range.mp hs
        exact swapCell_basis dim (saA s) (saB bits s)
          (by simp only [saA]; omega) (by simp only [saB]; omega) (hab s s hsn hsn) g) _

theorem swapAccMult_meets_its_spec (F : Nat) (c : Ctx) (dim bits : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ))
    (hb0 : 0 < bits) (hdim : 4*bits + 3 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+10) env
            (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple shSwapAccMultReq shDefs F c dim Cm := by
  rw [swapAccMult_lower_G] at hC2
  cases hC2
  exact swapAccMult_correct F c dim bits hnc hb0 hdim

theorem swapAccMult_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((2 : Nat) : ℂ)) :
    specTriple shSwapAccMultReq shDefs F c 11
      ((List.range 2).foldl
        (fun acc s => Com.useq acc (swapCom 11 (saA s) (saB 2 s))) Com.cskip) :=
  swapAccMult_meets_its_spec F c 11 2 hnc (by omega) (by omega) 0 [] [] _
    (swapAccMult_lower_G 11 2 0 [] [])

end FormalRV.QParamSpec.CorpusShor
