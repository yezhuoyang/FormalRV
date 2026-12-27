import FormalRV.Examples.MeasAdder.Proof.BlocksAndDefines

/-!
# MeasAdder rows: the gidneyFirst, gidneyInterior and gidneyLast rows

This part proves the three single-cell basis rows through `BasisRail.specTriple_of_basis_relabel`.
`gidneyFirst_correct` reads the five-wire band write back (`wb5_0` to `wb5_hi`);
`gidneyInterior_correct` is the first parametric row, with the cell value `vIntNat` read bit by bit;
and `gidneyLast_correct` handles a body with a compile-time branch, through `vLastNat`. Each row has a
`*_meets_its_spec` form on the parsed lowering.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt



namespace FormalRV.Examples.MeasAdder



open FormalRV.QParamSpec.QParamSpec

open FormalRV.QParamSpec.QParamSpec.Meaning

open FormalRV.Shor.Program.GateLang

open FormalRV.Framework

open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §6 `gidneyFirst` — the row -/



theorem gidneyFirst_binders : maGidneyFirstReq.binders
    = [("x", some (SExpr.pow (.lit 2) (.lit 5)))] := rfl

theorem gidneyFirst_assumes : maGidneyFirstReq.assumes
    = some { ket := .w (.ketE (.var "x") (.range .q (.lit 0) (.lit 5))) } := rfl

theorem gidneyFirst_ensures : maGidneyFirstReq.ensures
    = some { ket := .w (.ketE (.app "vFirst" [.var "x"]) (.range .q (.lit 0) (.lit 5))) } := rfl

theorem gidneyFirst_lower (dim off : Nat) (env : VarEnv) :
    (FormalRV.QParam.elabAt maGadgets [] 8 env
        (Circ.call "gidneyFirst" [] MapExpr.idM)).toBaseCom [] dim env off
      = some (Com.useq (Com.embedU (BaseUCom.CCX (off+0) (off+1) (off+2)))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+2) (off+3)))
                          (Com.embedU (BaseUCom.CNOT (off+2) (off+4))))) := rfl

theorem gidneyFirst_wires (de : DefEnv) (F : Nat) (c : Ctx) :
    Band.wires de F c (Band.range Space.q (SExpr.lit 0) (SExpr.lit 5)) = [0,1,2,3,4] := by
  have h0 : toN (SExpr.evalF de F c (SExpr.lit 0)) = 0 := by simp [SExpr.evalF, toN, toI]
  have h5 : toN (SExpr.evalF de F c (SExpr.lit 5)) = 5 := by simp [SExpr.evalF, toN, toI]
  have hsp : ((Space.q == Space.c) = false) := by decide
  simp only [Band.wires, h0, h5, hsp, Bool.false_eq_true, ite_false]
  decide

/-! ### the five-wire band write, read back -/

theorem wb5_0 (v : Nat) : writeBits [0,1,2,3,4] v (fun _ => false) 0 = Nat.testBit v 0 := by
  simp [writeBits, List.zipIdx, setAt]
theorem wb5_1 (v : Nat) : writeBits [0,1,2,3,4] v (fun _ => false) 1 = Nat.testBit v 1 := by
  simp [writeBits, List.zipIdx, setAt]
theorem wb5_2 (v : Nat) : writeBits [0,1,2,3,4] v (fun _ => false) 2 = Nat.testBit v 2 := by
  simp [writeBits, List.zipIdx, setAt]
theorem wb5_3 (v : Nat) : writeBits [0,1,2,3,4] v (fun _ => false) 3 = Nat.testBit v 3 := by
  simp [writeBits, List.zipIdx, setAt]
theorem wb5_4 (v : Nat) : writeBits [0,1,2,3,4] v (fun _ => false) 4 = Nat.testBit v 4 := by
  simp [writeBits, List.zipIdx, setAt]

theorem wb5_hi (v k : Nat) (hk : 5 ≤ k) :
    writeBits [0,1,2,3,4] v (fun _ => false) k = false := by
  have e0 : ¬ (k = 0) := by omega
  have e1 : ¬ (k = 1) := by omega
  have e2 : ¬ (k = 2) := by omega
  have e3 : ¬ (k = 3) := by omega
  have e4 : ¬ (k = 4) := by omega
  simp [writeBits, List.zipIdx, setAt, e0, e1, e2, e3, e4]

/-! ### The row -/

set_option maxHeartbeats 4000000 in
theorem gidneyFirst_correct (F : Nat) (c : Ctx) (dim : Nat) (hdim : 5 ≤ dim) :
    specTriple maGidneyFirstReq maDefs (F+7) c dim
      (Com.useq (Com.embedU (BaseUCom.CCX 0 1 2))
        (Com.useq (Com.embedU (BaseUCom.CNOT 2 3))
                  (Com.embedU (BaseUCom.CNOT 2 4)))) := by
  have d0 : (0:Nat) < dim := by omega
  have d1 : (1:Nat) < dim := by omega
  have d2 : (2:Nat) < dim := by omega
  have d3 : (3:Nat) < dim := by omega
  have d4 : (4:Nat) < dim := by omega
  refine specTriple_of_basis_relabel maGidneyFirstReq maDefs (F+7) c dim _ _ _
    (fun c' => writeBits [0,1,2,3,4]
        (toN (SExpr.evalF maDefs (F+7) c' (SExpr.app "vFirst" [SExpr.var "x"]))) (fun _ => false))
    gidneyFirst_assumes gidneyFirst_ensures rfl rfl ?_
  rw [gidneyFirst_binders]
  intro j _hj
  set cc := c.withVar "x" ((j : Nat) : ℂ) with hcc
  have hlx : cc.lookupVar "x" = ((j : Nat) : ℂ) := by rw [hcc]; rfl
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((j : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  -- the ensures value, through the `define` chain
  have hV : toN (SExpr.evalF maDefs (F+7) cc (SExpr.app "vFirst" [SExpr.var "x"]))
      = cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 j)) :=
    valN_toN (ma_vFirst_value F cc (SExpr.var "x") j (hvx (F+6)))
  set V := cxNat 2 4 (cxNat 2 3 (ccxNat 0 1 2 j)) with hVdef
  have hwir := gidneyFirst_wires maDefs (F+7) cc
  refine ⟨?_, ?_⟩
  · -- the ensures cells agree with `act`
    intro p hp
    simp only [writerCells, hwir, hV, List.zipIdx, List.map, List.mem_cons,
               List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨d0, by simp only [hV]; simpa using! wb5_0 V⟩
    · exact ⟨d1, by simp only [hV]; simpa using! wb5_1 V⟩
    · exact ⟨d2, by simp only [hV]; simpa using! wb5_2 V⟩
    · exact ⟨d3, by simp only [hV]; simpa using! wb5_3 V⟩
    · exact ⟨d4, by simp only [hV]; simpa using! wb5_4 V⟩
  · -- the channel relabels
    have hin : basisOf maDefs (F+7) cc
        (Writer.ketE (SExpr.var "x") (Band.range Space.q (SExpr.lit 0) (SExpr.lit 5)))
        (fun _ => false) = writeBits [0,1,2,3,4] j (fun _ => false) := by
      simp only [basisOf, hwir, valN_toN (hvx (F+7))]
    rw [hin]
    simp only [hV]
    set g := writeBits [0,1,2,3,4] j (fun _ => false) with hg
    have g0 : g 0 = Nat.testBit j 0 := wb5_0 j
    have g1 : g 1 = Nat.testBit j 1 := wb5_1 j
    have g2 : g 2 = Nat.testBit j 2 := wb5_2 j
    have g3 : g 3 = Nat.testBit j 3 := wb5_3 j
    have g4 : g 4 = Nat.testBit j 4 := wb5_4 j
    show c_eval (Com.embedU (BaseUCom.CNOT 2 4))
           (c_eval (Com.embedU (BaseUCom.CNOT 2 3))
             (c_eval (Com.embedU (BaseUCom.CCX 0 1 2))
               (f_to_vec dim g * (f_to_vec dim g)ᴴ))) = _
    rw [c_eval_ccx_basis dim 0 1 2 d0 d1 d2 (by omega) (by omega) (by omega) g]
    set f1 := update g 2 (xor (g 2) (g 0 && g 1)) with hf1
    rw [c_eval_cx_basis dim 2 3 d2 d3 (by omega) f1]
    set f2 := update f1 3 (xor (f1 3) (f1 2)) with hf2
    rw [c_eval_cx_basis dim 2 4 d2 d4 (by omega) f2]
    have hfin : update f2 4 (xor (f2 4) (f2 2)) = writeBits [0,1,2,3,4] V (fun _ => false) := by
      funext k
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk
      · rw [wb5_0 V, hVdef, vFirst_bit0]
        simp only [hf2, hf1, update]
        simp [g0]
      · rw [wb5_1 V, hVdef, vFirst_bit1]
        simp only [hf2, hf1, update]
        simp [g1]
      · rw [wb5_2 V, hVdef, vFirst_bit2]
        simp only [hf2, hf1, update]
        simp [g0, g1, g2]
      · rw [wb5_3 V, hVdef, vFirst_bit3]
        simp only [hf2, hf1, update]
        simp [g0, g1, g2, g3]
      · rw [wb5_4 V, hVdef, vFirst_bit4]
        simp only [hf2, hf1, update]
        simp [g0, g1, g2, g4]
      · rw [wb5_hi V k hk]
        have n0 : ¬ (k = 2) := by omega
        have n3 : ¬ (k = 3) := by omega
        have n4 : ¬ (k = 4) := by omega
        simp only [hf2, hf1, update]
        simp [n0, n3, n4, hg, wb5_hi j k hk]
    rw [hfin]
    rfl

/-- **The two halves meet** — the circuit is not named here; it is whatever the corpus
    lowers to, and the spec is whatever the corpus parses. -/
theorem gidneyFirst_meets_its_spec (F : Nat) (c : Ctx) (dim : Nat) (hdim : 5 ≤ dim)
    (env : VarEnv) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 env
            (Circ.call "gidneyFirst" [] MapExpr.idM)).toBaseCom [] dim env 0 = some C) :
    specTriple maGidneyFirstReq maDefs (F+7) c dim C := by
  rw [gidneyFirst_lower] at hC
  cases hC
  exact gidneyFirst_correct F c dim hdim


/-! ## §7 the `gidneyInterior` pins — the parsed shapes and the parametric lowering -/

theorem gidneyInterior_binders : maGidneyInteriorReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5))))] := rfl

theorem gidneyInterior_assumes : maGidneyInteriorReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)))) } := rfl

theorem gidneyInterior_ensures : maGidneyInteriorReq.ensures
    = some { ket := .w (.ketE (.app "vInt" [.var "i", .var "x"])
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)))) } := rfl

theorem gidneyInterior_lower (dim off I : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("i", I)]
        (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)).toBaseCom
          [] dim [("i", I)] off
      = some (Com.useq (Com.embedU (BaseUCom.CCX (off+3*I) (off+(3*I+1)) (off+(3*I+2))))
                (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*(I-1)+2)) (off+(3*I+2))))
                  (Com.useq (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)))))
                            (Com.embedU (BaseUCom.CNOT (off+(3*I+2)) (off+(3*(I+1)+1))))))) := rfl


/-! ## §7 `gidneyInterior` — the first parametric row

`gidneyFirst` could enumerate its five wires; this one cannot.  Its band is `q[0, 3*i+5)` and its
six wires are `3*(i-1)+2 … 3*i+4`, so it runs entirely on `BasisRail` §9 (`basisOf_range_eval`)
and the distinctness side conditions become `omega` obligations under `1 ≤ i`.

`3*(i-1)+2` is monus at `i = 0` — it would read wire `2`, aliasing the first cell — which is
exactly what the block's `requires 1 ≤ i` rules out.  `hI1` below is that `requires`, and
`valN_sub` cannot even be applied without it. -/

/-- the Nat reading of the file's `vInt` — pinned to the parse by `ma_vInt_value`. -/
def vIntNat (I x : Nat) : Nat :=
  cxNat (3*I+2) (3*(I+1)+1)
    (cxNat (3*I+2) (3*(I+1))
      (cxNat (3*(I-1)+2) (3*I+2)
        (ccxNat (3*I) (3*I+1) (3*I+2) x)))

/-- the file's `vInt` body, named so the `rfl` pin below is a one-liner. -/
abbrev vIntBody : SExpr :=
  SExpr.app "cxV"
    [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
     SExpr.add (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) (.lit 1),
     SExpr.app "cxV"
       [SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
        SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1)),
        SExpr.app "cxV"
          [SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2),
           SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
           SExpr.app "ccxV"
             [SExpr.mul (.lit 3) (.var "i"),
              SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 1),
              SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
              .var "x"]]]]

theorem vInt_lookup : maDefs.find? (fun p => p.1 == "vInt")
    = some ("vInt", { params := ["i","x"], body := vIntBody }) := rfl

theorem ma_vInt_unfold (F : Nat) (c : Ctx) (I X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vInt" [I, X])
      = SExpr.evalF maDefs F
          { c with vars := [("i", SExpr.evalF maDefs F c I),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vIntBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vInt_lookup]
  rfl

/-- `vInt` is the body of `gidneyInterior`, as arithmetic.  Eight `.app` levels deep. -/
theorem ma_vInt_value (F : Nat) (c : Ctx) (Ie Xe : SExpr) (I x : Nat)
    (hI : SExpr.evalF maDefs (F+7) c Ie = (I : ℂ))
    (hx : SExpr.evalF maDefs (F+7) c Xe = (x : ℂ))
    (hI1 : 1 ≤ I) :
    SExpr.evalF maDefs (F+8) c (SExpr.app "vInt" [Ie, Xe]) = ((vIntNat I x : Nat) : ℂ) := by
  rw [ma_vInt_unfold (F+7) c Ie Xe, hI, hx]
  set c' : Ctx := { c with vars := [("i", (I:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvi : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  -- the six wire expressions, as naturals
  have e3i : ∀ f, SExpr.evalF maDefs f c' (SExpr.mul (.lit 3) (.var "i")) = ((3*I : Nat) : ℂ) :=
    fun f => evalF_mul_nat _ _ _ _ _ 3 I (evalF_lit_any _ _ _ _) (hvi f)
  have eA : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2)) = ((3*I+2 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*I) 2 (e3i f) (evalF_lit_any _ _ _ _)
  have eQ : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 1)) = ((3*I+1 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*I) 1 (e3i f) (evalF_lit_any _ _ _ _)
  have ei1 : ∀ f, SExpr.evalF maDefs f c' (SExpr.add (.var "i") (.lit 1)) = ((I+1 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ I 1 (hvi f) (evalF_lit_any _ _ _ _)
  have eB' : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) = ((3*(I+1) : Nat) : ℂ) :=
    fun f => evalF_mul_nat _ _ _ _ _ 3 (I+1) (evalF_lit_any _ _ _ _) (ei1 f)
  have eB : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.add (.var "i") (.lit 1))) (.lit 1))
      = ((3*(I+1)+1 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*(I+1)) 1 (eB' f) (evalF_lit_any _ _ _ _)
  have ei_1 : ∀ f, SExpr.evalF maDefs f c' (SExpr.sub (.var "i") (.lit 1)) = ((I-1 : Nat) : ℂ) :=
    fun f => valN_sub _ _ _ _ _ I 1 (hvi f) (evalF_lit_any _ _ _ _) hI1
  have eC : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2))
      = ((3*(I-1)+2 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*(I-1)) 2
      (evalF_mul_nat _ _ _ _ _ 3 (I-1) (evalF_lit_any _ _ _ _) (ei_1 f)) (evalF_lit_any _ _ _ _)
  -- innermost first
  have h1 := ma_ccxV_value F c' _ _ _ _ (3*I) (3*I+1) (3*I+2) x
    (e3i (F+3)) (eQ (F+3)) (eA (F+3)) (hvx (F+3))
  have h2 := ma_cxV_value (F+1) c' _ _ _ (3*(I-1)+2) (3*I+2) (ccxNat (3*I) (3*I+1) (3*I+2) x)
    (eC (F+4)) (eA (F+4)) h1
  have h3 := ma_cxV_value (F+2) c' _ _ _ (3*I+2) (3*(I+1))
    (cxNat (3*(I-1)+2) (3*I+2) (ccxNat (3*I) (3*I+1) (3*I+2) x))
    (eA (F+5)) (eB' (F+5)) h2
  exact ma_cxV_value (F+3) c' _ _ _ (3*I+2) (3*(I+1)+1) _ (eA (F+6)) (eB (F+6)) h3

/-! ### §7b the four cells of `vInt`, bit by bit -/

theorem vIntNat_bit_A (I x : Nat) (hI : 1 ≤ I) :
    Nat.testBit (vIntNat I x) (3*I+2)
      = xor (xor (Nat.testBit x (3*I+2)) (Nat.testBit x (3*I) && Nat.testBit x (3*I+1)))
            (Nat.testBit x (3*(I-1)+2)) := by
  have e1 : ¬ (3*(I+1)+1 = 3*I+2) := by omega
  have e2 : ¬ (3*(I+1) = 3*I+2) := by omega
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vIntNat, testBit_cxNat, testBit_ccxNat, decide_eq_false e1, decide_eq_false e2,
             decide_eq_false eC, decide_true, Bool.and_false, Bool.xor_false, Bool.and_true]

theorem vIntNat_bit_B' (I x : Nat) (hI : 1 ≤ I) :
    Nat.testBit (vIntNat I x) (3*(I+1))
      = xor (Nat.testBit x (3*(I+1)))
            (xor (xor (Nat.testBit x (3*I+2)) (Nat.testBit x (3*I) && Nat.testBit x (3*I+1)))
                 (Nat.testBit x (3*(I-1)+2))) := by
  have e1 : ¬ (3*(I+1)+1 = 3*(I+1)) := by omega
  have e2 : ¬ (3*I+2 = 3*(I+1)) := by omega
  have e3 : ¬ (3*(I+1)+1 = 3*I+2) := by omega
  have e4 : ¬ (3*(I+1) = 3*I+2) := by omega
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vIntNat, testBit_cxNat, testBit_ccxNat, decide_eq_false e1, decide_eq_false e2,
             decide_eq_false e3, decide_eq_false e4, decide_eq_false eC, decide_true,
             Bool.and_false, Bool.xor_false, Bool.and_true]

theorem vIntNat_bit_B (I x : Nat) (hI : 1 ≤ I) :
    Nat.testBit (vIntNat I x) (3*(I+1)+1)
      = xor (Nat.testBit x (3*(I+1)+1))
            (xor (xor (Nat.testBit x (3*I+2)) (Nat.testBit x (3*I) && Nat.testBit x (3*I+1)))
                 (Nat.testBit x (3*(I-1)+2))) := by
  have e2 : ¬ (3*(I+1) = 3*(I+1)+1) := by omega
  have e3 : ¬ (3*I+2 = 3*(I+1)+1) := by omega
  have e4 : ¬ (3*(I+1)+1 = 3*I+2) := by omega
  have e5 : ¬ (3*(I+1) = 3*I+2) := by omega
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vIntNat, testBit_cxNat, testBit_ccxNat, decide_eq_false e2, decide_eq_false e3,
             decide_eq_false e4, decide_eq_false e5, decide_eq_false eC, decide_true,
             Bool.and_false, Bool.xor_false, Bool.and_true]

theorem vIntNat_bit_other (I x k : Nat) (hI : 1 ≤ I)
    (h1 : k ≠ 3*I+2) (h2 : k ≠ 3*(I+1)) (h3 : k ≠ 3*(I+1)+1) :
    Nat.testBit (vIntNat I x) k = Nat.testBit x k := by
  have e1 : ¬ (3*(I+1)+1 = k) := by omega
  have e2 : ¬ (3*(I+1) = k) := by omega
  have e3 : ¬ (3*I+2 = k) := by omega
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vIntNat, testBit_cxNat, testBit_ccxNat, decide_eq_false e1, decide_eq_false e2,
             decide_eq_false e3, decide_eq_false eC, Bool.and_false, Bool.xor_false]

/-! ### The row -/

set_option maxHeartbeats 4000000 in
theorem gidneyInterior_correct (F : Nat) (c : Ctx) (dim I : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I) (hdim : 3*I+5 ≤ dim) :
    specTriple maGidneyInteriorReq maDefs (F+8) c dim
      (Com.useq (Com.embedU (BaseUCom.CCX (3*I) (3*I+1) (3*I+2)))
        (Com.useq (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
          (Com.useq (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
                    (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))))) := by
  refine specTriple_of_basis_relabel maGidneyInteriorReq maDefs (F+8) c dim _ _ _
    (fun c' => writeBits (List.range (3*I+5))
        (toN (SExpr.evalF maDefs (F+8) c' (SExpr.app "vInt" [SExpr.var "i", SExpr.var "x"])))
        (fun _ => false))
    gidneyInterior_assumes gidneyInterior_ensures rfl rfl ?_
  rw [gidneyInterior_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  -- `i` is a gadget parameter, not a spec binder: it survives the `withVar "x"` untouched.
  have hli : cc.lookupVar "i" = (I : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using! hIc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvi : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ hli
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hN : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5)) = ((3*I+5 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*I) 5
      (evalF_mul_nat _ _ _ _ _ 3 I (evalF_lit_any _ _ _ _) (hvi f)) (evalF_lit_any _ _ _ _)
  have hV : toN (SExpr.evalF maDefs (F+8) cc (SExpr.app "vInt" [SExpr.var "i", SExpr.var "x"]))
      = vIntNat I jx :=
    valN_toN (ma_vInt_value F cc (SExpr.var "i") (SExpr.var "x") I jx
                (hvi (F+7)) (hvx (F+7)) hI1)
  refine ⟨?_, ?_⟩
  · -- the ensures cells agree with `act` — by membership, there is no finite case list
    intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F+8) cc _ _ (3*I+5) (vIntNat I jx)
      (hN (F+8))
      (ma_vInt_value F cc (SExpr.var "i") (SExpr.var "x") I jx (hvi (F+7)) (hvx (F+7)) hI1)
      p hp
    refine ⟨by omega, ?_⟩
    simp only [hV, writeBits_range, ite_eq_left hlt]
    exact hval.symm
  · -- the channel relabels
    have hin : basisOf maDefs (F+8) cc
        (Writer.ketE (SExpr.var "x")
          (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 5))))
        (fun _ => false) = writeBits (List.range (3*I+5)) jx (fun _ => false) := by
      simp only [basisOf, wires_range_zero maDefs (F+8) cc _ (3*I+5) (hN (F+8)),
                 valN_toN (hvx (F+8))]
    rw [hin]
    simp only [hV]
    set g := writeBits (List.range (3*I+5)) jx (fun _ => false) with hg
    have hgv : ∀ w, w < 3*I+5 → g w = Nat.testBit jx w := by
      intro w hw; rw [hg, writeBits_range, ite_eq_left hw]
    have gP : g (3*I)   = Nat.testBit jx (3*I)   := hgv _ (by omega)
    have gQ : g (3*I+1) = Nat.testBit jx (3*I+1) := hgv _ (by omega)
    have gA : g (3*I+2) = Nat.testBit jx (3*I+2) := hgv _ (by omega)
    have gC : g (3*(I-1)+2) = Nat.testBit jx (3*(I-1)+2) := hgv _ (by omega)
    have gB' : g (3*(I+1))   = Nat.testBit jx (3*(I+1))   := hgv _ (by omega)
    have gB : g (3*(I+1)+1) = Nat.testBit jx (3*(I+1)+1) := hgv _ (by omega)
    show c_eval (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1)+1)))
           (c_eval (Com.embedU (BaseUCom.CNOT (3*I+2) (3*(I+1))))
             (c_eval (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
               (c_eval (Com.embedU (BaseUCom.CCX (3*I) (3*I+1) (3*I+2)))
                 (f_to_vec dim g * (f_to_vec dim g)ᴴ)))) = _
    rw [c_eval_ccx_basis dim (3*I) (3*I+1) (3*I+2) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) g]
    set f1 := update g (3*I+2) (xor (g (3*I+2)) (g (3*I) && g (3*I+1))) with hf1
    rw [c_eval_cx_basis dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) f1]
    set f2 := update f1 (3*I+2) (xor (f1 (3*I+2)) (f1 (3*(I-1)+2))) with hf2
    rw [c_eval_cx_basis dim (3*I+2) (3*(I+1)) (by omega) (by omega) (by omega) f2]
    set f3 := update f2 (3*(I+1)) (xor (f2 (3*(I+1))) (f2 (3*I+2))) with hf3
    rw [c_eval_cx_basis dim (3*I+2) (3*(I+1)+1) (by omega) (by omega) (by omega) f3]
    -- the evolved value of the ancilla wire, which every later cell reads
    have nAB' : ¬ ((3*I+2 : Nat) = 3*(I+1)) := by omega
    have nAB  : ¬ ((3*I+2 : Nat) = 3*(I+1)+1) := by omega
    have nB'B : ¬ ((3*(I+1) : Nat) = 3*(I+1)+1) := by omega
    have nCA  : ¬ ((3*(I-1)+2 : Nat) = 3*I+2) := by omega
    -- the ancilla wire after the two writes into it; every later cell reads this
    have hf1A : f1 (3*I+2) = xor (Nat.testBit jx (3*I+2))
        (Nat.testBit jx (3*I) && Nat.testBit jx (3*I+1)) := by
      simp only [hf1, update, eq_self_iff_true, ite_true, gA, gP, gQ]
    have hf2A : f2 (3*I+2)
        = xor (xor (Nat.testBit jx (3*I+2)) (Nat.testBit jx (3*I) && Nat.testBit jx (3*I+1)))
              (Nat.testBit jx (3*(I-1)+2)) := by
      simp only [hf2, update, eq_self_iff_true, ite_true]
      rw [hf1A]
      congr 1
      simp only [hf1, update]
      rw [ite_eq_right nCA]
      exact gC
    have hf3A : f3 (3*I+2) = f2 (3*I+2) := by
      simp only [hf3, update]; rw [ite_eq_right nAB']
    -- a wire other than the three the gadget writes is carried through untouched
    have hother : ∀ k, ¬ (k = 3*I+2) → ¬ (k = 3*(I+1)) → f3 k = g k := by
      intro k h1 h2
      simp only [hf3, update]; rw [ite_eq_right h2]
      simp only [hf2, update]; rw [ite_eq_right h1]
      simp only [hf1, update]; rw [ite_eq_right h1]
    have hfin : update f3 (3*(I+1)+1) (xor (f3 (3*(I+1)+1)) (f3 (3*I+2)))
        = writeBits (List.range (3*I+5)) (vIntNat I jx) (fun _ => false) := by
      funext k
      rw [writeBits_range]
      by_cases kB : k = 3*(I+1)+1
      · subst kB
        rw [ite_eq_left (by omega), vIntNat_bit_B I jx hI1, ← hf2A, ← hf3A]
        simp only [update, eq_self_iff_true, ite_true]
        rw [hother _ (by omega) (by omega), gB]
      · simp only [update, ite_eq_right kB]
        by_cases kB' : k = 3*(I+1)
        · subst kB'
          rw [ite_eq_left (by omega), vIntNat_bit_B' I jx hI1, ← hf2A]
          simp only [hf3, update, eq_self_iff_true, ite_true]
          simp only [hf2, update]
          rw [ite_eq_right (by omega : ¬ ((3*(I+1) : Nat) = 3*I+2))]
          simp only [hf1, update]
          rw [ite_eq_right (by omega : ¬ ((3*(I+1) : Nat) = 3*I+2))]
          rw [gB']
        · by_cases kA : k = 3*I+2
          · subst kA
            rw [ite_eq_left (by omega), vIntNat_bit_A I jx hI1, ← hf2A, ← hf3A]
          · rw [hother k kA kB']
            by_cases hk : k < 3*I+5
            · rw [ite_eq_left hk, vIntNat_bit_other I jx k hI1 kA kB' kB]
              exact hgv k hk
            · rw [ite_eq_right hk, hg, writeBits_range, ite_eq_right hk]
    rw [hfin]
    rfl

/-- **The two halves meet**, parametrically. -/
theorem gidneyInterior_meets_its_spec (F : Nat) (c : Ctx) (dim I : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I) (hdim : 3*I+5 ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("i", I)]
            (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)).toBaseCom
              [] dim [("i", I)] 0 = some C) :
    specTriple maGidneyInteriorReq maDefs (F+8) c dim C := by
  rw [gidneyInterior_lower] at hC
  cases hC
  simpa using! gidneyInterior_correct F c dim I hIc hI1 hdim


/-! ## §8 `gidneyLast` — the row whose body has a compile-time branch

The gadget is `CCX(3*i, 3*i+1, 3*i+2)` followed by `if i ≠ 0: CX(3*(i-1)+2, 3*i+2)`, i.e.
`Circ.ite (GPred.nonzero (GExpr.var "i")) …`.  `GPred.nonzero e` evaluates to `e.eval ≠ 0`, which
does not reduce while `i` is a variable — so a bare `rfl` lowering pin is impossible.

The trick, and it keeps the pin a `rfl`: the block's `requires 1 ≤ i` means `i` is a successor.
Writing it as `J+1` makes `(J+1) != 0` reduce structurally (succ vs zero), the `ite` resolves during
elaboration, and the whole lowering is `rfl` again.  No `elab_ite_true` rewriting is needed.
`(J+1)-1` likewise reduces to `J`, so the control wire literalises to `3*J+2`. -/

/-- the Nat reading of the file's `vLast` — pinned to the parse by `ma_vLast_value`. -/
def vLastNat (I x : Nat) : Nat :=
  cxNat (3*(I-1)+2) (3*I+2) (ccxNat (3*I) (3*I+1) (3*I+2) x)

abbrev vLastBody : SExpr :=
  SExpr.app "cxV"
    [SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2),
     SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
     SExpr.app "ccxV"
       [SExpr.mul (.lit 3) (.var "i"),
        SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 1),
        SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2),
        .var "x"]]

theorem vLast_lookup : maDefs.find? (fun p => p.1 == "vLast")
    = some ("vLast", { params := ["i","x"], body := vLastBody }) := rfl

theorem ma_vLast_unfold (F : Nat) (c : Ctx) (I X : SExpr) :
    SExpr.evalF maDefs (F+1) c (SExpr.app "vLast" [I, X])
      = SExpr.evalF maDefs F
          { c with vars := [("i", SExpr.evalF maDefs F c I),
                            ("x", SExpr.evalF maDefs F c X)] ++ c.vars }
          vLastBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [vLast_lookup]
  rfl

/-- `vLast` is the body of `gidneyLast`, as arithmetic.  Six `.app` levels deep. -/
theorem ma_vLast_value (F : Nat) (c : Ctx) (Ie Xe : SExpr) (I x : Nat)
    (hI : SExpr.evalF maDefs (F+5) c Ie = (I : ℂ))
    (hx : SExpr.evalF maDefs (F+5) c Xe = (x : ℂ))
    (hI1 : 1 ≤ I) :
    SExpr.evalF maDefs (F+6) c (SExpr.app "vLast" [Ie, Xe]) = ((vLastNat I x : Nat) : ℂ) := by
  rw [ma_vLast_unfold (F+5) c Ie Xe, hI, hx]
  set c' : Ctx := { c with vars := [("i", (I:ℂ)), ("x", (x:ℂ))] ++ c.vars } with hc'
  have hvi : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have hvx : ∀ f, SExpr.evalF maDefs f c' (SExpr.var "x") = (x : ℂ) :=
    fun f => valN_var _ _ _ _ _ rfl
  have e3i : ∀ f, SExpr.evalF maDefs f c' (SExpr.mul (.lit 3) (.var "i")) = ((3*I : Nat) : ℂ) :=
    fun f => evalF_mul_nat _ _ _ _ _ 3 I (evalF_lit_any _ _ _ _) (hvi f)
  have eA : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 2)) = ((3*I+2 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*I) 2 (e3i f) (evalF_lit_any _ _ _ _)
  have eQ : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 1)) = ((3*I+1 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*I) 1 (e3i f) (evalF_lit_any _ _ _ _)
  have eC : ∀ f, SExpr.evalF maDefs f c'
      (SExpr.add (SExpr.mul (.lit 3) (SExpr.sub (.var "i") (.lit 1))) (.lit 2))
      = ((3*(I-1)+2 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*(I-1)) 2
      (evalF_mul_nat _ _ _ _ _ 3 (I-1) (evalF_lit_any _ _ _ _)
        (valN_sub _ _ _ _ _ I 1 (hvi f) (evalF_lit_any _ _ _ _) hI1)) (evalF_lit_any _ _ _ _)
  have h1 := ma_ccxV_value F c' _ _ _ _ (3*I) (3*I+1) (3*I+2) x
    (e3i (F+3)) (eQ (F+3)) (eA (F+3)) (hvx (F+3))
  exact ma_cxV_value (F+1) c' _ _ _ (3*(I-1)+2) (3*I+2) _ (eC (F+4)) (eA (F+4)) h1

/-! ### the one cell of `vLast`, bit by bit -/

theorem vLastNat_bit_A (I x : Nat) (hI : 1 ≤ I) :
    Nat.testBit (vLastNat I x) (3*I+2)
      = xor (xor (Nat.testBit x (3*I+2)) (Nat.testBit x (3*I) && Nat.testBit x (3*I+1)))
            (Nat.testBit x (3*(I-1)+2)) := by
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vLastNat, testBit_cxNat, testBit_ccxNat, decide_eq_false eC,
             decide_true, Bool.and_false, Bool.xor_false, Bool.and_true]

theorem vLastNat_bit_other (I x k : Nat) (hI : 1 ≤ I) (h1 : k ≠ 3*I+2) :
    Nat.testBit (vLastNat I x) k = Nat.testBit x k := by
  have e3 : ¬ (3*I+2 = k) := by omega
  have eC : ¬ (3*I+2 = 3*(I-1)+2) := by omega
  simp only [vLastNat, testBit_cxNat, testBit_ccxNat, decide_eq_false e3, decide_eq_false eC,
             Bool.and_false, Bool.xor_false]

/-! ### the pins -/

theorem gidneyLast_binders : maGidneyLastReq.binders
    = [("x", some (SExpr.pow (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3))))] := rfl

theorem gidneyLast_assumes : maGidneyLastReq.assumes
    = some { ket := .w (.ketE (.var "x")
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)))) } := rfl

theorem gidneyLast_ensures : maGidneyLastReq.ensures
    = some { ket := .w (.ketE (.app "vLast" [.var "i", .var "x"])
        (.range .q (.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)))) } := rfl

/-- the lowering, with the compile-time branch resolved — `rfl`, because `i = J+1`. -/
theorem gidneyLast_lower (dim off J : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 8 [("i", J+1)]
        (Circ.call "gidneyLast" [GExpr.var "i"] MapExpr.idM)).toBaseCom
          [] dim [("i", J+1)] off
      = some (Com.useq
                (Com.embedU (BaseUCom.CCX (off+3*(J+1)) (off+(3*(J+1)+1)) (off+(3*(J+1)+2))))
                (Com.embedU (BaseUCom.CNOT (off+(3*J+2)) (off+(3*(J+1)+2))))) := rfl

/-! ### The row -/

set_option maxHeartbeats 4000000 in
theorem gidneyLast_correct (F : Nat) (c : Ctx) (dim I : Nat)
    (hIc : c.lookupVar "i" = (I : ℂ)) (hI1 : 1 ≤ I) (hdim : 3*I+3 ≤ dim) :
    specTriple maGidneyLastReq maDefs (F+6) c dim
      (Com.useq (Com.embedU (BaseUCom.CCX (3*I) (3*I+1) (3*I+2)))
                (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))) := by
  refine specTriple_of_basis_relabel maGidneyLastReq maDefs (F+6) c dim _ _ _
    (fun c' => writeBits (List.range (3*I+3))
        (toN (SExpr.evalF maDefs (F+6) c' (SExpr.app "vLast" [SExpr.var "i", SExpr.var "x"])))
        (fun _ => false))
    gidneyLast_assumes gidneyLast_ensures rfl rfl ?_
  rw [gidneyLast_binders]
  intro jx _hjx
  set cc := c.withVar "x" ((jx : Nat) : ℂ) with hcc
  have hli : cc.lookupVar "i" = (I : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using! hIc
  have hlx : cc.lookupVar "x" = ((jx : Nat) : ℂ) := by rw [hcc]; rfl
  have hvi : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "i") = (I : ℂ) :=
    fun f => valN_var _ _ _ _ _ hli
  have hvx : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlx
  have hN : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3)) = ((3*I+3 : Nat) : ℂ) :=
    fun f => evalF_add_nat _ _ _ _ _ (3*I) 3
      (evalF_mul_nat _ _ _ _ _ 3 I (evalF_lit_any _ _ _ _) (hvi f)) (evalF_lit_any _ _ _ _)
  have hV : toN (SExpr.evalF maDefs (F+6) cc (SExpr.app "vLast" [SExpr.var "i", SExpr.var "x"]))
      = vLastNat I jx :=
    valN_toN (ma_vLast_value F cc (SExpr.var "i") (SExpr.var "x") I jx
                (hvi (F+5)) (hvx (F+5)) hI1)
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨hlt, hval⟩ := writerCells_range_mem maDefs (F+6) cc _ _ (3*I+3) (vLastNat I jx)
      (hN (F+6))
      (ma_vLast_value F cc (SExpr.var "i") (SExpr.var "x") I jx (hvi (F+5)) (hvx (F+5)) hI1)
      p hp
    refine ⟨by omega, ?_⟩
    simp only [hV, writeBits_range, ite_eq_left hlt]
    exact hval.symm
  · have hin : basisOf maDefs (F+6) cc
        (Writer.ketE (SExpr.var "x")
          (Band.range Space.q (SExpr.lit 0) (SExpr.add (SExpr.mul (.lit 3) (.var "i")) (.lit 3))))
        (fun _ => false) = writeBits (List.range (3*I+3)) jx (fun _ => false) := by
      simp only [basisOf, wires_range_zero maDefs (F+6) cc _ (3*I+3) (hN (F+6)),
                 valN_toN (hvx (F+6))]
    rw [hin]
    simp only [hV]
    set g := writeBits (List.range (3*I+3)) jx (fun _ => false) with hg
    have hgv : ∀ w, w < 3*I+3 → g w = Nat.testBit jx w := by
      intro w hw; rw [hg, writeBits_range, ite_eq_left hw]
    have gP : g (3*I)   = Nat.testBit jx (3*I)   := hgv _ (by omega)
    have gQ : g (3*I+1) = Nat.testBit jx (3*I+1) := hgv _ (by omega)
    have gA : g (3*I+2) = Nat.testBit jx (3*I+2) := hgv _ (by omega)
    have gC : g (3*(I-1)+2) = Nat.testBit jx (3*(I-1)+2) := hgv _ (by omega)
    show c_eval (Com.embedU (BaseUCom.CNOT (3*(I-1)+2) (3*I+2)))
           (c_eval (Com.embedU (BaseUCom.CCX (3*I) (3*I+1) (3*I+2)))
             (f_to_vec dim g * (f_to_vec dim g)ᴴ)) = _
    rw [c_eval_ccx_basis dim (3*I) (3*I+1) (3*I+2) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) g]
    set f1 := update g (3*I+2) (xor (g (3*I+2)) (g (3*I) && g (3*I+1))) with hf1
    rw [c_eval_cx_basis dim (3*(I-1)+2) (3*I+2) (by omega) (by omega) (by omega) f1]
    have nCA : ¬ ((3*(I-1)+2 : Nat) = 3*I+2) := by omega
    have hfin : update f1 (3*I+2) (xor (f1 (3*I+2)) (f1 (3*(I-1)+2)))
        = writeBits (List.range (3*I+3)) (vLastNat I jx) (fun _ => false) := by
      funext k
      rw [writeBits_range]
      by_cases kA : k = 3*I+2
      · subst kA
        rw [ite_eq_left (by omega), vLastNat_bit_A I jx hI1]
        simp only [update, eq_self_iff_true, ite_true]
        simp only [hf1, update, eq_self_iff_true, ite_true]
        rw [ite_eq_right nCA, gA, gP, gQ, gC]
      · simp only [update, ite_eq_right kA]
        simp only [hf1, update, ite_eq_right kA]
        by_cases hk : k < 3*I+3
        · rw [ite_eq_left hk, vLastNat_bit_other I jx k hI1 kA]
          exact hgv k hk
        · rw [ite_eq_right hk, hg, writeBits_range, ite_eq_right hk]
    rw [hfin]
    rfl

/-- **The two halves meet** — `i` written as `J+1`, which is the block's `requires 1 ≤ i`. -/
theorem gidneyLast_meets_its_spec (F : Nat) (c : Ctx) (dim J : Nat)
    (hIc : c.lookupVar "i" = ((J+1 : Nat) : ℂ)) (hdim : 3*(J+1)+3 ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 8 [("i", J+1)]
            (Circ.call "gidneyLast" [GExpr.var "i"] MapExpr.idM)).toBaseCom
              [] dim [("i", J+1)] 0 = some C) :
    specTriple maGidneyLastReq maDefs (F+6) c dim C := by
  rw [gidneyLast_lower] at hC
  cases hC
  simpa using! gidneyLast_correct F c dim (J+1) hIc (by omega) hdim

end FormalRV.Examples.MeasAdder
