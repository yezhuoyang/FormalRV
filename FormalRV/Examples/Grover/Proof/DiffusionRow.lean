import FormalRV.Examples.Grover.Proof.OracleRow

/-!
# Grover corpus rows: the diffusion

This part proves the `groverDiffusion` row: the H band and X band around `mcz`, whose matrix is the
reflection about the zero word. `xBandCom` and `xbAct` are the X band and its basis permutation,
`gdMid` the X-masked `mcz`, `gdMat` the whole diffusion matrix, and `gd_sum_identity` the Σ algebra
behind `grvNegDiffuse`. `groverDiffusion_correct` and `groverDiffusion_correct_n2` prove both arms, and
`groverDiffusion_row_is_satisfiable` and `grvNegDiffuse_is_not_the_identity` are the anti-vacuity
controls.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisTransport
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.Examples.Grover

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.Arithmetic

qparmspec_def grDiffReq from "FormalRV/Examples/Grover/Grover.prog"
  for "groverDiffusion"

theorem grDiffReq_present :
    (grDiffReq.assumes.isSome && grDiffReq.ensures.isSome) = true := rfl

/-! ## §D0 the X cell and the X band -/

noncomputable abbrev xBandCom (dim n : Nat) : BaseCom dim :=
  (List.range n).foldl (fun acc k => Com.useq acc (Com.embedU (BaseUCom.X k))) Com.cskip

theorem xBand_lower_G (dim n F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt grGadgets [] (F+1) (("i", 0+k) :: env)
          (Circ.X (GExpr.var "i"))) n).toBaseCom [] dim venv 0
      = some (xBandCom dim n) :=
  toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun k => by simpa [Nat.zero_add] using xLit_lower_G grGadgets dim (0+k) F (("i", 0+k) :: env) venv)
    n

theorem hBand_lower_G (dim n F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollAsc
        (fun k => FormalRV.QParam.elabAt grGadgets [] (F+1) (("i", 0+k) :: env)
          (Circ.H (GExpr.var "i"))) n).toBaseCom [] dim venv 0
      = some (FormalRV.QParam.Ex1.hBandCom dim 0 n) :=
  FormalRV.QParam.Ex1.toBaseCom_unrollAsc_H [] dim 0 venv 0 n

/-! ## §D1 The lowering -/

noncomputable abbrev mczCom (dim m0 anc : Nat) : BaseCom dim :=
  Com.useq (mczChainCom dim m0 anc)
    (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc))

noncomputable abbrev gdCom (dim n : Nat) (M : BaseCom dim) : BaseCom dim :=
  Com.useq (FormalRV.QParam.Ex1.hBandCom dim 0 n)
    (Com.useq (xBandCom dim n)
      (Com.useq M (Com.useq (xBandCom dim n) (FormalRV.QParam.Ex1.hBandCom dim 0 n))))

theorem groverDiffusion_lower_G (dim m0 anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+12) env
        (Circ.call "groverDiffusion" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gdCom dim (m0+3) (mczCom dim m0 anc)) := by
  show (Circ.seq
          (FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt grGadgets [] (F+9) (("i", 0+k) :: env)
              (Circ.H (GExpr.var "i"))) (m0+3))
          (Circ.seq
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt grGadgets [] (F+8) (("i", 0+k) :: env)
                (Circ.X (GExpr.var "i"))) (m0+3))
            (Circ.seq
              (FormalRV.QParam.elabAt grGadgets [] (F+8) env
                (Circ.call "mcz" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM))
              (Circ.seq
                (FormalRV.QParam.unrollAsc
                  (fun k => FormalRV.QParam.elabAt grGadgets [] (F+6) (("i", 0+k) :: env)
                    (Circ.X (GExpr.var "i"))) (m0+3))
                (FormalRV.QParam.unrollAsc
                  (fun k => FormalRV.QParam.elabAt grGadgets [] (F+6) (("i", 0+k) :: env)
                    (Circ.H (GExpr.var "i"))) (m0+3)))))).toBaseCom [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ (hBand_lower_G dim (m0+3) (F+8) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _ (xBand_lower_G dim (m0+3) (F+7) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _ (mcz_lower_G dim m0 anc F env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _ (xBand_lower_G dim (m0+3) (F+5) env venv)
    (hBand_lower_G dim (m0+3) (F+5) env venv)

/-! ## §D2 the X BAND, as a matrix and as a basis permutation -/

noncomputable def xBandMat (dim n : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  (List.range n).foldl (fun m k => uc_eval (BaseUCom.X k : BaseUCom dim) * m) 1

theorem xBand_conj (dim n : Nat) : ConjBy (xBandCom dim n) (xBandMat dim n) :=
  conjBy_foldl _ _ (fun _ => conjBy_embedU _) _ _ _ conjBy_cskip

def xbAct (n : Nat) (g : BasisFn) : BasisFn :=
  (List.range n).foldl (fun h k => update h k (!h k)) g

theorem xBand_act (dim n : Nat) (hn : n ≤ dim) : PermAct (xBandMat dim n) (xbAct n) :=
  permAct_foldl _ _ (List.range n)
    (fun k hk => permAct_x k (by have := List.mem_range.mp hk; omega)) 1 id permAct_one

theorem xbAct_succ (n : Nat) (g : BasisFn) :
    xbAct (n+1) g = update (xbAct n g) n (!(xbAct n g n)) := by
  unfold xbAct
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem xbAct_off (g : BasisFn) : ∀ (n w : Nat), n ≤ w → xbAct n g w = g w := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ p ih =>
      intro w hw
      rw [xbAct_succ, update_neq _ _ _ _ (by omega)]
      exact ih w (by omega)

theorem xbAct_at (g : BasisFn) : ∀ (n w : Nat), w < n → xbAct n g w = !(g w) := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ p ih =>
      intro w hw
      rw [xbAct_succ]
      by_cases hwp : w = p
      · rw [hwp, update_eq, xbAct_off g p p (le_refl _)]
      · rw [update_neq _ _ _ _ hwp]
        exact ih w (by omega)

theorem xbAct_involutive (n : Nat) (g : BasisFn) : xbAct n (xbAct n g) = g := by
  funext w
  by_cases hw : w < n
  · rw [xbAct_at _ n w hw, xbAct_at _ n w hw, Bool.not_not]
  · rw [xbAct_off _ n w (by omega), xbAct_off _ n w (by omega)]

theorem xbAct_offBandZero (n : Nat) (g : BasisFn) (hg : ∀ w, n ≤ w → g w = false) :
    ∀ w, n ≤ w → xbAct n g w = false := by
  intro w hw
  rw [xbAct_off g n w hw]
  exact hg w hw

/-! ## §D3 An off-band-zero label is a `bandAssign` -/

def bandIdx (n : Nat) (g : BasisFn) : Nat := funbool_to_nat n (fun j => g (n - 1 - j))

theorem bandIdx_lt (n : Nat) (g : BasisFn) : bandIdx n g < 2 ^ n :=
  funbool_to_nat_lt n _

theorem testBit_bandIdx (n : Nat) (g : BasisFn) (i : Nat) (hi : i < n) :
    Nat.testBit (bandIdx n g) i = g i := by
  rw [bandIdx, funbool_to_nat_testBit n _ i hi]
  exact congrArg g (by omega)

theorem bandAssign_bandIdx (n : Nat) (g : BasisFn) (hg : ∀ w, n ≤ w → g w = false) :
    FormalRV.QParam.Ex1.bandAssign 0 n (bandIdx n g) = g := by
  funext j
  simp only [FormalRV.QParam.Ex1.bandAssign]
  by_cases hj : j < n
  · rw [if_pos ⟨by omega, by omega⟩, show j - 0 = j from by omega]
    exact testBit_bandIdx n g j hj
  · rw [if_neg (by omega)]
    exact (hg j (by omega)).symm

/-! ## §D4 The X-masked `mcz` is the zero-reflection -/

noncomputable def gdMid (dim n m0 anc : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  xBandMat dim n * mczMat dim m0 anc * xBandMat dim n

/-- `MidSpecOffBandZero`'s `±1` is at **ℤ** (`zsmul`); the corpus's `mczMat_on_input_band`
    delivers a **ℂ** scalar.  This is the one-line bridge. -/
theorem zsmul_pm_one {dim : Nat} (P : Prop) [Decidable P]
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (if P then (-1 : ℤ) else 1) • v = (if P then (-1 : ℂ) else 1) • v := by
  by_cases h : P <;> simp [h]

/-- the marked word of the X-masked chain is the **all-zero** band word. -/
theorem gd_sign_iff (m0 : Nat) (g : BasisFn) :
    bandIdx (m0+3) (xbAct (m0+3) g) = 2 ^ (m0+3) - 1 ↔ ∀ i, i < m0+3 → g (0+i) = false := by
  constructor
  · intro h i hi
    have hb : Nat.testBit (bandIdx (m0+3) (xbAct (m0+3) g)) i = true := by
      rw [h]; exact lowBits_of_eq (m0+3) i hi
    rw [testBit_bandIdx (m0+3) _ i hi, xbAct_at g (m0+3) i hi] at hb
    rw [show 0 + i = i from by omega]
    exact Bool.not_eq_true' .. |>.mp hb
  · intro h
    refine allLowBits_eq (m0+3) _ (bandIdx_lt _ _) (fun i hi => ?_)
    rw [testBit_bandIdx (m0+3) _ i hi, xbAct_at g (m0+3) i hi,
        show g i = g (0+i) from congrArg g (by omega), h i hi]
    rfl

theorem gd_midSpec (dim m0 anc : Nat) (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    FormalRV.Examples.Grover.Mcz.MidSpecOffBandZero dim 0 (m0+3) (gdMid dim (m0+3) m0 anc) := by
  intro g hg
  have hg' : ∀ w, m0+3 ≤ w → g w = false := fun w hw => hg w (by omega)
  have hxg : ∀ w, m0+3 ≤ w → xbAct (m0+3) g w = false := xbAct_offBandZero (m0+3) g hg'
  have hba : FormalRV.QParam.Ex1.bandAssign 0 (m0+3) (bandIdx (m0+3) (xbAct (m0+3) g))
      = xbAct (m0+3) g := bandAssign_bandIdx (m0+3) _ hxg
  have hw : writeBits (strideWires 0 1 (m0+3)) (bandIdx (m0+3) (xbAct (m0+3) g)) (fun _ => false)
      = xbAct (m0+3) g := by
    rw [writeBits_range_base 0 (m0+3) _]; exact hba
  show xBandMat dim (m0+3) * mczMat dim m0 anc * xBandMat dim (m0+3) * f_to_vec dim g = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, xBand_act dim (m0+3) (by omega) g, ← hw,
      mczMat_on_input_band dim m0 anc _ hanc hdim (bandIdx_lt _ _), Matrix.mul_smul, hw,
      xBand_act dim (m0+3) (by omega) (xbAct (m0+3) g), xbAct_involutive, zsmul_pm_one]
  by_cases hc : bandIdx (m0+3) (xbAct (m0+3) g) = 2 ^ (m0+3) - 1
  · rw [if_pos hc, if_pos ((gd_sign_iff m0 g).mp hc)]
  · rw [if_neg hc, if_neg (fun hcon => hc ((gd_sign_iff m0 g).mpr hcon))]

/-! ## §D5 The whole `groverDiffusion` matrix -/

noncomputable def gdMat (dim n m0 anc : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  FormalRV.QParam.Ex1.bandMat dim 0 n * gdMid dim n m0 anc
    * FormalRV.QParam.Ex1.bandMat dim 0 n

theorem gd_conj (dim m0 anc : Nat) :
    ConjBy (gdCom dim (m0+3) (mczCom dim m0 anc)) (gdMat dim (m0+3) m0 anc) := by
  have h := conjBy_useq (FormalRV.QParam.Ex1.c_eval_hBandCom dim 0 (m0+3))
    (conjBy_useq (xBand_conj dim (m0+3))
      (conjBy_useq (mcz_conj dim m0 anc)
        (conjBy_useq (xBand_conj dim (m0+3))
          (FormalRV.QParam.Ex1.c_eval_hBandCom dim 0 (m0+3)))))
  intro ρ
  rw [h ρ]
  simp only [gdMat, gdMid, Matrix.mul_assoc]

/-! ## §D6 the DIFFUSION on ONE band word — `bandSpan_holds` + the restricted middle -/

theorem gdMat_on_input_band (dim m0 anc j : Nat)
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) (hj : j < 2 ^ (m0+3)) :
    gdMat dim (m0+3) m0 anc * f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 (m0+3) j)
      = f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 (m0+3) j)
        - ((2 : ℂ) / ((2 : ℂ) ^ (m0+3))) •
            ∑ y ∈ Finset.range (2 ^ (m0+3)),
              f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 (m0+3) y) := by
  obtain ⟨cf, hcf⟩ := FormalRV.Examples.Grover.Spec.L1.BandSpanProof.bandSpan_holds
    dim 0 (m0+3) j (by omega) hj
  exact FormalRV.Examples.Grover.Mcz.diffusion_from_bandSpan_clean dim 0 (m0+3) (by omega)
    (gdMid dim (m0+3) m0 anc) (gd_midSpec dim m0 anc hanc hdim) j hj cf hcf

/-! ## §D7 `grvNegDiffuse`, as a value -/

/-- `QParamEval` ships `evalF_mul_any`/`evalF_sub_any`/`evalF_neg_any` but NO `div` arm. -/
theorem gr_evalF_div (F : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF grDefs F c (SExpr.div a b)
      = SExpr.evalF grDefs F c a / SExpr.evalF grDefs F c b := by
  simp only [SExpr.evalF]

/-- the parsed `Σ y < 2ⁿ . α(y)`, as a number. -/
def ampSum (c : Ctx) (N : Nat) : ℂ :=
  (List.range N).foldl (fun acc k => acc + c.lookupAmp "α" k) 0

theorem gr_grvDiffuse_lookup : grDefs.find? (fun p => p.1 == "grvDiffuse")
    = some ("grvDiffuse",
        { params := ["n","α"], second := ["x"],
          body := SExpr.sub
            (SExpr.div
              (SExpr.mul (.lit 2)
                (SExpr.sum "y" (SExpr.pow (.lit 2) (.var "n")) (SExpr.amp "α" (.var "y"))))
              (SExpr.pow (.lit 2) (.var "n")))
            (SExpr.amp "α" (.var "x")) }) := rfl

theorem gr_grvNegDiffuse_lookup : grDefs.find? (fun p => p.1 == "grvNegDiffuse")
    = some ("grvNegDiffuse",
        { params := ["n","α"], second := ["x"],
          body := SExpr.neg
            (SExpr.appFun "grvDiffuse" [.var "n", .var "α"] (.var "x")) }) := rfl

theorem gr_grvDiffuse_unfold (F : Nat) (c : Ctx) (N A X : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.appFun "grvDiffuse" [N, A] X)
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("n", SExpr.evalF grDefs F c N),
                            ("α", SExpr.evalF grDefs F c A)] ++ c.vars }
          (SExpr.sub
            (SExpr.div
              (SExpr.mul (.lit 2)
                (SExpr.sum "y" (SExpr.pow (.lit 2) (.var "n")) (SExpr.amp "α" (.var "y"))))
              (SExpr.pow (.lit 2) (.var "n")))
            (SExpr.amp "α" (.var "x"))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_grvDiffuse_lookup]
  rfl

theorem gr_grvNegDiffuse_unfold (F : Nat) (c : Ctx) (N A X : SExpr) :
    SExpr.evalF grDefs (F+1) c (SExpr.appFun "grvNegDiffuse" [N, A] X)
      = SExpr.evalF grDefs F
          { c with vars := [("x", SExpr.evalF grDefs F c X),
                            ("n", SExpr.evalF grDefs F c N),
                            ("α", SExpr.evalF grDefs F c A)] ++ c.vars }
          (SExpr.neg (SExpr.appFun "grvDiffuse" [.var "n", .var "α"] (.var "x"))) := by
  conv_lhs => rw [SExpr.evalF]
  rw [gr_grvNegDiffuse_lookup]
  rfl

/-- the `Σ` arm of the corpus's `grvDiffuse` body, over the AMPLITUDE family. -/
theorem gr_ampSum_value (F : Nat) (c : Ctx) (bd : SExpr) (N : Nat)
    (hbd : toN (SExpr.evalF grDefs F c bd) = N) :
    SExpr.evalF grDefs F c (SExpr.sum "y" bd (SExpr.amp "α" (SExpr.var "y")))
      = ampSum c N := by
  have hcell : ∀ k : Nat,
      SExpr.evalF grDefs F (c.withVar "y" ((k : Nat) : ℂ)) (SExpr.amp "α" (SExpr.var "y"))
        = c.lookupAmp "α" k := by
    intro k
    rw [gr_evalF_amp, valN_var grDefs F (c.withVar "y" ((k : Nat) : ℂ)) "y" k
          (by simp [Ctx.withVar, Ctx.lookupVar]), toN_natCast]
    rfl
  rw [evalF_sum_any, hbd]
  simp only [hcell, ampSum]

set_option maxHeartbeats 1000000 in
theorem gr_grvNegDiffuse_value (F : Nat) (c : Ctx) (n j : Nat)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hx : c.lookupVar "x" = ((j : Nat) : ℂ)) :
    SExpr.evalF grDefs (F+2) c
        (SExpr.appFun "grvNegDiffuse" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
      = c.lookupAmp "α" j
        - 2 * ampSum c (2 ^ n) / ((2 ^ n : Nat) : ℂ) := by
  have hf2 : F + 2 = (F + 1) + 1 := by omega
  rw [hf2, gr_grvNegDiffuse_unfold (F+1) c (SExpr.var "n") (SExpr.var "α") (SExpr.var "x"),
      valN_var grDefs (F+1) c "x" j hx, valN_var grDefs (F+1) c "n" n hn]
  set av : ℂ := SExpr.evalF grDefs (F+1) c (SExpr.var "α") with hav
  set c1 : Ctx := { c with vars := [("x", ((j:Nat):ℂ)), ("n", ((n:Nat):ℂ)), ("α", av)] ++ c.vars }
    with hc1
  have hc1x : c1.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc1n : c1.lookupVar "n" = ((n:Nat):ℂ) := rfl
  rw [evalF_neg_any,
      gr_grvDiffuse_unfold F c1 (SExpr.var "n") (SExpr.var "α") (SExpr.var "x"),
      valN_var grDefs F c1 "x" j hc1x, valN_var grDefs F c1 "n" n hc1n]
  set av2 : ℂ := SExpr.evalF grDefs F c1 (SExpr.var "α") with hav2
  set c2 : Ctx := { c1 with vars := [("x", ((j:Nat):ℂ)), ("n", ((n:Nat):ℂ)), ("α", av2)] ++ c1.vars }
    with hc2
  have hc2x : c2.lookupVar "x" = ((j:Nat):ℂ) := rfl
  have hc2n : c2.lookupVar "n" = ((n:Nat):ℂ) := rfl
  have hc2a : c2.lookupAmp "α" = c.lookupAmp "α" := rfl
  have hP : SExpr.evalF grDefs F c2 (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))
      = ((2 ^ n : Nat) : ℂ) :=
    valN_pow grDefs F c2 _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hc2n)
  have hS : SExpr.evalF grDefs F c2
      (SExpr.sum "y" (SExpr.pow (SExpr.lit 2) (SExpr.var "n")) (SExpr.amp "α" (SExpr.var "y")))
      = ampSum c (2 ^ n) := by
    rw [gr_ampSum_value F c2 _ (2 ^ n) (valN_toN hP)]
    rfl
  rw [evalF_sub_any, gr_evalF_div, evalF_mul_any, hS, hP, evalF_lit_any, gr_evalF_amp,
      valN_var grDefs F c2 "x" j hc2x, toN_natCast, hc2a]
  ring

/-! ## §D8 The pins -/

theorem groverDiffusion_binders : grDiffReq.binders = [("α", none)] := rfl

theorem groverDiffusion_assumes : grDiffReq.assumes
    = some { ket := mczKet (SExpr.amp "α" (SExpr.var "x")) } := rfl

theorem groverDiffusion_ensures : grDiffReq.ensures
    = some { ket := mczKet (SExpr.appFun "grvNegDiffuse"
        [SExpr.var "n", SExpr.var "α"] (SExpr.var "x")) } := rfl

/-! ## §D9 the parsed WRITER is the band word `bandAssign 0 n j` -/

theorem gd_writer_basis (F : Nat) (n anc j : Nat) (cx : Ctx)
    (hcxn : cx.lookupVar "n" = ((n : Nat) : ℂ))
    (hcxa : cx.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hcxx : cx.lookupVar "x" = ((j : Nat) : ℂ))
    (hn : 2 ≤ n) (hanc : n ≤ anc) :
    basisOf grDefs F cx mczW (fun _ => false)
      = FormalRV.QParam.Ex1.bandAssign 0 n j := by
  have hwX : Band.wires grDefs F cx acXBand = strideWires 0 1 n :=
    wires_range2 grDefs _ cx _ _ 0 n (evalF_lit_any _ _ _ _)
      (by rw [show 0 + n = n from by omega]; exact valN_var _ _ _ _ _ hcxn)
  have hwY : Band.wires grDefs F cx acYBand = strideWires anc 1 (n-2) :=
    wires_range2 grDefs _ cx _ _ anc (n-2) (valN_var _ _ _ _ _ hcxa)
      (by rw [show anc + (n-2) = anc + n - 2 from by omega]
          exact valN_sub _ _ _ _ _ (anc+n) 2
            (evalF_add_nat _ _ _ _ _ anc n (valN_var _ _ _ _ _ hcxa) (valN_var _ _ _ _ _ hcxn))
            (evalF_lit_any _ _ _ _) (by omega))
  have hagree : ∀ w ∈ Band.wires grDefs F cx acYBand,
      basisOf grDefs F cx (Writer.ketE (SExpr.var "x") acXBand) (fun _ => false) w = false := by
    intro w hw
    rw [hwY] at hw
    have hw' : w ∈ (List.range (n-2)).map (fun p => anc + 1*p) := hw
    have hge : anc ≤ w := by
      rcases List.mem_map.mp hw' with ⟨p, _, hp⟩
      omega
    show writeBits (Band.wires grDefs F cx acXBand)
        (toN (SExpr.evalF grDefs F cx (SExpr.var "x"))) (fun _ => false) w = false
    rw [hwX, writeBits_stride_off 0 1 _ n _ w (fun p hp => by omega)]
  rw [basisOf_tensor_ketConst_of_agrees grDefs F cx
      (Writer.ketE (SExpr.var "x") acXBand) false acYBand (fun _ => false) hagree]
  show writeBits (Band.wires grDefs F cx acXBand)
      (toN (SExpr.evalF grDefs F cx (SExpr.var "x"))) (fun _ => false) = _
  rw [hwX, valN_toN (valN_var grDefs F cx "x" j hcxx)]
  exact writeBits_range_base 0 n j

theorem gd_toVec_branch (F : Nat) (dim n anc j : Nat) (cx : Ctx) (e : SExpr)
    (hcxn : cx.lookupVar "n" = ((n : Nat) : ℂ))
    (hcxa : cx.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hcxx : cx.lookupVar "x" = ((j : Nat) : ℂ))
    (hn : 2 ≤ n) (hanc : n ≤ anc) :
    Ket.toVec grDefs F cx dim (Ket.smul e (Ket.w mczW))
      = SExpr.evalF grDefs F cx e
        • f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j) := by
  rw [toVec_smul, toVec_of_isBasis grDefs F cx dim mczW rfl,
      gd_writer_basis F n anc j cx hcxn hcxa hcxx hn hanc]

/-! ## §D10 the Σ ALGEBRA — the one step that is NOT per-branch -/

theorem foldl_add_eq_sum (f : Nat → ℂ) : ∀ N : Nat,
    (List.range N).foldl (fun acc k => acc + f k) 0 = ∑ j ∈ Finset.range N, f j := by
  intro N
  induction N with
  | zero => rfl
  | succ p ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Finset.sum_range_succ]

/-- **THE DIFFUSION IS NOT DIAGONAL, SO THE ROW CANNOT CLOSE BRANCHWISE.**  Every branch's
    image carries the WHOLE band sum; this is the one identity that puts them back together. -/
theorem gd_sum_identity {dim : Nat} (N : Nat) (a : Nat → ℂ)
    (v : Nat → Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) (K : ℂ) :
    ∑ j ∈ Finset.range N, a j • (v j - K • ∑ y ∈ Finset.range N, v y)
      = ∑ j ∈ Finset.range N, ((a j - (∑ i ∈ Finset.range N, a i) * K) • v j) := by
  simp only [smul_sub, smul_smul, sub_smul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
      ← Finset.sum_mul]

/-! ## §D11 The row -/

set_option maxHeartbeats 4000000 in
/-- **THE `groverDiffusion` DRIVER.**  Every step that is about the PARSE — the `∀α`
    binder, the `Σ x < 2ⁿ`, the parsed writer, the `grvNegDiffuse` value chain — is discharged
    here, at an ARBITRARY `n ≥ 2` and an ARBITRARY matrix.  A caller owes exactly two facts: the
    circuit conjugates by `M`, and `M` reflects about the band's uniform vector.  Both arms of the
    inner `mcz`'s compile-time `if` are then two-line corollaries. -/
theorem groverDiffusion_row_of_matrix (F : Nat) (c : Ctx) (dim n anc : Nat) (C : BaseCom dim)
    (M : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hconj : ConjBy C M)
    (hn : 2 ≤ n) (hanc : n ≤ anc)
    (hact : ∀ j, j < 2 ^ n →
      M * f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
        = f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
          - ((2 : ℂ) / ((2 : ℂ) ^ n)) •
              ∑ y ∈ Finset.range (2 ^ n), f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n y))
    (hnc : c.lookupVar "n" = ((n : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ)) :
    specTriple grDiffReq grDefs (F+2) c dim C := by
  refine specTriple_of_conjugation grDiffReq grDefs (F+2) c dim _ M
    hconj _ _ groverDiffusion_assumes groverDiffusion_ensures rfl ?_
  rw [groverDiffusion_binders]
  intro α
  have hbound : toN (SExpr.evalF grDefs (F+2)
      ({ c with amps := ("α", α) :: c.amps } : Ctx) (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))
      = 2 ^ n :=
    valN_toN (valN_pow grDefs (F+2) _ _ _ 2 n (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hnc))
  show M * Ket.toVec grDefs (F+2)
      ({ c with amps := ("α", α) :: c.amps } : Ctx) dim
      (mczKet (SExpr.amp "α" (SExpr.var "x"))) = _
  rw [toVec_sumN, toVec_sumN, hbound, mul_list_sum,
      ← finset_range_sum_eq_list, ← finset_range_sum_eq_list]
  have hn' : ∀ j : Nat, ((({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x"
      ((j : Nat) : ℂ)) : Ctx).lookupVar "n" = ((n : Nat) : ℂ) := fun _ => by
    simpa [Ctx.withVar, Ctx.lookupVar] using hnc
  have ha' : ∀ j : Nat, ((({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x"
      ((j : Nat) : ℂ)) : Ctx).lookupVar "anc" = ((anc : Nat) : ℂ) := fun _ => by
    simpa [Ctx.withVar, Ctx.lookupVar] using hac
  have hx' : ∀ j : Nat, ((({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x"
      ((j : Nat) : ℂ)) : Ctx).lookupVar "x" = ((j : Nat) : ℂ) := fun _ => by
    simp [Ctx.withVar, Ctx.lookupVar]
  have hamp : ∀ j : Nat, ((({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x"
      ((j : Nat) : ℂ)) : Ctx).lookupAmp "α" = α := fun _ => rfl
  have hLb : ∀ j ∈ Finset.range (2 ^ n),
      M * Ket.toVec grDefs (F+2)
          (({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x" ((j : Nat) : ℂ)) dim
          (Ket.smul (SExpr.amp "α" (SExpr.var "x")) (Ket.w mczW))
        = α j • (f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j)
            - ((2 : ℂ) / ((2 : ℂ) ^ n)) •
                ∑ y ∈ Finset.range (2 ^ n),
                  f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n y)) := by
    intro j hj
    rw [gd_toVec_branch (F+2) dim n anc j _ _ (hn' j) (ha' j) (hx' j) hn hanc, Matrix.mul_smul,
        hact j (Finset.mem_range.mp hj)]
    congr 1
    rw [gr_evalF_amp, valN_var grDefs (F+2) _ "x" j (hx' j), toN_natCast, hamp j]
  have hRb : ∀ j ∈ Finset.range (2 ^ n),
      Ket.toVec grDefs (F+2)
          (({ c with amps := ("α", α) :: c.amps } : Ctx).withVar "x" ((j : Nat) : ℂ)) dim
          (Ket.smul (SExpr.appFun "grvNegDiffuse"
            [SExpr.var "n", SExpr.var "α"] (SExpr.var "x")) (Ket.w mczW))
        = (α j - (∑ i ∈ Finset.range (2 ^ n), α i) * ((2 : ℂ) / ((2 : ℂ) ^ n)))
          • f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 n j) := by
    intro j _
    rw [gd_toVec_branch (F+2) dim n anc j _ _ (hn' j) (ha' j) (hx' j) hn hanc,
        gr_grvNegDiffuse_value F _ n j (hn' j) (hx' j)]
    congr 1
    simp only [ampSum, hamp j, foldl_add_eq_sum]
    have h2 : ((2 ^ n : Nat) : ℂ) = (2 : ℂ) ^ n := by push_cast; ring
    rw [h2]
    ring
  rw [Finset.sum_congr rfl hLb, Finset.sum_congr rfl hRb]
  exact gd_sum_identity (2 ^ n) α _ _

/-- the row at `n ≥ 3` — the arm where the inner `mcz` takes its AND-chain branch. -/
theorem groverDiffusion_correct (F : Nat) (c : Ctx) (dim m0 anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    specTriple grDiffReq grDefs (F+2) c dim (gdCom dim (m0+3) (mczCom dim m0 anc)) :=
  groverDiffusion_row_of_matrix F c dim (m0+3) anc _ (gdMat dim (m0+3) m0 anc) (gd_conj dim m0 anc)
    (by omega) hanc (fun j hj => gdMat_on_input_band dim m0 anc j hanc hdim hj) hnc hac

/-! ## §D12 The row, from the corpus's own lowering -/

theorem groverDiffusion_meets_its_spec (F : Nat) (c : Ctx) (dim m0 anc : Nat)
    (hnc : c.lookupVar "n" = ((m0+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+12) env
            (Circ.call "groverDiffusion" [GExpr.lit (m0+3), GExpr.lit anc] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple grDiffReq grDefs (F+2) c dim Cm := by
  rw [groverDiffusion_lower_G] at hC
  cases hC
  exact groverDiffusion_correct F c dim m0 anc hnc hac hanc hdim

/-! ## §D13 …at a witness where every loop in the gadget really runs

`n = 3` (`m0 = 0`) would already exercise the two H bands and the two X bands (3 cells each),
but the `mcz` it wraps degenerates there: its AND-chain fold is `List.range 0`.  `n = 4` runs
every loop in the block — 4 H cells, 4 X cells, one AND-chain cell, one reverse cell — and the
`Σ x < 2⁴` of the assumes/ensures has 16 branches. -/

abbrev gdiffWitCtx : Ctx :=
  { vars := [("n", ((4:Nat):ℂ)), ("anc", ((4:Nat):ℂ)), ("dim", ((8:Nat):ℂ))] }

theorem groverDiffusion_row_holds_at_a_real_loop_cell :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt grGadgets [] (0+12) []
          (Circ.call "groverDiffusion" [GExpr.lit 4, GExpr.lit 4] MapExpr.idM)).toBaseCom
            [] 8 [] 0 = some C
      ∧ specTriple grDiffReq grDefs (0+2) gdiffWitCtx 8 C :=
  ⟨_, groverDiffusion_lower_G 8 1 4 0 [] [],
    groverDiffusion_meets_its_spec 0 gdiffWitCtx 8 1 4 rfl rfl (by omega) (by omega) 0 [] [] _
      (groverDiffusion_lower_G 8 1 4 0 [] [])⟩

/-- …and the block's OWN precondition column — `∀α` binder included — holds at that point. -/
theorem groverDiffusion_pre_holds_at_a_real_loop_cell : grDiffReq.pre grDefs (0+2) gdiffWitCtx := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+2)
      { vars := [("n", ((4:Nat):ℂ)), ("anc", ((4:Nat):ℂ)), ("dim", ((8:Nat):ℂ))],
        amps := ("α", g) :: [] } grDiffReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 4 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 8 8
           (evalF_add_nat _ _ _ _ _ 4 4 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

/-! ## §D14 THE OTHER ARM — `n = 2`, where the inner `mcz` is a bare `CZ(0,1)`

`groverDiffusion`'s `requires` is `2 ≤ n`, and at `n = 2` the `mcz` it wraps compiles to
`CZ(0, 1)` with no ancilla at all.  Stating the row only at `n = m0+3` would leave a third of the
`requires` unproved, so the second arm is discharged here from the SAME driver.  Note it needs
NO off-band-zero hypothesis: the bare `CZ` is diagonal on every label, so this arm inhabits the
FULL middle spec and `MidSpecOffBandZero` is obtained by forgetting the hypothesis. -/

noncomputable def czMat (dim a b : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  uc_eval (FormalRV.SQIRPort.controlled_Rz a b (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))
    : BaseUCom dim)

noncomputable def gdMid2 (dim : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  xBandMat dim 2 * czMat dim 0 1 * xBandMat dim 2

noncomputable def gdMat2 (dim : Nat) : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ :=
  FormalRV.QParam.Ex1.bandMat dim 0 2 * gdMid2 dim * FormalRV.QParam.Ex1.bandMat dim 0 2

theorem groverDiffusion_lower_G_n2 (dim anc F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt grGadgets [] (F+12) env
        (Circ.call "groverDiffusion" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM)).toBaseCom
          [] dim venv 0
      = some (gdCom dim 2 (czCom dim 0 1)) := by
  show (Circ.seq
          (FormalRV.QParam.unrollAsc
            (fun k => FormalRV.QParam.elabAt grGadgets [] (F+9) (("i", 0+k) :: env)
              (Circ.H (GExpr.var "i"))) 2)
          (Circ.seq
            (FormalRV.QParam.unrollAsc
              (fun k => FormalRV.QParam.elabAt grGadgets [] (F+8) (("i", 0+k) :: env)
                (Circ.X (GExpr.var "i"))) 2)
            (Circ.seq
              (FormalRV.QParam.elabAt grGadgets [] (F+8) env
                (Circ.call "mcz" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM))
              (Circ.seq
                (FormalRV.QParam.unrollAsc
                  (fun k => FormalRV.QParam.elabAt grGadgets [] (F+6) (("i", 0+k) :: env)
                    (Circ.X (GExpr.var "i"))) 2)
                (FormalRV.QParam.unrollAsc
                  (fun k => FormalRV.QParam.elabAt grGadgets [] (F+6) (("i", 0+k) :: env)
                    (Circ.H (GExpr.var "i"))) 2))))).toBaseCom [] dim venv 0 = _
  refine toBaseCom_seq [] venv 0 _ _ _ _ (hBand_lower_G dim 2 (F+8) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _ (xBand_lower_G dim 2 (F+7) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _ (mcz_lower_G_n2 dim anc F env venv) ?_
  exact toBaseCom_seq [] venv 0 _ _ _ _ (xBand_lower_G dim 2 (F+5) env venv)
    (hBand_lower_G dim 2 (F+5) env venv)

theorem gd_conj_n2 (dim : Nat) : ConjBy (gdCom dim 2 (czCom dim 0 1)) (gdMat2 dim) := by
  have h := conjBy_useq (FormalRV.QParam.Ex1.c_eval_hBandCom dim 0 2)
    (conjBy_useq (xBand_conj dim 2)
      (conjBy_useq (conjBy_embedU (FormalRV.SQIRPort.controlled_Rz 0 1
          (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) : BaseUCom dim))
        (conjBy_useq (xBand_conj dim 2)
          (FormalRV.QParam.Ex1.c_eval_hBandCom dim 0 2))))
  intro ρ
  rw [h ρ]
  simp only [gdMat2, gdMid2, czMat, Matrix.mul_assoc]

theorem gd_midSpec_n2 (dim : Nat) (hdim : 2 ≤ dim) :
    FormalRV.Examples.Grover.Mcz.MidSpecOffBandZero dim 0 2 (gdMid2 dim) := by
  intro g _
  show xBandMat dim 2 * czMat dim 0 1 * xBandMat dim 2 * f_to_vec dim g = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, xBand_act dim 2 hdim g, czMat,
      czU_act 0 1 (by omega) (by omega) (by omega) (xbAct 2 g), Matrix.mul_smul,
      xBand_act dim 2 hdim (xbAct 2 g), xbAct_involutive, zsmul_pm_one]
  have h0 : xbAct 2 g 0 = !(g 0) := xbAct_at g 2 0 (by omega)
  have h1 : xbAct 2 g 1 = !(g 1) := xbAct_at g 2 1 (by omega)
  have hiff : (xbAct 2 g 0 = true ∧ xbAct 2 g 1 = true) ↔ (∀ i, i < 2 → g (0+i) = false) := by
    constructor
    · rintro ⟨ha, hb⟩ i hi
      rw [h0] at ha
      rw [h1] at hb
      simp only [Nat.zero_add]
      interval_cases i
      · simpa using ha
      · simpa using hb
    · intro h
      have ha := h 0 (by omega)
      have hb := h 1 (by omega)
      simp only [Nat.zero_add] at ha hb
      exact ⟨by rw [h0, ha]; rfl, by rw [h1, hb]; rfl⟩
  by_cases hcc : xbAct 2 g 0 = true ∧ xbAct 2 g 1 = true
  · rw [if_pos hcc, if_pos (hiff.mp hcc)]
  · rw [if_neg hcc, if_neg (fun hcon => hcc (hiff.mpr hcon))]

theorem gdMat2_on_input_band (dim j : Nat) (hdim : 2 ≤ dim) (hj : j < 2 ^ 2) :
    gdMat2 dim * f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 2 j)
      = f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 2 j)
        - ((2 : ℂ) / ((2 : ℂ) ^ 2)) •
            ∑ y ∈ Finset.range (2 ^ 2),
              f_to_vec dim (FormalRV.QParam.Ex1.bandAssign 0 2 y) := by
  obtain ⟨cf, hcf⟩ := FormalRV.Examples.Grover.Spec.L1.BandSpanProof.bandSpan_holds
    dim 0 2 j (by omega) hj
  exact FormalRV.Examples.Grover.Mcz.diffusion_from_bandSpan_clean dim 0 2 (by omega)
    (gdMid2 dim) (gd_midSpec_n2 dim hdim) j hj cf hcf

theorem groverDiffusion_correct_n2 (F : Nat) (c : Ctx) (dim anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim) :
    specTriple grDiffReq grDefs (F+2) c dim (gdCom dim 2 (czCom dim 0 1)) :=
  groverDiffusion_row_of_matrix F c dim 2 anc _ (gdMat2 dim) (gd_conj_n2 dim) (by omega) hanc
    (fun j hj => gdMat2_on_input_band dim j (by omega) hj) hnc hac

theorem groverDiffusion_meets_its_spec_n2 (F : Nat) (c : Ctx) (dim anc : Nat)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((anc : Nat) : ℂ))
    (hanc : 2 ≤ anc) (hdim : anc + 2 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt grGadgets [] (G+12) env
            (Circ.call "groverDiffusion" [GExpr.lit 2, GExpr.lit anc] MapExpr.idM)).toBaseCom
              [] dim venv 0 = some Cm) :
    specTriple grDiffReq grDefs (F+2) c dim Cm := by
  rw [groverDiffusion_lower_G_n2] at hC
  cases hC
  exact groverDiffusion_correct_n2 F c dim anc hnc hac hanc hdim

abbrev gdiffWitCtx2 : Ctx :=
  { vars := [("n", ((2:Nat):ℂ)), ("anc", ((2:Nat):ℂ)), ("dim", ((4:Nat):ℂ))] }

theorem groverDiffusion_n2_row_holds_with_the_lowering :
    ∃ C : BaseCom 4,
      (FormalRV.QParam.elabAt grGadgets [] (0+12) []
          (Circ.call "groverDiffusion" [GExpr.lit 2, GExpr.lit 2] MapExpr.idM)).toBaseCom
            [] 4 [] 0 = some C
      ∧ specTriple grDiffReq grDefs (0+2) gdiffWitCtx2 4 C :=
  ⟨_, groverDiffusion_lower_G_n2 4 2 0 [] [],
    groverDiffusion_meets_its_spec_n2 0 gdiffWitCtx2 4 2 rfl rfl (by omega) (by omega) 0 [] [] _
      (groverDiffusion_lower_G_n2 4 2 0 [] [])⟩

theorem groverDiffusion_n2_pre_holds_at_the_witness : grDiffReq.pre grDefs (0+2) gdiffWitCtx2 := by
  show ∀ g : ℕ → ℂ, SProp'.holds grDefs (0+2)
      { vars := [("n", ((2:Nat):ℂ)), ("anc", ((2:Nat):ℂ)), ("dim", ((4:Nat):ℂ))],
        amps := ("α", g) :: [] } grDiffReq.requires
  intro g
  exact ⟨holds_le _ _ _ _ _ 2 2 (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl) (by omega),
         holds_le _ _ _ _ _ 4 4
           (evalF_add_nat _ _ _ _ _ 2 2 (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
           (valN_var _ _ _ _ _ rfl) (by omega)⟩

/-! ## §D15 The two anti-vacuity controls

The row is an EQUALITY between two states, and an equality is cheap if either side is secretly
the identity.  Both sides are checked here: the middle really carries `-1` at the all-zero band
word (so `gdMid` is a reflection, not `I`), and the parsed `ensures` amplitude really differs from
the parsed `assumes` amplitude at a legal `α` (so `grvNegDiffuse` is not the identity either). -/

/-- CIRCUIT SIDE: the X-masked `mcz` really is `-1` on the all-zero word. -/
theorem gdMid_flips_the_zero_word (dim m0 anc : Nat)
    (hanc : m0+3 ≤ anc) (hdim : anc + (m0+3) ≤ dim) :
    gdMid dim (m0+3) m0 anc * f_to_vec dim (fun _ => false)
      = (-1 : ℂ) • f_to_vec dim (fun _ => false) := by
  rw [gd_midSpec dim m0 anc hanc hdim (fun _ => false) (fun _ _ => rfl), zsmul_pm_one,
      if_pos (fun _ _ => rfl)]

/-- the flat amplitude family `α ≡ 1`, which the block's `∀α` binder admits. -/
abbrev flatCtx (n j : Nat) : Ctx :=
  { vars := [("n", ((n : Nat) : ℂ)), ("x", ((j : Nat) : ℂ))],
    amps := [("α", fun _ => (1 : ℂ))] }

/-- SPEC SIDE: at the flat family `α ≡ 1` the parsed `ensures` amplitude is `-1`, not `1` —
    so the `ensures` is not a restatement of the `assumes`. -/
theorem grvNegDiffuse_is_not_the_identity (F n j : Nat) :
    SExpr.evalF grDefs (F+2) (flatCtx n j)
        (SExpr.appFun "grvNegDiffuse" [SExpr.var "n", SExpr.var "α"] (SExpr.var "x"))
      = -1 := by
  rw [gr_grvNegDiffuse_value F (flatCtx n j) n j rfl rfl]
  have hsum : ampSum (flatCtx n j) (2 ^ n) = ((2 ^ n : Nat) : ℂ) := by
    show (List.range (2 ^ n)).foldl (fun acc _ => acc + (1 : ℂ)) 0 = _
    rw [foldl_add_eq_sum (fun _ => (1 : ℂ)) (2 ^ n)]
    simp
  have hne : ((2 ^ n : Nat) : ℂ) ≠ 0 := by
    have : (0 : Nat) < 2 ^ n := Nat.two_pow_pos n
    exact_mod_cast (Nat.cast_ne_zero (R := ℂ)).mpr (by omega)
  have hamp1 : (flatCtx n j).lookupAmp "α" j = 1 := rfl
  rw [hamp1, hsum, mul_div_assoc, div_self hne]
  ring

/-! ## §D16 the row at the witness, in the `_row_is_satisfiable` shape -/

/-- ANTI-VACUITY at a real setting, `hC` supplied from the corpus's own lowering. -/
theorem groverDiffusion_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1+3 : Nat) : ℂ)) (hac : c.lookupVar "anc" = ((4 : Nat) : ℂ)) :
    specTriple grDiffReq grDefs (F+2) c 8 (gdCom 8 (1+3) (mczCom 8 1 4)) :=
  groverDiffusion_meets_its_spec F c 8 1 4 hnc hac (by omega) (by omega) 0 [] [] _
    (groverDiffusion_lower_G 8 1 4 0 [] [])

#print axioms groverDiffusion_lower_G
#print axioms gd_midSpec
#print axioms gdMat_on_input_band
#print axioms groverDiffusion_row_of_matrix
#print axioms groverDiffusion_correct
#print axioms groverDiffusion_meets_its_spec
#print axioms groverDiffusion_row_is_satisfiable
#print axioms groverDiffusion_row_holds_at_a_real_loop_cell
#print axioms groverDiffusion_pre_holds_at_a_real_loop_cell
#print axioms groverDiffusion_lower_G_n2
#print axioms gd_midSpec_n2
#print axioms groverDiffusion_correct_n2
#print axioms groverDiffusion_meets_its_spec_n2
#print axioms groverDiffusion_n2_row_holds_with_the_lowering
#print axioms groverDiffusion_n2_pre_holds_at_the_witness
#print axioms gdMid_flips_the_zero_word
#print axioms grvNegDiffuse_is_not_the_identity

end FormalRV.Examples.Grover
