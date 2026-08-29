/-
  FormalRV.Audit.GidneyEkera2021.Semantic.MaskedPhaseFlips — `maskedPhaseFlips`, THE SIGN.

      gadget maskedPhaseFlips[q: max(ppLow + 2^kL, ppHigh + 2^kH)](kL, kH, ppLow, ppHigh, tOff):
        for 0 ≤ mL < 2^kL:
          for 0 ≤ mH < 2^kH:
            if (Tbar[tOff + mL] >> mH) % 2 = 1:
              CZ(ppLow + mL, ppHigh + mH)

      ensures  {{ (-1)^(Σ mL < 2^kL . Σ mH < 2^kH .
                        bit(Tbar[tOff+mL], mH)*bit(u, mL)*bit(v, mH))
                  * ( |u⟩_q[ppLow, …) ⊗ |v⟩_q[ppHigh, …) ) }}

  ⭐⭐ **THIS ROW IS ABOUT A SIGN, AND THE SIGN IS THE WHOLE CONTENT.**  The gadget moves no
  amplitude anywhere: every cell is `CZ`, which is diagonal, so `|u⟩⊗|v⟩` comes out as `|u⟩⊗|v⟩`
  and the ONLY thing the block claims is the scalar in front.

  ⚠⚠ **AND THAT IS WHY THIS BLOCK, AND NOT ITS NEIGHBOURS.**  The census of top-level-scalar
  `ensures` found three; the other two (`ventCorrectAt`, `gidneyCompare`) sit on gadgets that reach
  `when c[…]`, so `comUnitary` is `none`, no driver can state an eigenvector equation, and
  `specTriple`'s density arm cancels a modulus-one scalar outright.  `maskedPhaseFlips`'s `if` is
  an ELABORATION-time `Circ.ite` over the classical table `Tbar`, so the gadget really is unitary
  and `specTriple_of_conjugation`'s VECTOR obligation genuinely pins the sign.

  ⚠ `Tbar` IS READ TWICE — by the CIRCUIT through the `ArrEnv` and by the SPEC through `Ctx.arrs`.
  `htb`/`harr` below are the statement that they are the same table; without them the row would be
  about a circuit driven by one mask and a claim about another.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings
import FormalRV.QParamSpec.Corpus.CZBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusAsc
open FormalRV.QParamSpec.CorpusCZ
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def geMPFReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "maskedPhaseFlips"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem geMPFReq_is_a_full_triple :
    (geMPFReq.assumes.isSome && geMPFReq.ensures.isSome) = true := rfl

/-! ## §1 THE ARTIFACT, AS PARSED -/

def mpfBandL : Band :=
  .range .q (.var "ppLow") ((SExpr.var "ppLow").add ((SExpr.lit 2).pow (.var "kL")))

def mpfBandH : Band :=
  .range .q (.var "ppHigh") ((SExpr.var "ppHigh").add ((SExpr.lit 2).pow (.var "kH")))

def mpfPre : Writer := .tensor (.ketE (.var "u") mpfBandL) (.ketE (.var "v") mpfBandH)

/-- the exponent, transcribed term-for-term from the block. -/
def mpfExpE : SExpr :=
  .sum "mL" ((SExpr.lit 2).pow (.var "kL"))
    (.sum "mH" ((SExpr.lit 2).pow (.var "kH"))
      (((SExpr.app "bit" [SExpr.idx "Tbar" ((SExpr.var "tOff").add (.var "mL")), .var "mH"]).mul
        (SExpr.app "bit" [.var "u", .var "mL"])).mul
        (SExpr.app "bit" [.var "v", .var "mH"])))

def mpfSign : SExpr := (SExpr.neg (.lit 1)).pow mpfExpE

theorem mpf_binders : geMPFReq.binders
    = [("u", some ((SExpr.lit 2).pow ((SExpr.lit 2).pow (.var "kL")))),
       ("v", some ((SExpr.lit 2).pow ((SExpr.lit 2).pow (.var "kH"))))] := rfl

theorem mpf_assumes : geMPFReq.assumes = some { ket := .w mpfPre } := rfl

theorem mpf_ensures : geMPFReq.ensures = some { ket := .smul mpfSign (.w mpfPre) } := rfl

/-! ## §2 THE LOWERING

★ The `.prog`'s two `for`s ARE the two `CorpusAsc.ascCom` levels of `CorpusCZ.czGridCom`; the mask
is the elaboration-time `GPred`, so the absent cells are `Com.cskip` and nothing is controlled. -/

/-- the compile-time predicate, verbatim. -/
def mpfPredG : GPred :=
  GPred.testBit (GExpr.idx "Tbar" (GExpr.add (GExpr.var "tOff") (GExpr.var "mL")))
    (GExpr.var "mH")

/-- the `CZ` the true branch writes, verbatim. -/
def mpfBodyG : Circ :=
  Circ.ctrl (GExpr.add (GExpr.var "ppLow") (GExpr.var "mL"))
    (Circ.Rz (GExpr.add (GExpr.var "ppHigh") (GExpr.var "mH")) (GExpr.lit 0))

noncomputable def mpfCom (dim : Nat) (msk : Nat → Nat → Bool) (ppLow ppHigh nL nH : Nat) :
    BaseCom dim :=
  czGridCom dim msk (fun i => ppLow + i) (fun j => ppHigh + j) nL nH

set_option maxHeartbeats 2000000 in
/-- ★★★★★ **THE `.prog` LOWERS TO THE MASKED GRID.**  ⚠ `F + 6`, and each level is measured:
`call`, the gadget body's outer `for`, the inner `for`, the `ite`, the `ctrl`, and finally the
`Rz` leaf — six constructors, six fuels. -/
theorem maskedPhaseFlips_lower (dim F kL kH ppLow ppHigh tOff : Nat)
    (aenv : ArrEnv) (env : VarEnv) (tb : Nat → Nat)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb)) :
    (elabAt geGadgets aenv (F + 6)
        (("kL", kL) :: ("kH", kH) :: ("ppLow", ppLow) :: ("ppHigh", ppHigh) :: ("tOff", tOff)
          :: env)
        (Circ.call "maskedPhaseFlips" [] MapExpr.idM)).toBaseCom aenv dim
        (("kL", kL) :: ("kH", kH) :: ("ppLow", ppLow) :: ("ppHigh", ppHigh) :: ("tOff", tOff)
          :: env) 0
      = some (mpfCom dim (fun i j => Nat.testBit (tb (tOff + i)) j) ppLow ppHigh
          (2 ^ kL) (2 ^ kH)) := by
  set envP : VarEnv :=
    ("kL", kL) :: ("kH", kH) :: ("ppLow", ppLow) :: ("ppHigh", ppHigh) :: ("tOff", tOff) :: env
    with henvP
  have h : elabAt geGadgets aenv (F + 6) envP (Circ.call "maskedPhaseFlips" [] MapExpr.idM)
      = FormalRV.QParam.unrollAsc (fun i =>
          FormalRV.QParam.unrollAsc (fun j =>
            if GPred.eval (("mH", 0 + j) :: ("mL", 0 + i) :: envP) aenv mpfPredG
            then elabAt geGadgets aenv (F + 2)
                  (("mH", 0 + j) :: ("mL", 0 + i) :: envP) mpfBodyG
            else Circ.skip)
            (2 ^ kH - 0))
          (2 ^ kL - 0) := rfl
  rw [h, Nat.sub_zero, Nat.sub_zero, mpfCom, czGridCom]
  refine toBaseCom_unrollAsc_asc aenv envP 0 _ _ (fun i => ?_) _
  rw [czRowCom]
  refine toBaseCom_unrollAsc_asc aenv envP 0 _ _ (fun j => ?_) _
  have hp : GPred.eval (("mH", 0 + j) :: ("mL", 0 + i) :: envP) aenv mpfPredG
      = Nat.testBit (tb (tOff + i)) j := by
    show Nat.testBit
      (match aenv.find? (fun p => p.1 == "Tbar") with
       | some p => p.2 (tOff + (0 + i))
       | none => 0) (0 + j) = _
    rw [htb, Nat.zero_add, Nat.zero_add]
  rw [hp]
  have hcell : elabAt geGadgets aenv (F + 2) (("mH", 0 + j) :: ("mL", 0 + i) :: envP) mpfBodyG
      = Circ.ctrl (GExpr.lit (ppLow + i)) (Circ.Rz (GExpr.lit (ppHigh + j)) (GExpr.lit 0)) := by
    show Circ.ctrl (GExpr.lit (ppLow + (0 + i)))
        (Circ.Rz (GExpr.lit (ppHigh + (0 + j))) (GExpr.lit 0)) = _
    rw [Nat.zero_add, Nat.zero_add]
  rw [hcell]
  exact toBaseCom_czCell dim _ (ppLow + i) (ppHigh + j) aenv envP

/-! ## §3 THE ENCODED INPUT

★ Two contiguous bands, and the ONLY thing the row needs of them is what each wire holds.  `hsep`
is the block's own `ppLow + 2^kL ≤ ppHigh`; without it the high band's write would sit on top of
the low band's and `mpfEnc_low` would be false. -/

def mpfEnc (ppLow ppHigh kL kH u v : Nat) : BasisFn :=
  writeBits (strideWires ppHigh 1 (2 ^ kH)) v
    (writeBits (strideWires ppLow 1 (2 ^ kL)) u (fun _ => false))

theorem mpfEnc_low (ppLow ppHigh kL kH u v i : Nat)
    (hsep : ppLow + 2 ^ kL ≤ ppHigh) (hi : i < 2 ^ kL) :
    mpfEnc ppLow ppHigh kL kH u v (ppLow + i) = Nat.testBit u i := by
  rw [mpfEnc,
    writeBits_stride_off ppHigh 1 v (2 ^ kH) _ (ppLow + i) (fun k _ => by omega),
    show ppLow + i = ppLow + 1 * i from by omega,
    writeBits_stride_at ppLow 1 u (by omega) (2 ^ kL) _ i hi]

theorem mpfEnc_high (ppLow ppHigh kL kH u v j : Nat) (hj : j < 2 ^ kH) :
    mpfEnc ppLow ppHigh kL kH u v (ppHigh + j) = Nat.testBit v j := by
  rw [mpfEnc, show ppHigh + j = ppHigh + 1 * j from by omega,
    writeBits_stride_at ppHigh 1 v (by omega) (2 ^ kH) _ j hj]

/-- ★ ONE CELL OF THE EXPONENT.  The circuit contributes a minus sign exactly when all three bits
    are set; the `.prog` writes that as a PRODUCT of three `bit`s.  Same number, and this is the
    line that says so. -/
theorem mpf_cell_count (T u v i j : Nat) :
    (if Nat.testBit T j && Nat.testBit u i && Nat.testBit v j then 1 else 0)
      = bitN T j * bitN u i * bitN v j := by
  simp only [bitN]
  cases Nat.testBit T j <;> cases Nat.testBit u i <;> cases Nat.testBit v j <;> rfl

/-! ## §4 THE EXPONENT, AS THE ARTIFACT WRITES IT

⚠ `harr` is the clause that makes this about `Tbar` AND NOT ABOUT AN EMPTY TABLE: `Ctx.lookupArr`
returns the constant `0` family for a name it does not carry, so without it every `bit(Tbar[..])`
would evaluate to `0` and the exponent would be `0` — green, and about nothing. -/

theorem mpf_exp_value (F : Nat) (cc : Ctx) (kL kH tOff u v : Nat) (tb : Nat → Nat)
    (harr : ∀ j, cc.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hKL : cc.lookupVar "kL" = (kL : ℂ)) (hKH : cc.lookupVar "kH" = (kH : ℂ))
    (hTO : cc.lookupVar "tOff" = (tOff : ℂ))
    (hU : cc.lookupVar "u" = (u : ℂ)) (hV : cc.lookupVar "v" = (v : ℂ)) :
    SExpr.evalF geDefs (F + 1) cc mpfExpE
      = ((∑ i ∈ Finset.range (2 ^ kL), ∑ j ∈ Finset.range (2 ^ kH),
            bitN (tb (tOff + i)) j * bitN u i * bitN v j : Nat) : ℂ) := by
  have hbdO : SExpr.evalF geDefs (F + 1) cc ((SExpr.lit 2).pow (.var "kL"))
      = ((2 ^ kL : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hKL)
  refine Eq.trans (valN_sum geDefs (F + 1) cc "mL" _ _ (2 ^ kL)
    (fun i => ∑ j ∈ Finset.range (2 ^ kH), bitN (tb (tOff + i)) j * bitN u i * bitN v j)
    hbdO (fun i _ => ?_)) ?_
  · -- the INNER Σ, at the outer binder's value
    have hbdI : SExpr.evalF geDefs (F + 1) (cc.withVar "mL" ((i : Nat) : ℂ))
        ((SExpr.lit 2).pow (.var "kH")) = ((2 ^ kH : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _)
        (valN_var _ _ _ _ _ (by rw [← hKH]; rfl))
    refine Eq.trans (valN_sum geDefs (F + 1) _ "mH" _ _ (2 ^ kH)
      (fun j => bitN (tb (tOff + i)) j * bitN u i * bitN v j) hbdI (fun j _ => ?_)) ?_
    · -- the BODY: three `bit`s, multiplied
      have hmL : ((cc.withVar "mL" ((i : Nat) : ℂ)).withVar "mH" ((j : Nat) : ℂ)).lookupVar "mL"
          = ((i : Nat) : ℂ) := rfl
      have hmH : ((cc.withVar "mL" ((i : Nat) : ℂ)).withVar "mH" ((j : Nat) : ℂ)).lookupVar "mH"
          = ((j : Nat) : ℂ) := rfl
      have hT : SExpr.evalF geDefs F
            ((cc.withVar "mL" ((i : Nat) : ℂ)).withVar "mH" ((j : Nat) : ℂ))
            (SExpr.idx "Tbar" ((SExpr.var "tOff").add (.var "mL")))
          = ((tb (tOff + i) : Nat) : ℂ) := by
        rw [evalF_idx_any, valN_toN (valN_add geDefs F _ _ _ tOff i
          (valN_var _ _ _ _ _ (by rw [← hTO]; rfl))
          (valN_var _ _ _ _ _ hmL))]
        exact harr (tOff + i)
      exact valN_mul geDefs (F + 1) _ _ _ _ _
        (valN_mul geDefs (F + 1) _ _ _ _ _
          (bit_value_gen geDefs ge_bit_lookup F _ _ _ (tb (tOff + i)) j hT
            (valN_var _ _ _ _ _ hmH))
          (bit_value_gen geDefs ge_bit_lookup F _ _ _ u i
            (valN_var _ _ _ _ _ (by rw [← hU]; rfl))
            (valN_var _ _ _ _ _ hmL)))
        (bit_value_gen geDefs ge_bit_lookup F _ _ _ v j
          (valN_var _ _ _ _ _ (by rw [← hV]; rfl))
          (valN_var _ _ _ _ _ hmH))
    · rw [foldl_range_add_eq_sum]
  · rw [foldl_range_add_eq_sum]

/-! ## §5 THE ROW -/

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **`60_GE2021`'s `maskedPhaseFlips` MEETS ITS SPEC** — and the content is the SIGN.

⚠ `hsep`/`hdim` ARE THE BLOCK'S OWN `requires` (`ppLow + 2^kL ≤ ppHigh`, `ppHigh + 2^kH ≤ dim`).
`0 < kL` / `0 < kH` are NOT needed and are deliberately not assumed: the identity is true at every
width, and assuming a clause a proof does not use is how a row drifts from its artifact. -/
theorem maskedPhaseFlips_correct (F : Nat) (c : Ctx) (dim kL kH ppLow ppHigh tOff : Nat)
    (tb : Nat → Nat)
    (hsep : ppLow + 2 ^ kL ≤ ppHigh) (hdim : ppHigh + 2 ^ kH ≤ dim)
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hKL : c.lookupVar "kL" = (kL : ℂ)) (hKH : c.lookupVar "kH" = (kH : ℂ))
    (hPL : c.lookupVar "ppLow" = (ppLow : ℂ)) (hPH : c.lookupVar "ppHigh" = (ppHigh : ℂ))
    (hTO : c.lookupVar "tOff" = (tOff : ℂ)) :
    specTriple geMPFReq geDefs (F + 1) c dim
      (mpfCom dim (fun i j => Nat.testBit (tb (tOff + i)) j) ppLow ppHigh (2 ^ kL) (2 ^ kH)) := by
  refine specTriple_of_conjugation geMPFReq geDefs (F + 1) c dim _
    (czGridMat dim (fun i j => Nat.testBit (tb (tOff + i)) j)
      (fun i => ppLow + i) (fun j => ppHigh + j) (2 ^ kL) (2 ^ kH))
    (c_eval_czGridCom dim _ _ _ _ _) (.w mpfPre) (.smul mpfSign (.w mpfPre))
    mpf_assumes mpf_ensures rfl ?_
  rw [mpf_binders]
  intro ju _ jv _
  set cx : Ctx := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcx
  -- ⚠ `underBinders … [] cx k` IS `k cx` definitionally but NOT syntactically, so no `rw`
  --   reaches inside it until a `show` has unfolded the empty-binder arm.
  show czGridMat dim (fun i j => Nat.testBit (tb (tOff + i)) j)
        (fun i => ppLow + i) (fun j => ppHigh + j) (2 ^ kL) (2 ^ kH)
        * Ket.toVec geDefs (F + 1) cx dim (.w mpfPre)
      = Ket.toVec geDefs (F + 1) cx dim (.smul mpfSign (.w mpfPre))
  -- ⚠ `omega` treats `2 ^ k` as an opaque atom and does NOT know it is positive; without these
  --   two lines the wire-fit bounds below are genuinely out of its reach.
  have hposL : (0 : Nat) < 2 ^ kL := Nat.two_pow_pos kL
  have hposH : (0 : Nat) < 2 ^ kH := Nat.two_pow_pos kH
  have hlo : ∀ i, i < 2 ^ kL → ppLow + i < dim := fun i hi => by omega
  have hhiw : ∀ j, j < 2 ^ kH → ppHigh + j < dim := fun j hj => by omega
  have hnee : ∀ i, i < 2 ^ kL → ∀ j, j < 2 ^ kH → ppLow + i ≠ ppHigh + j :=
    fun i hi j hj => by omega
  -- ★ every parameter still reads through the two new binders: `withVar` PREPENDS.
  have hKLx : cx.lookupVar "kL" = (kL : ℂ) := by rw [hcx, ← hKL]; rfl
  have hKHx : cx.lookupVar "kH" = (kH : ℂ) := by rw [hcx, ← hKH]; rfl
  have hPLx : cx.lookupVar "ppLow" = (ppLow : ℂ) := by
    rw [hcx, ← hPL]; rfl
  have hPHx : cx.lookupVar "ppHigh" = (ppHigh : ℂ) := by
    rw [hcx, ← hPH]; rfl
  have hTOx : cx.lookupVar "tOff" = (tOff : ℂ) := by
    rw [hcx, ← hTO]; rfl
  have harrx : ∀ j, cx.lookupArr "Tbar" j = ((tb j : Nat) : ℂ) := by
    intro j; rw [hcx]; exact harr j
  have hUx : cx.lookupVar "u" = ((ju : Nat) : ℂ) := by
    rw [hcx]; rfl
  have hVx : cx.lookupVar "v" = ((jv : Nat) : ℂ) := by
    rw [hcx]; rfl
  -- ★ the two bands
  have hLw : Band.wires geDefs (F + 1) cx mpfBandL = strideWires ppLow 1 (2 ^ kL) := by
    rw [mpfBandL, wires_range_q geDefs (F + 1) cx _ _ ppLow (ppLow + 2 ^ kL)
      (valN_var _ _ _ _ _ hPLx)
      (valN_add _ _ _ _ _ ppLow (2 ^ kL) (valN_var _ _ _ _ _ hPLx)
        (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hKLx)))]
    congr 1; omega
  have hHw : Band.wires geDefs (F + 1) cx mpfBandH = strideWires ppHigh 1 (2 ^ kH) := by
    rw [mpfBandH, wires_range_q geDefs (F + 1) cx _ _ ppHigh (ppHigh + 2 ^ kH)
      (valN_var _ _ _ _ _ hPHx)
      (valN_add _ _ _ _ _ ppHigh (2 ^ kH) (valN_var _ _ _ _ _ hPHx)
        (valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hKHx)))]
    congr 1; omega
  have hpre : Ket.toVec geDefs (F + 1) cx dim (.w mpfPre)
      = f_to_vec dim (mpfEnc ppLow ppHigh kL kH ju jv) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf, mpfPre, hLw, hHw, mpfEnc,
      valN_toN (valN_var geDefs (F + 1) cx "u" ju hUx),
      valN_toN (valN_var geDefs (F + 1) cx "v" jv hVx)]
  rw [toVec_smul, hpre, mpfSign,
    valN_pow_neg_one geDefs (F + 1) cx mpfExpE _
      (mpf_exp_value F cx kL kH tOff ju jv tb harrx hKLx hKHx hTOx hUx hVx),
    czGridMat_on_basis dim _ _ _ (2 ^ kL) (2 ^ kH) hlo hhiw hnee _]
  -- ★ the two exponents are the same natural number, cell by cell
  congr 2
  refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
  rw [Finset.mem_range] at hi hj
  rw [mpfEnc_low ppLow ppHigh kL kH ju jv i hsep hi, mpfEnc_high ppLow ppHigh kL kH ju jv j hj]
  exact mpf_cell_count (tb (tOff + i)) ju jv i j

/-! ## §6 ⚠ THE ANTI-VACUITY WITNESSES -/

/-- the probe table: row `0` is `3 = 11₂`, every other row empty.  ★ Chosen so that SOME `(u, v)`
    gives an ODD exponent — see `mpf_witness_sign_is_negative`. -/
def mpfTbl : Nat → Nat := fun j => if j = 0 then 3 else 0

/-- the witness context.  ⚠ BOTH `requires` BOUNDS ARE TIGHT: `ppLow + 2^kL = 2 = ppHigh` and
    `ppHigh + 2^kH = 4 = dim`, so neither is met with room to spare. -/
noncomputable def mpfCtx : Ctx :=
  { vars := [("kL", ((1 : Nat) : ℂ)), ("kH", ((1 : Nat) : ℂ)), ("ppLow", ((0 : Nat) : ℂ)),
             ("ppHigh", ((2 : Nat) : ℂ)), ("tOff", ((0 : Nat) : ℂ)), ("dim", ((4 : Nat) : ℂ))],
    arrs := [("Tbar", fun j => ((mpfTbl j : Nat) : ℂ))] }

/-- ⚠⚠ **THE ROW IS INHABITED, AND ITS LOWERING IS THE ONE THE `.prog` PRODUCES.**  The circuit
    here is not written by hand: it is `elabAt` applied to the parsed call, and the same `C` is the
    one `specTriple` is proved about. -/
theorem maskedPhaseFlips_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 4,
      (elabAt geGadgets [("Tbar", mpfTbl)] (0 + 6)
            [("kL", 1), ("kH", 1), ("ppLow", 0), ("ppHigh", 2), ("tOff", 0)]
            (Circ.call "maskedPhaseFlips" [] MapExpr.idM)).toBaseCom
          [("Tbar", mpfTbl)] 4
          [("kL", 1), ("kH", 1), ("ppLow", 0), ("ppHigh", 2), ("tOff", 0)] 0 = some C
      ∧ specTriple geMPFReq geDefs (F + 1) mpfCtx 4 C := by
  refine ⟨_, maskedPhaseFlips_lower 4 0 1 1 0 2 0 [("Tbar", mpfTbl)] [] mpfTbl rfl, ?_⟩
  exact maskedPhaseFlips_correct F mpfCtx 4 1 1 0 2 0 mpfTbl (by norm_num) (by norm_num)
    (fun _ => rfl) rfl rfl rfl rfl rfl

/-- ⚠⚠⚠ **AND THE WITNESS'S SIGN IS REALLY `-1`.**  A row about a `(-1)^…` whose exponent happened
    to be EVEN at every reachable input would be satisfied by the identity channel and would say
    nothing.  At `u = v = 1` the exponent is `1`. -/
theorem mpf_witness_sign_is_negative :
    (-1 : ℂ) ^ (∑ i ∈ Finset.range (2 ^ 1), ∑ j ∈ Finset.range (2 ^ 1),
        bitN (mpfTbl (0 + i)) j * bitN 1 i * bitN 1 j) = -1 := by
  rw [show (∑ i ∈ Finset.range (2 ^ 1), ∑ j ∈ Finset.range (2 ^ 1),
      bitN (mpfTbl (0 + i)) j * bitN 1 i * bitN 1 j) = 1 from by decide]
  norm_num

end FormalRV.Audit.GidneyEkera2021.SemanticProof

-- reparse-2026-08-29
