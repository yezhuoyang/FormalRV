/-
  FormalRV.Audit.CainXu2026.Semantic.QclaRunway — the RUNWAY loops.

      gadget qclaRunwayAdd[…](bits, gSep, pieceLen, lg, qbase, ancBase):
        for 0 ≤ p < (bits + gSep - 1)//gSep:
          qclaPieceAdd(pieceLen, lg, qbase + p*(2*pieceLen + 1), ancBase + p*(2*pieceLen + 1))

  ⚠⚠ THE SPEC BINDS **ONE** PIECE INDEX WHILE THE CIRCUIT RUNS **ALL** PIECES.  That is the whole
  difficulty of these two rows, and the obvious route — a frame lemma saying "trip `q` writes only
  block `q`" — is much more work than needed.

  ⭐ THE SHORTCUT: the writer names ONE piece's bands and `basisOf` pads every wire it does not
  name with `|0⟩`, so every OTHER trip runs on a block that is entirely ZERO — where the adder
  computes `(0 + 0) mod 2ⁿ = 0` and writes back what was already there.  The other trips are
  literally the IDENTITY on this input (`inPlaceGate_id_on_zero`), and `ascGate_only_trip` turns
  that into "the loop IS its `p`-th trip".

  ⚠ `omega` CANNOT DO THE BLOCK ARITHMETIC.  Cross-piece disjointness is `p*W + a ≠ q*W + b`,
  which multiplies two variables; §1 stages it through `Nat.mul_le_mul_right` instead.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.QclaPiece
import FormalRV.Audit.CainXu2026.Resource.Loops

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusCarryTree
open FormalRV.QParamSpec.CorpusCcxLevel
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix FormalRV.BQAlgo

/-! ## §1 BLOCK ARITHMETIC — the two facts `omega` cannot reach

⚠ Both multiply two variables, which `omega` refuses; both come straight from
`Nat.mul_le_mul_right` once the successor is exposed. -/

/-- ★ distinct blocks of width `W` do not overlap. -/
theorem block_disjoint (W p q a b : Nat) (ha : a < W) (hb : b < W) (hpq : p ≠ q) :
    p * W + a ≠ q * W + b := by
  rcases Nat.lt_or_ge p q with h | h
  · have h1 : (p + 1) * W ≤ q * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.succ_mul] at h1
    omega
  · have hq : q < p := by omega
    have h1 : (q + 1) * W ≤ p * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.succ_mul] at h1
    omega

/-- ★ …and block `p` of `cnt` fits inside `cnt` blocks. -/
theorem block_fits (W p a cnt : Nat) (hp : p < cnt) (ha : a < W) : p * W + a < cnt * W := by
  have h1 : (p + 1) * W ≤ cnt * W := Nat.mul_le_mul_right W (by omega)
  rw [Nat.succ_mul] at h1
  omega


/-- ★★ **THE TWO LANES' `cxDefs` ARE THE SAME TABLE.**  `Semantic/Bindings` and `ProgramProof`
each run `qparmspec_defs` on the SAME artifact, so the two constants are `rfl`-equal — which is
what lets this row reuse the resource lane's `pieceCount_value_at` instead of re-deriving the
`pieceCount`/`ceilDiv` chain.  ⚠ `rw` CANNOT see through it (different constants); `exact` can
(defeq), which is why the wrapper below is a term and not a rewrite. -/
theorem cxDefs_eq_programProof :
    cxDefs = FormalRV.Audit.CainXu2026.ProgramProof.cxDefs := rfl

/-- ★ `pieceCount(b, sep)` IS `⌈b/sep⌉`, in the SEMANTIC lane's table. -/
theorem cx_pieceCount_value (F : Nat) (c : Ctx) (A B : SExpr) (bv sv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((bv : Nat) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 1) c B = ((sv : Nat) : ℂ))
    (hbs : 1 ≤ bv + sv) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "pieceCount" [A, B])
      = (((bv + sv - 1) / sv : Nat) : ℂ) :=
  FormalRV.Audit.CainXu2026.ResourceProof.pieceCount_value_at F c A B bv sv hA hB hbs

/-! ## §2 `qclaRunwayAdd` — THE LOOP, AS A GATE -/

abbrev rwW (L : Nat) : Nat := 2 * L + 1

abbrev rwCount (bits gSep : Nat) : Nat := (bits + gSep - 1) / gSep

noncomputable def runwayCell (L lg qbase ancBase p : Nat) : Gate :=
  inPlaceGate L lg (qbase + p * rwW L + 2) (qbase + p * rwW L + 1) 2
    (ancBase + p * rwW L) (ancBase + p * rwW L + L + 1)

noncomputable def runwayGate (bits gSep L lg qbase ancBase : Nat) : Gate :=
  ascGate (runwayCell L lg qbase ancBase) (rwCount bits gSep)

set_option maxHeartbeats 4000000 in
theorem qclaRunwayAdd_lower (dim bits gSep L lg qbase ancBase F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 25) env
        (Circ.call "qclaRunwayAdd"
          [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit lg, GExpr.lit qbase,
           GExpr.lit ancBase]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (runwayGate bits gSep L lg qbase ancBase)) := by
  have hel : elabAt cxGadgets [] (F + 25) env
      (Circ.call "qclaRunwayAdd"
        [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit lg, GExpr.lit qbase,
         GExpr.lit ancBase]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun p =>
          elabAt cxGadgets [] (F + 23)
            (("p", 0 + p) :: ("bits", bits) :: ("gSep", gSep) :: ("pieceLen", L)
              :: ("lg", lg) :: ("qbase", qbase) :: ("ancBase", ancBase) :: env)
            (Circ.call "qclaPieceAdd"
              [GExpr.lit L, GExpr.lit lg,
               GExpr.lit (qbase + (0 + p) * (2 * L + 1)),
               GExpr.lit (ancBase + (0 + p) * (2 * L + 1))]
              (MapExpr.gen (GExpr.var "#i"))))
          ((bits + gSep - 1) / gSep - 0) := rfl
  rw [hel, Nat.sub_zero, runwayGate]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (runwayCell L lg qbase ancBase) (fun p => ?_)
    (rwCount bits gSep)
  rw [show (0 : Nat) + p = p from by omega]
  exact qclaPieceAdd_lower dim L lg (qbase + p * (2 * L + 1)) (ancBase + p * (2 * L + 1))
    F _ venv


/-! ## §3 **THE `qclaRunwayAdd` ROW** -/

abbrev rwPB : SExpr :=
  (SExpr.var "qbase").add ((SExpr.var "p").mul
    (((SExpr.lit 2).mul (.var "pieceLen")).add (.lit 1)))

abbrev rwAB : SExpr :=
  (SExpr.var "ancBase").add ((SExpr.var "p").mul
    (((SExpr.lit 2).mul (.var "pieceLen")).add (.lit 1)))

def rwXBand : Band :=
  .strided .q (rwPB.add (.lit 1))
    ((rwPB.add ((SExpr.lit 2).mul (.var "pieceLen"))).add (.lit 1)) (.lit 2)

def rwYBand : Band :=
  .strided .q (rwPB.add (.lit 2))
    ((rwPB.add ((SExpr.lit 2).mul (.var "pieceLen"))).add (.lit 2)) (.lit 2)

def rwAncBand : Band :=
  .range .q rwAB ((rwAB.add ((SExpr.lit 2).mul (.var "pieceLen"))).add (.lit 1))

def rwPre : Writer :=
  .tensor (.tensor (.ketE (.var "x") rwXBand) (.ketE (.var "y") rwYBand))
    (.ketConst false rwAncBand)

def rwPost : Writer :=
  .tensor (.tensor
      (.ketE (SExpr.mod ((SExpr.var "x").add (.var "y"))
        ((SExpr.lit 2).pow (.var "pieceLen"))) rwXBand)
      (.ketE (.var "y") rwYBand))
    (.ketConst false rwAncBand)

qparmspec_def cxRunwayAddReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaRunwayAdd"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxRunwayAddReq_is_a_full_triple :
    (cxRunwayAddReq.assumes.isSome && cxRunwayAddReq.ensures.isSome) = true := rfl

theorem rw_assumes : cxRunwayAddReq.assumes = some { ket := .w rwPre } := rfl

theorem rw_ensures : cxRunwayAddReq.ensures = some { ket := .w rwPost } := rfl

theorem rw_binders : cxRunwayAddReq.binders
    = [("p", some (SExpr.app "pieceCount" [.var "bits", .var "gSep"])),
       ("x", some ((SExpr.lit 2).pow (.var "pieceLen"))),
       ("y", some ((SExpr.lit 2).pow (.var "pieceLen")))] := rfl


set_option maxHeartbeats 32000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `qclaRunwayAdd` MEETS ITS SPEC.**

⚠⚠ THE SPEC BINDS ONE PIECE WHILE THE CIRCUIT RUNS ALL OF THEM, and the proof never needs a frame
lemma: the writer names one piece, `basisOf` pads the rest with `|0⟩`, and the adder is the
IDENTITY on an all-zero block.  `ascGate_only_trip` then says the loop IS its `p`-th trip. -/
theorem qclaRunwayAdd_correct (F : Nat) (c : Ctx) (dim bits gSep L lg qbase ancBase : Nat)
    (hbits : 0 < bits) (hsep : 0 < gSep) (h2L : 2 < L) (hlo : 2 ^ lg ≤ L) (hhi : L < 2 * 2 ^ lg)
    (hreg : qbase + rwCount bits gSep * rwW L ≤ ancBase)
    (hdim : ancBase + rwCount bits gSep * rwW L ≤ dim)
    (hn : c.lookupVar "pieceLen" = ((L : Nat) : ℂ))
    (hb : c.lookupVar "bits" = ((bits : Nat) : ℂ))
    (hg : c.lookupVar "gSep" = ((gSep : Nat) : ℂ))
    (hqb : c.lookupVar "qbase" = ((qbase : Nat) : ℂ))
    (hab : c.lookupVar "ancBase" = ((ancBase : Nat) : ℂ)) :
    specTriple cxRunwayAddReq cxDefs (F + 2) c dim
      (gateCom dim (runwayGate bits gSep L lg qbase ancBase)) := by
  have hWval : rwW L = 2 * L + 1 := rfl
  have hcnt1 : 1 ≤ rwCount bits gSep := (Nat.one_le_div_iff hsep).mpr (by omega)
  have hWc1 : rwW L ≤ rwCount bits gSep * rwW L := Nat.le_mul_of_pos_left _ (by omega)
  have hWpos : 0 < rwW L := by omega
  have hWc : ∀ k, k < rwCount bits gSep → rwW L ≤ rwCount bits gSep * rwW L := by
    intro k hk; exact Nat.le_mul_of_pos_left _ (by omega)
  -- ★ within ANY piece the four bands are separated: `qbase + 2L < ancBase` because ONE block
  --   already fits inside `cnt` of them.
  have hqab : ∀ q i, i < L → ∀ j, j < L →
      qbase + q * rwW L + 2 + 2 * i ≠ qbase + q * rwW L + 1 + 2 * j := by
    intro q i _ j _; omega
  have hqaz : ∀ q, q < rwCount bits gSep → ∀ i, i < L → ∀ j, j ≤ L →
      qbase + q * rwW L + 2 + 2 * i ≠ ancBase + q * rwW L + j := by
    intro q hq i _ j _; have := hWc q hq; omega
  have hqbz : ∀ q, q < rwCount bits gSep → ∀ i, i < L → ∀ j, j ≤ L →
      qbase + q * rwW L + 1 + 2 * i ≠ ancBase + q * rwW L + j := by
    intro q hq i _ j _; have := hWc q hq; omega
  have hqax : ∀ q, q < rwCount bits gSep → ∀ i, i < L → ∀ y, y < L →
      qbase + q * rwW L + 2 + 2 * i ≠ ancBase + q * rwW L + L + 1 + y := by
    intro q hq i _ y _; have := hWc q hq; omega
  have hqbx : ∀ q, q < rwCount bits gSep → ∀ i, i < L → ∀ y, y < L →
      qbase + q * rwW L + 1 + 2 * i ≠ ancBase + q * rwW L + L + 1 + y := by
    intro q hq i _ y _; have := hWc q hq; omega
  have hqzx : ∀ q, ∀ y, y < L → ∀ j, j ≤ L →
      ancBase + q * rwW L + L + 1 + y ≠ ancBase + q * rwW L + j := by
    intro q y _ j _; omega
  have hcellwt : ∀ q, q < rwCount bits gSep →
      Gate.WellTyped dim (runwayCell L lg qbase ancBase q) := by
    intro q hq
    have h1 := hWc q hq
    have h2 := block_fits (rwW L) q (rwW L - 1) (rwCount bits gSep) hq (by omega)
    exact inPlaceGate_wellTyped dim L lg (qbase + q * rwW L + 2) (qbase + q * rwW L + 1) 2
      (ancBase + q * rwW L) (ancBase + q * rwW L + L + 1) (by omega) h2L hlo hhi
      (by omega) (by omega)
      (by omega) (by omega)
      (hqab q) (hqaz q hq) (hqbz q hq) (hqbx q hq) (hqzx q)
  have hwt : Gate.WellTyped dim (runwayGate bits gSep L lg qbase ancBase) :=
    ascGate_wellTyped (runwayCell L lg qbase ancBase) (by omega) _ hcellwt
  refine specTriple_of_basis_relabel cxRunwayAddReq cxDefs (F + 2) c dim _ rwPre rwPost
    (fun c' => Gate.applyNat (runwayGate bits gSep L lg qbase ancBase)
      (basisOf cxDefs (F + 2) c' rwPre (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [rw_binders]
  intro jp hjp jx hjx jy hjy
  set cc : Ctx :=
    ((c.withVar "p" ((jp : Nat) : ℂ)).withVar "x" ((jx : Nat) : ℂ)).withVar "y"
      ((jy : Nat) : ℂ) with hcc
  have hLL : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "pieceLen") = ((L : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have hQB : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qbase") = ((qbase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqb]; rfl)
  have hABv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "ancBase") = ((ancBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hab]; rfl)
  have hPP : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "p") = ((jp : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hXX : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hYY : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "y") = ((jy : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hp : jp < rwCount bits gSep := by
    rw [valN_toN (cx_pieceCount_value F c _ _ bits gSep
      (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hg) (by omega))] at hjp
    exact hjp
  have hx2 : jx < 2 ^ L := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 L (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjx
    exact hjx
  have hy2 : jy < 2 ^ L := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 L (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjy
    exact hjy
  -- ★ the block width and the two block bases, as VALUES — every band expression is built
  --   from these three, so factoring them keeps each `wires_*` call to one line.
  have h2LL : ∀ f, SExpr.evalF cxDefs f cc ((SExpr.lit 2).mul (.var "pieceLen"))
      = ((2 * L : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 2 L (valN_lit _ _ _ _) (hLL f)
  have hWv : ∀ f, SExpr.evalF cxDefs f cc
      (((SExpr.lit 2).mul (.var "pieceLen")).add (.lit 1)) = ((rwW L : Nat) : ℂ) := by
    intro f; rw [rwW]; exact valN_add _ _ _ _ _ (2 * L) 1 (h2LL f) (valN_lit _ _ _ _)
  have hPB : ∀ f, SExpr.evalF cxDefs f cc rwPB = ((qbase + jp * rwW L : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ qbase (jp * rwW L) (hQB f)
      (valN_mul _ _ _ _ _ jp (rwW L) (hPP f) (hWv f))
  have hAV : ∀ f, SExpr.evalF cxDefs f cc rwAB = ((ancBase + jp * rwW L : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ ancBase (jp * rwW L) (hABv f)
      (valN_mul _ _ _ _ _ jp (rwW L) (hPP f) (hWv f))
  have hwx : Band.wires cxDefs (F + 2) cc rwXBand
      = strideWires (qbase + jp * rwW L + 1) 2 L := by
    rw [rwXBand, wires_strided_q cxDefs (F + 2) cc _ _ _ (qbase + jp * rwW L + 1)
      (qbase + jp * rwW L + 2 * L + 1) 2
      (valN_add _ _ _ _ _ (qbase + jp * rwW L) 1 (hPB _) (valN_lit _ _ _ _))
      (valN_add _ _ _ _ _ (qbase + jp * rwW L + 2 * L) 1
        (valN_add _ _ _ _ _ (qbase + jp * rwW L) (2 * L) (hPB _) (h2LL _)) (valN_lit _ _ _ _))
      (valN_lit _ _ _ _) (by omega),
      show qbase + jp * rwW L + 2 * L + 1 - (qbase + jp * rwW L + 1) + 2 - 1 = 2 * L + 2 - 1
        from by omega, stride_cells L 2 (by omega)]
  have hwy : Band.wires cxDefs (F + 2) cc rwYBand
      = strideWires (qbase + jp * rwW L + 2) 2 L := by
    rw [rwYBand, wires_strided_q cxDefs (F + 2) cc _ _ _ (qbase + jp * rwW L + 2)
      (qbase + jp * rwW L + 2 * L + 2) 2
      (valN_add _ _ _ _ _ (qbase + jp * rwW L) 2 (hPB _) (valN_lit _ _ _ _))
      (valN_add _ _ _ _ _ (qbase + jp * rwW L + 2 * L) 2
        (valN_add _ _ _ _ _ (qbase + jp * rwW L) (2 * L) (hPB _) (h2LL _)) (valN_lit _ _ _ _))
      (valN_lit _ _ _ _) (by omega),
      show qbase + jp * rwW L + 2 * L + 2 - (qbase + jp * rwW L + 2) + 2 - 1 = 2 * L + 2 - 1
        from by omega, stride_cells L 2 (by omega)]
  have hwanc : Band.wires cxDefs (F + 2) cc rwAncBand
      = strideWires (ancBase + jp * rwW L) 1 (2 * L + 1) := by
    rw [rwAncBand, wires_range_q cxDefs (F + 2) cc _ _ (ancBase + jp * rwW L)
      (ancBase + jp * rwW L + 2 * L + 1) (hAV _)
      (valN_add _ _ _ _ _ (ancBase + jp * rwW L + 2 * L) 1
        (valN_add _ _ _ _ _ (ancBase + jp * rwW L) (2 * L) (hAV _) (h2LL _))
        (valN_lit _ _ _ _))]
    congr 1; omega
  have hSum : toN (SExpr.evalF cxDefs (F + 2) cc
      (SExpr.mod ((SExpr.var "x").add (.var "y")) ((SExpr.lit 2).pow (.var "pieceLen"))))
      = (jx + jy) % 2 ^ L :=
    valN_toN (valN_mod _ _ _ _ _ (jx + jy) (2 ^ L)
      (valN_add _ _ _ _ _ jx jy (hXX _) (hYY _))
      (valN_pow _ _ _ _ _ 2 L (valN_lit _ _ _ _) (hLL _)) (Nat.two_pow_pos L))
  set f : BasisFn := cmpEnc0 L (qbase + jp * rwW L + 2) (qbase + jp * rwW L + 1) 2
    (ancBase + jp * rwW L) (ancBase + jp * rwW L + L + 1) jy jx with hf
  have hpre : basisOf cxDefs (F + 2) cc rwPre (fun _ => false) = f := by
    simp only [basisOf, rwPre, hwx, hwy, hwanc, valN_toN (hXX _), valN_toN (hYY _)]
    exact pieceEnc_fold_eq L (qbase + jp * rwW L + 2) (qbase + jp * rwW L + 1) 2
      (ancBase + jp * rwW L) jy jx (by omega) (hqab jp) (hqaz jp hp) (hqbz jp hp)
      (hqax jp hp) (hqbx jp hp) (hqzx jp)
  -- ★★ EVERY OTHER TRIP IS THE IDENTITY: its block is entirely zero in `f`, and stays zero.
  have hother : ∀ (g : BasisFn) (q : Nat), q < rwCount bits gSep →
      (∀ i, i < L → g (qbase + q * rwW L + 2 + 2 * i) = false) →
      (∀ i, i < L → g (qbase + q * rwW L + 1 + 2 * i) = false) →
      (∀ j, j ≤ L → g (ancBase + q * rwW L + j) = false) →
      (∀ y, y < L → g (ancBase + q * rwW L + L + 1 + y) = false) →
      Gate.applyNat (runwayCell L lg qbase ancBase q) g = g := by
    intro g q hq h1 h2 h3 h4
    exact inPlaceGate_id_on_zero L lg (qbase + q * rwW L + 2) (qbase + q * rwW L + 1) 2
      (ancBase + q * rwW L) (ancBase + q * rwW L + L + 1) (by omega) h2L hlo hhi
      (hqab q) (hqaz q hq) (hqbz q hq) (hqax q hq) (hqbx q hq) (hqzx q) g h1 h2 h3 h4
  have hcross : ∀ q, q < rwCount bits gSep → q ≠ jp →
      (∀ i, i < L → ∀ j, j < L →
        qbase + q * rwW L + 2 + 2 * i ≠ qbase + jp * rwW L + 2 + 2 * j)
      ∧ (∀ i, i < L → ∀ j, j < L →
        qbase + q * rwW L + 2 + 2 * i ≠ qbase + jp * rwW L + 1 + 2 * j)
      ∧ (∀ i, i < L → ∀ j, j < L →
        qbase + q * rwW L + 1 + 2 * i ≠ qbase + jp * rwW L + 2 + 2 * j)
      ∧ (∀ i, i < L → ∀ j, j < L →
        qbase + q * rwW L + 1 + 2 * i ≠ qbase + jp * rwW L + 1 + 2 * j)
      ∧ (∀ i, i ≤ L → ∀ j, j ≤ L →
        ancBase + q * rwW L + i ≠ ancBase + jp * rwW L + j) := by
    intro q hq hne
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj
      have := block_disjoint (rwW L) q jp (2 + 2 * i) (2 + 2 * j) (by omega)
        (by omega) hne
      omega
    · intro i hi j hj
      have := block_disjoint (rwW L) q jp (2 + 2 * i) (1 + 2 * j) (by omega)
        (by omega) hne
      omega
    · intro i hi j hj
      have := block_disjoint (rwW L) q jp (1 + 2 * i) (2 + 2 * j) (by omega)
        (by omega) hne
      omega
    · intro i hi j hj
      have := block_disjoint (rwW L) q jp (1 + 2 * i) (1 + 2 * j) (by omega)
        (by omega) hne
      omega
    · intro i hi j hj
      have := block_disjoint (rwW L) q jp i j (by omega) (by omega) hne
      omega
  -- ★ a DATA wire of any in-range piece is below `ancBase`; an ANC wire is at or above it.
  have hdataanc : ∀ q, q < rwCount bits gSep → ∀ a, a < rwW L → ∀ j,
      qbase + q * rwW L + a ≠ ancBase + jp * rwW L + j := by
    intro q hq a ha j
    have h1 := block_fits (rwW L) q a (rwCount bits gSep) hq ha
    have h2 : 0 ≤ jp * rwW L := by omega
    omega
  have hancdata : ∀ q, ∀ j, ∀ a, a < rwW L →
      ancBase + q * rwW L + j ≠ qbase + jp * rwW L + a := by
    intro q j a ha
    have h1 := block_fits (rwW L) jp a (rwCount bits gSep) hp ha
    have h2 : 0 ≤ q * rwW L := by omega
    omega
  -- ★★ the four zero facts of piece `q`, for ANY state that is `false` off piece `jp`'s bands
  have hzero : ∀ (g : BasisFn),
      (∀ w, (∀ i, i < L → w ≠ qbase + jp * rwW L + 2 + 2 * i) →
            (∀ i, i < L → w ≠ qbase + jp * rwW L + 1 + 2 * i) →
            (∀ j, j ≤ L → w ≠ ancBase + jp * rwW L + j) →
            (∀ y, y < L → w ≠ ancBase + jp * rwW L + L + 1 + y) → g w = false) →
      ∀ q, q < rwCount bits gSep → q ≠ jp →
      Gate.applyNat (runwayCell L lg qbase ancBase q) g = g := by
    intro g hg q hq hne
    obtain ⟨c1, c2, c3, c4, c5⟩ := hcross q hq hne
    refine hother g q hq (fun i hi => hg _ ?_ ?_ ?_ ?_) (fun i hi => hg _ ?_ ?_ ?_ ?_)
      (fun j hj => hg _ ?_ ?_ ?_ ?_) (fun y hy => hg _ ?_ ?_ ?_ ?_)
    · exact fun k hk => c1 i hi k hk
    · exact fun k hk => c2 i hi k hk
    · exact fun k hk => by have := hdataanc q hq (2 + 2 * i) (by omega) k; omega
    · exact fun y hy => by
        have := hdataanc q hq (2 + 2 * i) (by omega) (L + 1 + y); omega
    · exact fun k hk => c3 i hi k hk
    · exact fun k hk => c4 i hi k hk
    · exact fun k hk => by have := hdataanc q hq (1 + 2 * i) (by omega) k; omega
    · exact fun y hy => by
        have := hdataanc q hq (1 + 2 * i) (by omega) (L + 1 + y); omega
    · exact fun k hk => by have := hancdata q j (2 + 2 * k) (by omega); omega
    · exact fun k hk => by have := hancdata q j (1 + 2 * k) (by omega); omega
    · exact fun k hk => c5 j hj k hk
    · exact fun y hy => by
        have := block_disjoint (rwW L) q jp j (L + 1 + y) (by omega) (by omega) hne; omega
    · exact fun k hk => by have := hancdata q (L + 1 + y) (2 + 2 * k) (by omega); omega
    · exact fun k hk => by have := hancdata q (L + 1 + y) (1 + 2 * k) (by omega); omega
    · exact fun k hk => by
        have := block_disjoint (rwW L) q jp (L + 1 + y) k (by omega) (by omega) hne; omega
    · exact fun z hz => by
        have := block_disjoint (rwW L) q jp (L + 1 + y) (L + 1 + z) (by omega) (by omega) hne
        omega
  -- ★ trip `jp` itself
  have htrip : Gate.applyNat (runwayCell L lg qbase ancBase jp) f
      = cmpEnc1 L (qbase + jp * rwW L + 2) (qbase + jp * rwW L + 1) 2
          (ancBase + jp * rwW L) (ancBase + jp * rwW L + L + 1) jy ((jy + jx) % 2 ^ L) 0 := by
    rw [hf]
    exact inPlaceGate_action L lg (qbase + jp * rwW L + 2) (qbase + jp * rwW L + 1) 2
      (ancBase + jp * rwW L) (ancBase + jp * rwW L + L + 1) jy jx (by omega) h2L hlo hhi
      hy2 hx2 (hqab jp) (hqaz jp hp) (hqbz jp hp) (hqax jp hp) (hqbx jp hp) (hqzx jp)
  have hloop : Gate.applyNat (runwayGate bits gSep L lg qbase ancBase) f
      = Gate.applyNat (runwayCell L lg qbase ancBase jp) f := by
    rw [runwayGate, ascGate_only_trip (runwayCell L lg qbase ancBase) jp f _
      (fun q hq hne => hzero f (fun w h1 h2 h3 h4 => by
        rw [hf]
        exact cmpEnc0_off L _ _ 2 _ _ jy jx w h1 h2 h3 h4) q hq hne)
      (fun q hq hne => hzero _ (fun w h1 h2 h3 h4 => by
        rw [htrip]
        exact cmpEnc1_off L _ _ 2 _ _ jy _ 0 w h1 h2 h3 h4) q hq hne), if_pos hp]
  have hact : Gate.applyNat (runwayGate bits gSep L lg qbase ancBase)
      (basisOf cxDefs (F + 2) cc rwPre (fun _ => false))
      = cmpEnc1 L (qbase + jp * rwW L + 2) (qbase + jp * rwW L + 1) 2
          (ancBase + jp * rwW L) (ancBase + jp * rwW L + L + 1) jy ((jy + jx) % 2 ^ L) 0 := by
    rw [hpre, hloop, htrip]
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, rwPost, hwx, hwy, hwanc, valN_toN (hYY _), hSum,
      List.mem_append] at hq
    dsimp only
    rw [hact]
    have hfitd := block_fits (rwW L) jp (rwW L - 1) (rwCount bits gSep) hp (by omega)
    rcases hq with (hq | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (qbase + jp * rwW L + 1) 2 L r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, cmpEnc1_qb L _ _ 2 _ _ jy _ 0 r.2 (by omega) hlt (hqbz jp hp) (hqbx jp hp),
        Nat.add_comm jx jy]
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (qbase + jp * rwW L + 2) 2 L r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval]
      exact cmpEnc1_qa L _ _ 2 _ _ jy _ 0 r.2 (by omega) hlt (hqab jp) (hqaz jp hp)
        (hqax jp hp)
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (ancBase + jp * rwW L) 1 (2 * L + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show ancBase + jp * rwW L + 1 * r.2 = ancBase + jp * rwW L + r.2 from by ring]
      rcases Nat.lt_or_ge r.2 (L + 1) with ht | ht
      · rw [cmpEnc1_qz L _ _ 2 _ _ jy _ 0 r.2 (by omega) (hqzx jp)]
        simp
      · rw [show ancBase + jp * rwW L + r.2
              = ancBase + jp * rwW L + L + 1 + (r.2 - (L + 1)) from by omega]
        exact cmpEnc1_qx L _ _ 2 _ _ jy _ 0 (r.2 - (L + 1)) (by omega)
  · dsimp only
    exact c_eval_gateCom (runwayGate bits gSep L lg qbase ancBase) hwt _


/-! ## §4 THE WELD AND THE WITNESS -/

theorem qclaRunwayAdd_spec_is_about_the_parsed_call (F G : Nat) (c : Ctx)
    (dim bits gSep L lg qbase ancBase : Nat) (env venv : VarEnv)
    (hbits : 0 < bits) (hsep : 0 < gSep) (h2L : 2 < L) (hlo : 2 ^ lg ≤ L) (hhi : L < 2 * 2 ^ lg)
    (hreg : qbase + rwCount bits gSep * rwW L ≤ ancBase)
    (hdim : ancBase + rwCount bits gSep * rwW L ≤ dim)
    (hn : c.lookupVar "pieceLen" = ((L : Nat) : ℂ))
    (hb : c.lookupVar "bits" = ((bits : Nat) : ℂ))
    (hg : c.lookupVar "gSep" = ((gSep : Nat) : ℂ))
    (hqb : c.lookupVar "qbase" = ((qbase : Nat) : ℂ))
    (hab : c.lookupVar "ancBase" = ((ancBase : Nat) : ℂ)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 25) env
          (Circ.call "qclaRunwayAdd"
            [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit lg, GExpr.lit qbase,
             GExpr.lit ancBase]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0 = some C
        ∧ specTriple cxRunwayAddReq cxDefs (F + 2) c dim C :=
  ⟨gateCom dim (runwayGate bits gSep L lg qbase ancBase),
   qclaRunwayAdd_lower dim bits gSep L lg qbase ancBase G env venv,
   qclaRunwayAdd_correct F c dim bits gSep L lg qbase ancBase hbits hsep h2L hlo hhi hreg
     hdim hn hb hg hqb hab⟩

/-- the witness context: `bits = 8`, `gSep = 4` (so TWO pieces), `pieceLen = 4`, `lg = 2`,
`qbase = 0`, `ancBase = 18`. -/
noncomputable def rwCtx : Ctx :=
  { vars := [("bits", ((8 : Nat) : ℂ)), ("gSep", ((4 : Nat) : ℂ)),
             ("pieceLen", ((4 : Nat) : ℂ)), ("qbase", ((0 : Nat) : ℂ)),
             ("ancBase", ((18 : Nat) : ℂ))] }

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS, AND IT RUNS TWO PIECES.**  ★ `pieceCount(8, 4) = 2`, so the
loop really iterates and the "every other trip is the identity" argument is EXERCISED rather than
vacuous — at one piece it would say nothing.  Both bounds are tight: `qbase + 2·9 = 18 = ancBase`
and `ancBase + 2·9 = 36 = dim`. -/
theorem qclaRunwayAdd_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 36,
      (elabAt cxGadgets [] (G + 25) []
          (Circ.call "qclaRunwayAdd"
            [GExpr.lit 8, GExpr.lit 4, GExpr.lit 4, GExpr.lit 2, GExpr.lit 0, GExpr.lit 18]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 36 [] 0 = some C
        ∧ specTriple cxRunwayAddReq cxDefs (F + 2) rwCtx 36 C :=
  qclaRunwayAdd_spec_is_about_the_parsed_call F G rwCtx 36 8 4 4 2 0 18 [] []
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) rfl rfl rfl rfl rfl

/-- ⚠⚠ ANTI-VACUITY: the witness really has TWO pieces, and they are DISJOINT blocks. -/
theorem qclaRunwayAdd_witness_has_two_pieces :
    rwCount 8 4 = 2 ∧ rwW 4 = 9 ∧ 0 + 0 * 9 + 1 ≠ 0 + 1 * 9 + 1 := by
  refine ⟨by decide, by decide, by decide⟩


/-! ## §5 `qclaRunwayAddC` — THE CONTIGUOUS RUNWAY

      for 0 ≤ p < count:
        qclaPieceAddC(pieceLen, lg, runBase + p*pieceLen,
                      runBase + count*pieceLen + p*(pieceLen + 1),
                      ancBase + p*(2*pieceLen + 1))

⚠ THREE DIFFERENT BLOCK WIDTHS IN ONE LOOP, and that is the whole difference from `qclaRunwayAdd`:
the accumulators are packed at stride `L`, the addends at stride `L + 1` (each carries a runway
bit), and the ancillas at stride `2L + 1`.  ★ `regWidth = cnt*(2L+1)` is exactly
`cnt*L + cnt*(L+1)` — the two data regions back to back — which is what puts every data wire below
`ancBase`. -/

noncomputable def runwayCCell (bits gSep L lg runBase ancBase p : Nat) : Gate :=
  inPlaceGate L lg (runBase + rwCount bits gSep * L + p * (L + 1)) (runBase + p * L) 1
    (ancBase + p * rwW L) (ancBase + p * rwW L + L + 1)

noncomputable def runwayCGate (bits gSep L lg runBase ancBase : Nat) : Gate :=
  ascGate (runwayCCell bits gSep L lg runBase ancBase) (rwCount bits gSep)

set_option maxHeartbeats 4000000 in
theorem qclaRunwayAddC_lower (dim bits gSep L lg runBase ancBase F : Nat)
    (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 25) env
        (Circ.call "qclaRunwayAddC"
          [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit lg, GExpr.lit runBase,
           GExpr.lit ancBase]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (runwayCGate bits gSep L lg runBase ancBase)) := by
  have hel : elabAt cxGadgets [] (F + 25) env
      (Circ.call "qclaRunwayAddC"
        [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit lg, GExpr.lit runBase,
         GExpr.lit ancBase]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun p =>
          elabAt cxGadgets [] (F + 23)
            (("p", 0 + p) :: ("bits", bits) :: ("gSep", gSep) :: ("pieceLen", L)
              :: ("lg", lg) :: ("runBase", runBase) :: ("ancBase", ancBase) :: env)
            (Circ.call "qclaPieceAddC"
              [GExpr.lit L, GExpr.lit lg,
               GExpr.lit (runBase + (0 + p) * L),
               GExpr.lit (runBase + (bits + gSep - 1) / gSep * L + (0 + p) * (L + 1)),
               GExpr.lit (ancBase + (0 + p) * (2 * L + 1))]
              (MapExpr.gen (GExpr.var "#i"))))
          ((bits + gSep - 1) / gSep - 0) := rfl
  rw [hel, Nat.sub_zero, runwayCGate]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (runwayCCell bits gSep L lg runBase ancBase)
    (fun p => ?_) (rwCount bits gSep)
  rw [show (0 : Nat) + p = p from by omega]
  exact qclaPieceAddC_lower dim L lg (runBase + p * L)
    (runBase + rwCount bits gSep * L + p * (L + 1)) (ancBase + p * rwW L) F _ venv

abbrev rwcAcc : SExpr := (SExpr.var "runBase").add ((SExpr.var "p").mul (.var "pieceLen"))

abbrev rwcAdd : SExpr :=
  ((SExpr.var "runBase").add
    ((SExpr.app "pieceCount" [.var "bits", .var "gSep"]).mul (.var "pieceLen"))).add
    ((SExpr.var "p").mul ((SExpr.var "pieceLen").add (.lit 1)))

def rwcAccBand : Band :=
  .range .q rwcAcc ((SExpr.var "runBase").add
    (((SExpr.var "p").add (.lit 1)).mul (.var "pieceLen")))

def rwcAddBand : Band := .range .q rwcAdd (rwcAdd.add (.var "pieceLen"))

def rwcAncBand : Band := .range .q rwAB ((rwAB.add ((SExpr.lit 2).mul (.var "pieceLen"))).add (.lit 1))

def rwcPre : Writer :=
  .tensor (.tensor (.ketE (.var "x") rwcAccBand) (.ketE (.var "y") rwcAddBand))
    (.ketConst false rwcAncBand)

def rwcPost : Writer :=
  .tensor (.tensor
      (.ketE (SExpr.mod ((SExpr.var "x").add (.var "y"))
        ((SExpr.lit 2).pow (.var "pieceLen"))) rwcAccBand)
      (.ketE (.var "y") rwcAddBand))
    (.ketConst false rwcAncBand)

qparmspec_def cxRunwayAddCReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaRunwayAddC"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxRunwayAddCReq_is_a_full_triple :
    (cxRunwayAddCReq.assumes.isSome && cxRunwayAddCReq.ensures.isSome) = true := rfl

theorem rwc_assumes : cxRunwayAddCReq.assumes = some { ket := .w rwcPre } := rfl

theorem rwc_ensures : cxRunwayAddCReq.ensures = some { ket := .w rwcPost } := rfl

theorem rwc_binders : cxRunwayAddCReq.binders = cxRunwayAddReq.binders := rfl


set_option maxHeartbeats 32000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `qclaRunwayAddC` MEETS ITS SPEC.**  Same argument as
`qclaRunwayAdd` — the other trips are the identity on an all-zero block — over THREE block widths
instead of one. -/
theorem qclaRunwayAddC_correct (F : Nat) (c : Ctx)
    (dim bits gSep L lg runBase ancBase : Nat)
    (hbits : 0 < bits) (hsep : 0 < gSep) (h2L : 2 < L) (hlo : 2 ^ lg ≤ L) (hhi : L < 2 * 2 ^ lg)
    (hreg : runBase + rwCount bits gSep * rwW L ≤ ancBase)
    (hdim : ancBase + rwCount bits gSep * rwW L ≤ dim)
    (hn : c.lookupVar "pieceLen" = ((L : Nat) : ℂ))
    (hb : c.lookupVar "bits" = ((bits : Nat) : ℂ))
    (hg : c.lookupVar "gSep" = ((gSep : Nat) : ℂ))
    (hrb : c.lookupVar "runBase" = ((runBase : Nat) : ℂ))
    (hab : c.lookupVar "ancBase" = ((ancBase : Nat) : ℂ)) :
    specTriple cxRunwayAddCReq cxDefs (F + 2) c dim
      (gateCom dim (runwayCGate bits gSep L lg runBase ancBase)) := by
  have hWval : rwW L = 2 * L + 1 := rfl
  have hcnt1 : 1 ≤ rwCount bits gSep := (Nat.one_le_div_iff hsep).mpr (by omega)
  have hWc1 : rwW L ≤ rwCount bits gSep * rwW L := Nat.le_mul_of_pos_left _ (by omega)
  -- ★ `regWidth` IS the two data regions back to back — that is what puts data below `ancBase`.
  have hsplit : rwCount bits gSep * rwW L
      = rwCount bits gSep * L + rwCount bits gSep * (L + 1) := by rw [hWval]; ring
  have hAcc : ∀ q, q < rwCount bits gSep → ∀ a, a < L →
      q * L + a < rwCount bits gSep * L := fun q hq a ha => block_fits L q a _ hq ha
  have hAdd : ∀ q, q < rwCount bits gSep → ∀ a, a < L + 1 →
      q * (L + 1) + a < rwCount bits gSep * (L + 1) := fun q hq a ha =>
    block_fits (L + 1) q a _ hq ha
  -- ★ within any in-range piece
  have hqab : ∀ q, q < rwCount bits gSep → ∀ i, i < L → ∀ j, j < L →
      runBase + rwCount bits gSep * L + q * (L + 1) + 1 * i ≠ runBase + q * L + 1 * j := by
    intro q hq i _ j hj; have := hAcc q hq j hj; omega
  have hqaz : ∀ q, q < rwCount bits gSep → ∀ i, i < L → ∀ j, j ≤ L →
      runBase + rwCount bits gSep * L + q * (L + 1) + 1 * i
        ≠ ancBase + q * rwW L + j := by
    intro q hq i hi j _; have := hAdd q hq (i + 1) (by omega); omega
  have hqbz : ∀ q, q < rwCount bits gSep → ∀ i, i < L → ∀ j, j ≤ L →
      runBase + q * L + 1 * i ≠ ancBase + q * rwW L + j := by
    intro q hq i hi j _
    have h1 := hAcc q hq i hi
    have h2 : 0 ≤ rwCount bits gSep * (L + 1) := by omega
    omega
  have hqax : ∀ q, q < rwCount bits gSep → ∀ i, i < L → ∀ y, y < L →
      runBase + rwCount bits gSep * L + q * (L + 1) + 1 * i
        ≠ ancBase + q * rwW L + L + 1 + y := by
    intro q hq i hi y _; have := hAdd q hq (i + 1) (by omega); omega
  have hqbx : ∀ q, q < rwCount bits gSep → ∀ i, i < L → ∀ y, y < L →
      runBase + q * L + 1 * i ≠ ancBase + q * rwW L + L + 1 + y := by
    intro q hq i hi y _
    have h1 := hAcc q hq i hi
    have h2 : 0 ≤ rwCount bits gSep * (L + 1) := by omega
    omega
  have hqzx : ∀ q, ∀ y, y < L → ∀ j, j ≤ L →
      ancBase + q * rwW L + L + 1 + y ≠ ancBase + q * rwW L + j := by
    intro q y _ j _; omega
  have hcellwt : ∀ q, q < rwCount bits gSep →
      Gate.WellTyped dim (runwayCCell bits gSep L lg runBase ancBase q) := by
    intro q hq
    have h1 := hAcc q hq (L - 1) (by omega)
    have h2 := hAdd q hq L (by omega)
    have h3 := block_fits (rwW L) q (rwW L - 1) _ hq (by omega)
    exact inPlaceGate_wellTyped dim L lg (runBase + rwCount bits gSep * L + q * (L + 1))
      (runBase + q * L) 1 (ancBase + q * rwW L) (ancBase + q * rwW L + L + 1)
      (by omega) h2L hlo hhi (by omega) (by omega) (by omega) (by omega)
      (hqab q hq) (hqaz q hq) (hqbz q hq) (hqbx q hq) (hqzx q)
  have hwt : Gate.WellTyped dim (runwayCGate bits gSep L lg runBase ancBase) :=
    ascGate_wellTyped (runwayCCell bits gSep L lg runBase ancBase) (by omega) _ hcellwt
  refine specTriple_of_basis_relabel cxRunwayAddCReq cxDefs (F + 2) c dim _ rwcPre rwcPost
    (fun c' => Gate.applyNat (runwayCGate bits gSep L lg runBase ancBase)
      (basisOf cxDefs (F + 2) c' rwcPre (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [rwc_binders, rw_binders]
  intro jp hjp jx hjx jy hjy
  set cc : Ctx :=
    ((c.withVar "p" ((jp : Nat) : ℂ)).withVar "x" ((jx : Nat) : ℂ)).withVar "y"
      ((jy : Nat) : ℂ) with hcc
  have hLL : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "pieceLen") = ((L : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have hRB : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "runBase") = ((runBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hrb]; rfl)
  have hABv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "ancBase") = ((ancBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hab]; rfl)
  have hBB : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "bits") = ((bits : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hb]; rfl)
  have hGG : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "gSep") = ((gSep : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hg]; rfl)
  have hPP : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "p") = ((jp : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hXX : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hYY : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "y") = ((jy : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hp : jp < rwCount bits gSep := by
    rw [valN_toN (cx_pieceCount_value F c _ _ bits gSep
      (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hg) (by omega))] at hjp
    exact hjp
  have hx2 : jx < 2 ^ L := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 L (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjx
    exact hjx
  have hy2 : jy < 2 ^ L := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 L (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjy
    exact hjy
  have hcv : ∀ f, SExpr.evalF cxDefs (f + 2)  cc
      (SExpr.app "pieceCount" [.var "bits", .var "gSep"])
      = ((rwCount bits gSep : Nat) : ℂ) := fun f =>
    cx_pieceCount_value f cc _ _ bits gSep (hBB _) (hGG _) (by omega)
  have h2LL : ∀ f, SExpr.evalF cxDefs f cc ((SExpr.lit 2).mul (.var "pieceLen"))
      = ((2 * L : Nat) : ℂ) :=
    fun f => valN_mul _ _ _ _ _ 2 L (valN_lit _ _ _ _) (hLL f)
  have hWv : ∀ f, SExpr.evalF cxDefs f cc
      (((SExpr.lit 2).mul (.var "pieceLen")).add (.lit 1)) = ((rwW L : Nat) : ℂ) := by
    intro f; rw [hWval]; exact valN_add _ _ _ _ _ (2 * L) 1 (h2LL f) (valN_lit _ _ _ _)
  have hAV : ∀ f, SExpr.evalF cxDefs f cc rwAB = ((ancBase + jp * rwW L : Nat) : ℂ) :=
    fun f => valN_add _ _ _ _ _ ancBase (jp * rwW L) (hABv f)
      (valN_mul _ _ _ _ _ jp (rwW L) (hPP f) (hWv f))
  have hAccV : SExpr.evalF cxDefs (F + 2) cc rwcAcc = ((runBase + jp * L : Nat) : ℂ) :=
    valN_add _ _ _ _ _ runBase (jp * L) (hRB _) (valN_mul _ _ _ _ _ jp L (hPP _) (hLL _))
  have hAddV : SExpr.evalF cxDefs (F + 2) cc rwcAdd
      = ((runBase + rwCount bits gSep * L + jp * (L + 1) : Nat) : ℂ) :=
    valN_add _ _ _ _ _ (runBase + rwCount bits gSep * L) (jp * (L + 1))
      (valN_add _ _ _ _ _ runBase (rwCount bits gSep * L) (hRB _)
        (valN_mul _ _ _ _ _ (rwCount bits gSep) L (hcv F) (hLL _)))
      (valN_mul _ _ _ _ _ jp (L + 1) (hPP _)
        (valN_add _ _ _ _ _ L 1 (hLL _) (valN_lit _ _ _ _)))
  have hwacc : Band.wires cxDefs (F + 2) cc rwcAccBand
      = strideWires (runBase + jp * L) 1 L := by
    rw [rwcAccBand, wires_range_q cxDefs (F + 2) cc _ _ (runBase + jp * L)
      (runBase + (jp + 1) * L) hAccV
      (valN_add _ _ _ _ _ runBase ((jp + 1) * L) (hRB _)
        (valN_mul _ _ _ _ _ (jp + 1) L
          (valN_add _ _ _ _ _ jp 1 (hPP _) (valN_lit _ _ _ _)) (hLL _)))]
    congr 1
    rw [Nat.succ_mul]
    omega
  have hwadd : Band.wires cxDefs (F + 2) cc rwcAddBand
      = strideWires (runBase + rwCount bits gSep * L + jp * (L + 1)) 1 L := by
    rw [rwcAddBand, wires_range_q cxDefs (F + 2) cc _ _
      (runBase + rwCount bits gSep * L + jp * (L + 1))
      (runBase + rwCount bits gSep * L + jp * (L + 1) + L) hAddV
      (valN_add _ _ _ _ _ (runBase + rwCount bits gSep * L + jp * (L + 1)) L hAddV (hLL _))]
    congr 1; omega
  have hwanc : Band.wires cxDefs (F + 2) cc rwcAncBand
      = strideWires (ancBase + jp * rwW L) 1 (2 * L + 1) := by
    rw [rwcAncBand, wires_range_q cxDefs (F + 2) cc _ _ (ancBase + jp * rwW L)
      (ancBase + jp * rwW L + 2 * L + 1) (hAV _)
      (valN_add _ _ _ _ _ (ancBase + jp * rwW L + 2 * L) 1
        (valN_add _ _ _ _ _ (ancBase + jp * rwW L) (2 * L) (hAV _) (h2LL _))
        (valN_lit _ _ _ _))]
    congr 1; omega
  have hSum : toN (SExpr.evalF cxDefs (F + 2) cc
      (SExpr.mod ((SExpr.var "x").add (.var "y")) ((SExpr.lit 2).pow (.var "pieceLen"))))
      = (jx + jy) % 2 ^ L :=
    valN_toN (valN_mod _ _ _ _ _ (jx + jy) (2 ^ L)
      (valN_add _ _ _ _ _ jx jy (hXX _) (hYY _))
      (valN_pow _ _ _ _ _ 2 L (valN_lit _ _ _ _) (hLL _)) (Nat.two_pow_pos L))
  set f : BasisFn := cmpEnc0 L (runBase + rwCount bits gSep * L + jp * (L + 1))
    (runBase + jp * L) 1 (ancBase + jp * rwW L) (ancBase + jp * rwW L + L + 1) jy jx with hf
  have hpre : basisOf cxDefs (F + 2) cc rwcPre (fun _ => false) = f := by
    simp only [basisOf, rwcPre, hwacc, hwadd, hwanc, valN_toN (hXX _), valN_toN (hYY _)]
    exact pieceEnc_fold_eq L (runBase + rwCount bits gSep * L + jp * (L + 1))
      (runBase + jp * L) 1 (ancBase + jp * rwW L) jy jx (by omega) (hqab jp hp)
      (hqaz jp hp) (hqbz jp hp) (hqax jp hp) (hqbx jp hp) (hqzx jp)
  -- ★★ every other trip is the identity: its three blocks are zero in `f`, and stay zero
  have hzero : ∀ (g : BasisFn),
      (∀ w, (∀ i, i < L → w ≠ runBase + rwCount bits gSep * L + jp * (L + 1) + 1 * i) →
            (∀ i, i < L → w ≠ runBase + jp * L + 1 * i) →
            (∀ j, j ≤ L → w ≠ ancBase + jp * rwW L + j) →
            (∀ y, y < L → w ≠ ancBase + jp * rwW L + L + 1 + y) → g w = false) →
      ∀ q, q < rwCount bits gSep → q ≠ jp →
      Gate.applyNat (runwayCCell bits gSep L lg runBase ancBase q) g = g := by
    intro g hg q hq hne
    have dAcc : ∀ a, a < L → ∀ b, b < L →
        runBase + q * L + 1 * a ≠ runBase + jp * L + 1 * b := by
      intro a ha b hb
      have := block_disjoint L q jp a b ha hb hne; omega
    have dAdd : ∀ a, a < L → ∀ b, b < L →
        runBase + rwCount bits gSep * L + q * (L + 1) + 1 * a
          ≠ runBase + rwCount bits gSep * L + jp * (L + 1) + 1 * b := by
      intro a ha b hb
      have := block_disjoint (L + 1) q jp a b (by omega) (by omega) hne; omega
    have dAnc : ∀ a, a ≤ 2 * L → ∀ b, b ≤ 2 * L →
        ancBase + q * rwW L + a ≠ ancBase + jp * rwW L + b := by
      intro a ha b hb
      have := block_disjoint (rwW L) q jp a b (by omega) (by omega) hne; omega
    have accLow : ∀ r, r < rwCount bits gSep → ∀ a, a < L →
        runBase + r * L + 1 * a < runBase + rwCount bits gSep * L := by
      intro r hr a ha; have := hAcc r hr a ha; omega
    have addHigh : ∀ r, r < rwCount bits gSep → ∀ a, a < L →
        runBase + rwCount bits gSep * L ≤ runBase + rwCount bits gSep * L + r * (L + 1) + 1 * a
        ∧ runBase + rwCount bits gSep * L + r * (L + 1) + 1 * a < ancBase := by
      intro r hr a ha
      have := hAdd r hr (a + 1) (by omega); omega
    refine inPlaceGate_id_on_zero L lg (runBase + rwCount bits gSep * L + q * (L + 1))
      (runBase + q * L) 1 (ancBase + q * rwW L) (ancBase + q * rwW L + L + 1)
      (by omega) h2L hlo hhi (hqab q hq) (hqaz q hq) (hqbz q hq) (hqax q hq) (hqbx q hq)
      (hqzx q) g (fun i hi => hg _ ?_ ?_ ?_ ?_) (fun i hi => hg _ ?_ ?_ ?_ ?_)
      (fun j hj => hg _ ?_ ?_ ?_ ?_) (fun y hy => hg _ ?_ ?_ ?_ ?_)
    · exact fun k hk => dAdd i hi k hk
    · exact fun k hk => by have := accLow jp hp k hk; have := addHigh q hq i hi; omega
    · exact fun k hk => by have := addHigh q hq i hi; omega
    · exact fun k hk => by have := addHigh q hq i hi; omega
    · exact fun k hk => by have := accLow q hq i hi; have := addHigh jp hp k hk; omega
    · exact fun k hk => dAcc i hi k hk
    · exact fun k hk => by have := accLow q hq i hi; have := addHigh jp hp 0 (by omega); omega
    · exact fun k hk => by have := accLow q hq i hi; have := addHigh jp hp 0 (by omega); omega
    · exact fun k hk => by have := addHigh jp hp k hk; omega
    · exact fun k hk => by have := accLow jp hp k hk; omega
    · exact fun k hk => dAnc j (by omega) k (by omega)
    · exact fun k hk => by have := dAnc j (by omega) (L + 1 + k) (by omega); omega
    · exact fun k hk => by have := addHigh jp hp k hk; omega
    · exact fun k hk => by have := accLow jp hp k hk; omega
    · exact fun k hk => by have := dAnc (L + 1 + y) (by omega) k (by omega); omega
    · exact fun k hk => by
        have := dAnc (L + 1 + y) (by omega) (L + 1 + k) (by omega); omega
  have htrip : Gate.applyNat (runwayCCell bits gSep L lg runBase ancBase jp) f
      = cmpEnc1 L (runBase + rwCount bits gSep * L + jp * (L + 1)) (runBase + jp * L) 1
          (ancBase + jp * rwW L) (ancBase + jp * rwW L + L + 1) jy ((jy + jx) % 2 ^ L) 0 := by
    rw [hf]
    exact inPlaceGate_action L lg (runBase + rwCount bits gSep * L + jp * (L + 1))
      (runBase + jp * L) 1 (ancBase + jp * rwW L) (ancBase + jp * rwW L + L + 1) jy jx
      (by omega) h2L hlo hhi hy2 hx2 (hqab jp hp) (hqaz jp hp) (hqbz jp hp) (hqax jp hp)
      (hqbx jp hp) (hqzx jp)
  have hact : Gate.applyNat (runwayCGate bits gSep L lg runBase ancBase)
      (basisOf cxDefs (F + 2) cc rwcPre (fun _ => false))
      = cmpEnc1 L (runBase + rwCount bits gSep * L + jp * (L + 1)) (runBase + jp * L) 1
          (ancBase + jp * rwW L) (ancBase + jp * rwW L + L + 1) jy ((jy + jx) % 2 ^ L) 0 := by
    rw [hpre, runwayCGate,
      ascGate_only_trip (runwayCCell bits gSep L lg runBase ancBase) jp f _
        (fun q hq hne => hzero f (fun w h1 h2 h3 h4 => by
          rw [hf]; exact cmpEnc0_off L _ _ 1 _ _ jy jx w h1 h2 h3 h4) q hq hne)
        (fun q hq hne => hzero _ (fun w h1 h2 h3 h4 => by
          rw [htrip]; exact cmpEnc1_off L _ _ 1 _ _ jy _ 0 w h1 h2 h3 h4) q hq hne),
      if_pos hp, htrip]
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, rwcPost, hwacc, hwadd, hwanc, valN_toN (hYY _), hSum,
      List.mem_append] at hq
    dsimp only
    rw [hact]
    have hb1 := hAcc jp hp 0 (by omega)
    have hb2 := hAdd jp hp L (by omega)
    have hb3 := block_fits (rwW L) jp (rwW L - 1) _ hp (by omega)
    rcases hq with (hq | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (runBase + jp * L) 1 L r hr
      subst hre
      refine ⟨by rw [hval]; have := hAcc jp hp r.2 hlt; omega, ?_⟩
      rw [hval, cmpEnc1_qb L _ _ 1 _ _ jy _ 0 r.2 (by omega) hlt (hqbz jp hp) (hqbx jp hp),
        Nat.add_comm jx jy]
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ :=
        stride_zipIdx_mem (runBase + rwCount bits gSep * L + jp * (L + 1)) 1 L r hr
      subst hre
      refine ⟨by rw [hval]; have := hAdd jp hp (r.2 + 1) (by omega); omega, ?_⟩
      rw [hval]
      exact cmpEnc1_qa L _ _ 1 _ _ jy _ 0 r.2 (by omega) hlt (hqab jp hp) (hqaz jp hp)
        (hqax jp hp)
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (ancBase + jp * rwW L) 1 (2 * L + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show ancBase + jp * rwW L + 1 * r.2 = ancBase + jp * rwW L + r.2 from by ring]
      rcases Nat.lt_or_ge r.2 (L + 1) with ht | ht
      · rw [cmpEnc1_qz L _ _ 1 _ _ jy _ 0 r.2 (by omega) (hqzx jp)]
        simp
      · rw [show ancBase + jp * rwW L + r.2
              = ancBase + jp * rwW L + L + 1 + (r.2 - (L + 1)) from by omega]
        exact cmpEnc1_qx L _ _ 1 _ _ jy _ 0 (r.2 - (L + 1)) (by omega)
  · dsimp only
    exact c_eval_gateCom (runwayCGate bits gSep L lg runBase ancBase) hwt _


theorem qclaRunwayAddC_spec_is_about_the_parsed_call (F G : Nat) (c : Ctx)
    (dim bits gSep L lg runBase ancBase : Nat) (env venv : VarEnv)
    (hbits : 0 < bits) (hsep : 0 < gSep) (h2L : 2 < L) (hlo : 2 ^ lg ≤ L) (hhi : L < 2 * 2 ^ lg)
    (hreg : runBase + rwCount bits gSep * rwW L ≤ ancBase)
    (hdim : ancBase + rwCount bits gSep * rwW L ≤ dim)
    (hn : c.lookupVar "pieceLen" = ((L : Nat) : ℂ))
    (hb : c.lookupVar "bits" = ((bits : Nat) : ℂ))
    (hg : c.lookupVar "gSep" = ((gSep : Nat) : ℂ))
    (hrb : c.lookupVar "runBase" = ((runBase : Nat) : ℂ))
    (hab : c.lookupVar "ancBase" = ((ancBase : Nat) : ℂ)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 25) env
          (Circ.call "qclaRunwayAddC"
            [GExpr.lit bits, GExpr.lit gSep, GExpr.lit L, GExpr.lit lg, GExpr.lit runBase,
             GExpr.lit ancBase]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0 = some C
        ∧ specTriple cxRunwayAddCReq cxDefs (F + 2) c dim C :=
  ⟨gateCom dim (runwayCGate bits gSep L lg runBase ancBase),
   qclaRunwayAddC_lower dim bits gSep L lg runBase ancBase G env venv,
   qclaRunwayAddC_correct F c dim bits gSep L lg runBase ancBase hbits hsep h2L hlo hhi hreg
     hdim hn hb hg hrb hab⟩

/-- the witness context: `bits = 8`, `gSep = 4` (TWO pieces), `pieceLen = 4`, `runBase = 0`,
`ancBase = 18`. -/
noncomputable def rwcCtx : Ctx :=
  { vars := [("bits", ((8 : Nat) : ℂ)), ("gSep", ((4 : Nat) : ℂ)),
             ("pieceLen", ((4 : Nat) : ℂ)), ("runBase", ((0 : Nat) : ℂ)),
             ("ancBase", ((18 : Nat) : ℂ))] }

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS**, again at TWO pieces so the loop really iterates.
★ And here the three block widths are all DIFFERENT and all exercised: accumulators at stride
`4`, addends at stride `5`, ancillas at stride `9`. -/
theorem qclaRunwayAddC_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 36,
      (elabAt cxGadgets [] (G + 25) []
          (Circ.call "qclaRunwayAddC"
            [GExpr.lit 8, GExpr.lit 4, GExpr.lit 4, GExpr.lit 2, GExpr.lit 0, GExpr.lit 18]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 36 [] 0 = some C
        ∧ specTriple cxRunwayAddCReq cxDefs (F + 2) rwcCtx 36 C :=
  qclaRunwayAddC_spec_is_about_the_parsed_call F G rwcCtx 36 8 4 4 2 0 18 [] []
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    (by decide) (by decide) rfl rfl rfl rfl rfl

/-- ⚠⚠ ANTI-VACUITY: the CONTIGUOUS layout really packs the two data regions back to back —
`regWidth = cnt·(2L+1) = cnt·L + cnt·(L+1)` — so the addend region starts exactly where the
accumulator region ends, and nothing is hidden in a gap. -/
theorem qclaRunwayAddC_regions_are_back_to_back :
    rwCount 8 4 * rwW 4 = rwCount 8 4 * 4 + rwCount 8 4 * 5 ∧ rwCount 8 4 * 4 = 8 := by
  refine ⟨by decide, by decide⟩

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
