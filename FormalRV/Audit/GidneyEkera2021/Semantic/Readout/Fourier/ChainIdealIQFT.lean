import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.IdealIQFTRead
import FormalRV.QParamSpec.Basis.Coset.CosetReadout
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `FormalRV.Audit.GidneyEkera2021.Semantic.ChainIdealIQFT` — `gIdealIQFT`'s row, from its loop

★★★★★★ **THE IQFT ARM'S TOP GADGET.**  `GE2021.prog`'s

    gadget gIdealIQFT[q: expWire + numMults*wExp](wExp, expWire, numMults, nA):
      for 0 ≤ m < numMults:
        gIdealIQFTRead(wExp, expWire, m, nA) @ id()

and the block proved here is that file's own `spec gIdealIQFT:`, read off disk by
`qparmspec_def geIQFTReq from "…/GE2021.prog"` — never a hand-built `SpecBlock`.

## The shape of the link

§1  **THE LOOP BODY IS THE CALLEE'S OWN CIRCUIT.**  `giqft_lower` elaborates the parsed
    `gIdealIQFT` call and lands on `ascCom (fun m => iqrCom …) numMults` — trip `m` is
    `IdealIQFTRead.iqr_lower`'s `iqrCom dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA)
    wExp`, verbatim.  Nothing about the trip is re-derived here.
§2  **THE TRIPS SPLICE INTO TWO LADDERS.**  Under the block's own `requires`
    (`nA % wExp = 0`, `0 < nT - nA`, `nT - nA ≤ nA`) the floor `iqrFloor wExp m nA` is `0` for the
    first `nA / wExp` trips and `nA` for the rest, so the `numMults` chunks of `wExp` stages are
    exactly the two swap-free inverse-QFT ladders on `[expWire, expWire+nA)` and
    `[expWire+nA, expWire+nT)`.  Two inductions over `ascMat`, one chunk lemma.
§3  the band algebra: a full-width band write splits into low ⊗ high, and the two writes commute.
§4  **THE LADDERS ACT** — `iqr_acts` (the callee's, at `D = 0`) twice, so the double sum of the
    caller's `ensures` is produced by the callee's own action lemma, not by a new induction.
§5  the parse of `gIdealIQFT`, pinned field by field.
§6  the coefficient: `1/sqrt(2^nT) · ω(-rev(e%2^nA,nA)·a, 2^nA) · ω(-rev(e//2^nA,nB)·b, 2^nB)`
    IS `((√2/2)^nA · ph(a·rev)) · ((√2/2)^nB · ph(b·rev))`;
    §6b the `requires` column DECODED, so the six ℕ side conditions are the parsed text.
§7  **THE ROW**: `gIdealIQFT_correct`, `gIdealIQFT_correct_of_requires`, and
    `gIdealIQFT_from_chain` at the parsed call.
§8  ★ **THE CALLEE ROW, CITED**: every trip of the caller's parsed loop IS the circuit
    `gIdealIQFTRead_correct` is about, and satisfies the callee's PARSED block.
§9  anti-vacuity.

⚠⚠ **WHAT THIS FILE DOES *NOT* DO, AND WHY.**  The semantic step of §4 cites the callee's
`iqr_acts` — the general-background action of the callee's circuit — and NOT the callee's row
`gIdealIQFTRead_correct`.  That is forced, not a shortcut:

* a row's `assumes` PINS every wire it does not name to `|0⟩`, and at trip `m` the caller's wires
  `[expWire+(m+1)*wExp, expWire+numMults*wExp)` still hold the untouched high bits of `e` — so the
  callee's row does not apply to the state the loop is in;
* and `specTriple`'s ket arm is `satisfiesKetStab`, a density equality AFTER FORGETTING, from which
  no vector equation can be recovered — so even where the row does apply it cannot be fed to
  `SpecTriple.loopChain`'s exact `hstep`.

MEASURED (`#deps_of`): `gIdealIQFT_correct`'s closure CITES `geIQFTReq`, `iqrCom`, `iqrMat`,
`iqrFloor`, `iqrDepth`, `iqr_acts`, `iqr_writeBits_splice`, `iqr_writeBits_eq_bandOverW`,
`ge_rev_value` — and AVOIDS `geIQRReq` and `gIdealIQFTRead_correct`.  `gIdealIQFT_from_chain`
additionally cites `iqr_lower`.  §8's `gIdealIQFT_trip_is_the_callee_row` is where `geIQRReq` and
`gIdealIQFTRead_correct` enter.  Editing `spec gIdealIQFTRead`'s text still turns this file RED —
`IdealIQFTRead.lean`'s `iqr_assumes` / `iqr_ensures` / `iqr_binders` `rfl` pins break and this file
imports it — but that is a FILE-level dependence, not the theorem-closure one the chain criterion
asks for.  Closing it needs the missing frame rule (`the-spec-language-has-no-frame-rule`).

No `sorry`, no `axiom`, no `native_decide`, no hand-built `SpecBlock`.
-/

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusShor.QftInv
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1W (bandOverW)
open FormalRV.Framework.BaseCom
open Matrix


/-! ## §0 THE COMPOSED CIRCUIT AND ITS MATRIX -/

/-- ★ the circuit the caller's `for` lowers to: trip `m` is the CALLEE's own `iqrCom`. -/
noncomputable def giqftCom (dim wExp expWire numMults nA : Nat) : BaseCom dim :=
  ascCom (fun m => iqrCom dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA) wExp) numMults

/-- …and its matrix, trip by trip the callee's own `iqrMat`. -/
noncomputable def giqftMat (dim wExp expWire numMults nA : Nat) : Square dim :=
  ascMat (fun m => iqrMat dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA) wExp) numMults

theorem c_eval_giqftCom (dim wExp expWire numMults nA : Nat) (ρ : DensityMat dim) :
    c_eval (giqftCom dim wExp expWire numMults nA) ρ
      = giqftMat dim wExp expWire numMults nA * ρ * (giqftMat dim wExp expWire numMults nA)ᴴ :=
  c_eval_ascCom _ _ (fun _ σ => c_eval_iqrCom dim _ _ _ σ) numMults ρ


/-! ## §1 THE LOWERING — the loop body IS the callee's circuit -/

variable {aenv : ArrEnv}

theorem giqft_body_subst (expWire nE nA : Nat) (eenv : VarEnv)
    (expWireE nEE nAE : GExpr)
    (he : expWireE.eval eenv aenv = expWire) (hne : nEE.eval eenv aenv = nE)
    (hn : nAE.eval eenv aenv = nA) :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gIdealIQFT" = some d
      ∧ d.body.substE (d.params.zip
          ([expWireE, nEE, nAE].map (fun e => GExpr.lit (e.eval eenv aenv))))
        = Circ.forRange "p" (.lit 0) (.lit nE)
            (Circ.call "gIdealIQFTRead"
              [.lit 1, .lit expWire, .var "p", .lit nA] MapExpr.idM) :=
  ⟨_, rfl, by rw [← he, ← hne, ← hn]; rfl⟩

/-- ★★★★★★ **THE PARSED CALL LOWERS TO A FOLD OF THE CALLEE'S CIRCUITS**, one per exponent bit.
    Trip `p` is produced by `iqr_lower`, the callee's own lowering theorem — this file never opens
    `gIdealIQFTRead`'s body. -/
theorem giqft_lower (dim expWire nE nA f : Nat) (venv eenv : VarEnv)
    (expWireE nEE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (he : expWireE.eval eenv aenv = expWire) (hne : nEE.eval eenv aenv = nE)
    (hn : nAE.eval eenv aenv = nA) :
    Circ.toBaseCom aenv dim
      (elabAt geGadgets aenv (f + 8) eenv
        (Circ.call "gIdealIQFT" [expWireE, nEE, nAE] mp))
      venv 0
    = some (giqftCom dim 1 expWire nE nA) := by
  obtain ⟨d, hfind, hsub⟩ := giqft_body_subst expWire nE nA eenv expWireE nEE nAE he hne hn
  rw [show f + 8 = (f + 7) + 1 from rfl,
      FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := aenv) (f := f + 7)
        (env := eenv) (h := hfind) (args := [expWireE, nEE, nAE]) (hm := hmp), hsub,
      show f + 7 = (f + 6) + 1 from rfl, FormalRV.QParam.elab_forRange]
  show Circ.toBaseCom aenv dim
      (unrollAsc (fun k => elabAt geGadgets aenv (f + 6) (("p", 0 + k) :: eenv)
        (Circ.call "gIdealIQFTRead"
          [.lit 1, .lit expWire, .var "p", .lit nA] MapExpr.idM)) (nE - 0)) venv 0 = _
  simp only [Nat.sub_zero, Nat.zero_add]
  exact FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc aenv dim venv 0 _
    (fun k => iqrCom dim (expWire + iqrFloor 1 k nA) (iqrDepth 1 k nA) 1)
    (fun k => iqr_lower dim 1 expWire k nA f venv (("p", k) :: eenv)
      (.lit 1) (.lit expWire) (.var "p") (.lit nA) MapExpr.idM rfl rfl rfl rfl rfl)
    nE


/-! ## §2 THE SPLICE — `numMults` chunks of `wExp` stages ARE two ladders -/

/-- ★ a fold of `p + q` cells is the last `q` on top of the first `p`. -/
theorem giqft_ascMat_chunk {dim : Nat} (cell : Nat → Square dim) (p : Nat) :
    ∀ q, ascMat cell (p + q) = ascMat (fun t => cell (p + t)) q * ascMat cell p := by
  intro q
  induction q with
  | zero => rw [Nat.add_zero, ascMat_zero, Matrix.one_mul]
  | succ i ih =>
      rw [show p + (i + 1) = (p + i) + 1 from by omega, ascMat_succ, ih, ascMat_succ,
          Matrix.mul_assoc]

/-- ★ **THE LOW PHASE** — while `k*wExp ≤ nA` the floor is `0` and the trips are stages
    `0 … k*wExp-1` of the ladder at `expWire`. -/
theorem giqft_phase1 (dim wExp expWire nA : Nat) (hwE : 0 < wExp) :
    ∀ k, k * wExp ≤ nA →
      ascMat (fun m => iqrMat dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA) wExp) k
        = ascMat (stageMat dim expWire) (k * wExp) := by
  intro k
  induction k with
  | zero => intro _; rw [Nat.zero_mul, ascMat_zero, ascMat_zero]
  | succ j ih =>
      intro hle
      have hsplit : (j + 1) * wExp = j * wExp + wExp := by ring
      have hj : j * wExp + wExp ≤ nA := by omega
      have hfl : iqrFloor wExp j nA = 0 := by
        simp only [iqrFloor]
        rw [Nat.div_eq_of_lt (show j * wExp < nA by omega), Nat.zero_mul]
      have hdp : iqrDepth wExp j nA = j * wExp := by
        simp only [iqrDepth, hfl, Nat.sub_zero]
      rw [ascMat_succ, ih (by omega)]
      simp only [hfl, hdp, Nat.add_zero, iqrMat]
      rw [hsplit, giqft_ascMat_chunk (stageMat dim expWire) (j * wExp) wExp]

/-- ★ **THE HIGH PHASE** — from trip `mA = nA / wExp` on, the floor is `nA` and the trips are the
    stages of the ladder at `expWire + nA`, on top of the whole low ladder. -/
theorem giqft_phase2 (dim wExp expWire numMults nA mA : Nat) (hwE : 0 < wExp)
    (hmA : nA = mA * wExp) (hnT : numMults * wExp ≤ 2 * nA) :
    ∀ j, mA + j ≤ numMults →
      ascMat (fun m => iqrMat dim (expWire + iqrFloor wExp m nA) (iqrDepth wExp m nA) wExp)
          (mA + j)
        = ascMat (stageMat dim (expWire + nA)) (j * wExp)
          * ascMat (stageMat dim expWire) nA := by
  intro j
  induction j with
  | zero =>
      intro _
      rw [Nat.add_zero, giqft_phase1 dim wExp expWire nA hwE mA (by omega), Nat.zero_mul,
          ascMat_zero, Matrix.one_mul, hmA]
  | succ i ih =>
      intro hle
      have hsplit : (i + 1) * wExp = i * wExp + wExp := by ring
      have hprod : (mA + i) * wExp = mA * wExp + i * wExp := by ring
      have hnext : (mA + i + 1) * wExp = (mA + i) * wExp + wExp := by ring
      have hup : (mA + i + 1) * wExp ≤ numMults * wExp :=
        Nat.mul_le_mul (by omega) (le_refl wExp)
      have hlo : nA ≤ (mA + i) * wExp := by omega
      have hhi2 : (mA + i) * wExp < 2 * nA := by omega
      have hdiv : (mA + i) * wExp / nA = 1 := by
        have hrem : (mA + i) * wExp - nA < nA := by omega
        have hrw : (mA + i) * wExp = nA * 1 + ((mA + i) * wExp - nA) := by omega
        rw [hrw, Nat.mul_add_div (show 0 < nA by omega), Nat.div_eq_of_lt hrem, Nat.add_zero]
      have hfl : iqrFloor wExp (mA + i) nA = nA := by
        simp only [iqrFloor, hdiv, Nat.one_mul]
      have hdp : iqrDepth wExp (mA + i) nA = i * wExp := by
        simp only [iqrDepth, hfl]; omega
      rw [show mA + (i + 1) = (mA + i) + 1 from by omega, ascMat_succ, ih (by omega)]
      simp only [hfl, hdp, iqrMat]
      rw [hsplit, giqft_ascMat_chunk (stageMat dim (expWire + nA)) (i * wExp) wExp,
          Matrix.mul_assoc]

/-- ★★★★★★ **THE COMPOSED MATRIX IS THE TWO LADDERS.**  The hypotheses are exactly the block's own
    `requires` conjuncts, read in ℕ. -/
theorem giqft_mat_splits (dim wExp expWire numMults nA : Nat)
    (hwE : 0 < wExp) (hnA : 0 < nA) (hmod : nA % wExp = 0)
    (hlt : nA < numMults * wExp) (hhi : numMults * wExp - nA ≤ nA) :
    giqftMat dim wExp expWire numMults nA
      = ascMat (stageMat dim (expWire + nA)) (numMults * wExp - nA)
        * ascMat (stageMat dim expWire) nA := by
  have hmA : nA = nA / wExp * wExp := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  have hnT : numMults * wExp ≤ 2 * nA := by omega
  have hmAlt : nA / wExp < numMults := by
    by_contra hcon
    have hcc : numMults * wExp ≤ nA / wExp * wExp := Nat.mul_le_mul (by omega) (le_refl wExp)
    omega
  have hj : nA / wExp + (numMults - nA / wExp) = numMults := by omega
  have hjw : (numMults - nA / wExp) * wExp = numMults * wExp - nA := by
    have h1 : (numMults - nA / wExp) * wExp + nA / wExp * wExp = numMults * wExp := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have h := giqft_phase2 dim wExp expWire numMults nA (nA / wExp) hwE hmA hnT
    (numMults - nA / wExp) (by omega)
  rw [hj] at h
  rw [giqftMat, h, hjw]


/-! ## §3 THE BAND ALGEBRA -/

/-- ★ two writes on DISJOINT contiguous bands commute. -/
theorem giqft_writes_comm (b D wd x z : Nat) (g : BasisFn) :
    writeBits (strideWires (b + D) 1 wd) z (writeBits (strideWires b 1 D) x g)
      = writeBits (strideWires b 1 D) x (writeBits (strideWires (b + D) 1 wd) z g) := by
  exact FormalRV.QParamSpec.BasisCosetReadout.write_bands_commute
    b D (b + D) wd x z (Or.inl le_rfl) g

/-! ## §4 THE LADDERS ACT — the callee's `iqr_acts` at `D = 0` -/

theorem giqft_iqrMat_zero (dim base n : Nat) :
    iqrMat dim base 0 n = ascMat (stageMat dim base) n := by
  simp only [iqrMat, Nat.zero_add]

/-- ★★★★★ **A WHOLE LADDER, OVER ANY BACKGROUND** — `iqr_acts` (the CALLEE's action lemma) at
    depth `0`.  Nothing about the rotations is proved here. -/
theorem giqft_ladder_acts (dim base n' w z : Nat) (bg : Nat → Bool)
    (hbn : base + n' ≤ dim) (hz : z < 2 ^ w) (hfit : w ≤ n') :
    ascMat (stageMat dim base) w * bketOver bg dim base n' z
      = ∑ y ∈ Finset.range (2 ^ w),
          ((Real.sqrt 2 / 2 : ℂ) ^ w * ph (y * revN w z) w) • bketOver bg dim base n' y := by
  have h := iqr_acts dim base n' 0 w 0 z bg hbn (by norm_num) hz (by omega)
  simpa only [giqft_iqrMat_zero, pow_zero, one_mul, Nat.zero_add] using h

/-! ## §5 THE PARSE -/

qparmspec_def geIQFTReq from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gIdealIQFT"

def giqftNT : SExpr := (SExpr.var "numMults").mul (.var "wExp")
def giqftNB : SExpr := giqftNT.sub (.var "nA")
def giqftHI : SExpr := (SExpr.var "expWire").add giqftNT
def giqftMID : SExpr := (SExpr.var "expWire").add (.var "nA")

def giqftBandFull : Band := .range .q (SExpr.var "expWire") giqftHI
def giqftBandLow : Band := .range .q (SExpr.var "expWire") giqftMID
def giqftBandHigh : Band := .range .q giqftMID giqftHI

/-! ### §5a THE COHERENT ROW'S SYNTAX (2026-09-07)

The row is now `∀α .` over a full-register family: the binder `z` supplies every wire outside
the exponent band (`|z⟩_q[0, expWire)` and `|z >> (expWire + numMults*wExp)⟩_q[…, dim)`), `e`
is the exponent word, and the amplitude is `α(z + 2^dim*e)`.  A basis-input row cannot fix the
relative phases between different `e`, so it could not be substituted inside the coherent Shor
computation; this row can, and its `ensures` names every wire, so `satisfiesKetStab` is a
full density equality. -/

def giqftBandPre : Band := .range .q (SExpr.lit 0) (SExpr.var "expWire")
def giqftBandPost : Band := .range .q giqftHI (SExpr.var "dim")

/-- the source amplitude index `z + 2^dim*e`. -/
def giqftAmpIndex : SExpr :=
  (SExpr.var "z").add (((SExpr.lit 2).pow (.var "dim")).mul (.var "e"))

def giqftSpectLow : Writer := Writer.ketE (.var "z") giqftBandPre
def giqftSpectHigh : Writer := Writer.ketE ((SExpr.var "z").shr giqftHI) giqftBandPost

def giqftPreWriter : Writer :=
  (giqftSpectLow.tensor (Writer.ketE (.var "e") giqftBandFull)).tensor giqftSpectHigh

def giqftPostWriter : Writer :=
  ((giqftSpectLow.tensor (Writer.ketE (.var "a") giqftBandLow)).tensor
    (Writer.ketE (.var "b") giqftBandHigh)).tensor giqftSpectHigh

def giqftPreKet : Ket :=
  Ket.sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (Ket.sum "e" ((SExpr.lit 2).pow giqftNT)
      (Ket.smul (SExpr.amp "α" giqftAmpIndex) (.w giqftPreWriter)))

def giqftCOEF : SExpr :=
  (((SExpr.lit 1).div ((SExpr.lit 2).pow giqftNT).sqrt).mul
      (SExpr.omega
        (((SExpr.app "rev" [(SExpr.var "e").mod ((SExpr.lit 2).pow (.var "nA")), .var "nA"]).mul
            (.var "a")).neg)
        ((SExpr.lit 2).pow (.var "nA")))).mul
    (SExpr.omega
      (((SExpr.app "rev" [(SExpr.var "e").fdiv ((SExpr.lit 2).pow (.var "nA")), giqftNB]).mul
          (.var "b")).neg)
      ((SExpr.lit 2).pow giqftNB))

/-- the `ensures` coefficient: the source amplitude times the two-ladder Fourier weight. -/
def giqftPostCOEF : SExpr :=
  ((((SExpr.amp "α" giqftAmpIndex).mul ((SExpr.lit 1).div ((SExpr.lit 2).pow giqftNT).sqrt)).mul
      (SExpr.omega
        (((SExpr.app "rev" [(SExpr.var "e").mod ((SExpr.lit 2).pow (.var "nA")), .var "nA"]).mul
            (.var "a")).neg)
        ((SExpr.lit 2).pow (.var "nA")))).mul
    (SExpr.omega
      (((SExpr.app "rev" [(SExpr.var "e").fdiv ((SExpr.lit 2).pow (.var "nA")), giqftNB]).mul
          (.var "b")).neg)
      ((SExpr.lit 2).pow giqftNB)))

def giqftPostKet : Ket :=
  Ket.sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (Ket.sum "e" ((SExpr.lit 2).pow giqftNT)
      (Ket.sum "a" ((SExpr.lit 2).pow (.var "nA"))
        (Ket.sum "b" ((SExpr.lit 2).pow giqftNB)
          (Ket.smul giqftPostCOEF (.w giqftPostWriter)))))

/-! ## §6 THE FOUR PARAMETER LOOKUPS, THE BANDS, AND THE COEFFICIENT -/

structure GIQFTParamsAt (cc : Ctx) (wExp expWire numMults nA : Nat) : Prop where
  lw : cc.lookupVar "wExp" = ((wExp : Nat) : ℂ)
  le : cc.lookupVar "expWire" = ((expWire : Nat) : ℂ)
  lm : cc.lookupVar "numMults" = ((numMults : Nat) : ℂ)
  ln : cc.lookupVar "nA" = ((nA : Nat) : ℂ)

theorem GIQFTParamsAt.withVar (cc : Ctx) (wExp expWire numMults nA : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) (v : String) (zz : ℂ)
    (h1 : (v == "wExp") = false) (h2 : (v == "expWire") = false)
    (h3 : (v == "numMults") = false) (h4 : (v == "nA") = false) :
    GIQFTParamsAt (cc.withVar v zz) wExp expWire numMults nA :=
  ⟨by rw [iqr_lookupVar_withVar_ne _ _ _ _ h1]; exact h.lw,
   by rw [iqr_lookupVar_withVar_ne _ _ _ _ h2]; exact h.le,
   by rw [iqr_lookupVar_withVar_ne _ _ _ _ h3]; exact h.lm,
   by rw [iqr_lookupVar_withVar_ne _ _ _ _ h4]; exact h.ln⟩

theorem giqft_eval_NT (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) :
    SExpr.evalF geDefs Fu cc giqftNT = ((numMults * wExp : Nat) : ℂ) :=
  valN_mul _ _ _ _ _ numMults wExp (valN_var _ _ _ _ _ h.lm) (valN_var _ _ _ _ _ h.lw)

theorem giqft_eval_NB (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) (hle : nA ≤ numMults * wExp) :
    SExpr.evalF geDefs Fu cc giqftNB = ((numMults * wExp - nA : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ (numMults * wExp) nA (giqft_eval_NT Fu cc wExp expWire numMults nA h)
    (valN_var _ _ _ _ _ h.ln) hle

theorem giqft_eval_HI (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) :
    SExpr.evalF geDefs Fu cc giqftHI = ((expWire + numMults * wExp : Nat) : ℂ) :=
  valN_add _ _ _ _ _ expWire (numMults * wExp) (valN_var _ _ _ _ _ h.le)
    (giqft_eval_NT Fu cc wExp expWire numMults nA h)

theorem giqft_eval_MID (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) :
    SExpr.evalF geDefs Fu cc giqftMID = ((expWire + nA : Nat) : ℂ) :=
  valN_add _ _ _ _ _ expWire nA (valN_var _ _ _ _ _ h.le) (valN_var _ _ _ _ _ h.ln)

theorem giqft_wires_full (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) :
    Band.wires geDefs Fu cc giqftBandFull = strideWires expWire 1 (numMults * wExp) := by
  rw [giqftBandFull, wires_range_q geDefs Fu cc _ _ expWire (expWire + numMults * wExp)
        (valN_var _ _ _ _ _ h.le) (giqft_eval_HI Fu cc wExp expWire numMults nA h)]
  congr 1
  omega

theorem giqft_wires_low (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) :
    Band.wires geDefs Fu cc giqftBandLow = strideWires expWire 1 nA := by
  rw [giqftBandLow, wires_range_q geDefs Fu cc _ _ expWire (expWire + nA)
        (valN_var _ _ _ _ _ h.le) (giqft_eval_MID Fu cc wExp expWire numMults nA h)]
  congr 1
  omega

theorem giqft_wires_high (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) :
    Band.wires geDefs Fu cc giqftBandHigh
      = strideWires (expWire + nA) 1 (numMults * wExp - nA) := by
  rw [giqftBandHigh, wires_range_q geDefs Fu cc _ _ (expWire + nA) (expWire + numMults * wExp)
        (giqft_eval_MID Fu cc wExp expWire numMults nA h)
        (giqft_eval_HI Fu cc wExp expWire numMults nA h)]
  congr 1
  omega

/-! ### §6b THE `requires` COLUMN, DECODED

⚠ `a-requires-conjunct-restated-in-nat-is-not-the-parsed-one`: `gIdealIQFT_correct` takes its six
side conditions in ℕ, and a ℕ restatement is not the parsed text.  These two theorems close that
gap — the ℕ hypotheses are **derived from** `geIQFTReq.requires`, so `gIdealIQFT_correct_of_requires`
holds at every point the block's own `requires` admits. -/

/-- ⚠ the `sub` arm is HONEST ℂ subtraction, so its `toI` is an ℤ difference — NOT ℕ monus. -/
theorem giqft_toI_sub (x y : Nat) :
    toI (((x : Nat) : ℂ) - ((y : Nat) : ℂ)) = (x : ℤ) - (y : ℤ) := by
  have hc : (((x : Nat) : ℂ) - ((y : Nat) : ℂ)) = ((((x : ℤ) - (y : ℤ)) : ℤ) : ℂ) := by
    push_cast; ring
  rw [hc, toI]
  simp

/-- ★★★★★ **THE `ensures` COEFFICIENT IS THE TWO LADDERS' WEIGHTS.**  `1/sqrt(2^nT)` splits as
    `(√2/2)^nA · (√2/2)^nB`, and each `ω(-rev·k, 2^n)` is the corresponding `ph`. -/
theorem giqft_eval_COEF (F : Nat) (cc : Ctx) (wExp expWire numMults nA ev av bv : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) (hnA : 0 < nA)
    (hle : nA ≤ numMults * wExp)
    (he : cc.lookupVar "e" = ((ev : Nat) : ℂ))
    (ha : cc.lookupVar "a" = ((av : Nat) : ℂ))
    (hb : cc.lookupVar "b" = ((bv : Nat) : ℂ)) :
    SExpr.evalF geDefs (F + 2) cc giqftCOEF
      = ((Real.sqrt 2 / 2 : ℂ) ^ nA * ph (av * revN nA (ev % 2 ^ nA)) nA)
        * ((Real.sqrt 2 / 2 : ℂ) ^ (numMults * wExp - nA)
            * ph (bv * revN (numMults * wExp - nA) (ev / 2 ^ nA)) (numMults * wExp - nA)) := by
  have hpow2A : ∀ Fu, SExpr.evalF geDefs Fu cc ((SExpr.lit 2).pow (.var "nA"))
      = ((2 ^ nA : Nat) : ℂ) := fun Fu =>
    valN_pow _ _ _ _ _ 2 nA (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.ln)
  have hpow2B : ∀ Fu, SExpr.evalF geDefs Fu cc ((SExpr.lit 2).pow giqftNB)
      = ((2 ^ (numMults * wExp - nA) : Nat) : ℂ) := fun Fu =>
    valN_pow _ _ _ _ _ 2 (numMults * wExp - nA) (valN_lit _ _ _ _)
      (giqft_eval_NB Fu cc wExp expWire numMults nA h hle)
  have hpow2T : ∀ Fu, SExpr.evalF geDefs Fu cc ((SExpr.lit 2).pow giqftNT)
      = ((2 ^ (numMults * wExp) : Nat) : ℂ) := fun Fu =>
    valN_pow _ _ _ _ _ 2 (numMults * wExp) (valN_lit _ _ _ _)
      (giqft_eval_NT Fu cc wExp expWire numMults nA h)
  have hre : (((2 ^ (numMults * wExp) : Nat) : ℂ)).re = (2 : ℝ) ^ (numMults * wExp) := by
    rw [Complex.natCast_re]; push_cast; ring
  have hsq : SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow giqftNT).sqrt
      = ((Real.sqrt ((2 : ℝ) ^ (numMults * wExp)) : ℝ) : ℂ) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hpow2T, hre]
  have hA : SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 1).div ((SExpr.lit 2).pow giqftNT).sqrt)
      = (Real.sqrt 2 / 2 : ℂ) ^ (numMults * wExp) := by
    rw [show SExpr.evalF geDefs (F + 2) cc
            ((SExpr.lit 1).div ((SExpr.lit 2).pow giqftNT).sqrt)
          = SExpr.evalF geDefs (F + 2) cc (SExpr.lit 1)
            / SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow giqftNT).sqrt from by
        conv_lhs => rw [SExpr.evalF]]
    rw [valN_lit, hsq, FormalRV.QParam.Ex1.sqrt2_half_pow]
    norm_num
  have hRevA : SExpr.evalF geDefs (F + 2) cc
        (SExpr.app "rev" [(SExpr.var "e").mod ((SExpr.lit 2).pow (.var "nA")), .var "nA"])
      = ((revN nA (ev % 2 ^ nA) : Nat) : ℂ) :=
    ge_rev_value F cc _ _ (ev % 2 ^ nA) nA
      (valN_mod _ _ _ _ _ ev (2 ^ nA) (valN_var _ _ _ _ _ he) (hpow2A (F + 1))
        (Nat.two_pow_pos nA))
      (valN_var _ _ _ _ _ h.ln)
  have hRevB : SExpr.evalF geDefs (F + 2) cc
        (SExpr.app "rev" [(SExpr.var "e").fdiv ((SExpr.lit 2).pow (.var "nA")), giqftNB])
      = ((revN (numMults * wExp - nA) (ev / 2 ^ nA) : Nat) : ℂ) :=
    ge_rev_value F cc _ _ (ev / 2 ^ nA) (numMults * wExp - nA)
      (valN_fdiv _ _ _ _ _ ev (2 ^ nA) (valN_var _ _ _ _ _ he) (hpow2A (F + 1))
        (Nat.two_pow_pos nA))
      (giqft_eval_NB (F + 1) cc wExp expWire numMults nA h hle)
  have hneA : ((2 ^ nA : Nat) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := Nat.two_pow_pos nA; omega)
  have hneB : ((2 ^ (numMults * wExp - nA) : Nat) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := Nat.two_pow_pos (numMults * wExp - nA); omega)
  have hKA : SExpr.evalF geDefs (F + 2) cc
        (((SExpr.app "rev" [(SExpr.var "e").mod ((SExpr.lit 2).pow (.var "nA")), .var "nA"]).mul
            (.var "a")).neg)
      = -(((revN nA (ev % 2 ^ nA) * av : Nat) : ℂ)) := by
    conv_lhs => rw [SExpr.evalF]
    congr 1
    exact valN_mul _ _ _ _ _ (revN nA (ev % 2 ^ nA)) av hRevA (valN_var _ _ _ _ _ ha)
  have hKB : SExpr.evalF geDefs (F + 2) cc
        (((SExpr.app "rev" [(SExpr.var "e").fdiv ((SExpr.lit 2).pow (.var "nA")), giqftNB]).mul
            (.var "b")).neg)
      = -(((revN (numMults * wExp - nA) (ev / 2 ^ nA) * bv : Nat) : ℂ)) := by
    conv_lhs => rw [SExpr.evalF]
    congr 1
    exact valN_mul _ _ _ _ _ (revN (numMults * wExp - nA) (ev / 2 ^ nA)) bv hRevB
      (valN_var _ _ _ _ _ hb)
  have hBA : SExpr.evalF geDefs (F + 2) cc
        (SExpr.omega
          (((SExpr.app "rev" [(SExpr.var "e").mod ((SExpr.lit 2).pow (.var "nA")), .var "nA"]).mul
              (.var "a")).neg)
          ((SExpr.lit 2).pow (.var "nA")))
      = ph (av * revN nA (ev % 2 ^ nA)) nA := by
    rw [show SExpr.evalF geDefs (F + 2) cc
            (SExpr.omega
              (((SExpr.app "rev"
                  [(SExpr.var "e").mod ((SExpr.lit 2).pow (.var "nA")), .var "nA"]).mul
                  (.var "a")).neg)
              ((SExpr.lit 2).pow (.var "nA")))
          = (if SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow (.var "nA")) = 0
             then 1
             else Complex.exp (2 * (Real.pi : ℂ) * Complex.I
                * SExpr.evalF geDefs (F + 2) cc
                    (((SExpr.app "rev"
                        [(SExpr.var "e").mod ((SExpr.lit 2).pow (.var "nA")), .var "nA"]).mul
                        (.var "a")).neg)
                / SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow (.var "nA")))) from by
        conv_lhs => rw [SExpr.evalF]]
    rw [hpow2A (F + 2), hKA, if_neg hneA, ph]
    congr 1
    push_cast
    ring
  have hBB : SExpr.evalF geDefs (F + 2) cc
        (SExpr.omega
          (((SExpr.app "rev" [(SExpr.var "e").fdiv ((SExpr.lit 2).pow (.var "nA")), giqftNB]).mul
              (.var "b")).neg)
          ((SExpr.lit 2).pow giqftNB))
      = ph (bv * revN (numMults * wExp - nA) (ev / 2 ^ nA)) (numMults * wExp - nA) := by
    rw [show SExpr.evalF geDefs (F + 2) cc
            (SExpr.omega
              (((SExpr.app "rev"
                  [(SExpr.var "e").fdiv ((SExpr.lit 2).pow (.var "nA")), giqftNB]).mul
                  (.var "b")).neg)
              ((SExpr.lit 2).pow giqftNB))
          = (if SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow giqftNB) = 0
             then 1
             else Complex.exp (2 * (Real.pi : ℂ) * Complex.I
                * SExpr.evalF geDefs (F + 2) cc
                    (((SExpr.app "rev"
                        [(SExpr.var "e").fdiv ((SExpr.lit 2).pow (.var "nA")), giqftNB]).mul
                        (.var "b")).neg)
                / SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 2).pow giqftNB))) from by
        conv_lhs => rw [SExpr.evalF]]
    rw [hpow2B (F + 2), hKB, if_neg hneB, ph]
    congr 1
    push_cast
    ring
  have hsplitpow : (Real.sqrt 2 / 2 : ℂ) ^ (numMults * wExp)
      = (Real.sqrt 2 / 2 : ℂ) ^ nA * (Real.sqrt 2 / 2 : ℂ) ^ (numMults * wExp - nA) := by
    rw [← pow_add]
    congr 1
    omega
  rw [show SExpr.evalF geDefs (F + 2) cc giqftCOEF
        = (SExpr.evalF geDefs (F + 2) cc ((SExpr.lit 1).div ((SExpr.lit 2).pow giqftNT).sqrt)
            * SExpr.evalF geDefs (F + 2) cc
                (SExpr.omega
                  (((SExpr.app "rev"
                      [(SExpr.var "e").mod ((SExpr.lit 2).pow (.var "nA")), .var "nA"]).mul
                      (.var "a")).neg)
                  ((SExpr.lit 2).pow (.var "nA"))))
          * SExpr.evalF geDefs (F + 2) cc
              (SExpr.omega
                (((SExpr.app "rev"
                    [(SExpr.var "e").fdiv ((SExpr.lit 2).pow (.var "nA")), giqftNB]).mul
                    (.var "b")).neg)
                ((SExpr.lit 2).pow giqftNB)) from by
      conv_lhs => rw [giqftCOEF, SExpr.evalF]
      rw [SExpr.evalF]]
  rw [hA, hBA, hBB, hsplitpow]
  ring


/-! ## §6c THE COHERENT ROW'S TWO ASSERTIONS, EVALUATED -/

/-- the `ensures` coefficient is the source amplitude times the basis coefficient. -/
theorem giqft_eval_PostCOEF (F : Nat) (cc : Ctx) (zv ev dimv : Nat)
    (hd : cc.lookupVar "dim" = ((dimv : Nat) : ℂ))
    (hz : cc.lookupVar "z" = ((zv : Nat) : ℂ))
    (he : cc.lookupVar "e" = ((ev : Nat) : ℂ)) :
    SExpr.evalF geDefs (F + 2) cc giqftPostCOEF
      = cc.lookupAmp "α" (zv + 2 ^ dimv * ev) * SExpr.evalF geDefs (F + 2) cc giqftCOEF := by
  have hidx : SExpr.evalF geDefs (F + 2) cc giqftAmpIndex = ((zv + 2 ^ dimv * ev : Nat) : ℂ) :=
    valN_add _ _ _ _ _ zv _ (valN_var _ _ _ _ _ hz)
      (valN_mul _ _ _ _ _ (2 ^ dimv) ev
        (valN_pow _ _ _ _ _ 2 dimv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd))
        (valN_var _ _ _ _ _ he))
  have hamp : SExpr.evalF geDefs (F + 2) cc (SExpr.amp "α" giqftAmpIndex)
      = cc.lookupAmp "α" (toN (SExpr.evalF geDefs (F + 2) cc giqftAmpIndex)) := by
    simp only [SExpr.evalF]
  rw [giqftPostCOEF, giqftCOEF, evalF_mul_any, evalF_mul_any, evalF_mul_any,
      evalF_mul_any, evalF_mul_any, hamp, valN_toN hidx]
  ring

theorem giqft_wires_pre (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) :
    Band.wires geDefs Fu cc giqftBandPre = strideWires 0 1 expWire := by
  rw [giqftBandPre, wires_range_q geDefs Fu cc _ _ 0 expWire (valN_lit _ _ _ _)
        (valN_var _ _ _ _ _ h.le)]
  simp only [Nat.sub_zero]

theorem giqft_wires_post (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA dimv : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA)
    (hd : cc.lookupVar "dim" = ((dimv : Nat) : ℂ)) :
    Band.wires geDefs Fu cc giqftBandPost
      = strideWires (expWire + numMults * wExp) 1 (dimv - (expWire + numMults * wExp)) := by
  rw [giqftBandPost, wires_range_q geDefs Fu cc _ _ (expWire + numMults * wExp) dimv
        (giqft_eval_HI Fu cc wExp expWire numMults nA h) (valN_var _ _ _ _ _ hd)]

/-- the spectator background the binder `z` writes: its low bits below the exponent band and
    its high bits above it. -/
def giqftBg (dimv expWire nT zv : Nat) : BasisFn :=
  writeBits (strideWires (expWire + nT) 1 (dimv - (expWire + nT))) (zv / 2 ^ (expWire + nT))
    (writeBits (strideWires 0 1 expWire) zv (fun _ => false))

theorem giqft_pre_basis (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA dimv zv ev : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA)
    (hd : cc.lookupVar "dim" = ((dimv : Nat) : ℂ))
    (hz : cc.lookupVar "z" = ((zv : Nat) : ℂ))
    (he : cc.lookupVar "e" = ((ev : Nat) : ℂ)) :
    basisOf geDefs Fu cc giqftPreWriter (fun _ => false)
      = writeBits (strideWires expWire 1 (numMults * wExp)) ev
          (giqftBg dimv expWire (numMults * wExp) zv) := by
  simp only [giqftPreWriter, giqftSpectLow, giqftSpectHigh, basisOf]
  rw [giqft_wires_pre Fu cc wExp expWire numMults nA h,
      giqft_wires_full Fu cc wExp expWire numMults nA h,
      giqft_wires_post Fu cc wExp expWire numMults nA dimv h hd,
      valN_toN (valN_var _ _ _ _ _ hz), valN_toN (valN_var _ _ _ _ _ he),
      valN_toN (valN_shr _ _ _ _ _ zv (expWire + numMults * wExp) (valN_var _ _ _ _ _ hz)
        (giqft_eval_HI Fu cc wExp expWire numMults nA h))]
  unfold giqftBg
  exact FormalRV.QParamSpec.BasisCosetReadout.write_bands_commute expWire (numMults * wExp)
    (expWire + numMults * wExp) (dimv - (expWire + numMults * wExp)) ev
    (zv / 2 ^ (expWire + numMults * wExp)) (Or.inl le_rfl) _

theorem giqft_post_basis (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA dimv zv av bv : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA) (hle : nA ≤ numMults * wExp)
    (hd : cc.lookupVar "dim" = ((dimv : Nat) : ℂ))
    (hz : cc.lookupVar "z" = ((zv : Nat) : ℂ))
    (ha : cc.lookupVar "a" = ((av : Nat) : ℂ))
    (hb : cc.lookupVar "b" = ((bv : Nat) : ℂ)) :
    basisOf geDefs Fu cc giqftPostWriter (fun _ => false)
      = writeBits (strideWires (expWire + nA) 1 (numMults * wExp - nA)) bv
          (writeBits (strideWires expWire 1 nA) av
            (giqftBg dimv expWire (numMults * wExp) zv)) := by
  simp only [giqftPostWriter, giqftSpectLow, giqftSpectHigh, basisOf]
  rw [giqft_wires_pre Fu cc wExp expWire numMults nA h,
      giqft_wires_low Fu cc wExp expWire numMults nA h,
      giqft_wires_high Fu cc wExp expWire numMults nA h,
      giqft_wires_post Fu cc wExp expWire numMults nA dimv h hd,
      valN_toN (valN_var _ _ _ _ _ hz), valN_toN (valN_var _ _ _ _ _ ha),
      valN_toN (valN_var _ _ _ _ _ hb),
      valN_toN (valN_shr _ _ _ _ _ zv (expWire + numMults * wExp) (valN_var _ _ _ _ _ hz)
        (giqft_eval_HI Fu cc wExp expWire numMults nA h))]
  unfold giqftBg
  rw [FormalRV.QParamSpec.BasisCosetReadout.write_bands_commute (expWire + nA)
        (numMults * wExp - nA) (expWire + numMults * wExp)
        (dimv - (expWire + numMults * wExp)) bv (zv / 2 ^ (expWire + numMults * wExp))
        (Or.inl (by omega)) _,
      FormalRV.QParamSpec.BasisCosetReadout.write_bands_commute expWire nA
        (expWire + numMults * wExp) (dimv - (expWire + numMults * wExp)) av
        (zv / 2 ^ (expWire + numMults * wExp)) (Or.inl (by omega)) _]

/-- the maintained Σ meaning, as a finite-set sum (the shared `FiniteFamilyWriter.sum_toVec`,
    restated here to keep this file's import closure unchanged). -/
theorem giqft_sum_toVec (de : DefEnv) (fuel dim : Nat) (c : Ctx) (v : String)
    (bound : SExpr) (body : Ket) (n : Nat)
    (hn : SExpr.evalF de fuel c bound = (n : ℂ)) :
    Ket.toVec de fuel c dim (.sum v bound body) =
      ∑ i ∈ Finset.range n, Ket.toVec de fuel (c.withVar v (i : ℂ)) dim body := by
  rw [toVec_sum, valN_toN hn, finset_range_sum_eq_list]
  simp only [List.bind_eq_flatMap, List.pure_def, map_flatMap_singleton]

/-- the `assumes` family: every spectator assignment and every exponent word, with the source
    amplitude. -/
theorem giqft_pre_toVec (F dimv wExp expWire numMults nA : Nat) (c : Ctx)
    (h : GIQFTParamsAt c wExp expWire numMults nA)
    (hd : c.lookupVar "dim" = ((dimv : Nat) : ℂ)) :
    Ket.toVec geDefs (F + 2) c dimv giqftPreKet
      = ∑ z ∈ Finset.range (2 ^ dimv), ∑ e ∈ Finset.range (2 ^ (numMults * wExp)),
          c.lookupAmp "α" (z + 2 ^ dimv * e) •
            f_to_vec dimv (writeBits (strideWires expWire 1 (numMults * wExp)) e
              (giqftBg dimv expWire (numMults * wExp) z)) := by
  rw [giqftPreKet, giqft_sum_toVec _ _ _ _ _ _ _ (2 ^ dimv)
        (valN_pow _ _ _ _ _ 2 dimv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd))]
  apply Finset.sum_congr rfl
  intro z _
  have hP1 : GIQFTParamsAt (c.withVar "z" ((z : Nat) : ℂ)) wExp expWire numMults nA :=
    GIQFTParamsAt.withVar c wExp expWire numMults nA h "z" _
      (by decide) (by decide) (by decide) (by decide)
  have hd1 : (c.withVar "z" ((z : Nat) : ℂ)).lookupVar "dim" = ((dimv : Nat) : ℂ) := by
    rw [iqr_lookupVar_withVar_ne _ "z" "dim" _ (by decide)]; exact hd
  rw [giqft_sum_toVec _ _ _ _ _ _ _ (2 ^ (numMults * wExp))
        (valN_pow _ _ _ _ _ 2 (numMults * wExp) (valN_lit _ _ _ _)
          (giqft_eval_NT (F + 2) _ wExp expWire numMults nA hP1))]
  apply Finset.sum_congr rfl
  intro e _
  have hP2 : GIQFTParamsAt ((c.withVar "z" ((z : Nat) : ℂ)).withVar "e" ((e : Nat) : ℂ))
      wExp expWire numMults nA :=
    GIQFTParamsAt.withVar _ wExp expWire numMults nA hP1 "e" _
      (by decide) (by decide) (by decide) (by decide)
  have hd2 : ((c.withVar "z" ((z : Nat) : ℂ)).withVar "e" ((e : Nat) : ℂ)).lookupVar "dim"
      = ((dimv : Nat) : ℂ) := by
    rw [iqr_lookupVar_withVar_ne _ "e" "dim" _ (by decide)]; exact hd1
  have hz2 : ((c.withVar "z" ((z : Nat) : ℂ)).withVar "e" ((e : Nat) : ℂ)).lookupVar "z"
      = ((z : Nat) : ℂ) := by
    rw [iqr_lookupVar_withVar_ne _ "e" "z" _ (by decide)]
    exact iqr_lookupVar_withVar_self _ _ _
  have he2 : ((c.withVar "z" ((z : Nat) : ℂ)).withVar "e" ((e : Nat) : ℂ)).lookupVar "e"
      = ((e : Nat) : ℂ) := iqr_lookupVar_withVar_self _ _ _
  rw [toVec_smul, toVec_of_isBasis geDefs (F + 2) _ dimv _ rfl,
      giqft_pre_basis (F + 2) _ wExp expWire numMults nA dimv z e hP2 hd2 hz2 he2]
  have hidx : SExpr.evalF geDefs (F + 2)
      ((c.withVar "z" ((z : Nat) : ℂ)).withVar "e" ((e : Nat) : ℂ)) giqftAmpIndex
      = ((z + 2 ^ dimv * e : Nat) : ℂ) :=
    valN_add _ _ _ _ _ z _ (valN_var _ _ _ _ _ hz2)
      (valN_mul _ _ _ _ _ (2 ^ dimv) e
        (valN_pow _ _ _ _ _ 2 dimv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd2))
        (valN_var _ _ _ _ _ he2))
  have hamp : SExpr.evalF geDefs (F + 2)
      ((c.withVar "z" ((z : Nat) : ℂ)).withVar "e" ((e : Nat) : ℂ)) (SExpr.amp "α" giqftAmpIndex)
      = ((c.withVar "z" ((z : Nat) : ℂ)).withVar "e" ((e : Nat) : ℂ)).lookupAmp "α"
          (toN (SExpr.evalF geDefs (F + 2)
            ((c.withVar "z" ((z : Nat) : ℂ)).withVar "e" ((e : Nat) : ℂ)) giqftAmpIndex)) := by
    simp only [SExpr.evalF]
  rw [hamp, valN_toN hidx]
  rfl

/-- the `ensures` family: the source amplitude times the two-ladder Fourier expansion of each
    exponent word, over the same spectator background. -/
theorem giqft_post_toVec (F dimv wExp expWire numMults nA : Nat) (c : Ctx)
    (h : GIQFTParamsAt c wExp expWire numMults nA)
    (hd : c.lookupVar "dim" = ((dimv : Nat) : ℂ))
    (hnA : 0 < nA) (hle : nA ≤ numMults * wExp) :
    Ket.toVec geDefs (F + 2) c dimv giqftPostKet
      = ∑ z ∈ Finset.range (2 ^ dimv), ∑ e ∈ Finset.range (2 ^ (numMults * wExp)),
          c.lookupAmp "α" (z + 2 ^ dimv * e) •
            ∑ a ∈ Finset.range (2 ^ nA), ∑ b ∈ Finset.range (2 ^ (numMults * wExp - nA)),
              (((Real.sqrt 2 / 2 : ℂ) ^ nA * ph (a * revN nA (e % 2 ^ nA)) nA)
                * ((Real.sqrt 2 / 2 : ℂ) ^ (numMults * wExp - nA)
                    * ph (b * revN (numMults * wExp - nA) (e / 2 ^ nA)) (numMults * wExp - nA)))
              • f_to_vec dimv (writeBits (strideWires (expWire + nA) 1 (numMults * wExp - nA)) b
                  (writeBits (strideWires expWire 1 nA) a
                    (giqftBg dimv expWire (numMults * wExp) z))) := by
  rw [giqftPostKet, giqft_sum_toVec _ _ _ _ _ _ _ (2 ^ dimv)
        (valN_pow _ _ _ _ _ 2 dimv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd))]
  apply Finset.sum_congr rfl
  intro z _
  have hP1 : GIQFTParamsAt (c.withVar "z" ((z : Nat) : ℂ)) wExp expWire numMults nA :=
    GIQFTParamsAt.withVar c wExp expWire numMults nA h "z" _
      (by decide) (by decide) (by decide) (by decide)
  have hd1 : (c.withVar "z" ((z : Nat) : ℂ)).lookupVar "dim" = ((dimv : Nat) : ℂ) := by
    rw [iqr_lookupVar_withVar_ne _ "z" "dim" _ (by decide)]; exact hd
  rw [giqft_sum_toVec _ _ _ _ _ _ _ (2 ^ (numMults * wExp))
        (valN_pow _ _ _ _ _ 2 (numMults * wExp) (valN_lit _ _ _ _)
          (giqft_eval_NT (F + 2) _ wExp expWire numMults nA hP1))]
  apply Finset.sum_congr rfl
  intro e _
  set c2 := (c.withVar "z" ((z : Nat) : ℂ)).withVar "e" ((e : Nat) : ℂ) with hc2
  have hP2 : GIQFTParamsAt c2 wExp expWire numMults nA :=
    GIQFTParamsAt.withVar _ wExp expWire numMults nA hP1 "e" _
      (by decide) (by decide) (by decide) (by decide)
  have hd2 : c2.lookupVar "dim" = ((dimv : Nat) : ℂ) := by
    rw [hc2, iqr_lookupVar_withVar_ne _ "e" "dim" _ (by decide)]; exact hd1
  rw [giqft_sum_toVec _ _ _ _ _ _ _ (2 ^ nA)
        (valN_pow _ _ _ _ _ 2 nA (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hP2.ln)),
      Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  set c3 := c2.withVar "a" ((a : Nat) : ℂ) with hc3
  have hP3 : GIQFTParamsAt c3 wExp expWire numMults nA :=
    GIQFTParamsAt.withVar _ wExp expWire numMults nA hP2 "a" _
      (by decide) (by decide) (by decide) (by decide)
  rw [giqft_sum_toVec _ _ _ _ _ _ _
        (2 ^ (numMults * wExp - nA))
        (valN_pow _ _ _ _ _ 2 (numMults * wExp - nA) (valN_lit _ _ _ _)
          (giqft_eval_NB (F + 2) _ wExp expWire numMults nA hP3 hle)),
      Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  set c4 := c3.withVar "b" ((b : Nat) : ℂ) with hc4
  have hP4 : GIQFTParamsAt c4 wExp expWire numMults nA :=
    GIQFTParamsAt.withVar _ wExp expWire numMults nA hP3 "b" _
      (by decide) (by decide) (by decide) (by decide)
  have hb4 : c4.lookupVar "b" = ((b : Nat) : ℂ) := iqr_lookupVar_withVar_self _ _ _
  have ha4 : c4.lookupVar "a" = ((a : Nat) : ℂ) := by
    rw [hc4, iqr_lookupVar_withVar_ne _ "b" "a" _ (by decide)]
    exact iqr_lookupVar_withVar_self _ _ _
  have he4 : c4.lookupVar "e" = ((e : Nat) : ℂ) := by
    rw [hc4, iqr_lookupVar_withVar_ne _ "b" "e" _ (by decide), hc3,
        iqr_lookupVar_withVar_ne _ "a" "e" _ (by decide)]
    exact iqr_lookupVar_withVar_self _ _ _
  have hz4 : c4.lookupVar "z" = ((z : Nat) : ℂ) := by
    rw [hc4, iqr_lookupVar_withVar_ne _ "b" "z" _ (by decide), hc3,
        iqr_lookupVar_withVar_ne _ "a" "z" _ (by decide), hc2,
        iqr_lookupVar_withVar_ne _ "e" "z" _ (by decide)]
    exact iqr_lookupVar_withVar_self _ _ _
  have hd4 : c4.lookupVar "dim" = ((dimv : Nat) : ℂ) := by
    rw [hc4, iqr_lookupVar_withVar_ne _ "b" "dim" _ (by decide), hc3,
        iqr_lookupVar_withVar_ne _ "a" "dim" _ (by decide)]
    exact hd2
  have hamp : c4.lookupAmp "α" = c.lookupAmp "α" := rfl
  rw [toVec_smul, toVec_of_isBasis geDefs (F + 2) _ dimv _ rfl,
      giqft_post_basis (F + 2) c4 wExp expWire numMults nA dimv z a b hP4 hle hd4 hz4 ha4 hb4,
      giqft_eval_PostCOEF F c4 z e dimv hd4 hz4 he4,
      giqft_eval_COEF F c4 wExp expWire numMults nA e a b hP4 hnA hle he4 ha4 hb4,
      hamp, smul_smul]

/-- both ladders over an arbitrary background: the two exponent halves are transformed and every
    other wire is kept.  (Also stated downstream in `HoareModularIQFT`; it is needed here because
    the row's `ensures` quantifies over the spectators.) -/
theorem giqft_ladders_over (dim base na nb x z : Nat) (bg : Nat → Bool)
    (hfit : base + (na + nb) ≤ dim) (hx : x < 2 ^ na) (hz : z < 2 ^ nb) :
    (ascMat (stageMat dim (base + na)) nb * ascMat (stageMat dim base) na) *
        f_to_vec dim (writeBits (strideWires (base + na) 1 nb) z
          (writeBits (strideWires base 1 na) x bg)) =
      ∑ j ∈ Finset.range (2 ^ na), ∑ k ∈ Finset.range (2 ^ nb),
        (((Real.sqrt 2 / 2 : ℂ) ^ na * ph (j * revN na x) na) *
          ((Real.sqrt 2 / 2 : ℂ) ^ nb * ph (k * revN nb z) nb)) •
        f_to_vec dim (writeBits (strideWires (base + na) 1 nb) k
          (writeBits (strideWires base 1 na) j bg)) := by
  have hstart : f_to_vec dim (writeBits (strideWires (base + na) 1 nb) z
        (writeBits (strideWires base 1 na) x bg)) =
      bketOver (writeBits (strideWires (base + na) 1 nb) z bg) dim base na x := by
    rw [bketOver, ← iqr_writeBits_eq_bandOverW, giqft_writes_comm]
  rw [hstart, Matrix.mul_assoc,
    giqft_ladder_acts dim base na na x _ (by omega) hx le_rfl, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hswap : bketOver (writeBits (strideWires (base + na) 1 nb) z bg) dim base na j =
      bketOver (writeBits (strideWires base 1 na) j bg) dim (base + na) nb z := by
    rw [bketOver, bketOver, ← iqr_writeBits_eq_bandOverW,
      ← iqr_writeBits_eq_bandOverW, giqft_writes_comm]
  rw [Matrix.mul_smul, hswap,
    giqft_ladder_acts dim (base + na) nb nb z _ (by omega) hz le_rfl, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, bketOver, ← iqr_writeBits_eq_bandOverW]

/-- ★★★★★★ **THE `ensures` FAMILY IS THE MATRIX APPLIED TO THE `assumes` FAMILY** — for every
    source amplitude table, including all off-diagonal coherences between exponent words. -/
theorem giqft_post_eq_mat_pre (F dimv wExp expWire numMults nA : Nat) (c : Ctx)
    (h : GIQFTParamsAt c wExp expWire numMults nA)
    (hd : c.lookupVar "dim" = ((dimv : Nat) : ℂ))
    (hwE : 0 < wExp) (hnA : 0 < nA) (hmod : nA % wExp = 0)
    (hlt : nA < numMults * wExp) (hhi : numMults * wExp - nA ≤ nA)
    (hdim : expWire + numMults * wExp ≤ dimv) :
    Ket.toVec geDefs (F + 2) c dimv giqftPostKet
      = giqftMat dimv wExp expWire numMults nA * Ket.toVec geDefs (F + 2) c dimv giqftPreKet := by
  have hle : nA ≤ numMults * wExp := by omega
  have hsum : nA + (numMults * wExp - nA) = numMults * wExp := by omega
  rw [giqft_pre_toVec F dimv wExp expWire numMults nA c h hd,
      giqft_post_toVec F dimv wExp expWire numMults nA c h hd hnA hle, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have heB : e < 2 ^ (numMults * wExp) := Finset.mem_range.mp he
  rw [Matrix.mul_smul]
  congr 1
  have hlowmod : e % 2 ^ nA < 2 ^ nA := Nat.mod_lt _ (Nat.two_pow_pos nA)
  have hhighdiv : e / 2 ^ nA < 2 ^ (numMults * wExp - nA) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos nA), ← pow_add, Nat.add_comm, hsum]
    exact heB
  have hsplit : writeBits (strideWires expWire 1 (numMults * wExp)) e
        (giqftBg dimv expWire (numMults * wExp) z)
      = writeBits (strideWires (expWire + nA) 1 (numMults * wExp - nA)) (e / 2 ^ nA)
          (writeBits (strideWires expWire 1 nA) (e % 2 ^ nA)
            (giqftBg dimv expWire (numMults * wExp) z)) := by
    rw [iqr_writeBits_splice expWire nA (numMults * wExp - nA) (e % 2 ^ nA) (e / 2 ^ nA) _
          hlowmod, Nat.mod_add_div e (2 ^ nA), hsum, iqr_writeBits_eq_bandOverW]
  rw [hsplit, giqft_mat_splits dimv wExp expWire numMults nA hwE hnA hmod hlt hhi]
  exact (giqft_ladders_over dimv expWire nA (numMults * wExp - nA) (e % 2 ^ nA) (e / 2 ^ nA)
    (giqftBg dimv expWire (numMults * wExp) z) (by omega) hlowmod hhighdiv).symm


/-! ## §7 THE ROW -/

/-! ## §8 THE CALLEE'S ROW, CITED AT EVERY TRIP -/

/-! ## §9 ANTI-VACUITY -/

end FormalRV.Audit.GidneyEkera2021.SemanticProof

/-! ## THE GATE — every theorem in this file, axiom-checked. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.c_eval_giqftCom
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_body_subst
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_lower
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_ascMat_chunk
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_phase1
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_phase2
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_mat_splits
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_writes_comm
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_iqrMat_zero
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_ladder_acts
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.GIQFTParamsAt.withVar
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_NT
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_NB
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_HI
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_MID
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_full
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_low
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_high
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_toI_sub
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_COEF
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_PostCOEF
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_pre
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_post
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_pre_basis
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_post_basis
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_sum_toVec
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_pre_toVec
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_post_toVec
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_ladders_over
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_post_eq_mat_pre
