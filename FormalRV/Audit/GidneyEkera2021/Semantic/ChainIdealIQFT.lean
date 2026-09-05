import FormalRV.Audit.GidneyEkera2021.Semantic.IdealIQFTRead
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `FormalRV.Audit.GidneyEkera2021.Semantic.ChainIdealIQFT` — `gIdealIQFT`'s row, from its loop

★★★★★★ **THE IQFT ARM'S TOP GADGET.**  `60_GE2021.prog`'s

    gadget gIdealIQFT[q: expWire + numMults*wExp](wExp, expWire, numMults, nA):
      for 0 ≤ m < numMults:
        gIdealIQFTRead(wExp, expWire, m, nA) @ id()

and the block proved here is that file's own `spec gIdealIQFT:`, read off disk by
`qparmspec_def geIQFTReq from "…/60_GE2021.prog"` — never a hand-built `SpecBlock`.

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

theorem giqft_body_subst (wExp expWire numMults nA : Nat) (eenv : VarEnv)
    (wExpE expWireE nmE nAE : GExpr)
    (hw : wExpE.eval eenv [] = wExp) (he : expWireE.eval eenv [] = expWire)
    (hnm : nmE.eval eenv [] = numMults) (hn : nAE.eval eenv [] = nA) :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gIdealIQFT" = some d
      ∧ d.body.substE (d.params.zip
          ([wExpE, expWireE, nmE, nAE].map (fun e => GExpr.lit (e.eval eenv []))))
        = Circ.forRange "m" (.lit 0) (.lit numMults)
            (Circ.call "gIdealIQFTRead"
              [.lit wExp, .lit expWire, .var "m", .lit nA] MapExpr.idM) :=
  ⟨_, rfl, by rw [← hw, ← he, ← hnm, ← hn]; rfl⟩

/-- ★★★★★★ **THE PARSED CALL LOWERS TO A FOLD OF THE CALLEE'S CIRCUITS.**  Trip `m` is produced by
    `iqr_lower`, the callee's own lowering theorem — this file never opens `gIdealIQFTRead`'s
    body. -/
theorem giqft_lower (dim wExp expWire numMults nA f : Nat) (venv eenv : VarEnv)
    (wExpE expWireE nmE nAE : GExpr) (mp : MapExpr) (hmp : mp.isId = true)
    (hw : wExpE.eval eenv [] = wExp) (he : expWireE.eval eenv [] = expWire)
    (hnm : nmE.eval eenv [] = numMults) (hn : nAE.eval eenv [] = nA) :
    Circ.toBaseCom [] dim
      (elabAt geGadgets [] (f + 8) eenv
        (Circ.call "gIdealIQFT" [wExpE, expWireE, nmE, nAE] mp))
      venv 0
    = some (giqftCom dim wExp expWire numMults nA) := by
  obtain ⟨d, hfind, hsub⟩ := giqft_body_subst wExp expWire numMults nA eenv wExpE expWireE nmE nAE
    hw he hnm hn
  rw [show f + 8 = (f + 7) + 1 from rfl,
      FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := []) (f := f + 7)
        (env := eenv) (h := hfind) (args := [wExpE, expWireE, nmE, nAE]) (hm := hmp), hsub,
      show f + 7 = (f + 6) + 1 from rfl, FormalRV.QParam.elab_forRange]
  show Circ.toBaseCom [] dim
      (unrollAsc (fun k => elabAt geGadgets [] (f + 6) (("m", 0 + k) :: eenv)
        (Circ.call "gIdealIQFTRead"
          [.lit wExp, .lit expWire, .var "m", .lit nA] MapExpr.idM)) (numMults - 0)) venv 0 = _
  simp only [Nat.sub_zero, Nat.zero_add]
  exact FormalRV.QParamSpec.BasisRail.toBaseCom_unrollAsc [] dim venv 0 _
    (fun k => iqrCom dim (expWire + iqrFloor wExp k nA) (iqrDepth wExp k nA) wExp)
    (fun k => iqr_lower dim wExp expWire k nA f venv (("m", k) :: eenv)
      (.lit wExp) (.lit expWire) (.var "m") (.lit nA) MapExpr.idM rfl rfl rfl rfl rfl)
    numMults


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
  funext w
  by_cases h1 : ∃ i, i < D ∧ w = b + 1 * i
  · obtain ⟨i, hi, rfl⟩ := h1
    rw [writeBits_stride_off (b + D) 1 z wd _ (b + 1 * i) (fun j hj => by omega),
        writeBits_stride_at b 1 x (by omega) D _ i hi,
        writeBits_stride_at b 1 x (by omega) D _ i hi]
  · by_cases h2 : ∃ j, j < wd ∧ w = b + D + 1 * j
    · obtain ⟨j, hj, rfl⟩ := h2
      rw [writeBits_stride_at (b + D) 1 z (by omega) wd _ j hj,
          writeBits_stride_off b 1 x D _ (b + D + 1 * j) (fun i hi => by omega),
          writeBits_stride_at (b + D) 1 z (by omega) wd _ j hj]
    · push_neg at h1 h2
      rw [writeBits_stride_off (b + D) 1 z wd _ w (fun j hj => by have := h2 j hj; omega),
          writeBits_stride_off b 1 x D _ w (fun i hi => by have := h1 i hi; omega),
          writeBits_stride_off b 1 x D _ w (fun i hi => by have := h1 i hi; omega),
          writeBits_stride_off (b + D) 1 z wd _ w (fun j hj => by have := h2 j hj; omega)]

/-- ★ a full-width band write IS the low write over the high write. -/
theorem giqft_pre_split (b D wd x z : Nat) (hx : x < 2 ^ D) :
    writeBits (strideWires b 1 (D + wd)) (x + 2 ^ D * z) (fun _ => false)
      = writeBits (strideWires b 1 D) x
          (writeBits (strideWires (b + D) 1 wd) z (fun _ => false)) := by
  rw [iqr_writeBits_eq_bandOverW, ← iqr_writeBits_splice b D wd x z _ hx, giqft_writes_comm]

/-- ★ ONE basis assignment, read as a band at `b` over a high background, or as a band at `b+D`
    over a low background. -/
theorem giqft_bket_swap (dim b D wd a z : Nat) :
    bketOver (writeBits (strideWires (b + D) 1 wd) z (fun _ => false)) dim b D a
      = bketOver (writeBits (strideWires b 1 D) a (fun _ => false)) dim (b + D) wd z := by
  rw [bketOver, bketOver, ← iqr_writeBits_eq_bandOverW, ← iqr_writeBits_eq_bandOverW,
      giqft_writes_comm]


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

/-- ★★★★★★ **THE TWO LADDERS, ON THE CALLER'S OWN INPUT.**  The double sum of `gIdealIQFT`'s
    `ensures`, produced by two applications of the callee's action lemma. -/
theorem giqft_acts (dim expWire nA nB ev : Nat)
    (hdim : expWire + (nA + nB) ≤ dim) (hev : ev < 2 ^ (nA + nB)) :
    (ascMat (stageMat dim (expWire + nA)) nB * ascMat (stageMat dim expWire) nA)
      * f_to_vec dim (writeBits (strideWires expWire 1 (nA + nB)) ev (fun _ => false))
    = ∑ a ∈ Finset.range (2 ^ nA), ∑ b ∈ Finset.range (2 ^ nB),
        (((Real.sqrt 2 / 2 : ℂ) ^ nA * ph (a * revN nA (ev % 2 ^ nA)) nA)
          * ((Real.sqrt 2 / 2 : ℂ) ^ nB * ph (b * revN nB (ev / 2 ^ nA)) nB))
        • f_to_vec dim (writeBits (strideWires (expWire + nA) 1 nB) b
            (writeBits (strideWires expWire 1 nA) a (fun _ => false))) := by
  have hlowmod : ev % 2 ^ nA < 2 ^ nA := Nat.mod_lt _ (Nat.two_pow_pos nA)
  have hhighdiv : ev / 2 ^ nA < 2 ^ nB := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos nA), ← pow_add, Nat.add_comm nB nA]
    exact hev
  have hstart : f_to_vec dim (writeBits (strideWires expWire 1 (nA + nB)) ev (fun _ => false))
      = bketOver (writeBits (strideWires (expWire + nA) 1 nB) (ev / 2 ^ nA) (fun _ => false))
          dim expWire nA (ev % 2 ^ nA) := by
    rw [bketOver, ← iqr_writeBits_eq_bandOverW,
        ← giqft_pre_split expWire nA nB (ev % 2 ^ nA) (ev / 2 ^ nA) hlowmod,
        Nat.mod_add_div ev (2 ^ nA)]
  rw [hstart, Matrix.mul_assoc,
      giqft_ladder_acts dim expWire nA nA (ev % 2 ^ nA) _ (by omega) hlowmod (le_refl nA),
      Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Matrix.mul_smul, giqft_bket_swap dim expWire nA nB a (ev / 2 ^ nA),
      giqft_ladder_acts dim (expWire + nA) nB nB (ev / 2 ^ nA) _ (by omega) hhighdiv (le_refl nB),
      Finset.smul_sum]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [smul_smul, bketOver, ← iqr_writeBits_eq_bandOverW]


/-! ## §5 THE PARSE -/

qparmspec_def geIQFTReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "gIdealIQFT"

def giqftNT : SExpr := (SExpr.var "numMults").mul (.var "wExp")
def giqftNB : SExpr := giqftNT.sub (.var "nA")
def giqftHI : SExpr := (SExpr.var "expWire").add giqftNT
def giqftMID : SExpr := (SExpr.var "expWire").add (.var "nA")

def giqftBandFull : Band := .range .q (SExpr.var "expWire") giqftHI
def giqftBandLow : Band := .range .q (SExpr.var "expWire") giqftMID
def giqftBandHigh : Band := .range .q giqftMID giqftHI

def giqftPreKet : Ket := .w (Writer.ketE (.var "e") giqftBandFull)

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

def giqftPostKet : Ket :=
  Ket.sum "a" ((SExpr.lit 2).pow (.var "nA"))
    (Ket.sum "b" ((SExpr.lit 2).pow giqftNB)
      (Ket.smul giqftCOEF
        (.w ((Writer.ketE (.var "a") giqftBandLow).tensor
              (Writer.ketE (.var "b") giqftBandHigh)))))

theorem giqft_unit : geIQFTReq.unit = "gIdealIQFT" := rfl

theorem giqft_binders : geIQFTReq.binders = [("e", some ((SExpr.lit 2).pow giqftNT))] := rfl

theorem giqft_assumes : geIQFTReq.assumes = some { ket := giqftPreKet } := rfl

theorem giqft_ensures : geIQFTReq.ensures = some { ket := giqftPostKet } := rfl

theorem giqft_post_not_writer : Assertion.asWriter { ket := giqftPostKet } = none := rfl

theorem giqft_qWidth : geIQFTReq.qWidth = some giqftHI := rfl

theorem giqft_outcomes_is_none : geIQFTReq.outcomes = Outcomes.none := rfl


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

theorem giqft_requires : geIQFTReq.requires =
    (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "nA")).and
      ((SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "wExp")).and
        ((SProp'.cmp CmpOp.lt (SExpr.lit 0) giqftNB).and
          ((SProp'.cmp CmpOp.eq ((SExpr.var "nA").mod (SExpr.var "wExp")) (SExpr.lit 0)).and
            ((SProp'.cmp CmpOp.le giqftNB (SExpr.var "nA")).and
              (SProp'.cmp CmpOp.le giqftHI (SExpr.var "dim")))))) := rfl

/-- ⚠ the `sub` arm is HONEST ℂ subtraction, so its `toI` is an ℤ difference — NOT ℕ monus. -/
theorem giqft_toI_sub (x y : Nat) :
    toI (((x : Nat) : ℂ) - ((y : Nat) : ℂ)) = (x : ℤ) - (y : ℤ) := by
  have hc : (((x : Nat) : ℂ) - ((y : Nat) : ℂ)) = ((((x : ℤ) - (y : ℤ)) : ℤ) : ℂ) := by
    push_cast; ring
  rw [hc, toI]
  simp

theorem giqft_requires_holds_decodes (Fu : Nat) (cc : Ctx)
    (wExp expWire numMults nA dimv : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA)
    (hd : cc.lookupVar "dim" = ((dimv : Nat) : ℂ))
    (hh : SProp'.holds geDefs Fu cc geIQFTReq.requires) :
    0 < wExp ∧ 0 < nA ∧ nA % wExp = 0 ∧ nA < numMults * wExp
      ∧ numMults * wExp - nA ≤ nA ∧ expWire + numMults * wExp ≤ dimv := by
  rw [giqft_requires] at hh
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hh
  have e0 : toI (SExpr.evalF geDefs Fu cc (SExpr.lit 0)) = (0 : ℤ) := by
    rw [valN_lit]; exact toI_cast 0
  have enA : toI (SExpr.evalF geDefs Fu cc (SExpr.var "nA")) = (nA : ℤ) := by
    rw [valN_var _ _ _ _ _ h.ln]; exact toI_cast nA
  have ewE : toI (SExpr.evalF geDefs Fu cc (SExpr.var "wExp")) = (wExp : ℤ) := by
    rw [valN_var _ _ _ _ _ h.lw]; exact toI_cast wExp
  have edim : toI (SExpr.evalF geDefs Fu cc (SExpr.var "dim")) = (dimv : ℤ) := by
    rw [valN_var _ _ _ _ _ hd]; exact toI_cast dimv
  have eHI : toI (SExpr.evalF geDefs Fu cc giqftHI)
      = ((expWire + numMults * wExp : Nat) : ℤ) := by
    rw [giqft_eval_HI Fu cc wExp expWire numMults nA h]; exact toI_cast _
  have eNB : toI (SExpr.evalF geDefs Fu cc giqftNB) = (numMults * wExp : ℤ) - (nA : ℤ) := by
    have hsub : SExpr.evalF geDefs Fu cc giqftNB
        = SExpr.evalF geDefs Fu cc giqftNT - SExpr.evalF geDefs Fu cc (SExpr.var "nA") := by
      conv_lhs => rw [giqftNB, SExpr.evalF]
    rw [hsub, giqft_eval_NT Fu cc wExp expWire numMults nA h, valN_var _ _ _ _ _ h.ln,
        giqft_toI_sub]
    push_cast
    ring
  have hwE : 0 < wExp := by
    have hx : (0 : ℤ) < (wExp : ℤ) := by rw [← e0, ← ewE]; exact c2
    omega
  have hnA : 0 < nA := by
    have hx : (0 : ℤ) < (nA : ℤ) := by rw [← e0, ← enA]; exact c1
    omega
  have hlt : nA < numMults * wExp := by
    have hx : (0 : ℤ) < (numMults * wExp : ℤ) - (nA : ℤ) := by rw [← e0, ← eNB]; exact c3
    omega
  have hmod : nA % wExp = 0 := by
    have hm : toI (SExpr.evalF geDefs Fu cc ((SExpr.var "nA").mod (SExpr.var "wExp")))
        = ((nA % wExp : Nat) : ℤ) := by
      rw [valN_mod _ _ _ _ _ nA wExp (valN_var _ _ _ _ _ h.ln) (valN_var _ _ _ _ _ h.lw) hwE]
      exact toI_cast _
    have hx : ((nA % wExp : Nat) : ℤ) = (0 : ℤ) := by rw [← e0, ← hm]; exact c4
    omega
  have hhi : numMults * wExp - nA ≤ nA := by
    have hx : (numMults * wExp : ℤ) - (nA : ℤ) ≤ (nA : ℤ) := by rw [← eNB, ← enA]; exact c5
    omega
  have hdimN : expWire + numMults * wExp ≤ dimv := by
    have hx : ((expWire + numMults * wExp : Nat) : ℤ) ≤ (dimv : ℤ) := by
      rw [← edim, ← eHI]; exact c6
    omega
  exact ⟨hwE, hnA, hmod, hlt, hhi, hdimN⟩

/-- ★★★★★ **THE SIX ℕ SIDE CONDITIONS ARE THE PARSED `requires`, NOT A RESTATEMENT.** -/
theorem giqft_requires_decodes (Fu : Nat) (cc : Ctx) (wExp expWire numMults nA dimv : Nat)
    (h : GIQFTParamsAt cc wExp expWire numMults nA)
    (hd : cc.lookupVar "dim" = ((dimv : Nat) : ℂ))
    (hpre : geIQFTReq.pre geDefs Fu cc) :
    0 < wExp ∧ 0 < nA ∧ nA % wExp = 0 ∧ nA < numMults * wExp
      ∧ numMults * wExp - nA ≤ nA ∧ expWire + numMults * wExp ≤ dimv := by
  -- ⚠ `underBinders … [("e", …)] c k` IS `∀ j < …, k (c.withVar "e" j)`, definitionally.
  have hpre' : ∀ j : Nat, j < toN (SExpr.evalF geDefs Fu cc ((SExpr.lit 2).pow giqftNT)) →
      SProp'.holds geDefs Fu (cc.withVar "e" ((j : Nat) : ℂ)) geIQFTReq.requires := hpre
  have hbnd : (0 : Nat) < toN (SExpr.evalF geDefs Fu cc ((SExpr.lit 2).pow giqftNT)) := by
    rw [valN_toN (valN_pow geDefs Fu cc _ _ 2 (numMults * wExp) (valN_lit _ _ _ _)
      (giqft_eval_NT Fu cc wExp expWire numMults nA h))]
    exact Nat.two_pow_pos _
  exact giqft_requires_holds_decodes Fu (cc.withVar "e" ((0 : Nat) : ℂ))
    wExp expWire numMults nA dimv
    (GIQFTParamsAt.withVar cc wExp expWire numMults nA h "e" _
      (by decide) (by decide) (by decide) (by decide))
    (by rw [iqr_lookupVar_withVar_ne _ "e" "dim" _ (by decide)]; exact hd)
    (hpre' 0 hbnd)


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


/-! ## §7 THE ROW -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gIdealIQFT`'s PARSED ROW.**  The hypotheses are the block's own `requires`, read in
    ℕ; the circuit is the fold of the CALLEE's circuits (§1). -/
theorem gIdealIQFT_correct (F dim wExp expWire numMults nA : Nat) (c : Ctx)
    (h : GIQFTParamsAt c wExp expWire numMults nA)
    (hwE : 0 < wExp) (hnA : 0 < nA) (hmod : nA % wExp = 0)
    (hlt : nA < numMults * wExp) (hhi : numMults * wExp - nA ≤ nA)
    (hdim : expWire + numMults * wExp ≤ dim) :
    specTriple geIQFTReq geDefs (F + 2) c dim (giqftCom dim wExp expWire numMults nA) := by
  have hle : nA ≤ numMults * wExp := by omega
  have hsum : nA + (numMults * wExp - nA) = numMults * wExp := by omega
  refine specTriple_of_conjugation geIQFTReq geDefs (F + 2) c dim _
    (giqftMat dim wExp expWire numMults nA)
    (c_eval_giqftCom dim wExp expWire numMults nA) giqftPreKet giqftPostKet
    giqft_assumes giqft_ensures giqft_post_not_writer ?_
  rw [giqft_binders]
  intro ev hev
  have hP1 : GIQFTParamsAt (c.withVar "e" ((ev : Nat) : ℂ)) wExp expWire numMults nA :=
    GIQFTParamsAt.withVar c wExp expWire numMults nA h "e" _
      (by decide) (by decide) (by decide) (by decide)
  have hevB : ev < 2 ^ (numMults * wExp) := by
    rwa [valN_toN (valN_pow geDefs (F + 2) c _ _ 2 (numMults * wExp) (valN_lit _ _ _ _)
      (giqft_eval_NT (F + 2) c wExp expWire numMults nA h))] at hev
  have hpre : Ket.toVec geDefs (F + 2) (c.withVar "e" ((ev : Nat) : ℂ)) dim giqftPreKet
      = f_to_vec dim
          (writeBits (strideWires expWire 1 (numMults * wExp)) ev (fun _ => false)) := by
    rw [giqftPreKet, toVec_of_isBasis geDefs (F + 2) _ dim _ rfl]
    congr 1
    show writeBits (Band.wires geDefs (F + 2) _ giqftBandFull)
        (toN (SExpr.evalF geDefs (F + 2) _ (SExpr.var "e"))) (fun _ => false) = _
    rw [giqft_wires_full _ _ wExp expWire numMults nA hP1,
        valN_toN (valN_var _ _ _ _ _ (iqr_lookupVar_withVar_self c "e" ((ev : Nat) : ℂ)))]
  have hinner : ∀ av bv : Nat,
      Ket.toVec geDefs (F + 2)
          (((c.withVar "e" ((ev : Nat) : ℂ)).withVar "a" ((av : Nat) : ℂ)).withVar "b"
            ((bv : Nat) : ℂ)) dim
          (Ket.smul giqftCOEF
            (.w ((Writer.ketE (.var "a") giqftBandLow).tensor
                  (Writer.ketE (.var "b") giqftBandHigh))))
        = (((Real.sqrt 2 / 2 : ℂ) ^ nA * ph (av * revN nA (ev % 2 ^ nA)) nA)
            * ((Real.sqrt 2 / 2 : ℂ) ^ (numMults * wExp - nA)
                * ph (bv * revN (numMults * wExp - nA) (ev / 2 ^ nA)) (numMults * wExp - nA)))
          • f_to_vec dim (writeBits (strideWires (expWire + nA) 1 (numMults * wExp - nA)) bv
              (writeBits (strideWires expWire 1 nA) av (fun _ => false))) := by
    intro av bv
    have hP2 : GIQFTParamsAt ((c.withVar "e" ((ev : Nat) : ℂ)).withVar "a" ((av : Nat) : ℂ))
        wExp expWire numMults nA :=
      GIQFTParamsAt.withVar _ wExp expWire numMults nA hP1 "a" _
        (by decide) (by decide) (by decide) (by decide)
    have hP3 : GIQFTParamsAt
        (((c.withVar "e" ((ev : Nat) : ℂ)).withVar "a" ((av : Nat) : ℂ)).withVar "b"
          ((bv : Nat) : ℂ)) wExp expWire numMults nA :=
      GIQFTParamsAt.withVar _ wExp expWire numMults nA hP2 "b" _
        (by decide) (by decide) (by decide) (by decide)
    have hb3 : (((c.withVar "e" ((ev : Nat) : ℂ)).withVar "a" ((av : Nat) : ℂ)).withVar "b"
        ((bv : Nat) : ℂ)).lookupVar "b" = ((bv : Nat) : ℂ) :=
      iqr_lookupVar_withVar_self _ _ _
    have ha3 : (((c.withVar "e" ((ev : Nat) : ℂ)).withVar "a" ((av : Nat) : ℂ)).withVar "b"
        ((bv : Nat) : ℂ)).lookupVar "a" = ((av : Nat) : ℂ) := by
      rw [iqr_lookupVar_withVar_ne _ "b" "a" _ (by decide)]
      exact iqr_lookupVar_withVar_self _ _ _
    have he3 : (((c.withVar "e" ((ev : Nat) : ℂ)).withVar "a" ((av : Nat) : ℂ)).withVar "b"
        ((bv : Nat) : ℂ)).lookupVar "e" = ((ev : Nat) : ℂ) := by
      rw [iqr_lookupVar_withVar_ne _ "b" "e" _ (by decide),
          iqr_lookupVar_withVar_ne _ "a" "e" _ (by decide)]
      exact iqr_lookupVar_withVar_self _ _ _
    rw [toVec_smul,
        giqft_eval_COEF F _ wExp expWire numMults nA ev av bv hP3 hnA hle he3 ha3 hb3,
        toVec_of_isBasis geDefs (F + 2) _ dim _ rfl]
    congr 2
    show writeBits (Band.wires geDefs (F + 2) _ giqftBandHigh)
        (toN (SExpr.evalF geDefs (F + 2) _ (SExpr.var "b")))
        (writeBits (Band.wires geDefs (F + 2) _ giqftBandLow)
          (toN (SExpr.evalF geDefs (F + 2) _ (SExpr.var "a"))) (fun _ => false)) = _
    rw [giqft_wires_low _ _ wExp expWire numMults nA hP3,
        giqft_wires_high _ _ wExp expWire numMults nA hP3,
        valN_toN (valN_var _ _ _ _ _ ha3), valN_toN (valN_var _ _ _ _ _ hb3)]
  have hbndA : toN (SExpr.evalF geDefs (F + 2) (c.withVar "e" ((ev : Nat) : ℂ))
      ((SExpr.lit 2).pow (SExpr.var "nA"))) = 2 ^ nA :=
    valN_toN (valN_pow _ _ _ _ _ 2 nA (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hP1.ln))
  have hbndB : ∀ av : Nat, toN (SExpr.evalF geDefs (F + 2)
      ((c.withVar "e" ((ev : Nat) : ℂ)).withVar "a" ((av : Nat) : ℂ))
      ((SExpr.lit 2).pow giqftNB)) = 2 ^ (numMults * wExp - nA) := by
    intro av
    have hP2 : GIQFTParamsAt ((c.withVar "e" ((ev : Nat) : ℂ)).withVar "a" ((av : Nat) : ℂ))
        wExp expWire numMults nA :=
      GIQFTParamsAt.withVar _ wExp expWire numMults nA hP1 "a" _
        (by decide) (by decide) (by decide) (by decide)
    exact valN_toN (valN_pow _ _ _ _ _ 2 (numMults * wExp - nA) (valN_lit _ _ _ _)
      (giqft_eval_NB (F + 2) _ wExp expWire numMults nA hP2 hle))
  have hpost : Ket.toVec geDefs (F + 2) (c.withVar "e" ((ev : Nat) : ℂ)) dim giqftPostKet
      = ∑ a ∈ Finset.range (2 ^ nA), ∑ b ∈ Finset.range (2 ^ (numMults * wExp - nA)),
          (((Real.sqrt 2 / 2 : ℂ) ^ nA * ph (a * revN nA (ev % 2 ^ nA)) nA)
            * ((Real.sqrt 2 / 2 : ℂ) ^ (numMults * wExp - nA)
                * ph (b * revN (numMults * wExp - nA) (ev / 2 ^ nA)) (numMults * wExp - nA)))
          • f_to_vec dim (writeBits (strideWires (expWire + nA) 1 (numMults * wExp - nA)) b
              (writeBits (strideWires expWire 1 nA) a (fun _ => false))) := by
    have hstep : ∀ av : Nat, Ket.toVec geDefs (F + 2)
        ((c.withVar "e" ((ev : Nat) : ℂ)).withVar "a" ((av : Nat) : ℂ)) dim
        (Ket.sum "b" ((SExpr.lit 2).pow giqftNB)
          (Ket.smul giqftCOEF
            (.w ((Writer.ketE (.var "a") giqftBandLow).tensor
                  (Writer.ketE (.var "b") giqftBandHigh)))))
        = ∑ b ∈ Finset.range (2 ^ (numMults * wExp - nA)),
            (((Real.sqrt 2 / 2 : ℂ) ^ nA * ph (av * revN nA (ev % 2 ^ nA)) nA)
              * ((Real.sqrt 2 / 2 : ℂ) ^ (numMults * wExp - nA)
                  * ph (b * revN (numMults * wExp - nA) (ev / 2 ^ nA)) (numMults * wExp - nA)))
            • f_to_vec dim (writeBits (strideWires (expWire + nA) 1 (numMults * wExp - nA)) b
                (writeBits (strideWires expWire 1 nA) av (fun _ => false))) := by
      intro av
      rw [toVec_sum, hbndB av]
      simp [hinner av, finset_range_sum_eq_list, map_flatMap_singleton]
    rw [giqftPostKet, toVec_sum, hbndA]
    simp [hstep, finset_range_sum_eq_list, map_flatMap_singleton]
  -- ⚠ `rw` cannot see through `underBinders de f [] c k`; it IS `k c`, so `show` it.
  show giqftMat dim wExp expWire numMults nA
        * Ket.toVec geDefs (F + 2) (c.withVar "e" ((ev : Nat) : ℂ)) dim giqftPreKet
      = Ket.toVec geDefs (F + 2) (c.withVar "e" ((ev : Nat) : ℂ)) dim giqftPostKet
  rw [hpre, hpost, giqft_mat_splits dim wExp expWire numMults nA hwE hnA hmod hlt hhi]
  have hact := giqft_acts dim expWire nA (numMults * wExp - nA) ev (by omega)
    (by rw [hsum]; exact hevB)
  rw [hsum] at hact
  exact hact

/-- ★★★★★★ **THE ROW AT EVERY POINT THE BLOCK'S OWN `requires` ADMITS.**  No ℕ restatement: the six
    side conditions come out of `geIQFTReq.requires` by §6b. -/
theorem gIdealIQFT_correct_of_requires (F dim wExp expWire numMults nA : Nat) (c : Ctx)
    (h : GIQFTParamsAt c wExp expWire numMults nA)
    (hd : c.lookupVar "dim" = ((dim : Nat) : ℂ))
    (hpre : geIQFTReq.pre geDefs (F + 2) c) :
    specTriple geIQFTReq geDefs (F + 2) c dim (giqftCom dim wExp expWire numMults nA) := by
  obtain ⟨hwE, hnA, hmod, hlt, hhi, hdim⟩ :=
    giqft_requires_decodes (F + 2) c wExp expWire numMults nA dim h hd hpre
  exact gIdealIQFT_correct F dim wExp expWire numMults nA c h hwE hnA hmod hlt hhi hdim

/-- ★★★★★★ **THE ROW, AT THE PROGRAM'S OWN CALL.**  The `Com` the row is about IS what the parsed
    `.call` lowers to, and its loop body is the callee's own circuit. -/
theorem gIdealIQFT_from_chain (F dim wExp expWire numMults nA f : Nat) (c : Ctx)
    (eenv venv : VarEnv) (h : GIQFTParamsAt c wExp expWire numMults nA)
    (hwE : 0 < wExp) (hnA : 0 < nA) (hmod : nA % wExp = 0)
    (hlt : nA < numMults * wExp) (hhi : numMults * wExp - nA ≤ nA)
    (hdim : expWire + numMults * wExp ≤ dim) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom [] dim
          (elabAt geGadgets [] (f + 8) eenv
            (Circ.call "gIdealIQFT"
              [.lit wExp, .lit expWire, .lit numMults, .lit nA] MapExpr.idM))
          venv 0 = some C
      ∧ specTriple geIQFTReq geDefs (F + 2) c dim C :=
  ⟨_, giqft_lower dim wExp expWire numMults nA f venv eenv _ _ _ _ MapExpr.idM rfl rfl rfl rfl rfl,
   gIdealIQFT_correct F dim wExp expWire numMults nA c h hwE hnA hmod hlt hhi hdim⟩

/-- ★★ …at the LIBRARY context — `ctxOf` of the block's own parse. -/
theorem gIdealIQFT_meets_its_spec (F dim wExp expWire numMults nA : Nat)
    (hwE : 0 < wExp) (hnA : 0 < nA) (hmod : nA % wExp = 0)
    (hlt : nA < numMults * wExp) (hhi : numMults * wExp - nA ≤ nA)
    (hdim : expWire + numMults * wExp ≤ dim) :
    specTriple geIQFTReq geDefs (F + 2)
      (ctxOf geIQFTReq dim
        [("wExp", wExp), ("expWire", expWire), ("numMults", numMults), ("nA", nA)]) dim
      (giqftCom dim wExp expWire numMults nA) :=
  gIdealIQFT_correct F dim wExp expWire numMults nA _
    ⟨by simp [ctxOf, natEnv, Ctx.lookupVar], by simp [ctxOf, natEnv, Ctx.lookupVar],
     by simp [ctxOf, natEnv, Ctx.lookupVar], by simp [ctxOf, natEnv, Ctx.lookupVar]⟩
    hwE hnA hmod hlt hhi hdim


/-! ## §8 THE CALLEE'S ROW, CITED AT EVERY TRIP -/

/-- ★★★★★★ **EVERY TRIP OF THE CALLER'S PARSED LOOP IS THE CALLEE'S ROW.**  The circuit trip `m`
    lowers to is exactly the one `gIdealIQFTRead_correct` is stated about, and it satisfies the
    CALLEE's parsed block `geIQRReq` — so a change to `spec gIdealIQFTRead`'s text breaks this. -/
theorem gIdealIQFT_trip_is_the_callee_row (F dim wExp expWire numMults nA f : Nat)
    (eenv venv : VarEnv) (hnA : 0 < nA) (hdim : expWire + numMults * wExp ≤ dim) :
    ∀ m, m < numMults →
      ∃ C : BaseCom dim,
        Circ.toBaseCom [] dim
            (elabAt geGadgets [] (f + 6) (("m", m) :: eenv)
              (Circ.call "gIdealIQFTRead"
                [.lit wExp, .lit expWire, .var "m", .lit nA] MapExpr.idM))
            venv 0 = some C
        ∧ ∀ cc : Ctx, IQRParamsAt cc wExp expWire m nA →
            specTriple geIQRReq geDefs (F + 2) cc dim C := by
  intro m hm
  have hstep : expWire + (m + 1) * wExp ≤ dim := by
    have hmul : (m + 1) * wExp ≤ numMults * wExp := Nat.mul_le_mul (by omega) (le_refl wExp)
    omega
  exact ⟨_, iqr_lower dim wExp expWire m nA f venv (("m", m) :: eenv)
      (.lit wExp) (.lit expWire) (.var "m") (.lit nA) MapExpr.idM rfl rfl rfl rfl rfl,
    fun cc hcc => gIdealIQFTRead_correct F dim wExp expWire m nA cc hcc hnA hstep⟩


/-! ## §9 ANTI-VACUITY -/

/-- ⚠⚠ **THE ROW IS NOT VACUOUS.**  `wExp = 1, expWire = 0, numMults = 2, nA = 1, dim = 2`:
    `0 < nA`, `0 < wExp`, `nA % wExp = 0`, `nA < numMults*wExp = 2` and `2 - 1 ≤ 1` all hold, and
    the loop really runs TWO trips. -/
theorem gIdealIQFT_is_satisfiable :
    ∃ C : BaseCom 2,
      Circ.toBaseCom [] 2
          (elabAt geGadgets [] 8 []
            (Circ.call "gIdealIQFT" [.lit 1, .lit 0, .lit 2, .lit 1] MapExpr.idM)) [] 0 = some C
      ∧ specTriple geIQFTReq geDefs 2
          (ctxOf geIQFTReq 2
            [("wExp", 1), ("expWire", 0), ("numMults", 2), ("nA", 1)]) 2 C := by
  refine ⟨_, giqft_lower 2 1 0 2 1 0 [] [] (.lit 1) (.lit 0) (.lit 2) (.lit 1)
    MapExpr.idM rfl rfl rfl rfl rfl, ?_⟩
  exact gIdealIQFT_meets_its_spec 0 2 1 0 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- ⚠ …and the circuit at that point is NOT the identity. -/
theorem giqftCom_witness_is_not_skip : giqftCom 2 1 0 2 1 ≠ Com.cskip := by
  intro hcon
  rw [giqftCom] at hcon
  simp only [ascCom, show List.range 2 = [0, 1] from rfl, List.foldl_cons, List.foldl_nil] at hcon
  simp at hcon

/-- ⚠⚠ **THE `requires` COLUMN IS INHABITED**, at the same point the row is witnessed at. -/
theorem geIQFTReq_requires_is_inhabited :
    geIQFTReq.pre geDefs 8
      (ctxOf geIQFTReq 2 [("wExp", 1), ("expWire", 0), ("numMults", 2), ("nA", 1)]) := by
  intro e _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ctxOf, natEnv, SProp'.holds, CmpOp.rel, SExpr.evalF, Ctx.lookupVar, Ctx.withVar,
          toI, toN]
  decide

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
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_pre_split
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_bket_swap
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_iqrMat_zero
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_ladder_acts
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_acts
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_unit
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_binders
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_assumes
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_ensures
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_post_not_writer
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_qWidth
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_outcomes_is_none
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.GIQFTParamsAt.withVar
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_NT
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_NB
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_HI
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_MID
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_full
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_low
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_wires_high
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_requires
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_toI_sub
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_requires_holds_decodes
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_requires_decodes
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqft_eval_COEF
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_correct
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_correct_of_requires
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_from_chain
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_meets_its_spec
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_trip_is_the_callee_row
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.gIdealIQFT_is_satisfiable
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.giqftCom_witness_is_not_skip
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.geIQFTReq_requires_is_inhabited
