/-
  FormalRV.Audit.Gidney2025.Semantic.CxCascade — `cxCascade`, and the proof that the REPAIR was right.

      gadget cxCascade[…](n, cStride, cBase, tStride, tBase):
        for 0 ≤ i < n:  CX(cBase + cStride*i, tBase + tStride*i)

  ⚠⚠ **THIS BLOCK WAS FALSE UNTIL 2026-08-26.**  Its `requires` separated the two bands at the
  SAME INDEX only (`cBase + cStride*i ≠ tBase + tStride*i`), which permits them to INTERLEAVE — and
  then trip `i` writes a wire trip `i+1` reads as its control.  At `n=2, cBase=0, cStride=1,
  tBase=1, tStride=1, z=1` the gadget ends `{0:1, 1:1, 2:1}` where the `ensures` demands
  `{0:1, 1:1, 2:0}`; 148 of the 482 settings the old `requires` admitted falsify it.

  ★ THE REPAIRED `requires` IS CROSS-INDEX, and `cascActS_at`'s `hdisj` is exactly it — so this row
  is the proof that the repair is not merely sufficient for the counterexample but sufficient
  outright.  A numeric sweep said 0 falsifications; this says it for every setting.

  ⚠ IT IS ALSO THIS LANE'S FIRST `∀α` ROW.  `underBinders`' `none` arm quantifies over the
  AMPLITUDE FUNCTION (`∀ g : ℕ → ℂ`), and both sides of the equality carry the SAME coefficient
  expression — so nothing has to be known about `g`, which is what makes an arbitrary
  superposition tractable at all.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.Gidney2025.SemanticProof
import FormalRV.QParamSpec.Corpus.CascadeBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.Gidney2025.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusCascade
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def gCxCascReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "cxCascade"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem gCxCascReq_is_a_full_triple :
    (gCxCascReq.assumes.isSome && gCxCascReq.ensures.isSome) = true := rfl

/-! ## §1 THE BANDS AND THE VALUES, AS PARSED -/

def ccCBand : Band :=
  .strided .q (.var "cBase")
    ((SExpr.var "cBase").add ((SExpr.var "cStride").mul (.var "n"))) (.var "cStride")
def ccTBand : Band :=
  .strided .q (.var "tBase")
    ((SExpr.var "tBase").add ((SExpr.var "tStride").mul (.var "n"))) (.var "tStride")
def ccCVal : SExpr := (SExpr.var "z").mod ((SExpr.lit 2).pow (.var "n"))
def ccPreT : SExpr := (SExpr.var "z").shr (.var "n")
def ccPostT : SExpr := SExpr.app "bitXor" [.var "n", ccPreT, ccCVal]
def ccBound : SExpr := (SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "n"))

theorem cc_binders : gCxCascReq.binders = [("α", none)] := rfl

theorem cc_assumes : gCxCascReq.assumes
    = some { ket := (Ket.sum "z" ccBound (.smul (.amp "α" (.var "z"))
        (.w (.tensor (.ketE ccCVal ccCBand) (.ketE ccPreT ccTBand))))) } := rfl

theorem cc_ensures : gCxCascReq.ensures
    = some { ket := (Ket.sum "z" ccBound (.smul (.amp "α" (.var "z"))
        (.w (.tensor (.ketE ccCVal ccCBand) (.ketE ccPostT ccTBand))))) } := rfl

/-! ## §2 THE LOWERING -/

set_option maxHeartbeats 1000000 in
theorem cxCascade_lower (dim n cS cB tS tB F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 3) env
        (Circ.call "cxCascade" [GExpr.lit n, GExpr.lit cS, GExpr.lit cB, GExpr.lit tS,
          GExpr.lit tB] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (cascGateS cB cS tB tS) n)) := by
  have h : elabAt gGadgets [] (F + 3) env
      (Circ.call "cxCascade" [GExpr.lit n, GExpr.lit cS, GExpr.lit cB, GExpr.lit tS,
        GExpr.lit tB] MapExpr.idM)
    = FormalRV.QParam.unrollAsc
        (fun i => elabAt gGadgets [] (F + 1) (("i", 0 + i) :: env)
          (Circ.CX (GExpr.add (GExpr.lit cB) (GExpr.mul (GExpr.lit cS) (GExpr.var "i")))
            (GExpr.add (GExpr.lit tB) (GExpr.mul (GExpr.lit tS) (GExpr.var "i")))))
        (n - 0) := rfl
  rw [h, Nat.sub_zero]
  exact toBaseCom_cascS gGadgets dim cB cS tB tS n F env venv

/-! ## §3 ONE TERM OF THE SUPERPOSITION -/

/-- the `assumes` assignment at index `z`. -/
noncomputable def ccEnc (n cB cS tB tS z : Nat) : BasisFn :=
  writeBits (strideWires tB tS n) (z >>> n)
    (writeBits (strideWires cB cS n) (z % 2 ^ n) (fun _ => false))

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **THE CASCADE TAKES ONE TERM TO ONE TERM.**  ⚠ `hdisj` is the REPAIRED `requires`;
with only the same-index form this is false, and `70_Gidney2025.prog` shipped the same-index
form. -/
theorem ccEnc_step (n cB cS tB tS z : Nat) (hcS : 0 < cS) (htS : 0 < tS)
    (hdisj : ∀ i k, i < n → k < n → cB + cS * i ≠ tB + tS * k) :
    FormalRV.BQAlgo.Gate.applyNat (ascGate (cascGateS cB cS tB tS) n) (ccEnc n cB cS tB tS z)
      = writeBits (strideWires tB tS n) (xorNN n (z >>> n) (z % 2 ^ n))
          (writeBits (strideWires cB cS n) (z % 2 ^ n) (fun _ => false)) := by
  have htinj : ∀ i k, i < n → k < n → i ≠ k → tB + tS * i ≠ tB + tS * k := by
    intro i k _ _ hne he
    exact hne (Nat.eq_of_mul_eq_mul_left htS (Nat.add_left_cancel he))
  set f : BasisFn := ccEnc n cB cS tB tS z with hf
  -- the encoding, read on each band
  have hfc : ∀ i, i < n → f (cB + cS * i) = Nat.testBit (z % 2 ^ n) i := by
    intro i hi
    rw [hf, ccEnc, writeBits_stride_off tB tS _ n _ _ (fun k hk he => hdisj i k hi hk he)]
    exact writeBits_stride_at cB cS _ hcS n _ i hi
  have hft : ∀ i, i < n → f (tB + tS * i) = Nat.testBit (z >>> n) i := by
    intro i hi
    rw [hf, ccEnc]
    exact writeBits_stride_at tB tS _ htS n _ i hi
  funext w
  by_cases hw : ∃ j, j < n ∧ w = tB + tS * j
  · obtain ⟨j, hj, rfl⟩ := hw
    rw [show FormalRV.BQAlgo.Gate.applyNat (ascGate (cascGateS cB cS tB tS) n) f (tB + tS * j)
          = cascActS cB cS tB tS n f (tB + tS * j) from rfl,
      cascActS_at cB cS tB tS f n j hj hdisj htinj, hft j hj, hfc j hj,
      writeBits_stride_at tB tS _ htS n _ j hj, testBit_xorNN _ _ n j hj]
  · have hw' : ∀ i, i < n → w ≠ tB + tS * i := fun i hi he => hw ⟨i, hi, he⟩
    rw [show FormalRV.BQAlgo.Gate.applyNat (ascGate (cascGateS cB cS tB tS) n) f w
          = cascActS cB cS tB tS n f w from rfl,
      cascActS_off cB cS tB tS f n w hw',
      hf, ccEnc, writeBits_stride_off tB tS _ n _ w (fun i hi he => hw' i hi he),
      writeBits_stride_off tB tS _ n _ w (fun i hi he => hw' i hi he)]

/-! ## §4 THE ROW

⚠ THE PINS ARE QUANTIFIED OVER THE AMPLITUDE FUNCTION.  `underBinders`' `none` arm evaluates
everything in `{ c with amps := ("α", g) :: c.amps }`, so a band's endpoints have to be pinned for
EVERY `g`.  They do not depend on it — no band expression mentions an amplitude — but the
statement has to say so. -/

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **`70_Gidney2025`'s `cxCascade` MEETS ITS SPEC** — at every amplitude function, the
target band ends xored with the control band.

⚠⚠ AND THIS IS THE PROOF THAT THE 2026-08-26 REPAIR WAS RIGHT.  `hdisj` below is the repaired
`requires` verbatim (`∀ i . ∀ j . cBase + cStride*i ≠ tBase + tStride*j`).  With the SAME-INDEX
form the block shipped with, `cascActS_at` does not apply and the row is not merely unprovable —
it is false, at `n=2, cBase=0, cStride=1, tBase=1, tStride=1, z=1`. -/
theorem cxCascade_correct (F : Nat) (c : Ctx) (dim n cS cB tS tB : Nat)
    (hCLo : ∀ (g : ℕ → ℂ) (z : ℂ), SExpr.evalF gDefs F
        (({ c with amps := ("α", g) :: c.amps }).withVar "z" z) (SExpr.var "cBase") = (cB : ℂ))
    (hCHi : ∀ (g : ℕ → ℂ) (z : ℂ), SExpr.evalF gDefs F
        (({ c with amps := ("α", g) :: c.amps }).withVar "z" z)
        ((SExpr.var "cBase").add ((SExpr.var "cStride").mul (.var "n")))
          = ((cB + cS * n : Nat) : ℂ))
    (hCSt : ∀ (g : ℕ → ℂ) (z : ℂ), SExpr.evalF gDefs F
        (({ c with amps := ("α", g) :: c.amps }).withVar "z" z) (SExpr.var "cStride") = (cS : ℂ))
    (hTLo : ∀ (g : ℕ → ℂ) (z : ℂ), SExpr.evalF gDefs F
        (({ c with amps := ("α", g) :: c.amps }).withVar "z" z) (SExpr.var "tBase") = (tB : ℂ))
    (hTHi : ∀ (g : ℕ → ℂ) (z : ℂ), SExpr.evalF gDefs F
        (({ c with amps := ("α", g) :: c.amps }).withVar "z" z)
        ((SExpr.var "tBase").add ((SExpr.var "tStride").mul (.var "n")))
          = ((tB + tS * n : Nat) : ℂ))
    (hTSt : ∀ (g : ℕ → ℂ) (z : ℂ), SExpr.evalF gDefs F
        (({ c with amps := ("α", g) :: c.amps }).withVar "z" z) (SExpr.var "tStride") = (tS : ℂ))
    (hNb : ∀ g : ℕ → ℂ,
        toN (SExpr.evalF gDefs F { c with amps := ("α", g) :: c.amps } ccBound) = 2 ^ (2 * n))
    (hCV : ∀ (g : ℕ → ℂ) (j : Nat), toN (SExpr.evalF gDefs F
        (({ c with amps := ("α", g) :: c.amps }).withVar "z" ((j : Nat) : ℂ)) ccCVal)
          = j % 2 ^ n)
    (hPT : ∀ (g : ℕ → ℂ) (j : Nat), toN (SExpr.evalF gDefs F
        (({ c with amps := ("α", g) :: c.amps }).withVar "z" ((j : Nat) : ℂ)) ccPreT)
          = j >>> n)
    (hQT : ∀ (g : ℕ → ℂ) (j : Nat), toN (SExpr.evalF gDefs F
        (({ c with amps := ("α", g) :: c.amps }).withVar "z" ((j : Nat) : ℂ)) ccPostT)
          = xorNN n (j >>> n) (j % 2 ^ n))
    -- the `requires`, VERBATIM (the REPAIRED one)
    (hcS : 0 < cS) (htS : 0 < tS) (h0 : 0 < dim)
    (hc : ∀ i, i < n → cB + cS * i < dim) (ht : ∀ i, i < n → tB + tS * i < dim)
    (hdisj : ∀ i k, i < n → k < n → cB + cS * i ≠ tB + tS * k) :
    specTriple gCxCascReq gDefs F c dim
      (gateCom dim (ascGate (cascGateS cB cS tB tS) n)) := by
  have hwt := cascGateS_ascGate_wellTyped dim cB cS tB tS n h0 hc ht
    (fun i hi => hdisj i i hi hi)
  refine specTriple_of_conjugation gCxCascReq gDefs F c dim _
    (uc_eval (FormalRV.BQAlgo.Gate.toUCom dim (ascGate (cascGateS cB cS tB tS) n)))
    (c_eval_gateCom_conj _ hwt) _ _ cc_assumes cc_ensures rfl ?_
  rw [cc_binders]
  intro g
  set c' : Ctx := { c with amps := ("α", g) :: c.amps } with hc'
  have hCw : ∀ z : ℂ, Band.wires gDefs F (c'.withVar "z" z) ccCBand = strideWires cB cS n := by
    intro z
    rw [ccCBand, wires_strided_q gDefs F _ _ _ _ cB (cB + cS * n) cS (hCLo g z) (hCHi g z)
      (hCSt g z) hcS, show cB + cS * n - cB + cS - 1 = cS * n + cS - 1 from by omega,
      stride_cells n cS hcS]
  have hTw : ∀ z : ℂ, Band.wires gDefs F (c'.withVar "z" z) ccTBand = strideWires tB tS n := by
    intro z
    rw [ccTBand, wires_strided_q gDefs F _ _ _ _ tB (tB + tS * n) tS (hTLo g z) (hTHi g z)
      (hTSt g z) htS, show tB + tS * n - tB + tS - 1 = tS * n + tS - 1 from by omega,
      stride_cells n tS htS]
  -- ⚠ the pins are stated at the EXPANDED record; `set` folded the goal to `c'`.  Specialise once
  --   rather than unfolding `c'` back out at every use.
  have hCVj : ∀ a : Nat, toN (SExpr.evalF gDefs F (c'.withVar "z" ((a : Nat) : ℂ)) ccCVal)
      = a % 2 ^ n := fun a => by rw [hc']; exact hCV g a
  have hPTj : ∀ a : Nat, toN (SExpr.evalF gDefs F (c'.withVar "z" ((a : Nat) : ℂ)) ccPreT)
      = a >>> n := fun a => by rw [hc']; exact hPT g a
  have hQTj : ∀ a : Nat, toN (SExpr.evalF gDefs F (c'.withVar "z" ((a : Nat) : ℂ)) ccPostT)
      = xorNN n (a >>> n) (a % 2 ^ n) := fun a => by rw [hc']; exact hQT g a
  show uc_eval _ * Ket.toVec gDefs F c' dim _ = Ket.toVec gDefs F c' dim _
  rw [toVec_sum, toVec_sum, hNb g, mul_list_sum]
  -- ⚠ `Ket.denote`'s Σ arm returns a `do`-block over ℂ, so the list index is a COMPLEX number and
  --   the pins are stated at `↑j` for `j : Nat`.  The membership is what recovers that `j`.
  refine congrArg List.sum (List.map_congr_left (fun x hx => ?_))
  obtain ⟨j, hjmem, hxj⟩ := List.mem_flatMap.mp hx
  rw [List.mem_range] at hjmem
  simp only [List.pure_def, List.mem_singleton] at hxj
  subst hxj
  have hj : j < 2 ^ (2 * n) := hjmem
  rw [toVec_smul, toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, toVec_of_isBasis _ _ _ _ _ rfl,
    Matrix.mul_smul]
  congr 1
  have hpre : basisOf gDefs F (c'.withVar "z" ((j : Nat) : ℂ))
      (.tensor (.ketE ccCVal ccCBand) (.ketE ccPreT ccTBand)) (fun _ => false)
      = ccEnc n cB cS tB tS j := by
    simp only [basisOf, hCw, hTw, hCVj j, hPTj j, ccEnc]
  have hpost : basisOf gDefs F (c'.withVar "z" ((j : Nat) : ℂ))
      (.tensor (.ketE ccCVal ccCBand) (.ketE ccPostT ccTBand)) (fun _ => false)
      = writeBits (strideWires tB tS n) (xorNN n (j >>> n) (j % 2 ^ n))
          (writeBits (strideWires cB cS n) (j % 2 ^ n) (fun _ => false)) := by
    simp only [basisOf, hCw, hTw, hCVj j, hQTj j]
  rw [hpre, hpost, FormalRV.BQAlgo.uc_eval_toUCom_acts_on_basis dim _ hwt,
    ccEnc_step n cB cS tB tS j hcS htS hdisj]


end FormalRV.Audit.Gidney2025.SemanticProof
