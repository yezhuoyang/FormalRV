/-
  FormalRV.QParamSpec.Corpus.CosetPrepBasis — ★★★★★★ **COSET PREPARATION, SHARED.**

  ⚠⚠ `cosetPrepFromZero` is declared by BOTH `80_CainXu2026.prog` and `60_GE2021.prog`, with
  IDENTICAL bodies (the one difference is that CainXu names the offset `kOff` and GE2021 names it
  `k`) and identical specs.  So this is one proof serving two rows.

      gadget cosetPrepFromZero[…](bits, cm, N, Ninv, kOff, regBase, accBase, addBase):
        hadamards(regBase, cm) @ id()
        mulFromLowConst(bits, cm, N, Ninv, regBase, accBase, addBase) @ id()
        addConstInto(bits, kOff, regBase, addBase) @ id()

  ★ THE ALGORITHM: put the low `cm` wires into uniform superposition, multiply the register by `N`,
  add `kOff`.  The result is the uniform superposition over the COSET `{kOff + j·N}`.

  ⚠⚠ **THIS IS THE FIRST ROW IN THE THREE PAPER LANES WHOSE `assumes` IS A SUPERPOSITION, AND THAT
  IS WHY IT NEEDED `Gate`s.**  Every earlier row rides `c_eval C (pureOf f) = pureOf (act f)`,
  which is PHASE-BLIND: it gives `M v = c · w` for some unit `c`.  With one basis state in and one
  out, nobody notices.  With `2^cm` terms summed, the per-term phases must agree, so the circuit is
  taken at the VECTOR level through `Arithmetic.Correctness.uc_eval_toUCom_acts_on_basis` — which
  needs a `Gate`, which is what `MulConstBasis` §8–§10 supplies.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.MulConstBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusCosetPrep

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusRelocAdder
open FormalRV.QParamSpec.CorpusMulConst
open FormalRV.Framework.BaseCom

/-! ## §1 THE CIRCUIT

⚠ The Hadamard layer is NOT a `Gate` (a `Gate` is X/CX/CCX only), so the circuit is a `Com.useq` of
the H band and the `gateCom` of everything after it.  That split is exactly the phase story: the H
layer makes the superposition, and the `Gate` half is what has to act on it term by term. -/

/-- everything after the Hadamards, as one `Gate`.  ⚠ `addConstInto` gets `regBase` in the
ACCUMULATOR slot — it adds the offset into the register itself. -/
def cosetGate (bits cm N Ninv kOff regBase accBase addBase : Nat) : Gate :=
  Gate.seq (mipGate bits N Ninv regBase accBase addBase cm)
    (acGateAll bits kOff regBase addBase)

theorem cosetGate_wellTyped (dim bits cm N Ninv kOff regBase accBase addBase : Nat)
    (h0 : 0 < dim) (hcmb : cm ≤ bits) (hsrc : regBase + bits ≤ accBase)
    (hv : accBase + bits ≤ addBase) (hdim : addBase + bits + 1 ≤ dim) :
    FormalRV.BQAlgo.Gate.WellTyped dim (cosetGate bits cm N Ninv kOff regBase accBase addBase) :=
  ⟨mipGate_wellTyped dim bits N Ninv regBase accBase addBase cm h0 hcmb hsrc hv hdim,
   acGateAll_wellTyped dim bits kOff regBase addBase h0 (by omega) (by omega)⟩

/-! ## §2 WHAT IT DOES TO ONE TERM OF THE SUPERPOSITION

★★★★★★ **THE WHOLE ARITHMETIC OF THE ROW, AND IT PROVES NONE OF ITS OWN.**  `mipAct_spec` does the
multiply; `acGateAll_spec` does the add; `acGateAll_gap` is what keeps the accumulator band clean
across the second stage. -/

set_option maxHeartbeats 2000000 in
theorem cosetGate_applyNat (bits cm N Ninv kOff regBase accBase addBase x : Nat)
    (hcmb : cm ≤ bits) (hkN : kOff < N) (hN : N < 2 ^ bits)
    (hinv : N * Ninv % 2 ^ bits = 1) (hNi : Ninv < 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hx : x < 2 ^ cm) :
    (∀ i, i < bits →
        FormalRV.BQAlgo.Gate.applyNat (cosetGate bits cm N Ninv kOff regBase accBase addBase)
            (FormalRV.QParam.Ex1.bandAssign regBase cm x) (regBase + i)
          = Nat.testBit ((kOff + x * N) % 2 ^ bits) i)
  ∧ (∀ i, i < bits →
        FormalRV.BQAlgo.Gate.applyNat (cosetGate bits cm N Ninv kOff regBase accBase addBase)
            (FormalRV.QParam.Ex1.bandAssign regBase cm x) (accBase + i) = false)
  ∧ (∀ j, j ≤ bits →
        FormalRV.BQAlgo.Gate.applyNat (cosetGate bits cm N Ninv kOff regBase accBase addBase)
            (FormalRV.QParam.Ex1.bandAssign regBase cm x) (addBase + j) = false) := by
  have hn : 0 < 2 ^ bits := Nat.two_pow_pos bits
  set f : BasisFn := FormalRV.QParam.Ex1.bandAssign regBase cm x with hf
  -- ★ the `assumes` assignment, read on each band
  have hfreg : ∀ i, i < bits → f (regBase + i) = Nat.testBit x i := by
    intro i hi
    rw [hf]
    simp only [FormalRV.QParam.Ex1.bandAssign]
    by_cases hic : i < cm
    · rw [if_pos (by omega), show regBase + i - regBase = i from by omega]
    · rw [if_neg (by omega)]
      exact (Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  have hfacc : ∀ i, i < bits → f (accBase + i) = false := by
    intro i hi
    rw [hf]; simp only [FormalRV.QParam.Ex1.bandAssign]; rw [if_neg (by omega)]
  have hfadd : ∀ j, j ≤ bits → f (addBase + j) = false := by
    intro j hj
    rw [hf]; simp only [FormalRV.QParam.Ex1.bandAssign]; rw [if_neg (by omega)]
  -- ★ STAGE 1+2 — the multiplier, quoted
  obtain ⟨mr, ma, md, mc, _⟩ := mipAct_spec bits N Ninv regBase accBase addBase x cm
    hv hsrc hinv hNi hcmb hx f hfreg hfacc (fun j hj => hfadd j (by omega))
    (hfadd bits (le_refl bits))
  have hgdec : FormalRV.BQAlgo.decodeReg (fun i => regBase + i) bits
      (mipAct bits N Ninv regBase accBase addBase cm f) = (N * x) % 2 ^ bits := by
    rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ bits _ _ mr]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ hn)
  -- ★ STAGE 3 — the offset, quoted
  obtain ⟨ar, aadd, acar, _⟩ := acGateAll_spec bits kOff regBase addBase _ (by omega)
    (by omega) (mipAct bits N Ninv regBase accBase addBase cm f) (fun j hj => md j hj) mc hgdec
  have hval : ((N * x) % 2 ^ bits + kOff) % 2 ^ bits = (kOff + x * N) % 2 ^ bits := by
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd_rfl, ← Nat.add_mod]
    rw [show N * x + kOff = kOff + x * N from by ring]
  rw [hval] at ar
  -- ★ the two stages, split.  ⚠ `mipAct_eq_applyNat` is where §8's `Gate` form earns its keep:
  --   the arithmetic above is stated over the ACT, the row below needs the GATE.
  have hsplit : ∀ w, FormalRV.BQAlgo.Gate.applyNat
        (cosetGate bits cm N Ninv kOff regBase accBase addBase) f w
      = FormalRV.BQAlgo.Gate.applyNat (acGateAll bits kOff regBase addBase)
          (mipAct bits N Ninv regBase accBase addBase cm f) w := by
    intro w
    show FormalRV.BQAlgo.Gate.applyNat (acGateAll bits kOff regBase addBase)
        (FormalRV.BQAlgo.Gate.applyNat (mipGate bits N Ninv regBase accBase addBase cm) f) w = _
    rw [← mipAct_eq_applyNat]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hbit := FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit (fun i => regBase + i) bits
      (FormalRV.BQAlgo.Gate.applyNat (acGateAll bits kOff regBase addBase)
        (mipAct bits N Ninv regBase accBase addBase cm f)) i hi
    rw [hsplit, ← hbit, ar]
  · intro i hi
    rw [hsplit,
      acGateAll_gap bits kOff regBase addBase (by omega) _ (accBase + i) (by omega) (by omega)]
    exact ma i hi
  · intro j hj
    rw [hsplit]
    rcases Nat.lt_or_ge j bits with hb | hb
    · exact aadd j hb
    · rw [show j = bits from by omega]; exact acar

/-- ★ …and the frame: every wire the three bands do not name comes back unchanged. -/
theorem cosetGate_off (bits cm N Ninv kOff regBase accBase addBase : Nat)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase) (hcmb : cm ≤ bits)
    (f : BasisFn) (w : Nat) (hw : mcOutside regBase accBase addBase bits w) :
    FormalRV.BQAlgo.Gate.applyNat (cosetGate bits cm N Ninv kOff regBase accBase addBase) f w
      = f w := by
  have hw2 : w < regBase ∨ (regBase + bits ≤ w ∧ w < addBase) ∨ addBase + bits < w := by
    rcases hw with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr h)
  show FormalRV.BQAlgo.Gate.applyNat (acGateAll bits kOff regBase addBase)
      (FormalRV.BQAlgo.Gate.applyNat (mipGate bits N Ninv regBase accBase addBase cm) f) w = _
  rw [← mipAct_eq_applyNat,
    acGateAll_off_gen bits kOff regBase addBase (by omega) _ w hw2]
  exact mipAct_off_gen bits N Ninv regBase accBase addBase cm hsrc hv hcmb f w hw

/-! ## §3 THE TERM-BY-TERM IDENTIFICATION

★★★★★★ **ONE TERM OF THE `assumes` GOES TO ONE TERM OF THE `ensures`.**  With the three band
values and the frame, the two assignments agree at EVERY wire — which is what a vector equality
needs and what a basis row's `satisfiesKetStab` would have let us skip. -/

set_option maxHeartbeats 2000000 in
theorem cosetGate_term (bits cm N Ninv kOff regBase accBase addBase x : Nat)
    (hcmb : cm ≤ bits) (hkN : kOff < N) (hN : N < 2 ^ bits)
    (hinv : N * Ninv % 2 ^ bits = 1) (hNi : Ninv < 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hx : x < 2 ^ cm) :
    FormalRV.BQAlgo.Gate.applyNat (cosetGate bits cm N Ninv kOff regBase accBase addBase)
        (FormalRV.QParam.Ex1.bandAssign regBase cm x)
      = mcEnc bits regBase accBase addBase ((kOff + x * N) % 2 ^ bits) := by
  obtain ⟨hr, ha, hd⟩ := cosetGate_applyNat bits cm N Ninv kOff regBase accBase addBase x
    hcmb hkN hN hinv hNi hsrc hv hx
  funext w
  by_cases h1 : ∃ i, i < bits ∧ w = regBase + i
  · obtain ⟨i, hi, rfl⟩ := h1
    rw [hr i hi, mcEnc_reg bits regBase accBase addBase _ i hsrc hv hi]
  by_cases h2 : ∃ i, i < bits ∧ w = accBase + i
  · obtain ⟨i, hi, rfl⟩ := h2
    rw [ha i hi, mcEnc_acc bits regBase accBase addBase _ i hv hi]
  by_cases h3 : ∃ j, j ≤ bits ∧ w = addBase + j
  · obtain ⟨j, hj, rfl⟩ := h3
    rw [hd j hj, mcEnc_add bits regBase accBase addBase _ j hj]
  · push_neg at h1 h2 h3
    have hout : mcOutside regBase accBase addBase bits w := by
      rcases Nat.lt_or_ge w regBase with h | h
      · exact Or.inl h
      rcases Nat.lt_or_ge w (regBase + bits) with hb | hb
      · exact absurd (show w = regBase + (w - regBase) from by omega)
          (h1 (w - regBase) (by omega))
      rcases Nat.lt_or_ge w accBase with h' | h'
      · exact Or.inr (Or.inl ⟨hb, h'⟩)
      rcases Nat.lt_or_ge w (accBase + bits) with hb' | hb'
      · exact absurd (show w = accBase + (w - accBase) from by omega)
          (h2 (w - accBase) (by omega))
      rcases Nat.lt_or_ge w addBase with hlo | hlo
      · exact Or.inr (Or.inr (Or.inl ⟨hb', hlo⟩))
      rcases Nat.lt_or_ge (addBase + bits) w with hhi | hhi
      · exact Or.inr (Or.inr (Or.inr hhi))
      · exact absurd (show w = addBase + (w - addBase) from by omega)
          (h3 (w - addBase) (by omega))
    rw [cosetGate_off bits cm N Ninv kOff regBase accBase addBase hsrc hv hcmb _ w hout,
      mcEnc_off bits regBase accBase addBase _ w hsrc hv hout]
    simp only [FormalRV.QParam.Ex1.bandAssign]
    rw [if_neg (by rcases hout with hA | ⟨hB, hC⟩ | ⟨hD, hE⟩ | hF <;> omega)]


/-! ## §4 THE ROW, ONCE, FOR BOTH PAPERS

⚠ The two blocks differ ONLY in the offset's NAME (`kOff` in `80_CainXu2026.prog`, `k` in
`60_GE2021.prog`), so the value expression is a PARAMETER here and each lane pins it. -/

/-- the whole gadget's `Com`: the Hadamard layer, then the `Gate`. -/
noncomputable def cosetCom (dim bits cm N Ninv kOff regBase accBase addBase : Nat) : BaseCom dim :=
  Com.useq (FormalRV.QParam.Ex1.hBandCom dim regBase cm)
    (gateCom dim (cosetGate bits cm N Ninv kOff regBase accBase addBase))

set_option maxHeartbeats 1000000 in
/-- ★ the `ensures`, as a scaled `Finset` sum of encodings — the Σ counterpart of `mcEnc`. -/
theorem toVec_coset_post (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (jv : String)
    (valE : SExpr) (bits cm N kOff regBase accBase addBase : Nat)
    (hN : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (.var "cm"))) = 2 ^ cm)
    (hRLo : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z) (SExpr.var "regBase") = (regBase : ℂ))
    (hRHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z)
        ((SExpr.var "regBase").add (.var "bits")) = ((regBase + bits : Nat) : ℂ))
    (hALo : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z) (SExpr.var "accBase") = (accBase : ℂ))
    (hAHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z)
        ((SExpr.var "accBase").add (.var "bits")) = ((accBase + bits : Nat) : ℂ))
    (hDLo : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z) (SExpr.var "addBase") = (addBase : ℂ))
    (hDHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z)
        (((SExpr.var "addBase").add (.var "bits")).add (.lit 1))
          = ((addBase + bits + 1 : Nat) : ℂ))
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z)
        ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var "cm")).sqrt))
          = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ cm) : ℂ)))
    (hVal : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar jv ((j : Nat) : ℂ)) valE)
        = (kOff + j * N) % 2 ^ bits) :
    Ket.toVec de F c dim
        (.sum jv ((SExpr.lit 2).pow (.var "cm"))
          (.smul ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var "cm")).sqrt))
            (.w (.tensor (.tensor (.ketE valE mcRegBand) (.ketConst false mcAccBand))
              (.ketConst false mcAddBand)))))
      = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ cm) : ℂ)) •
          ∑ j ∈ Finset.range (2 ^ cm),
            f_to_vec dim (mcEnc bits regBase accBase addBase ((kOff + j * N) % 2 ^ bits)) := by
  rw [toVec_sum, hN]
  have hbr : ∀ j : Nat,
      Ket.toVec de F (c.withVar jv ((j : Nat) : ℂ)) dim
          (.smul ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var "cm")).sqrt))
            (.w (.tensor (.tensor (.ketE valE mcRegBand) (.ketConst false mcAccBand))
              (.ketConst false mcAddBand))))
        = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ cm) : ℂ))
          • f_to_vec dim (mcEnc bits regBase accBase addBase ((kOff + j * N) % 2 ^ bits)) := by
    intro j
    rw [toVec_smul, hS, toVec_of_isBasis _ _ _ _ _ rfl]
    congr 2
    have hRw : Band.wires de F (c.withVar jv ((j : Nat) : ℂ)) mcRegBand
        = strideWires regBase 1 bits := by
      rw [mcRegBand, wires_range_q de F _ _ _ regBase (regBase + bits) (hRLo _) (hRHi _)]
      congr 1; omega
    have hAw : Band.wires de F (c.withVar jv ((j : Nat) : ℂ)) mcAccBand
        = strideWires accBase 1 bits := by
      rw [mcAccBand, wires_range_q de F _ _ _ accBase (accBase + bits) (hALo _) (hAHi _)]
      congr 1; omega
    have hDw : Band.wires de F (c.withVar jv ((j : Nat) : ℂ)) mcAddBand
        = strideWires addBase 1 (bits + 1) := by
      rw [mcAddBand, wires_range_q de F _ _ _ addBase (addBase + bits + 1) (hDLo _) (hDHi _)]
      congr 1; omega
    simp only [basisOf, hRw, hAw, hDw, hVal j, mcEnc]
  simp [hbr, List.smul_sum, finset_range_sum_eq_list, map_flatMap_singleton, Function.comp_def]

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ **COSET PREPARATION MEETS ITS SPEC.**  `|0…0⟩` ↦ the uniform superposition over
`{ (kOff + j·N) mod 2^bits : j < 2^cm }`, accumulator and addend band clean.

⚠ THE `assumes` NEEDS NO BAND PINS AT ALL.  `|0⟩` over any band writes `false` onto an already
all-`false` assignment, so which wires it names cannot matter — only the `ensures` side reads them.
`toVec_uniform_band`'s docstring records the same observation for the contiguous H-band row. -/
theorem specTriple_of_cosetPrep
    (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (jv : String) (valE : SExpr)
    (bits cm N Ninv kOff regBase accBase addBase : Nat)
    (hbind : b.binders = [])
    (hA : b.assumes = some { ket := .w (.tensor
      (.tensor (.ketConst false mcRegBand) (.ketConst false mcAccBand))
      (.ketConst false mcAddBand)) })
    (hE : b.ensures = some { ket := (Ket.sum jv ((SExpr.lit 2).pow (.var "cm"))
      (.smul ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var "cm")).sqrt))
        (.w (.tensor (.tensor (.ketE valE mcRegBand) (.ketConst false mcAccBand))
          (.ketConst false mcAddBand))))) })
    (hNv : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (.var "cm"))) = 2 ^ cm)
    (hRLo : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z) (SExpr.var "regBase") = (regBase : ℂ))
    (hRHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z)
        ((SExpr.var "regBase").add (.var "bits")) = ((regBase + bits : Nat) : ℂ))
    (hALo : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z) (SExpr.var "accBase") = (accBase : ℂ))
    (hAHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z)
        ((SExpr.var "accBase").add (.var "bits")) = ((accBase + bits : Nat) : ℂ))
    (hDLo : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z) (SExpr.var "addBase") = (addBase : ℂ))
    (hDHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z)
        (((SExpr.var "addBase").add (.var "bits")).add (.lit 1))
          = ((addBase + bits + 1 : Nat) : ℂ))
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar jv z)
        ((SExpr.lit 1).div (((SExpr.lit 2).pow (.var "cm")).sqrt))
          = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ cm) : ℂ)))
    (hVal : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar jv ((j : Nat) : ℂ)) valE)
        = (kOff + j * N) % 2 ^ bits)
    -- the `requires`, VERBATIM
    (hcmb : cm ≤ bits) (hkN : kOff < N) (hNb : N < 2 ^ bits)
    (hinv : N * Ninv % 2 ^ bits = 1) (hNi : Ninv < 2 ^ bits)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hdim : addBase + bits + 1 ≤ dim) (h0 : 0 < dim) :
    specTriple b de F c dim (cosetCom dim bits cm N Ninv kOff regBase accBase addBase) := by
  have hwt := cosetGate_wellTyped dim bits cm N Ninv kOff regBase accBase addBase h0 hcmb hsrc
    hv hdim
  set G : Gate := cosetGate bits cm N Ninv kOff regBase accBase addBase with hG
  refine specTriple_of_conjugation b de F c dim _
    (uc_eval (FormalRV.BQAlgo.Gate.toUCom dim G) * FormalRV.QParam.Ex1.bandMat dim regBase cm)
    ?_ _ _ hA hE rfl ?_
  · intro ρ
    show c_eval (gateCom dim G) (c_eval (FormalRV.QParam.Ex1.hBandCom dim regBase cm) ρ) = _
    rw [FormalRV.QParam.Ex1.c_eval_hBandCom, c_eval_gateCom_conj G hwt, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · rw [hbind]
    have hpre : Ket.toVec de F c dim
        (.w (.tensor (.tensor (.ketConst false mcRegBand) (.ketConst false mcAccBand))
          (.ketConst false mcAddBand)))
        = FormalRV.QParam.Ex1.zeroKet dim := by
      rw [toVec_of_isBasis _ _ _ _ _ rfl]
      show f_to_vec dim _ = f_to_vec dim (fun _ => false)
      congr 1
      simp only [basisOf]
      rw [FormalRV.QParamSpec.CorpusRail.foldl_setAt_false _ _ (fun _ => rfl),
        FormalRV.QParamSpec.CorpusRail.foldl_setAt_false _ _ (fun _ => rfl)]
      exact FormalRV.QParamSpec.CorpusRail.foldl_setAt_false _ _ (fun _ => rfl)
    show uc_eval (FormalRV.BQAlgo.Gate.toUCom dim G) * FormalRV.QParam.Ex1.bandMat dim regBase cm
        * Ket.toVec de F c dim _ = Ket.toVec de F c dim _
    rw [hpre, Matrix.mul_assoc,
      FormalRV.QParam.Ex1.bandMat_on_zeros_norm dim regBase cm (by omega),
      toVec_coset_post de F c dim jv valE bits cm N kOff regBase accBase addBase hNv
        hRLo hRHi hALo hAHi hDLo hDHi hS hVal,
      FormalRV.QParam.Ex1.uniformBand, Matrix.mul_smul, Matrix.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl (fun x hx => ?_))
    rw [Finset.mem_range] at hx
    rw [FormalRV.BQAlgo.uc_eval_toUCom_acts_on_basis dim G hwt, hG,
      cosetGate_term bits cm N Ninv kOff regBase accBase addBase x hcmb hkN hNb hinv hNi
        hsrc hv hx]


end FormalRV.QParamSpec.CorpusCosetPrep

-- reparse-2026-08-29
