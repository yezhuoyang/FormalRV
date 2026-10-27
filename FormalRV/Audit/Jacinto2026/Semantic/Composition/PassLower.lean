import FormalRV.Audit.Jacinto2026.Semantic.Composition.Window
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.SmallRows

/-!
# The multiplication, lowered

`jcMultiplication(m, cnt, cb)` is GE2021's `hadamards` on the exponent window, then the two passes
`jcMultiplyAdd(m, 0, cb)` and `jcMultiplyAdd(m, 1, cb + numWinMul·stepRec)`; a pass is
`jcMultiplyAddFull`'s `numFullMul` lookup additions of `wMul`-bit source windows and one last
lookup addition of the remaining `jL − numFullMul·wMul` bits.  Pass `p` of window `m` reads the
register `(m + p) mod 2` selects (`jcSrc`) and adds into the other (`jcTgt`).  With the globals
read from the environment (`JcEnv`), the three lower to the Hadamard band and the lowered lookup
additions (`maf_lower`, `madd_lower`, `mul_lower`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets)
open FormalRV.QParam.ExE (comAsc)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq)
open FormalRV.QParam.Ex1 (hBandCom)

/-- The globals a multiplication reads. -/
structure JcEnv (env : VarEnv) (aenv : ArrEnv) (W tB E eB cB jL wM aB bB nF nW tS S : Nat) : Prop where
  bits : (GExpr.var "bits").eval env aenv = W
  tBase : (GExpr.var "tBase").eval env aenv = tB
  wExp : (GExpr.var "wExp").eval env aenv = E
  expWire : (GExpr.var "expWire").eval env aenv = eB
  cBase : (GExpr.var "cBase").eval env aenv = cB
  jL : (GExpr.var "jL").eval env aenv = jL
  wMul : (GExpr.var "wMul").eval env aenv = wM
  aBase : (GExpr.var "aBase").eval env aenv = aB
  bBase : (GExpr.var "bBase").eval env aenv = bB
  numFullMul : (GExpr.var "numFullMul").eval env aenv = nF
  numWinMul : (GExpr.var "numWinMul").eval env aenv = nW
  tSize : (GExpr.var "tSize").eval env aenv = tS
  stepRec : (GExpr.var "stepRec").eval env aenv = S

theorem var_cons {x a : String} (h : x ≠ a) (n : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var a).eval ((x, n) :: env) aenv = (GExpr.var a).eval env aenv := by
  have hb : (x == a) = false := beq_false_of_ne h
  simp [FormalRV.Symbolic.NExpr.eval, List.find?, hb]

/-- the globals, under the window binder `k` -/
theorem JcEnv.k {env : VarEnv} {aenv : ArrEnv} {W tB E eB cB jL wM aB bB nF nW tS S : Nat}
    (h : JcEnv env aenv W tB E eB cB jL wM aB bB nF nW tS S) (n : Nat) :
    JcEnv (("k", n) :: env) aenv W tB E eB cB jL wM aB bB nF nW tS S :=
  ⟨(var_cons (by decide) n env aenv).trans h.bits, (var_cons (by decide) n env aenv).trans h.tBase,
    (var_cons (by decide) n env aenv).trans h.wExp, (var_cons (by decide) n env aenv).trans h.expWire,
    (var_cons (by decide) n env aenv).trans h.cBase, (var_cons (by decide) n env aenv).trans h.jL,
    (var_cons (by decide) n env aenv).trans h.wMul, (var_cons (by decide) n env aenv).trans h.aBase,
    (var_cons (by decide) n env aenv).trans h.bBase,
    (var_cons (by decide) n env aenv).trans h.numFullMul,
    (var_cons (by decide) n env aenv).trans h.numWinMul, (var_cons (by decide) n env aenv).trans h.tSize,
    (var_cons (by decide) n env aenv).trans h.stepRec⟩

/-- the register pass `p` of window `m` reads -/
def jcSrc (aB bB m p : Nat) : Nat := aB + (m + p) % 2 * (bB - aB)

/-- the register it adds into -/
def jcTgt (aB bB m p : Nat) : Nat := aB + (m + p + 1) % 2 * (bB - aB)

section Lower

variable (aenv : ArrEnv) (env venv : VarEnv) (dim : Nat)

/-- `la_lower` at the call's own widths `wq = D + 1`, `hq = Du + 1` -/
theorem la_lower' (W tB L eB cB jL D Du wq hq sB yB tOff cb F : Nat) (hwq : wq = D + 1)
    (hhq : hq = Du + 1) (h2 : 2 ≤ W) (hWj : W < jL)
    (hW : (GExpr.var "bits").eval env aenv = W) (htB : (GExpr.var "tBase").eval env aenv = tB)
    (hL : (GExpr.var "wExp").eval env aenv = L) (heB : (GExpr.var "expWire").eval env aenv = eB)
    (hcB : (GExpr.var "cBase").eval env aenv = cB) (hjL : (GExpr.var "jL").eval env aenv = jL) :
    (elabAt jcGadgets aenv (F + 12 * D + 50) env
        (.call "jcLookupAdd" ([wq, hq, sB, yB, tOff, cb].map GExpr.lit) MapExpr.idM)).toBaseCom
      aenv dim venv 0 = some (jcLaCom aenv dim W tB L eB cB jL D Du sB yB tOff cb) := by
  subst hwq hhq
  exact la_lower aenv env venv dim W tB L eB cB jL D Du sB yB tOff cb F h2 hWj hW htB hL heB hcB hjL

variable {W tB E eB cB jL wM aB bB nF nW tS S : Nat}

/-- a full window of pass `p` of window `m` -/
noncomputable def jcFull (m p cbP k : Nat) : BaseCom dim :=
  jcLaCom aenv dim W tB E eB cB jL (E + (wM - 1)) (wM - 1) (jcSrc aB bB m p + k * wM)
    (jcTgt aB bB m p) (((2 * m + p) * nW + k) * tS) (cbP + k * S)

/-- the pass's last window, of the remaining `jL − nF·wM` bits -/
noncomputable def jcLast (m p cbP : Nat) : BaseCom dim :=
  jcLaCom aenv dim W tB E eB cB jL (E + (jL - nF * wM - 1)) (jL - nF * wM - 1)
    (jcSrc aB bB m p + nF * wM) (jcTgt aB bB m p) (((2 * m + p) * nW + nF) * tS) (cbP + nF * S)

/-- pass `p` of window `m`: the full windows, then the last -/
noncomputable def jcPass (m p cbP : Nat) : BaseCom dim :=
  Com.useq (comAsc (jcFull aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL)
      (wM := wM) (aB := aB) (bB := bB) (nW := nW) (tS := tS) (S := S) m p cbP) nF)
    (jcLast aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL) (wM := wM)
      (aB := aB) (bB := bB) (nF := nF) (nW := nW) (tS := tS) (S := S) m p cbP)

variable {env} in
/-- ★ `jcMultiplyAddFull(m, p, cbP)`: the `nF` full windows -/
theorem maf_lower (He : JcEnv env aenv W tB E eB cB jL wM aB bB nF nW tS S) (m p cbP F : Nat)
    (hwM : 1 ≤ wM) (h2 : 2 ≤ W) (hWj : W < jL) :
    (elabAt jcGadgets aenv (F + 12 * (E + wM) + 58) env
        (.call "jcMultiplyAddFull" ([m, p, cbP].map GExpr.lit) MapExpr.idM)).toBaseCom aenv dim
      venv 0 = some (comAsc (jcFull aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB)
        (jL := jL) (wM := wM) (aB := aB) (bB := bB) (nW := nW) (tS := tS) (S := S) m p cbP) nF) := by
  have hnF := He.numFullMul
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv] at hnF
  rw [show F + 12 * (E + wM) + 58 = (F + 12 * (E + wM) + 57) + 1 by ring,
    FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 12 * (E + wM) + 57 = (F + 12 * (E + wM) + 56) + 1 by ring,
    FormalRV.QParam.elab_forRange]
  simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, hnF]
  refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
  have Hk := He.k k
  have h1 := He.wExp; have h2' := He.wMul; have h3 := He.aBase; have h4 := He.bBase
  have h5 := He.numWinMul; have h6 := He.tSize; have h7 := He.stepRec
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv] at h1 h2' h3 h4
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv] at h5 h6 h7
  rw [show F + 12 * (E + wM) + 56 = (F + 12 * (E + wM) + 55) + 1 by ring, call_lits aenv _ rfl _
    [E + wM, wM, jcSrc aB bB m p + k * wM, jcTgt aB bB m p, ((2 * m + p) * nW + k) * tS, cbP + k * S]
    (M' := MapExpr.idM) (by rfl) rfl
    (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, jcSrc, jcTgt, h1, h2', h3,
      h4, h5, h6, h7]) _ rfl,
    show F + 12 * (E + wM) + 55 + 1 = (F + 18) + 12 * (E + (wM - 1)) + 50 by omega]
  exact la_lower' aenv _ venv dim W tB E eB cB jL (E + (wM - 1)) (wM - 1) _ _ _ _ _ _ (F + 18)
    (by omega) (by omega) h2 hWj Hk.bits Hk.tBase Hk.wExp Hk.expWire Hk.cBase Hk.jL

variable {env} in
/-- ★ `jcMultiplyAdd(m, p, cbP)`: the pass -/
theorem madd_lower (He : JcEnv env aenv W tB E eB cB jL wM aB bB nF nW tS S) (m p cbP F : Nat)
    (hwM : 1 ≤ wM) (hl1 : nF * wM < jL) (hl2 : jL - nF * wM ≤ wM) (h2 : 2 ≤ W) (hWj : W < jL) :
    (elabAt jcGadgets aenv (F + 12 * (E + wM) + 60) env
        (.call "jcMultiplyAdd" ([m, p, cbP].map GExpr.lit) MapExpr.idM)).toBaseCom aenv dim
      venv 0 = some (jcPass aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL)
        (wM := wM) (aB := aB) (bB := bB) (nF := nF) (nW := nW) (tS := tS) (S := S) m p cbP) := by
  have h1 := He.wExp; have h2' := He.wMul; have h3 := He.aBase; have h4 := He.bBase
  have h5 := He.numWinMul; have h6 := He.tSize; have h7 := He.stepRec; have h8 := He.jL
  have h9 := He.numFullMul
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv] at h1 h2' h3 h4
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv] at h5 h6 h7 h8 h9
  rw [show F + 12 * (E + wM) + 60 = (F + 12 * (E + wM) + 59) + 1 by ring,
    FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 12 * (E + wM) + 59 = (F + 12 * (E + wM) + 58) + 1 by ring, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 12 * (E + wM) + 58 = (F + 12 * (E + wM) + 57) + 1 by ring, call_lits aenv env rfl _
      [m, p, cbP] (M' := MapExpr.idM) (by rfl) rfl
      (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]) _ rfl]
    exact maf_lower aenv venv dim He m p cbP F hwM h2 hWj
  · rw [show F + 12 * (E + wM) + 58 = (F + 12 * (E + wM) + 57) + 1 by ring, call_lits aenv env rfl _
      [E + jL - nF * wM, jL - nF * wM, jcSrc aB bB m p + nF * wM, jcTgt aB bB m p,
        ((2 * m + p) * nW + nF) * tS, cbP + nF * S] (M' := MapExpr.idM) (by rfl) rfl
      (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, jcSrc, jcTgt, h1, h2', h3,
        h4, h5, h6, h7, h8, h9]) _ rfl,
      show F + 12 * (E + wM) + 57 + 1 = (F + 12 * (E + wM) + 8 - 12 * (E + (jL - nF * wM - 1))) +
        12 * (E + (jL - nF * wM - 1)) + 50 by omega]
    exact la_lower' aenv env venv dim W tB E eB cB jL (E + (jL - nF * wM - 1)) (jL - nF * wM - 1) _ _
      _ _ _ _ _ (by omega) (by omega) h2 hWj He.bits He.tBase He.wExp He.expWire He.cBase He.jL

end Lower

/-- GE2021's `hadamards` elaborates in Jacinto's table as in GE2021's -/
theorem jc_hadamards_environment :
    CxGenvCongr.GenvAgree jcGadgets FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets
      ["hadamards"] where
  find n hn := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst hn; rfl
  closed n hn d hd x hx := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst hn
    (conv at hd => lhs; whnf)
    cases hd
    simp_all [CxGenvCongr.callNames]
  resolve n hn := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst hn; decide

theorem jc_hadamards_lower (aenv : ArrEnv) (dim eB cnt F : Nat) (env venv : VarEnv) :
    (elabAt jcGadgets aenv (F + 3) env
        (Circ.call "hadamards" [GExpr.lit eB, GExpr.lit cnt] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (hBandCom dim eB cnt) := by
  have h : elabAt jcGadgets aenv (F + 3) env
      (Circ.call "hadamards" [GExpr.lit eB, GExpr.lit cnt] MapExpr.idM) =
      elabAt FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets aenv (F + 3) env
        (Circ.call "hadamards" [GExpr.lit eB, GExpr.lit cnt] MapExpr.idM) := by
    simp only [FormalRV.QParam.elabAt_eq_instantiate]
    exact CxGenvCongr.instantiate_genv_congr jc_hadamards_environment aenv _ env _
      (fun x hx ↦ by
        simp only [CxGenvCongr.callNames, List.mem_singleton] at hx
        subst hx; decide)
  rw [h]
  exact FormalRV.Audit.GidneyEkera2021.SemanticProof.hadamards_lower dim eB cnt F env venv

section Mul

variable (aenv : ArrEnv) (dim : Nat) {env : VarEnv} (venv : VarEnv)
variable {W tB E eB cB jL wM aB bB nF nW tS S : Nat}

/-- ★★ **`jcMultiplication(m, cnt, cb)` lowers to the Hadamards and the two passes** -/
theorem mul_lower (He : JcEnv env aenv W tB E eB cB jL wM aB bB nF nW tS S) (m cnt cb F : Nat)
    (hwM : 1 ≤ wM) (hl1 : nF * wM < jL) (hl2 : jL - nF * wM ≤ wM) (h2 : 2 ≤ W) (hWj : W < jL) :
    (elabAt jcGadgets aenv (F + 12 * (E + wM) + 64) env
        (.call "jcMultiplication" ([m, cnt, cb].map GExpr.lit) MapExpr.idM)).toBaseCom aenv dim
      venv 0 = some (Com.useq (hBandCom dim eB cnt)
        (Com.useq (jcPass aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL)
            (wM := wM) (aB := aB) (bB := bB) (nF := nF) (nW := nW) (tS := tS) (S := S) m 0 cb)
          (jcPass aenv dim (W := W) (tB := tB) (E := E) (eB := eB) (cB := cB) (jL := jL)
            (wM := wM) (aB := aB) (bB := bB) (nF := nF) (nW := nW) (tS := tS) (S := S) m 1
            (cb + nW * S)))) := by
  have h1 := He.expWire; have h5 := He.numWinMul; have h7 := He.stepRec
  simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv] at h1 h5 h7
  rw [show F + 12 * (E + wM) + 64 = (F + 12 * (E + wM) + 63) + 1 by ring,
    FormalRV.QParam.elab_call_idM jcGadgets aenv _ env rfl _ rfl]
  simp only [Circ.substE]
  rw [show F + 12 * (E + wM) + 63 = (F + 12 * (E + wM) + 62) + 1 by ring, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show F + 12 * (E + wM) + 62 = (F + 12 * (E + wM) + 61) + 1 by ring, call_lits aenv env rfl _
      [eB, cnt] (M' := MapExpr.idM) (by rfl) rfl
      (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, h1]) _ rfl,
      show F + 12 * (E + wM) + 61 + 1 = (F + 12 * (E + wM) + 59) + 3 by ring]
    exact jc_hadamards_lower aenv dim eB cnt _ env venv
  rw [show F + 12 * (E + wM) + 62 = (F + 12 * (E + wM) + 61) + 1 by ring, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [call_lits aenv env rfl _ [m, 0, cb] (M' := MapExpr.idM) (by rfl) rfl
      (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst]) _ rfl,
      show F + 12 * (E + wM) + 60 + 1 = (F + 1) + 12 * (E + wM) + 60 by ring]
    exact madd_lower aenv venv dim He m 0 cb (F + 1) hwM hl1 hl2 h2 hWj
  · rw [call_lits aenv env rfl _ [m, 1, cb + nW * S] (M' := MapExpr.idM) (by rfl) rfl
      (by simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.NExpr.subst, h5, h7]) _ rfl,
      show F + 12 * (E + wM) + 60 + 1 = (F + 1) + 12 * (E + wM) + 60 by ring]
    exact madd_lower aenv venv dim He m 1 (cb + nW * S) (F + 1) hwM hl1 hl2 h2 hWj

end Mul

#verify_clean maf_lower
#verify_clean madd_lower
#verify_clean mul_lower

end FormalRV.Audit.Jacinto2026.Driver
