import FormalRV.Audit.CainXu2026.Semantic.FullState.Top.Names
import FormalRV.Audit.CainXu2026.Semantic.FullState.Top.Straddled
import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.Contracts.HoareArithmeticReference

/-!
# Cain–Xu `cainxu2026`: the parsed program's statements

This module reads the parsed program `cainxu2026` (bound as `cxNewProg`) statement by statement. It
names the statements' parts (`cxW`, `cxHalf`, `cxT0`, …, `cxSt7`) and proves `cxNewProg_split` (the
program is these eight statements, text for text) and `cxNewProg_elab`. It lowers the readout loop
to the `roChain` sweep (`cxRo_lower`), relates the modexp row's output to the zone band
(`meQN_zone`), and identifies the rows' modexp output with the arithmetic reference (`cxArith`,
`arith_vec_eq`, `cx_arith_eq`). `Semantic` builds on it.
-/

set_option autoImplicit false

/-! ## `cainxu2026`: the parsed program's statements

The parsed program is seven calls and gates followed by its own readout loop (`cxNewProg_split`).
The loop lowers to GE2021's `roChain` sweep (`cxRo_lower`), whose word action is the sweep's own
(`FullState.ro_action`). The mod-exp row's output, read on the prepared words, is GE2021's
`topOut5` over the zone band from `ancZone` to the end of the address zones (`meQN_zone`), and the
state before the inverse QFT is the arithmetic reference on the `nA + ehL` Hadamarded exponent
wires (`cx_arith_eq`). -/

namespace FormalRV.Audit.CainXu2026.CxTop

open FormalRV.Audit.Shared
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisReadout (roChain roChain_eq_foldl)
open FormalRV.QParam.GateLang
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Audit.Shared.WordContract
open FormalRV.Audit.SharedGadgets.FullState (laM pprM lwS meQN meSN maClrN topU4 topU4_bit topB4_eq
  topOut5)
open FormalRV.Audit.Shared.FullState (topB4)
open Matrix

prog_def cxNewProg from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"

/-! ### The statements, read off the parse -/

def cxW : GExpr := (GExpr.var "wExp").add (GExpr.var "wMul")
def cxHalf : GExpr := cxW.div (GExpr.lit 2)
def cxRest : GExpr := cxW.sub cxHalf
def cxT0 : GExpr := ((GExpr.lit 2).pow cxW).sub (.lit 1)
def cxT1 : GExpr := (((cxT0.add (.var "W")).add ((GExpr.lit 2).pow cxHalf)).sub cxHalf).sub (.lit 1)
def cxT2 : GExpr := ((cxT1.add ((GExpr.lit 2).pow cxRest)).sub cxRest).sub (.lit 1)

/-- the program's record count, as the parse writes it -/
def cxRecE : GExpr := (GExpr.var "numMults").mul (((GExpr.lit 2).mul (.var "numWinMul")).mul cxT2)

def cxId : MapExpr := MapExpr.gen (GExpr.var "#i")
def cxCB : GExpr := (GExpr.var "ctrlWire").add (GExpr.lit 1)

def cxA0 : List GExpr := [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1, .var "pBase",
  .var "accBase", .var "addBase"]
def cxA1 : List GExpr := [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0, .var "wBase",
  .var "accBase", .var "addBase"]
/-- the Hadamarded exponent width `nA + ehL`, as the parse writes it -/
def cxNE : GExpr := (GExpr.var "nA").add (.var "ehL")

def cxA2 : List GExpr := [.var "expWire", cxNE]
def cxA4 : List GExpr := [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep",
  .var "pieceLen", .var "lgPiece", .var "pBase", .var "wBase", .var "ancZone", .var "addrZone",
  .var "expWire", .var "numMults", .var "numWinMul", .var "tSize", .var "ctrlWire", cxCB]
def cxA5 : List GExpr := [.var "wExp", .var "expWire", cxNE, .var "nA", .var "bits",
  .var "gSep", .var "pieceLen", .var "wMul", .var "numWinMul", .var "ancZone", .var "addrZone"]
def cxA6 : List GExpr := [.lit 1, .var "expWire", .var "recBase", cxNE, cxCB.add cxRecE]

/-- the readout loop's count, active register and record slot -/
def cxRoN : GExpr :=
  ((((GExpr.var "bits").add (.var "gSep")).sub (.lit 1)).div (.var "gSep")).mul
    (((GExpr.lit 2).mul (.var "pieceLen")).add (.lit 1))
def cxRoB : GExpr :=
  (GExpr.var "pBase").add (((GExpr.var "numMults").mod (.lit 2)).mul
    ((GExpr.var "wBase").sub (.var "pBase")))
def cxRoC : GExpr :=
  cxCB.add (((cxRecE.add (.var "nA")).add (.var "ehL")).add (.var "i"))

def cxSt0 : Circ := Circ.call "cosetPrepFromZero" cxA0 cxId
def cxSt1 : Circ := Circ.call "cosetPrepFromZero" cxA1 cxId
def cxSt2 : Circ := Circ.call "hadamards" cxA2 cxId
def cxSt3 : Circ := Circ.X (.var "ctrlWire")
def cxSt4 : Circ := Circ.call "cxModExp" cxA4 cxId
def cxSt5 : Circ := Circ.call "cxIQFT" cxA5 cxId
def cxSt6 : Circ := Circ.call "cxExpMeasure" cxA6 cxId
def cxSt7 : Circ := Circ.forRange "i" (.lit 0) cxRoN (Circ.measure (cxRoB.add (.var "i")) cxRoC)

/-- the parsed program is these eight statements, text for text -/
theorem cxNewProg_split :
    cxNewProg = (cxSt0 ⨾ (cxSt1 ⨾ (cxSt2 ⨾ (cxSt3 ⨾ (cxSt4 ⨾ (cxSt5 ⨾ (cxSt6 ⨾ cxSt7))))))) :=
  rfl

theorem cxNewProg_elab (N : Nat) (aenv : ArrEnv) (env : VarEnv) :
    elabAt cxGadgets aenv (N + 8) env cxNewProg =
      (elabAt cxGadgets aenv (N + 7) env cxSt0 ⨾ (elabAt cxGadgets aenv (N + 6) env cxSt1 ⨾
        (elabAt cxGadgets aenv (N + 5) env cxSt2 ⨾ (elabAt cxGadgets aenv (N + 4) env cxSt3 ⨾
          (elabAt cxGadgets aenv (N + 3) env cxSt4 ⨾ (elabAt cxGadgets aenv (N + 2) env cxSt5 ⨾
            (elabAt cxGadgets aenv (N + 1) env cxSt6 ⨾
              elabAt cxGadgets aenv (N + 1) env cxSt7))))))) := by
  rw [cxNewProg_split]
  rfl

/-- the record count's value -/
theorem cxRecE_value (env : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name) :
    cxRecE.eval env aenv =
      v "numMults" * (2 * v "numWinMul" * laM (v "wExp" + v "wMul") (v "W")) := by
  have h1 := hargs "numMults" (by simp)
  have h2 := hargs "numWinMul" (by simp)
  have h3 := hargs "wExp" (by simp)
  have h4 := hargs "wMul" (by simp)
  have h5 := hargs "W" (by simp)
  simp only [nexpr_eval] at h1 h2 h3 h4 h5
  simp only [cxRecE, cxT0, cxT1, cxT2, cxW, cxHalf, cxRest, nexpr_eval, h1, h2, h3, h4, h5, laM,
    pprM]
  have a := Nat.lt_two_pow_self (n := (v "wExp" + v "wMul") / 2)
  have b := Nat.lt_two_pow_self (n := v "wExp" + v "wMul" - (v "wExp" + v "wMul") / 2)
  have d := Nat.one_le_two_pow (n := v "wExp" + v "wMul")
  congr 2
  omega

/-! ### The readout loop -/

/-- the program's own readout loop lowers to the `roChain` sweep -/
theorem cxRo_lower (dim G B cb N : Nat) (env venv : VarEnv) (aenv : ArrEnv)
    (hN : cxRoN.eval env aenv = N)
    (hB : ∀ x : Nat, (cxRoB.add (GExpr.var "i")).eval (("i", x) :: env) aenv = B + x)
    (hC : ∀ x : Nat, cxRoC.eval (("i", x) :: env) aenv = cb + x) :
    (elabAt cxGadgets aenv (G + 2) env cxSt7).toBaseCom aenv dim venv 0 =
      some (roChain dim B cb N) := by
  rw [cxSt7, FormalRV.QParam.elab_forRange]
  have hlo : (GExpr.lit 0).eval env aenv = 0 := rfl
  rw [hN, hlo, Nat.sub_zero, roChain_eq_foldl]
  refine toBaseCom_unrollAsc aenv dim venv 0 _
    (fun k => writeCell dim (B + k) (cb + k)) (fun k => ?_) N
  rw [FormalRV.QParam.elab_measure, hB (0 + k), hC (0 + k)]
  show (Circ.measure (GExpr.lit (B + (0 + k))) (GExpr.lit (cb + (0 + k)))).toBaseCom aenv dim venv 0
      = _
  rw [Nat.zero_add]
  show (some (Com.meas (0 + (B + k)) (Com.embedU (BaseUCom.X (cb + k))) Com.cskip)
      : Option (BaseCom dim)) = _
  rw [Nat.zero_add]
  rfl

/-! ### The mod-exp row's output on the prepared words -/

/-- clearing `ancZone` first and then the address zones is clearing the zone band from
`ancZone`, on a word that is clear there -/
theorem meQN_zone (T : Nat → Nat) {bits pb wb anz P az nZ ctrl xw nM wE wM nW tSize z : Nat}
    (hpw : pb + bits ≤ wb) (hwa : wb + bits + (bits + 1) ≤ anz) (hP : anz + P ≤ az)
    (hzx : az + nZ ≤ xw) (hzc : az + nZ ≤ ctrl)
    (hz : ∀ q, anz ≤ q → q < az + nZ → z.testBit q = false) :
    meQN T bits pb wb az nZ ctrl xw nM wE wM nW tSize (setRegN z anz P 0) =
      meQN T bits pb wb anz (az + nZ - anz) ctrl xw nM wE wM nW tSize z := by
  have hS : meSN T bits pb wb xw nM wE wM nW tSize nM (setRegN z anz P 0) =
      meSN T bits pb wb xw nM wE wM nW tSize nM z := by
    unfold meSN
    rw [getRegN_setRegN_off (Or.inl (by omega)), getRegN_setRegN_off (Or.inl (by omega)),
      getRegN_setRegN_off (Or.inr (by omega))]
  unfold meQN
  rw [hS]
  congr 2
  unfold maClrN
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [testBit_setRegN, Nat.zero_testBit]
  by_cases h1 : ctrl ≤ q ∧ q < ctrl + 1
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : anz ≤ q ∧ q < az + nZ
    · have hq := hz q h2.1 h2.2
      rw [ite_eq_left (show anz ≤ q ∧ q < anz + (az + nZ - anz) by omega)]
      simp only [hq]
      split_ifs <;> rfl
    · rw [ite_eq_right (show ¬(anz ≤ q ∧ q < anz + (az + nZ - anz)) by omega),
        ite_eq_right (show ¬(az ≤ q ∧ q < az + nZ) by omega)]
      split_ifs <;> first | rfl | omega

/-! ### The arithmetic reference -/

/-- the mod-exp reference, numerically: the loop on the `nE` Hadamarded exponent wires -/
noncomputable def cxArith (dim bits cm N wE wM nE nM nW tSize pb wb xw ctrl : Nat)
    (T : Nat → Nat) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ a : (Fin (2 ^ nE) × Fin (2 ^ cm)) × Fin (2 ^ cm),
    ((1 / (2 ^ cm : Nat) : ℂ) * (Real.sqrt 2 / 2 : ℂ) ^ nE) •
      f_to_vec dim (FormalRV.Audit.CainXu2026.HoareStraddledModExp.actualFamilyF bits cm N wE wM
        nW tSize pb wb xw nE nM T (update (fun _ ↦ false) ctrl true) a)

/-- production's arithmetic reference is that sum -/
theorem arith_vec_eq (v : String → Nat) (T : Nat → Nat) :
    FormalRV.Audit.CainXu2026.HoareArithmeticReference.arithmeticVector v T =
      cxArith (v "dim") (v "bits") (v "cm") (v "N") (v "wExp") (v "wMul") (v "nA" + v "ehL")
        (v "numMults") (v "numWinMul") (v "tSize") (v "pBase") (v "wBase") (v "expWire")
        (v "ctrlWire") T := rfl

/-- the rows' mod-exp output state is the arithmetic reference -/
theorem cx_arith_eq (T : Nat → Nat)
    {dim bits cm N wE wM nE nM nW tSize pb wb az nZ xw ctrl MR : Nat} (hN : 1 < N)
    (hcap : N * 2 ^ cm ≤ 2 ^ bits) (hcover : bits ≤ nW * wM) (hnw : nW * wM ≤ 2 * bits + 1)
    (hpw : pb + (2 * bits + 1) ≤ wb) (hwz : wb + (2 * bits + 1) ≤ az) (hze : az + nZ ≤ xw)
    (hxc : xw + nM * wE ≤ ctrl) (hnE : nE ≤ nM * wE) :
    ∑ x ∈ FormalRV.Audit.Shared.Runway.ixSet cm nE, topB4 cm nE • word dim
        (topOut5 T bits pb wb az nZ ctrl xw nM wE wM nW tSize MR
          (topU4 bits N pb wb xw nE ctrl x.2 x.1.1 x.1.2)) =
      cxArith dim bits cm N wE wM nE nM nW tSize pb wb xw ctrl T := by
  unfold cxArith
  symm
  refine Finset.sum_nbij' (fun a ↦ ((a.1.2.val, a.2.val), a.1.1.val))
    (fun x ↦ ((⟨x.2 % 2 ^ nE, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
      ⟨x.1.1 % 2 ^ cm, Nat.mod_lt _ (Nat.two_pow_pos _)⟩),
      ⟨x.1.2 % 2 ^ cm, Nat.mod_lt _ (Nat.two_pow_pos _)⟩))
    (fun a _ ↦ by
      simp only [FormalRV.Audit.Shared.Runway.ixSet, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨a.1.2.isLt, a.2.isLt⟩, a.1.1.isLt⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ ↦ by
      simp only [Nat.mod_eq_of_lt a.1.1.isLt, Nat.mod_eq_of_lt a.1.2.isLt,
        Nat.mod_eq_of_lt a.2.isLt])
    (fun x hx ↦ by
      simp only [FormalRV.Audit.Shared.Runway.ixSet, Finset.mem_product, Finset.mem_range] at hx
      simp only [Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hx.1.2, Nat.mod_eq_of_lt hx.2])
    (fun a _ ↦ ?_)
  rw [topB4_eq]
  congr 1
  unfold topOut5
  exact (top_word_actualS T hN hcap hcover hnw hpw hwz hze hxc (by omega) hnE a.1.1.val
    a.1.2.val a.2.val a.1.1.isLt a.1.2.isLt a.2.isLt).symm

#verify_clean cxNewProg_split
#verify_clean cxRecE_value
#verify_clean cxRo_lower
#verify_clean meQN_zone
#verify_clean cx_arith_eq

end FormalRV.Audit.CainXu2026.CxTop
