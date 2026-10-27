import FormalRV.Audit.Jacinto2026.Semantic.Composition.Contracts
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Recycled.Lower
import FormalRV.QParam.ExE_Loops

/-!
# The recycled-window driver, as parsed and as lowered

`jcRecycled`'s body is pinned statement by statement to the parse (`driver_body`): the flip of
`aBase`, the two coset initialisers, the window loop `jLoop` over the `numFullExp` full windows,
each the multiplication `jcMultiplication(m, wExp, …)` and the readout of its bits (the shared
readout text, `Semiclassical.rdRead`), and the last window `jLast` of the remaining
`nA + ehL − numFullExp·wExp` bits.

`prog_lower`: with the callees lowered as their contracts state (`Contracts.JcContracts`), the
program lowers to the flip, the two initialisers, and the shared window loop of `numMults`
windows (`jcLoopCom`), window `k` of width `qpeW wExp (nA + ehL) k` (`Semiclassical.qpeRead`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq toBaseCom_unrollAsc)
open FormalRV.Audit.Jacinto2026.Semantic (jcGadgets jcProgram)
open FormalRV.Audit.Shared.Semiclassical (qpeW qpeRead rdRead rdRead_lower rdRead_qpe)
open FormalRV.QParam.Ex1 (hBandCom)
open GEWordContract (call_args_any MargAction)
open FormalRV.QParamSpec.Hoare (ComAvoids)

/-! ## The parsed driver, statement by statement -/

/-- The coset initialiser on the register `zB`, its records from `cbE`. -/
def jCI (zB : String) (cbE : GExpr) : Circ :=
  .call "jcCosetInit" [.var "jL", .var "cm", .var "N", .var zB, .var "tBase", .var "cBase", cbE]
    MapExpr.idM

/-- Window `mE`'s multiplication records. -/
def jMulRec (cbE mE : GExpr) : GExpr :=
  .add (.add cbE (.mul (.lit 2) (.var "initRec"))) (.mul mE (.var "windowRecords"))

/-- The multiplication of window `mE`, of width `wE`. -/
def jMul (cbE mE wE : GExpr) : Circ :=
  .call "jcMultiplication" [mE, wE, jMulRec cbE mE] MapExpr.idM

def jStart : GExpr := .mul (.var "m") (.var "wExp")

/-- A full window: its multiplication and its readout. -/
def jWin (cbE : GExpr) : Circ :=
  .seq (jMul cbE (.var "m") (.var "wExp")) (rdRead cbE jStart (.var "wExp"))

def jLoop (cbE : GExpr) : Circ := .forRange "m" (.lit 0) (.var "numFullExp") (jWin cbE)

def jLastStart : GExpr := .mul (.var "numFullExp") (.var "wExp")

def jLastW : GExpr := .sub (.add (.var "nA") (.var "ehL")) jLastStart

/-- The last window, of the remaining bits. -/
def jLast (cbE : GExpr) : Circ :=
  .seq (jMul cbE (.var "numFullExp") jLastW) (rdRead cbE jLastStart jLastW)

def jBody (cbE : GExpr) : Circ :=
  .seq (.X (.var "aBase")) (.seq (jCI "aBase" cbE) (.seq (jCI "bBase" (.add cbE (.var "initRec")))
    (.seq (jLoop cbE) (jLast cbE))))

/-- ★ **The driver is these statements, text for text.** -/
theorem driver_body :
    (GadgetEnv.find jcGadgets "jcRecycled").map (·.body) = some (jBody (.var "cb")) := rfl

theorem driver_params : (GadgetEnv.find jcGadgets "jcRecycled").map (·.params) = some ["cb"] :=
  rfl

/-- The program is one call of the driver, its records after the quantum register. -/
theorem program_is_call :
    jcProgram = .call "jcRecycled" [.add (.var "tBase") (.var "bits")] MapExpr.idM := rfl

/-! ## The lowered program -/

/-- Window `k`, lowered: its Hadamards and multiplication `Mf k`, then its readout. -/
noncomputable def jcWinCom (dim xw R0 nA wE nE : Nat) (Mf : Nat → BaseCom dim) (k : Nat) :
    BaseCom dim :=
  Com.useq (Com.useq (hBandCom dim xw (qpeW wE nE k)) (Mf k))
    (qpeRead dim xw R0 nA (k * wE) (qpeW wE nE k))

/-- The lowered window loop. -/
noncomputable def jcLoopCom (dim xw R0 nA wE nE : Nat) (Mf : Nat → BaseCom dim) (n : Nat) :
    BaseCom dim :=
  FormalRV.QParam.ExE.comAsc (jcWinCom dim xw R0 nA wE nE Mf) n

/-- The lowered program: the flip, the two initialisers, the full windows and the last one. -/
noncomputable def jcProgCom (dim aB xw R0 nA wE nE nF : Nat) (CA CB : BaseCom dim)
    (Mf : Nat → BaseCom dim) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.X aB)) (Com.useq CA (Com.useq CB
    (Com.useq (jcLoopCom dim xw R0 nA wE nE Mf nF) (jcWinCom dim xw R0 nA wE nE Mf nF))))

/-- The lowered loop runs as the shared window loop. -/
theorem c_eval_jcLoopCom (dim xw R0 nA wE nE : Nat) (Mf : Nat → BaseCom dim)
    (ρ : DensityMat dim) : ∀ n,
    c_eval (jcLoopCom dim xw R0 nA wE nE Mf n) ρ =
      FormalRV.Audit.Shared.Semiclassical.qpeRun dim xw R0 nA wE nE Mf ρ n
  | 0 => by simp [jcLoopCom, FormalRV.QParam.ExE.comAsc, FormalRV.Audit.Shared.Semiclassical.qpeRun]
  | n + 1 => by
      have h := c_eval_jcLoopCom dim xw R0 nA wE nE Mf ρ n
      simp only [jcLoopCom, FormalRV.QParam.ExE.comAsc, jcWinCom] at h ⊢
      rw [c_eval_useq, c_eval_useq, c_eval_useq, h]
      rfl

/-- ★ **The lowered program runs the prefix and the `nF + 1` windows of the shared loop.** -/
theorem c_eval_jcProgCom (dim aB xw R0 nA wE nE nF : Nat) (CA CB : BaseCom dim)
    (Mf : Nat → BaseCom dim) (ρ : DensityMat dim) :
    c_eval (jcProgCom dim aB xw R0 nA wE nE nF CA CB Mf) ρ =
      FormalRV.Audit.Shared.Semiclassical.qpeRun dim xw R0 nA wE nE Mf
        (c_eval CB (c_eval CA (c_eval (Com.embedU (BaseUCom.X aB)) ρ))) (nF + 1) := by
  simp only [jcProgCom, jcWinCom, c_eval_useq]
  rw [c_eval_jcLoopCom]
  rfl

/-! ## The program, lowered -/

/-- Window `k`'s environment carries the point's values. -/
theorem envAt_win (env0 : VarEnv) (aenv : ArrEnv) (v : String → Nat) (he : EnvAt env0 aenv v)
    (k : Nat) : EnvAt (("m", k) :: env0) aenv v := by
  intro s hs hm
  have hb : ("m" == s) = false := by simpa using Ne.symm hm
  have h1 : (GExpr.var s).eval (("m", k) :: env0) aenv = (GExpr.var s).eval env0 aenv := by
    simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.find?,
      hb]
  rw [h1, he s hs hm]

/-- The variables of readout stage `i` of window `k`. -/
theorem stage_var (env : VarEnv) (aenv : ArrEnv) (v : String → Nat) (he : EnvAt env aenv v)
    (i : Nat) (s : String) (hs : s ≠ "dim") (hm : s ≠ "m") (hi : s ≠ "i") :
    (GExpr.var s).eval (("i", i) :: env) aenv = v s := by
  have hb : ("i" == s) = false := by simpa using Ne.symm hi
  have h1 : (GExpr.var s).eval (("i", i) :: env) aenv = (GExpr.var s).eval env aenv := by
    simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.find?,
      hb]
  rw [h1, he s hs hm]

/-- A window's readout, lowered and evaluated: `qpeRead` from `start`, of width `w`. -/
theorem read_lower (dim N : Nat) (aenv : ArrEnv) (env venv : VarEnv) (v : String → Nat)
    (he : EnvAt env aenv v) (c0 : Nat) (sE wE : GExpr) {start w : Nat}
    (hsd : ∀ i t, sE.eval (("d", 1 + t) :: ("i", i) :: env) aenv = sE.eval (("i", i) :: env) aenv)
    (hs : ∀ i, sE.eval (("i", i) :: env) aenv = start) (hw : wE.eval env aenv = w) :
    (elabAt jcGadgets aenv (N + 6) env (rdRead (.lit c0) sE wE)).toBaseCom aenv dim venv 0 =
      some (qpeRead dim (v "expWire") (c0 + v "readBase") (v "nA") start w) := by
  rw [rdRead_lower jcGadgets dim N aenv env venv c0 sE wE hsd,
    rdRead_qpe dim aenv env c0 sE wE hw
      (fun i ↦ stage_var env aenv v he i "expWire" (by decide) (by decide) (by decide))
      (fun i ↦ stage_var env aenv v he i "readBase" (by decide) (by decide) (by decide))
      (fun i ↦ stage_var env aenv v he i "nA" (by decide) (by decide) (by decide)) hs]

/-- ★★ **The program lowers to the flip, the two initialisers and the window loop**, every
callee as its contract states. -/
theorem prog_lower (dim fuel f0 : Nat) (aenv : ArrEnv) (env0 venv : VarEnv) (v : String → Nat)
    (T : Nat → Nat) (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name)
    (hcon : JcContracts dim aenv v T f0) (hnF : v "numFullExp" + 1 = v "numMults")
    (hqF : ∀ k < v "numFullExp", qpeW (v "wExp") (jcNE v) k = v "wExp")
    (hqL : qpeW (v "wExp") (jcNE v) (v "numFullExp") = jcNE v - v "numFullExp" * v "wExp") :
    ∃ (CA CB : BaseCom dim) (Mf : Nat → BaseCom dim),
      CosetAction CA (jcClearCells (v "cBase") (jcNS v) (jcRb v) (v "initRec"))
        (recBand dim (jcRb v) (v "initRec")) (v "aBase") (v "jL") (v "cm") (v "N") ∧
      CosetAction CB (jcClearCells (v "cBase") (jcNS v) (jcRb v + v "initRec") (v "initRec"))
        (recBand dim (jcRb v + v "initRec") (v "initRec")) (v "bBase") (v "jL") (v "cm")
        (v "N") ∧
      (∀ w ∈ recBand dim (jcRb v) (v "initRec"), ComAvoids w CB) ∧
      (∀ k < v "numMults", MargAction (Mf k)
        (jcMulPre (v "cBase") (jcNS v) (jcC0 v + k * v "windowRecords") (v "windowRecords"))
        (recBand dim (jcC0 v + k * v "windowRecords") (v "windowRecords"))
        (jcMulOut T (v "bits") (v "jL") (v "aBase") (v "bBase") (v "expWire") (v "wExp")
          (v "wMul") (v "numWinMul") (v "tSize") k (v "cBase") (jcNS v)
          (jcC0 v + k * v "windowRecords") (v "windowRecords"))) ∧
      (elabAt jcGadgets aenv (fuel + f0 + 13) env0 jcProgram).toBaseCom aenv dim venv 0 =
        some (jcProgCom dim (v "aBase") (v "expWire") (jcRb v + v "readBase") (v "nA") (v "wExp")
          (jcNE v) (v "numFullExp") CA CB Mf) := by
  have e : EnvAt env0 aenv v := fun name hn _ ↦ hargs name hn
  have ev : ∀ s, s ≠ "dim" →
      (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env0)).getD 0 = v s :=
    fun s hs ↦ by simpa [FormalRV.Symbolic.NExpr.eval] using hargs s hs
  -- the callees
  obtain ⟨CA, hlA, hA⟩ := hcon.cosetA (fuel + 10) env0 venv e
  obtain ⟨CB, hlB, hB, hav⟩ := hcon.cosetB (fuel + 9) env0 venv e
  have hw : ∀ k, ∃ M : BaseCom dim, k < v "numMults" →
      (elabAt jcGadgets aenv ((fuel + 6) + f0) (("m", k) :: env0)
          (mulCall k (qpeW (v "wExp") (jcNE v) k) (jcC0 v + k * v "windowRecords"))).toBaseCom
          aenv dim venv 0 =
        some (Com.useq (hBandCom dim (v "expWire") (qpeW (v "wExp") (jcNE v) k)) M) ∧
      MargAction M
        (jcMulPre (v "cBase") (jcNS v) (jcC0 v + k * v "windowRecords") (v "windowRecords"))
        (recBand dim (jcC0 v + k * v "windowRecords") (v "windowRecords"))
        (jcMulOut T (v "bits") (v "jL") (v "aBase") (v "bBase") (v "expWire") (v "wExp")
          (v "wMul") (v "numWinMul") (v "tSize") k (v "cBase") (jcNS v)
          (jcC0 v + k * v "windowRecords") (v "windowRecords")) := by
    intro k
    by_cases hk : k < v "numMults"
    · obtain ⟨M, h1, h2⟩ := hcon.mult (fuel + 6) (("m", k) :: env0) venv (envAt_win env0 aenv v e k)
        k hk
      exact ⟨M, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨Com.cskip, fun h ↦ absurd h hk⟩
  choose Mw hMw using hw
  obtain ⟨ML, hlL, hML⟩ := hcon.mult (fuel + 7) env0 venv e (v "numFullExp") (by omega)
  obtain ⟨Mf, hMf⟩ : ∃ Mf : Nat → BaseCom dim,
      Mf = fun k ↦ if k < v "numFullExp" then Mw k else ML := ⟨_, rfl⟩
  have hMw' : ∀ k, k < v "numFullExp" → Mf k = Mw k := fun k hk ↦ by rw [hMf]; simp [hk]
  have hML' : Mf (v "numFullExp") = ML := by rw [hMf]; simp
  refine ⟨CA, CB, Mf, hA, hB, hav, ?_, ?_⟩
  · intro k hk
    by_cases hkF : k < v "numFullExp"
    · rw [hMw' k hkF]; exact (hMw k hk).2
    · have hk' : k = v "numFullExp" := by omega
      subst hk'
      rw [hML']
      exact hML
  -- the lowering
  have hc0 : (GExpr.add (.var "tBase") (.var "bits")).eval env0 aenv = jcRb v := by
    simp [FormalRV.Symbolic.NExpr.eval, ev "tBase" (by decide), ev "bits" (by decide)]
  have hcall : elabAt jcGadgets aenv (fuel + f0 + 13) env0 jcProgram =
      elabAt jcGadgets aenv (fuel + f0 + 12) env0 (jBody (.lit (jcRb v))) := by
    rw [program_is_call, show fuel + f0 + 13 = (fuel + f0 + 12) + 1 by rfl,
      FormalRV.QParam.elab_call_idM (h := rfl) (hm := rfl)]
    simp only [List.map, hc0]
    rfl
  rw [hcall, show fuel + f0 + 12 = (fuel + f0 + 11) + 1 by rfl, jBody, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show fuel + f0 + 11 = (fuel + f0 + 10) + 1 by rfl, FormalRV.QParam.elab_X]
    simp [Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, ev "aBase" (by decide)]
  rw [show fuel + f0 + 11 = (fuel + f0 + 10) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show fuel + f0 + 10 = (fuel + f0 + 9) + 1 by rfl, jCI,
      call_args_any jcGadgets "jcCosetInit" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "jL", v "cm", v "N", v "aBase", v "tBase", v "cBase", jcRb v]
        (by simp [FormalRV.Symbolic.NExpr.eval, ev "jL" (by decide), ev "cm" (by decide),
          ev "N" (by decide), ev "aBase" (by decide), ev "tBase" (by decide),
          ev "cBase" (by decide)])]
    rw [show fuel + f0 + 9 + 1 = (fuel + 10) + f0 by omega]
    exact hlA
  rw [show fuel + f0 + 10 = (fuel + f0 + 9) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show fuel + f0 + 9 = (fuel + f0 + 8) + 1 by rfl, jCI,
      call_args_any jcGadgets "jcCosetInit" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "jL", v "cm", v "N", v "bBase", v "tBase", v "cBase", jcRb v + v "initRec"]
        (by simp [FormalRV.Symbolic.NExpr.eval, ev "jL" (by decide), ev "cm" (by decide),
          ev "N" (by decide), ev "bBase" (by decide), ev "tBase" (by decide),
          ev "cBase" (by decide), ev "initRec" (by decide)])]
    rw [show fuel + f0 + 8 + 1 = (fuel + 9) + f0 by omega]
    exact hlB
  rw [show fuel + f0 + 9 = (fuel + f0 + 8) + 1 by rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · -- the full windows
    rw [show fuel + f0 + 8 = (fuel + f0 + 7) + 1 by rfl, jLoop, FormalRV.QParam.elab_forRange]
    have hn : (GExpr.var "numFullExp").eval env0 aenv - (GExpr.lit 0).eval env0 aenv =
        v "numFullExp" := by
      simp [FormalRV.Symbolic.NExpr.eval, ev "numFullExp" (by decide)]
    rw [hn]
    refine FormalRV.QParam.ExE.toBaseCom_unrollAsc_lt aenv venv 0 _ _ _ (fun k hk ↦ ?_)
    have ek := envAt_win env0 aenv v e k
    simp only [show (GExpr.lit 0).eval env0 aenv = 0 from rfl, Nat.zero_add]
    rw [show fuel + f0 + 7 = (fuel + f0 + 6) + 1 by rfl, jWin, FormalRV.QParam.elab_seq]
    refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
    · rw [show fuel + f0 + 6 = (fuel + f0 + 5) + 1 by rfl, jMul,
        call_args_any jcGadgets "jcMultiplication" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
          [k, qpeW (v "wExp") (jcNE v) k, jcC0 v + k * v "windowRecords"]
          (by
            rw [hqF k hk]
            have h1 := ek "wExp" (by decide) (by decide)
            have h2 := ek "initRec" (by decide) (by decide)
            have h3 := ek "windowRecords" (by decide) (by decide)
            simp only [FormalRV.Symbolic.NExpr.eval] at h1 h2 h3
            simp [jMulRec, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv,
              h1, h2, h3])]
      rw [show fuel + f0 + 5 + 1 = (fuel + 6) + f0 by omega, hMw' k hk]
      exact (hMw k (by omega)).1
    · rw [show fuel + f0 + 6 = (fuel + f0) + 6 by rfl,
        read_lower dim (fuel + f0) aenv _ venv v ek (jcRb v) jStart (.var "wExp")
          (start := k * v "wExp") (w := v "wExp")
          (fun i t ↦ by simp [jStart, FormalRV.Symbolic.NExpr.eval,
            FormalRV.Symbolic.ScalarEnv.get_varEnv])
          (fun i ↦ by
            have h1 := stage_var _ aenv v ek i "wExp" (by decide) (by decide) (by decide)
            simp only [FormalRV.Symbolic.NExpr.eval] at h1
            simp [jStart, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv, h1])
          (by have h1 := ek "wExp" (by decide) (by decide); simpa using h1),
        hqF k hk]
  · -- the last window
    rw [show fuel + f0 + 8 = (fuel + f0 + 7) + 1 by rfl, jLast, FormalRV.QParam.elab_seq]
    refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
    · rw [show fuel + f0 + 7 = (fuel + f0 + 6) + 1 by rfl, jMul,
        call_args_any jcGadgets "jcMultiplication" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
          [v "numFullExp", qpeW (v "wExp") (jcNE v) (v "numFullExp"),
            jcC0 v + v "numFullExp" * v "windowRecords"]
          (by
            rw [hqL]
            simp [jMulRec, jLastW, jLastStart, FormalRV.Symbolic.NExpr.eval,
              ev "numFullExp" (by decide), ev "nA" (by decide), ev "ehL" (by decide),
              ev "wExp" (by decide), ev "initRec" (by decide), ev "windowRecords" (by decide)])]
      rw [show fuel + f0 + 6 + 1 = (fuel + 7) + f0 by omega, hML']
      exact hlL
    · rw [show fuel + f0 + 7 = (fuel + f0 + 1) + 6 by rfl,
        read_lower dim (fuel + f0 + 1) aenv _ venv v e (jcRb v) jLastStart jLastW
          (start := v "numFullExp" * v "wExp") (w := jcNE v - v "numFullExp" * v "wExp")
          (fun i t ↦ by simp [jLastStart, FormalRV.Symbolic.NExpr.eval,
            FormalRV.Symbolic.ScalarEnv.get_varEnv])
          (fun i ↦ by
            have h1 := stage_var _ aenv v e i "wExp" (by decide) (by decide) (by decide)
            have h2 := stage_var _ aenv v e i "numFullExp" (by decide) (by decide) (by decide)
            simp only [FormalRV.Symbolic.NExpr.eval] at h1 h2
            simp [jLastStart, FormalRV.Symbolic.NExpr.eval, h1, h2])
          (by simp [jLastW, jLastStart, FormalRV.Symbolic.NExpr.eval, ev "numFullExp" (by decide),
            ev "nA" (by decide), ev "ehL" (by decide), ev "wExp" (by decide)]),
        hqL]

#verify_clean driver_body
#verify_clean program_is_call
#verify_clean c_eval_jcLoopCom
#verify_clean c_eval_jcProgCom
#verify_clean read_lower
#verify_clean prog_lower

end FormalRV.Audit.Jacinto2026.Driver
