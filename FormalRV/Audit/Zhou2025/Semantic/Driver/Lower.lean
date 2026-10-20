import FormalRV.Audit.Zhou2025.Semantic.Bindings.Source
import FormalRV.Audit.Semantic.Shared.Readout.Semiclassical.Window
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwFinal

/-!
# The recycled-window driver, as parsed and as lowered

`zhRecycled`'s body is pinned statement by statement to the parse (`driver_body`): the two runway
preparations, the control flip, and the window loop `zLoop`, whose window `m` is the exponent
window's Hadamards, the multiplication by window `m`, and the readout `zRead` of the window's
bits.  Each readout bit is one semiclassical stage (`zStage`): the rotations guarded by the
earlier records of the same register, a Hadamard, the measurement into its record and the reset.

`stage_lower` and `read_lower`: the readout of a window lowers to the shared `windowCells`
(`Audit/Semantic/Shared/Readout/Semiclassical`), stage `i` reading wire `expWire + i` into record
`K + i` after `(m·wExp + i) mod nA` rotations guarded by the records just below it.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace FormalRV.Audit.Zhou2025.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Audit.Zhou2025.Semantic (zhGadgets zhProgram)
open FormalRV.Audit.Shared.Semiclassical (rotCells stageCell windowCells)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq toBaseCom_unrollAsc)
open FormalRV.QParamSpec.Hoare (Block)
open FormalRV.QParamSpec.QParamSpec (Ctx)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open GEWordContract (Binds call_args_any)
open GEFullStatePilot (newDefs newHad hadBinds had_block)
open FormalRV.QParam.Ex1 (hBandCom)
open GERunway (rwMul rmBinds rm_parsedCall rwPrep prBinds pr_parsedCall)

/-! ## The parsed driver, statement by statement -/

def zA0 : List GExpr := [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 1, .var "gSep",
  .var "pBase", .var "outBase", .var "addBase"]
def zA1 : List GExpr := [.var "bits", .var "cm", .var "N", .var "Ninv", .lit 0, .var "gSep",
  .var "wBase", .var "outBase", .var "addBase"]

def zSt0 : Circ := .call "gePrepareRunways" zA0 MapExpr.idM
def zSt1 : Circ := .call "gePrepareRunways" zA1 MapExpr.idM
def zSt2 : Circ := .X (.var "ctrl")

/-- The window's width, `min(wExp, nA + ehL − m·wExp)`. -/
def zWidth : GExpr :=
  .ifLt (.var "wExp") (.sub (.add (.var "nA") (.var "ehL")) (.mul (.var "m") (.var "wExp")))
    (.var "wExp") (.sub (.add (.var "nA") (.var "ehL")) (.mul (.var "m") (.var "wExp")))

def zHad : Circ := .call "hadamards" [.var "expWire", zWidth] MapExpr.idM

def zMul (cbE : GExpr) : Circ :=
  .call "gMultiplicationRwLoaded" [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep",
    .var "pieceLen", .var "pBase", .var "wBase", .var "outBase", .var "addrZone", .var "expWire",
    .lit 0, .var "m", .var "numWin", .var "numWinMul", .var "tSize", .var "ctrl",
    .add cbE (.mul (.var "m") (.var "windowRecords"))] MapExpr.idM

/-- The record of readout bit `i` of window `m`. -/
def zRec (cbE : GExpr) : GExpr :=
  .add (.add (.add cbE (.var "readBase")) (.mul (.var "m") (.var "wExp"))) (.var "i")

def zQ : GExpr := .add (.var "expWire") (.var "i")

def zRot (cbE : GExpr) : Circ :=
  .forRange "d" (.lit 1) (.add (.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA"))
    (.lit 1)) (.cif (.sub (zRec cbE) (.var "d")) (.Rz zQ (.var "d")))

def zStage (cbE : GExpr) : Circ :=
  .seq (zRot cbE) (.seq (.H zQ) (.seq (.measure zQ (zRec cbE)) (.cif (zRec cbE) (.X zQ))))

def zRead (cbE : GExpr) : Circ := .forRange "i" (.lit 0) zWidth (zStage cbE)

def zWin (cbE : GExpr) : Circ := .seq zHad (.seq (zMul cbE) (zRead cbE))

def zLoop (cbE : GExpr) : Circ := .forRange "m" (.lit 0) (.var "numMults") (zWin cbE)

def zBody (cbE : GExpr) : Circ := .seq zSt0 (.seq zSt1 (.seq zSt2 (zLoop cbE)))

/-- ★ **The driver is these statements, text for text.** -/
theorem driver_body : (GadgetEnv.find zhGadgets "zhRecycled").map (·.body) = some (zBody (.var "cb")) := rfl

theorem driver_params : (GadgetEnv.find zhGadgets "zhRecycled").map (·.params) = some ["cb"] := rfl

/-- The program is one call of the driver, at the record base `ctrl + 1`. -/
theorem program_is_call :
    zhProgram = .call "zhRecycled" [.add (.var "ctrl") (.lit 1)] MapExpr.idM := rfl

/-- The record base substituted. -/
theorem body_subst (c0 : Nat) :
    (zBody (.var "cb")).substE [("cb", GExpr.lit c0)] = zBody (.lit c0) := rfl

/-! ## One readout stage, lowered -/

/-- The stage's rotation angles: `−π/2^(1+t)`, the lowering's `Rz q d` at `d = 1 + t`. -/
noncomputable def zAngle (t : Nat) : ℝ := -(Real.pi / (2 : ℝ) ^ (1 + t))

/-- One guarded rotation, lowered. -/
theorem rot_cell_lower (dim N : Nat) (aenv : ArrEnv) (env venv : VarEnv) (c0 t : Nat) :
    (elabAt zhGadgets aenv (N + 2) (("d", 1 + t) :: env)
      (Circ.cif (.sub (zRec (.lit c0)) (.var "d")) (.Rz zQ (.var "d")))).toBaseCom aenv dim venv 0 =
      some (Com.meas ((zRec (.lit c0)).eval env aenv - (1 + t))
        (Com.embedU (BaseUCom.Rz (zAngle t) ((zQ).eval env aenv))) Com.cskip) := by
  show (Circ.cif (.lit ((GExpr.sub (zRec (.lit c0)) (.var "d")).eval (("d", 1 + t) :: env) aenv))
      (.Rz (.lit ((zQ).eval (("d", 1 + t) :: env) aenv))
        (.lit ((GExpr.var "d").eval (("d", 1 + t) :: env) aenv)))).toBaseCom aenv dim venv 0 = _
  simp [Circ.toBaseCom, zRec, zQ, zAngle, FormalRV.Symbolic.NExpr.eval,
    FormalRV.Symbolic.ScalarEnv.get_varEnv]

/-- The guarded rotations of a stage, lowered. -/
theorem rot_lower (dim N : Nat) (aenv : ArrEnv) (env venv : VarEnv) (c0 : Nat) :
    (elabAt zhGadgets aenv (N + 3) env (zRot (.lit c0))).toBaseCom aenv dim venv 0 =
      some (rotCells dim ((zQ).eval env aenv)
        ((GExpr.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA")).eval env aenv)
        (fun t ↦ (zRec (.lit c0)).eval env aenv - (1 + t)) zAngle) := by
  rw [show N + 3 = (N + 2) + 1 by rfl, zRot, FormalRV.QParam.elab_forRange]
  have h := toBaseCom_unrollAsc aenv dim venv 0
    (fun k ↦ elabAt zhGadgets aenv (N + 2) (("d", (GExpr.lit 1).eval env aenv + k) :: env)
      (Circ.cif (.sub (zRec (.lit c0)) (.var "d")) (.Rz zQ (.var "d"))))
    (fun t ↦ Com.meas ((zRec (.lit c0)).eval env aenv - (1 + t))
      (Com.embedU (BaseUCom.Rz (zAngle t) ((zQ).eval env aenv))) Com.cskip)
    (fun t ↦ rot_cell_lower dim N aenv env venv c0 t)
  rw [h]
  simp [rotCells, FormalRV.Symbolic.NExpr.eval]

/-- ★ **A readout stage lowers to the shared stage cell.** -/
theorem stage_lower (dim N : Nat) (aenv : ArrEnv) (env venv : VarEnv) (c0 : Nat) :
    (elabAt zhGadgets aenv (N + 5) env (zStage (.lit c0))).toBaseCom aenv dim venv 0 =
      some (stageCell dim ((zQ).eval env aenv) ((zRec (.lit c0)).eval env aenv)
        ((GExpr.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA")).eval env aenv)
        (fun t ↦ (zRec (.lit c0)).eval env aenv - (1 + t)) zAngle) := by
  rw [show N + 5 = (N + 1 + 3) + 1 by rfl, zStage, FormalRV.QParam.elab_seq]
  refine (toBaseCom_seq aenv venv 0 _ _ _ _ (rot_lower dim (N + 1) aenv env venv c0) ?_).trans rfl
  show (Circ.seq (.H (.lit ((zQ).eval env aenv)))
      (Circ.seq (.measure (.lit ((zQ).eval env aenv)) (.lit ((zRec (.lit c0)).eval env aenv)))
        (.cif (.lit ((zRec (.lit c0)).eval env aenv)) (.X (.lit ((zQ).eval env aenv)))))).toBaseCom
      aenv dim venv 0 = _
  simp [Circ.toBaseCom, writeCell, FormalRV.Symbolic.NExpr.eval]

/-- ★ **A window's readout lowers to the shared window of stages**: stage `i` is evaluated at
`i` bound in the environment. -/
theorem read_lower (dim N : Nat) (aenv : ArrEnv) (env venv : VarEnv) (c0 : Nat) :
    (elabAt zhGadgets aenv (N + 6) env (zRead (.lit c0))).toBaseCom aenv dim venv 0 =
      some (windowCells dim (zWidth.eval env aenv)
        (fun i ↦ (zQ).eval (("i", i) :: env) aenv)
        (fun i ↦ (zRec (.lit c0)).eval (("i", i) :: env) aenv)
        (fun i ↦ (GExpr.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA")).eval
          (("i", i) :: env) aenv)
        (fun i t ↦ (zRec (.lit c0)).eval (("i", i) :: env) aenv - (1 + t)) (fun _ ↦ zAngle)) := by
  rw [show N + 6 = (N + 5) + 1 by rfl, zRead, FormalRV.QParam.elab_forRange]
  have h := toBaseCom_unrollAsc aenv dim venv 0
    (fun k ↦ elabAt zhGadgets aenv (N + 5) (("i", (GExpr.lit 0).eval env aenv + k) :: env)
      (zStage (.lit c0)))
    (fun i ↦ stageCell dim ((zQ).eval (("i", i) :: env) aenv)
      ((zRec (.lit c0)).eval (("i", i) :: env) aenv)
      ((GExpr.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA")).eval
        (("i", i) :: env) aenv)
      (fun t ↦ (zRec (.lit c0)).eval (("i", i) :: env) aenv - (1 + t)) zAngle)
    (fun k ↦ by
      simp only [show (GExpr.lit 0).eval env aenv = 0 from rfl, Nat.zero_add]
      exact stage_lower dim N aenv (("i", k) :: env) venv c0)
  rw [h]
  simp [windowCells, FormalRV.Symbolic.NExpr.eval]

/-! ## One window, lowered -/

/-- The window `m = k`'s environment: the loop binder over the program's. -/
abbrev winEnv (env0 : VarEnv) (k : Nat) : VarEnv := ("m", k) :: env0

theorem win_var (env0 : VarEnv) (aenv : ArrEnv) (v : String → Nat) (k : Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name)
    (s : String) (hs : s ≠ "dim") (hm : s ≠ "m") :
    (GExpr.var s).eval (winEnv env0 k) aenv = v s := by
  have hb : ("m" == s) = false := by simpa using Ne.symm hm
  have h1 : (GExpr.var s).eval (winEnv env0 k) aenv = (GExpr.var s).eval env0 aenv := by
    simp only [winEnv, FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv,
      List.find?, hb]
  rw [h1, hargs s hs]

/-- ★ **A window lowers to the parsed Hadamards and multiplication, then the readout.** -/
theorem win_lower (dim F G : Nat) (aenv : ArrEnv) (env0 venv : VarEnv) (v : String → Nat)
    (k c0 : Nat) (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name)
    (T tb : Nat → Nat) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb)) (cH cM : Ctx)
    (hcH : Binds cH (hadBinds dim (v "expWire") (zWidth.eval (winEnv env0 k) aenv)))
    (hcM : Binds cM (rmBinds dim (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep")
      (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire") 0 k
      (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl") (c0 + k * v "windowRecords")))
    (harrT : ∀ j, cM.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, cM.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) :
    ∃ M : BaseCom dim,
      Block newHad newDefs (F + 1) cH dim (hBandCom dim (v "expWire") (zWidth.eval (winEnv env0 k) aenv)) ∧
      Block rwMul newDefs (F + 3 * ((v "bits" + v "gSep" - 1) / v "gSep" - 1) + 14) cM dim M ∧
      (elabAt zhGadgets aenv (G + 6 * (v "wExp" + v "wMul") + 48) (winEnv env0 k)
        (zWin (.lit c0))).toBaseCom aenv dim venv 0 =
        some (Com.useq (hBandCom dim (v "expWire") (zWidth.eval (winEnv env0 k) aenv))
          (Com.useq M (windowCells dim (zWidth.eval (winEnv env0 k) aenv)
          (fun i ↦ (zQ).eval (("i", i) :: winEnv env0 k) aenv)
          (fun i ↦ (zRec (.lit c0)).eval (("i", i) :: winEnv env0 k) aenv)
          (fun i ↦ (GExpr.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA")).eval
            (("i", i) :: winEnv env0 k) aenv)
          (fun i t ↦ (zRec (.lit c0)).eval (("i", i) :: winEnv env0 k) aenv - (1 + t))
          (fun _ ↦ zAngle)))) := by
  have e : ∀ s, s ≠ "dim" → s ≠ "m" → (GExpr.var s).eval (winEnv env0 k) aenv = v s :=
    fun s hs hm ↦ win_var env0 aenv v k hargs s hs hm
  -- the Hadamards
  have hlH := FormalRV.Audit.GidneyEkera2021.SemanticProof.hadamards_lower (aenv := aenv) dim
    (v "expWire") (zWidth.eval (winEnv env0 k) aenv) (G + 6 * (v "wExp" + v "wMul") + 44)
    (winEnv env0 k) venv
  have hbH := had_block F dim (v "expWire") (zWidth.eval (winEnv env0 k) aenv) cH hcH
  have eH : (elabAt zhGadgets aenv (G + 6 * (v "wExp" + v "wMul") + 47) (winEnv env0 k)
      zHad).toBaseCom aenv dim venv 0 =
        some (hBandCom dim (v "expWire") (zWidth.eval (winEnv env0 k) aenv)) := by
    rw [show G + 6 * (v "wExp" + v "wMul") + 47 = (G + 6 * (v "wExp" + v "wMul") + 46) + 1 by rfl,
      zHad, call_args_any zhGadgets "hadamards" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "expWire", zWidth.eval (winEnv env0 k) aenv]
        (by simp only [List.map, e "expWire" (by decide) (by decide)]),
      FormalRV.Audit.Zhou2025.Semantic.zhou_arithmetic_elab aenv _ _ _ (by
        intro name hn
        simp only [CxGenvCongr.callNames, List.mem_singleton] at hn
        subst hn
        decide)]
    exact hlH
  -- the multiplication
  obtain ⟨M, hlM, hbM⟩ := rm_parsedCall F (G + 6) dim (v "wExp") (v "wMul") (v "W") (v "bits")
    (v "gSep") (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire") 0
    k (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl") (c0 + k * v "windowRecords") T tb cM hcM
    aenv hT htb harrT harr (winEnv env0 k) venv
  have eM : (elabAt zhGadgets aenv (G + 6 * (v "wExp" + v "wMul") + 46) (winEnv env0 k)
      (zMul (.lit c0))).toBaseCom aenv dim venv 0 = some M := by
    rw [show G + 6 * (v "wExp" + v "wMul") + 46 = (G + 6 * (v "wExp" + v "wMul") + 45) + 1 by rfl,
      zMul, call_args_any zhGadgets "gMultiplicationRwLoaded" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "wExp", v "wMul", v "W", v "bits", v "gSep", v "pieceLen", v "pBase", v "wBase",
          v "outBase", v "addrZone", v "expWire", 0, k, v "numWin", v "numWinMul", v "tSize",
          v "ctrl", c0 + k * v "windowRecords"]
        (by
          simp only [List.map, e "wExp" (by decide) (by decide), e "wMul" (by decide) (by decide),
            e "W" (by decide) (by decide), e "bits" (by decide) (by decide),
            e "gSep" (by decide) (by decide), e "pieceLen" (by decide) (by decide),
            e "pBase" (by decide) (by decide), e "wBase" (by decide) (by decide),
            e "outBase" (by decide) (by decide), e "addrZone" (by decide) (by decide),
            e "expWire" (by decide) (by decide), e "numWin" (by decide) (by decide),
            e "numWinMul" (by decide) (by decide), e "tSize" (by decide) (by decide),
            e "ctrl" (by decide) (by decide)]
          have hW := hargs "windowRecords" (by decide)
          simp only [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv] at hW
          simp [FormalRV.Symbolic.NExpr.eval, FormalRV.Symbolic.ScalarEnv.get_varEnv, hW]),
      FormalRV.Audit.Zhou2025.Semantic.zhou_arithmetic_elab aenv _ _ _ (by
        intro name hn
        simp only [CxGenvCongr.callNames, List.mem_singleton] at hn
        subst hn
        decide)]
    rw [show G + 6 * (v "wExp" + v "wMul") + 45 + 1 = G + 6 + 6 * (v "wExp" + v "wMul") + 40 by
      omega]
    exact hlM
  refine ⟨M, hbH, hbM, ?_⟩
  rw [show G + 6 * (v "wExp" + v "wMul") + 48 = (G + 6 * (v "wExp" + v "wMul") + 47) + 1 by rfl,
    zWin, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ eH ?_
  rw [show G + 6 * (v "wExp" + v "wMul") + 47 = (G + 6 * (v "wExp" + v "wMul") + 46) + 1 by rfl,
    FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ eM ?_
  rw [show G + 6 * (v "wExp" + v "wMul") + 46 = (G + 6 * (v "wExp" + v "wMul") + 40) + 6 by rfl]
  exact read_lower dim _ aenv _ venv c0

/-! ## The window loop and the program, lowered -/

/-- The readout of window `k`, as the shared window of stages. -/
noncomputable def zWinCells (dim : Nat) (aenv : ArrEnv) (env0 : VarEnv) (c0 k : Nat) : BaseCom dim :=
  windowCells dim (zWidth.eval (winEnv env0 k) aenv)
    (fun i ↦ (zQ).eval (("i", i) :: winEnv env0 k) aenv)
    (fun i ↦ (zRec (.lit c0)).eval (("i", i) :: winEnv env0 k) aenv)
    (fun i ↦ (GExpr.mod (.add (.mul (.var "m") (.var "wExp")) (.var "i")) (.var "nA")).eval
      (("i", i) :: winEnv env0 k) aenv)
    (fun i t ↦ (zRec (.lit c0)).eval (("i", i) :: winEnv env0 k) aenv - (1 + t)) (fun _ ↦ zAngle)

/-- The lowered window loop, from each window's Hadamards and multiplication. -/
noncomputable def zLoopCom (dim nM xw : Nat) (aenv : ArrEnv) (env0 : VarEnv) (c0 : Nat)
    (Mf : Nat → BaseCom dim) : BaseCom dim :=
  (List.range nM).foldl (fun acc k ↦ Com.useq acc
    (Com.useq (hBandCom dim xw (zWidth.eval (winEnv env0 k) aenv))
      (Com.useq (Mf k) (zWinCells dim aenv env0 c0 k)))) Com.cskip

/-- The lowered program. -/
noncomputable def zProgCom (dim nM xw : Nat) (aenv : ArrEnv) (env0 : VarEnv) (c0 ctrl : Nat)
    (C1 C2 : BaseCom dim) (Mf : Nat → BaseCom dim) : BaseCom dim :=
  Com.useq C1 (Com.useq C2 (Com.useq (Com.embedU (BaseUCom.X ctrl))
    (zLoopCom dim nM xw aenv env0 c0 Mf)))

/-- ★★ **The program lowers to the two preparations, the control flip and the window loop**, every
callee through its parsed row: the preparations' and each window's Hadamards' and multiplication's
`Block`s, at the contexts given. -/
theorem prog_lower (dim F f : Nat) (aenv : ArrEnv) (env0 venv : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name)
    (T tb : Nat → Nat) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb)) (c1 c2 : Ctx)
    (hc1 : Binds c1 (prBinds dim (v "bits") (v "cm") (v "N") (v "Ninv") 1 (v "gSep") (v "pBase")
      (v "outBase") (v "addBase")))
    (hc2 : Binds c2 (prBinds dim (v "bits") (v "cm") (v "N") (v "Ninv") 0 (v "gSep") (v "wBase")
      (v "outBase") (v "addBase")))
    (cH cM : Nat → Ctx)
    (hcH : ∀ k, Binds (cH k) (hadBinds dim (v "expWire") (zWidth.eval (winEnv env0 k) aenv)))
    (hcM : ∀ k, Binds (cM k) (rmBinds dim (v "wExp") (v "wMul") (v "W") (v "bits") (v "gSep")
      (v "pieceLen") (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire") 0 k
      (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl") (v "ctrl" + 1 + k * v "windowRecords")))
    (harrT : ∀ k j, (cM k).lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ k j, (cM k).lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) :
    ∃ (C1 C2 : BaseCom dim) (Mf : Nat → BaseCom dim),
      Block rwPrep newDefs (f + 6 * (v "wExp" + v "wMul") + 45) c1 dim C1 ∧
      Block rwPrep newDefs (f + 6 * (v "wExp" + v "wMul") + 44) c2 dim C2 ∧
      (∀ k, Block newHad newDefs (F + 1) (cH k) dim
        (hBandCom dim (v "expWire") (zWidth.eval (winEnv env0 k) aenv))) ∧
      (∀ k, Block rwMul newDefs (F + 3 * ((v "bits" + v "gSep" - 1) / v "gSep" - 1) + 14) (cM k)
        dim (Mf k)) ∧
      (elabAt zhGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 60) env0 zhProgram).toBaseCom
        aenv dim venv 0 =
        some (zProgCom dim (v "numMults") (v "expWire") aenv env0 (v "ctrl" + 1) (v "ctrl") C1 C2
          Mf) := by
  have e : ∀ s, s ≠ "dim" →
      (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env0)).getD 0 = v s :=
    fun s hs ↦ by simpa [FormalRV.Symbolic.NExpr.eval] using hargs s hs
  -- the windows
  have hw : ∀ k, ∃ M : BaseCom dim, Block newHad newDefs (F + 1) (cH k) dim
        (hBandCom dim (v "expWire") (zWidth.eval (winEnv env0 k) aenv)) ∧
      Block rwMul newDefs (F + 3 * ((v "bits" + v "gSep" - 1) / v "gSep" - 1) + 14) (cM k) dim M ∧
      (elabAt zhGadgets aenv ((f + 7) + 6 * (v "wExp" + v "wMul") + 48) (winEnv env0 k)
        (zWin (.lit (v "ctrl" + 1)))).toBaseCom aenv dim venv 0 =
        some (Com.useq (hBandCom dim (v "expWire") (zWidth.eval (winEnv env0 k) aenv))
          (Com.useq M (zWinCells dim aenv env0 (v "ctrl" + 1) k))) :=
    fun k ↦ win_lower dim F (f + 7) aenv env0 venv v k (v "ctrl" + 1) hargs T tb hT htb (cH k)
      (cM k) (hcH k) (hcM k) (harrT k) (harr k)
  choose Mf hHf hMf hlw using hw
  -- the preparations
  obtain ⟨C1, hl1, hb1⟩ := pr_parsedCall (f + 6 * (v "wExp" + v "wMul") + 36) dim (v "bits")
    (v "cm") (v "N") (v "Ninv") 1 (v "gSep") (v "pBase") (v "outBase") (v "addBase") c1 hc1 aenv
    env0 venv
  obtain ⟨C2, hl2, hb2⟩ := pr_parsedCall (f + 6 * (v "wExp" + v "wMul") + 35) dim (v "bits")
    (v "cm") (v "N") (v "Ninv") 0 (v "gSep") (v "wBase") (v "outBase") (v "addBase") c2 hc2 aenv
    env0 venv
  refine ⟨C1, C2, Mf, hb1, hb2, hHf, hMf, ?_⟩
  have hc0 : (GExpr.add (.var "ctrl") (.lit 1)).eval env0 aenv = v "ctrl" + 1 := by
    simp [FormalRV.Symbolic.NExpr.eval, e "ctrl" (by decide)]
  have hcall : elabAt zhGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 60) env0 zhProgram =
      elabAt zhGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 59) env0
        (zBody (.lit (v "ctrl" + 1))) := by
    rw [program_is_call, show f + 6 * (v "wExp" + v "wMul") + 60 =
      (f + 6 * (v "wExp" + v "wMul") + 59) + 1 by rfl,
      FormalRV.QParam.elab_call_idM (h := rfl) (hm := rfl)]
    simp only [List.map, hc0]
    rfl
  rw [hcall, show f + 6 * (v "wExp" + v "wMul") + 59 = (f + 6 * (v "wExp" + v "wMul") + 58) + 1 by
    rfl, zBody, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show f + 6 * (v "wExp" + v "wMul") + 58 = (f + 6 * (v "wExp" + v "wMul") + 57) + 1 by rfl,
      zSt0, call_args_any zhGadgets "gePrepareRunways" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "bits", v "cm", v "N", v "Ninv", 1, v "gSep", v "pBase", v "outBase", v "addBase"]
        (by simp [zA0, FormalRV.Symbolic.NExpr.eval, e "bits" (by decide), e "cm" (by decide),
          e "N" (by decide), e "Ninv" (by decide), e "gSep" (by decide), e "pBase" (by decide),
          e "outBase" (by decide), e "addBase" (by decide)]),
      FormalRV.Audit.Zhou2025.Semantic.zhou_arithmetic_elab aenv _ _ _ (by
        intro name hn
        simp only [CxGenvCongr.callNames, List.mem_singleton] at hn
        subst hn
        decide)]
    rw [show f + 6 * (v "wExp" + v "wMul") + 57 + 1 = f + 6 * (v "wExp" + v "wMul") + 36 + 22 by
      omega]
    exact hl1
  rw [FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show f + 6 * (v "wExp" + v "wMul") + 57 = (f + 6 * (v "wExp" + v "wMul") + 56) + 1 by rfl,
      zSt1, call_args_any zhGadgets "gePrepareRunways" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "bits", v "cm", v "N", v "Ninv", 0, v "gSep", v "wBase", v "outBase", v "addBase"]
        (by simp [zA1, FormalRV.Symbolic.NExpr.eval, e "bits" (by decide), e "cm" (by decide),
          e "N" (by decide), e "Ninv" (by decide), e "gSep" (by decide), e "wBase" (by decide),
          e "outBase" (by decide), e "addBase" (by decide)]),
      FormalRV.Audit.Zhou2025.Semantic.zhou_arithmetic_elab aenv _ _ _ (by
        intro name hn
        simp only [CxGenvCongr.callNames, List.mem_singleton] at hn
        subst hn
        decide)]
    rw [show f + 6 * (v "wExp" + v "wMul") + 56 + 1 = f + 6 * (v "wExp" + v "wMul") + 35 + 22 by
      omega]
    exact hl2
  rw [FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show f + 6 * (v "wExp" + v "wMul") + 56 = (f + 6 * (v "wExp" + v "wMul") + 55) + 1 by rfl,
      zSt2, FormalRV.QParam.elab_X]
    simp [Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, e "ctrl" (by decide)]
  rw [show f + 6 * (v "wExp" + v "wMul") + 56 = (f + 6 * (v "wExp" + v "wMul") + 55) + 1 by rfl,
    zLoop, FormalRV.QParam.elab_forRange]
  have h := toBaseCom_unrollAsc aenv dim venv 0
    (fun k ↦ elabAt zhGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 55)
      (("m", (GExpr.lit 0).eval env0 aenv + k) :: env0) (zWin (.lit (v "ctrl" + 1))))
    (fun k ↦ Com.useq (hBandCom dim (v "expWire") (zWidth.eval (winEnv env0 k) aenv))
      (Com.useq (Mf k) (zWinCells dim aenv env0 (v "ctrl" + 1) k)))
    (fun k ↦ by
      simp only [show (GExpr.lit 0).eval env0 aenv = 0 from rfl, Nat.zero_add]
      rw [show f + 6 * (v "wExp" + v "wMul") + 55 = (f + 7) + 6 * (v "wExp" + v "wMul") + 48 by
        omega]
      exact hlw k)
  rw [h]
  simp [zLoopCom, FormalRV.Symbolic.NExpr.eval, e "numMults" (by decide)]

#verify_clean driver_body
#verify_clean body_subst
#verify_clean rot_lower
#verify_clean stage_lower
#verify_clean read_lower
#verify_clean win_lower
#verify_clean prog_lower

end FormalRV.Audit.Zhou2025.Driver
