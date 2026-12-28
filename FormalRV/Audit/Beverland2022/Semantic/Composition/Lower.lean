import FormalRV.Audit.Beverland2022.Semantic.Preparation.Coset
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwCall
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Top.Recycled.Chain

/-!
# Beverland 2022's driver, as parsed and as lowered

`bvRecycled`'s body is pinned statement by statement to the parse (`bv_driver_body`): the two coset
preparations `cosetPrepFromZero(bits + cm, cm, N, Ninv, k, base, outBase, addBase)`, the control
flip, and the window loop `bvLoop`, whose window `m` is the exponent window's Hadamards
`hadamards(expWire, min(5, nA + ehL − 5m))`, the multiplication `gMultiplicationRwLoaded` at one
piece (`gSep = bits`, `pieceLen = bits + cm`), and the shared readout text from `5m`
(`Semiclassical.rdRead`). The program is one call of the driver at the record base `ctrl + 1`,
through the identity placement (`MapExpr.gen (.var "#i")` is `MapExpr.idM`, `idm_isId`).

`bv_win_lower`: a window lowers to its Hadamards, its multiplication's command (a `Block` of
GE2021's `rwMul` row) and the shared `qpeRead` window. `bv_prog_lower`: the program lowers to the
two preparations (each a `Block` of the coset row), the flip and the shared loop
`Semiclassical.qpeLoop` with `wE = 5`, `nE = nA + ehL` and the records at `ctrl + 1 + readBase`.
The environment lemmas are the shared window's (`winEnv`, `win_var`, `stage_var`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Audit.Shared.Semiclassical (qpeW qpeRead qpeLoop rdRec rdQ rdRead rdRead_lower
  rdRead_qpe)
open FormalRV.Audit.SharedGadgets.Driver (winEnv win_var stage_var)
open FormalRV.QParamSpec.BasisRail (toBaseCom_seq toBaseCom_unrollAsc)
open FormalRV.QParamSpec.Hoare (Block)
open FormalRV.QParamSpec (Ctx)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.SharedGadgets.WordContract (Binds)
open FormalRV.Audit.Shared.WordContract (call_args_any)
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs newHad had_block)
open FormalRV.Audit.SharedGadgets.FullState (hadBinds cosetBinds)
open FormalRV.QParam.Ex1 (hBandCom)
open FormalRV.Audit.GidneyEkera2021.Runway (rwMul rm_parsedCall)
open FormalRV.Audit.SharedGadgets.Runway (rmBinds)

/-! ## The parsed driver, statement by statement -/

def bvA0 : List GExpr := [.add (.var "bits") (.var "cm"), .var "cm", .var "N", .var "Ninv", .lit 1,
  .var "pBase", .var "outBase", .var "addBase"]
def bvA1 : List GExpr := [.add (.var "bits") (.var "cm"), .var "cm", .var "N", .var "Ninv", .lit 0,
  .var "wBase", .var "outBase", .var "addBase"]
def bvSt0 : Circ := .call "cosetPrepFromZero" bvA0 MapExpr.idM
def bvSt1 : Circ := .call "cosetPrepFromZero" bvA1 MapExpr.idM
def bvSt2 : Circ := .X (.var "ctrl")

/-- The window's width, `min(5, nA + ehL − 5m)`. -/
def bvWidth : GExpr :=
  .ifLt (.lit 5) (.sub (.add (.var "nA") (.var "ehL")) (.mul (.var "m") (.lit 5)))
    (.lit 5) (.sub (.add (.var "nA") (.var "ehL")) (.mul (.var "m") (.lit 5)))

def bvHad : Circ := .call "hadamards" [.var "expWire", bvWidth] MapExpr.idM

def bvMul (cbE : GExpr) : Circ :=
  .call "gMultiplicationRwLoaded" [.var "wExp", .var "wMul", .var "W", .var "bits", .var "bits",
    .add (.var "bits") (.var "cm"), .var "pBase", .var "wBase", .var "outBase", .var "addrZone",
    .var "expWire", .lit 0, .var "m", .var "numWin", .var "numWinMul", .var "tSize", .var "ctrl",
    .add cbE (.mul (.var "m") (.var "windowRecords"))] MapExpr.idM

/-- Window `m`'s start, `5m`. -/
def bvStart : GExpr := .mul (.var "m") (.lit 5)

def bvWin (cbE : GExpr) : Circ := .seq bvHad (.seq (bvMul cbE) (rdRead cbE bvStart bvWidth))

def bvLoop (cbE : GExpr) : Circ := .forRange "m" (.lit 0) (.var "numMults") (bvWin cbE)

def bvBody (cbE : GExpr) : Circ := .seq bvSt0 (.seq bvSt1 (.seq bvSt2 (bvLoop cbE)))

/-- **The driver is these statements, text for text.** -/
theorem bv_driver_body :
    (GadgetEnv.find bvGadgets "bvRecycled").map (·.body) = some (bvBody (.var "cb")) := rfl

theorem bv_driver_params : (GadgetEnv.find bvGadgets "bvRecycled").map (·.params) = some ["cb"] :=
  rfl

/-- The record base substituted. -/
theorem bv_body_subst (c0 : Nat) :
    (bvBody (.var "cb")).substE [("cb", GExpr.lit c0)] = bvBody (.lit c0) := rfl

/-! ## One window, lowered -/

/-- The window's width, evaluated: the shared loop's `qpeW 5 (nA + ehL) k`. -/
theorem bv_width_eval (env0 : VarEnv) (aenv : ArrEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name) (k : Nat) :
    bvWidth.eval (winEnv env0 k) aenv = qpeW 5 (v "nA" + v "ehL") k := by
  have e := fun s hs hm ↦ win_var env0 aenv v k hargs s hs hm
  have hk : (GExpr.var "m").eval (winEnv env0 k) aenv = k := by
    simp [winEnv, FormalRV.Core.Symbolic.NExpr.eval, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv]
  simp only [bvWidth, FormalRV.Core.Symbolic.NExpr.eval] at hk e ⊢
  simp only [hk, e "nA" (by decide) (by decide), e "ehL" (by decide) (by decide)]
  rfl

/-- **A window lowers to the parsed Hadamards and multiplication, then the shared readout
window.** -/
theorem bv_win_lower (dim F G : Nat) (aenv : ArrEnv) (env0 venv : VarEnv) (v : String → Nat)
    (k c0 : Nat) (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name)
    (T tb : Nat → Nat) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb)) (cH cM : Ctx)
    (hcH : Binds cH (hadBinds dim (v "expWire") (qpeW 5 (v "nA" + v "ehL") k)))
    (hcM : Binds cM (rmBinds dim (v "wExp") (v "wMul") (v "W") (v "bits") (v "bits")
      (v "bits" + v "cm") (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire") 0 k
      (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl") (c0 + k * v "windowRecords")))
    (harrT : ∀ j, cM.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, cM.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) :
    ∃ M : BaseCom dim,
      Block newHad newDefs (F + 1) cH dim
        (hBandCom dim (v "expWire") (qpeW 5 (v "nA" + v "ehL") k)) ∧
      Block rwMul newDefs (F + 3 * ((v "bits" + v "bits" - 1) / v "bits" - 1) + 14) cM dim M ∧
      (elabAt bvGadgets aenv (G + 6 * (v "wExp" + v "wMul") + 48) (winEnv env0 k)
        (bvWin (.lit c0))).toBaseCom aenv dim venv 0 =
        some (Com.useq (hBandCom dim (v "expWire") (qpeW 5 (v "nA" + v "ehL") k))
          (Com.useq M (qpeRead dim (v "expWire") (c0 + v "readBase") (v "nA") (k * 5)
            (qpeW 5 (v "nA" + v "ehL") k)))) := by
  have e : ∀ s, s ≠ "dim" → s ≠ "m" → (GExpr.var s).eval (winEnv env0 k) aenv = v s :=
    fun s hs hm ↦ win_var env0 aenv v k hargs s hs hm
  have hw := bv_width_eval env0 aenv v hargs k
  -- the Hadamards
  have hlH := FormalRV.Audit.GidneyEkera2021.SemanticProof.hadamards_lower (aenv := aenv) dim
    (v "expWire") (qpeW 5 (v "nA" + v "ehL") k) (G + 6 * (v "wExp" + v "wMul") + 44)
    (winEnv env0 k) venv
  have hbH := had_block F dim (v "expWire") (qpeW 5 (v "nA" + v "ehL") k) cH hcH
  have eH : (elabAt bvGadgets aenv (G + 6 * (v "wExp" + v "wMul") + 47) (winEnv env0 k)
      bvHad).toBaseCom aenv dim venv 0 =
        some (hBandCom dim (v "expWire") (qpeW 5 (v "nA" + v "ehL") k)) := by
    rw [show G + 6 * (v "wExp" + v "wMul") + 47 = (G + 6 * (v "wExp" + v "wMul") + 46) + 1 by rfl,
      bvHad, call_args_any bvGadgets "hadamards" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "expWire", qpeW 5 (v "nA" + v "ehL") k]
        (by simp only [List.map, e "expWire" (by decide) (by decide), hw]),
      beverland_arithmetic_elab aenv _ _ _ (by
        intro name hn
        simp only [FormalRV.QParamSpec.GenvCongr.callNames, List.mem_singleton] at hn
        subst hn
        decide)]
    exact hlH
  -- the multiplication
  obtain ⟨M, hlM, hbM⟩ := rm_parsedCall F (G + 6) dim (v "wExp") (v "wMul") (v "W") (v "bits")
    (v "bits") (v "bits" + v "cm") (v "pBase") (v "wBase") (v "outBase") (v "addrZone")
    (v "expWire") 0 k (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl")
    (c0 + k * v "windowRecords") T tb cM hcM aenv hT htb harrT harr (winEnv env0 k) venv
  have eM : (elabAt bvGadgets aenv (G + 6 * (v "wExp" + v "wMul") + 46) (winEnv env0 k)
      (bvMul (.lit c0))).toBaseCom aenv dim venv 0 = some M := by
    rw [show G + 6 * (v "wExp" + v "wMul") + 46 = (G + 6 * (v "wExp" + v "wMul") + 45) + 1 by rfl,
      bvMul, call_args_any bvGadgets "gMultiplicationRwLoaded" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "wExp", v "wMul", v "W", v "bits", v "bits", v "bits" + v "cm", v "pBase", v "wBase",
          v "outBase", v "addrZone", v "expWire", 0, k, v "numWin", v "numWinMul", v "tSize",
          v "ctrl", c0 + k * v "windowRecords"]
        (by
          simp only [List.map, e "wExp" (by decide) (by decide), e "wMul" (by decide) (by decide),
            e "W" (by decide) (by decide), e "bits" (by decide) (by decide),
            e "pBase" (by decide) (by decide), e "wBase" (by decide) (by decide),
            e "outBase" (by decide) (by decide), e "addrZone" (by decide) (by decide),
            e "expWire" (by decide) (by decide), e "numWin" (by decide) (by decide),
            e "numWinMul" (by decide) (by decide), e "tSize" (by decide) (by decide),
            e "ctrl" (by decide) (by decide)]
          have hW := hargs "windowRecords" (by decide)
          have hB := hargs "bits" (by decide)
          have hC := hargs "cm" (by decide)
          simp only [Symbolic.NExpr.eval, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv] at hW hB hC
          simp [Symbolic.NExpr.eval, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv, hW, hB, hC]),
      beverland_arithmetic_elab aenv _ _ _ (by
        intro name hn
        simp only [FormalRV.QParamSpec.GenvCongr.callNames, List.mem_singleton] at hn
        subst hn
        decide)]
    rw [show G + 6 * (v "wExp" + v "wMul") + 45 + 1 = G + 6 + 6 * (v "wExp" + v "wMul") + 40 by
      omega]
    exact hlM
  refine ⟨M, hbH, hbM, ?_⟩
  -- the readout
  have es := fun i s hs hm hi ↦ stage_var env0 aenv v hargs k i s hs hm hi
  have hR := rdRead_lower bvGadgets dim (G + 6 * (v "wExp" + v "wMul") + 40) aenv (winEnv env0 k)
    venv c0 bvStart bvWidth (fun i t ↦ by
      simp [bvStart, Symbolic.NExpr.eval, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv])
  have hq := rdRead_qpe dim aenv (winEnv env0 k) c0 bvStart bvWidth hw
    (fun i ↦ es i "expWire" (by decide) (by decide) (by decide))
    (fun i ↦ es i "readBase" (by decide) (by decide) (by decide))
    (fun i ↦ es i "nA" (by decide) (by decide) (by decide)) (s := k * 5) (fun i ↦ by
      simp [bvStart, winEnv, Symbolic.NExpr.eval, FormalRV.Core.Symbolic.ScalarEnv.get_varEnv])
  rw [hq] at hR
  rw [show G + 6 * (v "wExp" + v "wMul") + 48 = (G + 6 * (v "wExp" + v "wMul") + 47) + 1 by rfl,
    bvWin, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ eH ?_
  rw [show G + 6 * (v "wExp" + v "wMul") + 47 = (G + 6 * (v "wExp" + v "wMul") + 46) + 1 by rfl,
    FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ eM ?_
  rw [show G + 6 * (v "wExp" + v "wMul") + 46 = (G + 6 * (v "wExp" + v "wMul") + 40) + 6 by rfl]
  exact hR

/-! ## The program, lowered -/

/-- The lowered program: the two preparations, the flip and the shared window loop. -/
noncomputable def bvProgCom (dim : Nat) (v : String → Nat) (C1 C2 : BaseCom dim)
    (Mf : Nat → BaseCom dim) : BaseCom dim :=
  Com.useq C1 (Com.useq C2 (Com.useq (Com.embedU (BaseUCom.X (v "ctrl")))
    (qpeLoop dim (v "expWire") (v "ctrl" + 1 + v "readBase") (v "nA") 5 (v "nA" + v "ehL") Mf
      (v "numMults"))))

/-- **The program lowers to the two coset preparations, the control flip and the shared window
loop**, every callee through its parsed row: the preparations' `Block`s of the coset row, each
window's Hadamards' and multiplication's `Block`s, at the contexts given. -/
theorem bv_prog_lower (dim F f : Nat) (aenv : ArrEnv) (env0 venv : VarEnv) (v : String → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env0 aenv = v name)
    (T tb : Nat → Nat) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb)) (c1 c2 : Ctx)
    (hc1 : Binds c1 (cosetBinds dim (v "bits" + v "cm") (v "cm") (v "N") (v "Ninv") 1 (v "pBase")
      (v "outBase") (v "addBase")))
    (hc2 : Binds c2 (cosetBinds dim (v "bits" + v "cm") (v "cm") (v "N") (v "Ninv") 0 (v "wBase")
      (v "outBase") (v "addBase")))
    (cH cM : Nat → Ctx)
    (hcH : ∀ k, Binds (cH k) (hadBinds dim (v "expWire") (qpeW 5 (v "nA" + v "ehL") k)))
    (hcM : ∀ k, Binds (cM k) (rmBinds dim (v "wExp") (v "wMul") (v "W") (v "bits") (v "bits")
      (v "bits" + v "cm") (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire") 0 k
      (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl") (v "ctrl" + 1 + k * v "windowRecords")))
    (harrT : ∀ k j, (cM k).lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ k j, (cM k).lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) :
    ∃ (C1 C2 : BaseCom dim) (Mf : Nat → BaseCom dim),
      Block bvCoset bvDefs (f + 6 * (v "wExp" + v "wMul") + 43) c1 dim C1 ∧
      Block bvCoset bvDefs (f + 6 * (v "wExp" + v "wMul") + 42) c2 dim C2 ∧
      (∀ k, Block newHad newDefs (F + 1) (cH k) dim
        (hBandCom dim (v "expWire") (qpeW 5 (v "nA" + v "ehL") k))) ∧
      (∀ k, Block rwMul newDefs (F + 3 * ((v "bits" + v "bits" - 1) / v "bits" - 1) + 14) (cM k)
        dim (Mf k)) ∧
      (elabAt bvGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 60) env0 bvProgram).toBaseCom
        aenv dim venv 0 = some (bvProgCom dim v C1 C2 Mf) := by
  have e : ∀ s, s ≠ "dim" →
      (Option.map (fun x => x.2) (List.find? (fun p => p.1 == s) env0)).getD 0 = v s :=
    fun s hs ↦ by simpa [FormalRV.Core.Symbolic.NExpr.eval] using hargs s hs
  -- the windows
  have hw : ∀ k, ∃ M : BaseCom dim, Block newHad newDefs (F + 1) (cH k) dim
        (hBandCom dim (v "expWire") (qpeW 5 (v "nA" + v "ehL") k)) ∧
      Block rwMul newDefs (F + 3 * ((v "bits" + v "bits" - 1) / v "bits" - 1) + 14) (cM k) dim M ∧
      (elabAt bvGadgets aenv ((f + 7) + 6 * (v "wExp" + v "wMul") + 48) (winEnv env0 k)
        (bvWin (.lit (v "ctrl" + 1)))).toBaseCom aenv dim venv 0 =
        some (Com.useq (hBandCom dim (v "expWire") (qpeW 5 (v "nA" + v "ehL") k))
          (Com.useq M (qpeRead dim (v "expWire") (v "ctrl" + 1 + v "readBase") (v "nA") (k * 5)
            (qpeW 5 (v "nA" + v "ehL") k)))) :=
    fun k ↦ bv_win_lower dim F (f + 7) aenv env0 venv v k (v "ctrl" + 1) hargs T tb hT htb (cH k)
      (cM k) (hcH k) (hcM k) (harrT k) (harr k)
  choose Mf hHf hMf hlw using hw
  -- the preparations
  obtain ⟨C1, hl1, hb1⟩ := beverland_coset_parsedCall (f + 6 * (v "wExp" + v "wMul") + 38) dim
    (v "bits" + v "cm") (v "cm") (v "N") (v "Ninv") 1 (v "pBase") (v "outBase") (v "addBase") c1
    hc1 aenv env0 venv
  obtain ⟨C2, hl2, hb2⟩ := beverland_coset_parsedCall (f + 6 * (v "wExp" + v "wMul") + 37) dim
    (v "bits" + v "cm") (v "cm") (v "N") (v "Ninv") 0 (v "wBase") (v "outBase") (v "addBase") c2
    hc2 aenv env0 venv
  refine ⟨C1, C2, Mf, hb1, hb2, hHf, hMf, ?_⟩
  have hc0 : (GExpr.add (.var "ctrl") (.lit 1)).eval env0 aenv = v "ctrl" + 1 := by
    simp [FormalRV.Core.Symbolic.NExpr.eval, e "ctrl" (by decide)]
  have hcall : elabAt bvGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 60) env0 bvProgram =
      elabAt bvGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 59) env0
        (bvBody (.lit (v "ctrl" + 1))) := by
    rw [beverland_main_record_base, show f + 6 * (v "wExp" + v "wMul") + 60 =
      (f + 6 * (v "wExp" + v "wMul") + 59) + 1 by rfl,
      FormalRV.QParam.elab_call_idM (h := rfl) (hm := rfl)]
    simp only [List.map, hc0]
    rfl
  rw [hcall, show f + 6 * (v "wExp" + v "wMul") + 59 = (f + 6 * (v "wExp" + v "wMul") + 58) + 1 by
    rfl, bvBody, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show f + 6 * (v "wExp" + v "wMul") + 58 = (f + 6 * (v "wExp" + v "wMul") + 57) + 1 by rfl,
      bvSt0, call_args_any bvGadgets "cosetPrepFromZero" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "bits" + v "cm", v "cm", v "N", v "Ninv", 1, v "pBase", v "outBase", v "addBase"]
        (by simp [bvA0, FormalRV.Core.Symbolic.NExpr.eval, e "bits" (by decide), e "cm" (by decide),
          e "N" (by decide), e "Ninv" (by decide), e "pBase" (by decide),
          e "outBase" (by decide), e "addBase" (by decide)])]
    rw [show f + 6 * (v "wExp" + v "wMul") + 57 + 1 = f + 6 * (v "wExp" + v "wMul") + 38 + 20 by
      omega]
    exact hl1
  rw [FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show f + 6 * (v "wExp" + v "wMul") + 57 = (f + 6 * (v "wExp" + v "wMul") + 56) + 1 by rfl,
      bvSt1, call_args_any bvGadgets "cosetPrepFromZero" ⟨_, rfl⟩ rfl _ aenv _ _ _ rfl
        [v "bits" + v "cm", v "cm", v "N", v "Ninv", 0, v "wBase", v "outBase", v "addBase"]
        (by simp [bvA1, FormalRV.Core.Symbolic.NExpr.eval, e "bits" (by decide), e "cm" (by decide),
          e "N" (by decide), e "Ninv" (by decide), e "wBase" (by decide),
          e "outBase" (by decide), e "addBase" (by decide)])]
    rw [show f + 6 * (v "wExp" + v "wMul") + 56 + 1 = f + 6 * (v "wExp" + v "wMul") + 37 + 20 by
      omega]
    exact hl2
  rw [FormalRV.QParam.elab_seq]
  refine toBaseCom_seq aenv venv 0 _ _ _ _ ?_ ?_
  · rw [show f + 6 * (v "wExp" + v "wMul") + 56 = (f + 6 * (v "wExp" + v "wMul") + 55) + 1 by rfl,
      bvSt2, FormalRV.QParam.elab_X]
    simp [Circ.toBaseCom, FormalRV.Core.Symbolic.NExpr.eval, e "ctrl" (by decide)]
  rw [show f + 6 * (v "wExp" + v "wMul") + 56 = (f + 6 * (v "wExp" + v "wMul") + 55) + 1 by rfl,
    bvLoop, FormalRV.QParam.elab_forRange]
  have h := toBaseCom_unrollAsc aenv dim venv 0
    (fun k ↦ elabAt bvGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 55)
      (("m", (GExpr.lit 0).eval env0 aenv + k) :: env0) (bvWin (.lit (v "ctrl" + 1))))
    (fun k ↦ Com.useq (hBandCom dim (v "expWire") (qpeW 5 (v "nA" + v "ehL") k))
      (Com.useq (Mf k) (qpeRead dim (v "expWire") (v "ctrl" + 1 + v "readBase") (v "nA") (k * 5)
        (qpeW 5 (v "nA" + v "ehL") k))))
    (fun k ↦ by
      simp only [show (GExpr.lit 0).eval env0 aenv = 0 from rfl, Nat.zero_add]
      rw [show f + 6 * (v "wExp" + v "wMul") + 55 = (f + 7) + 6 * (v "wExp" + v "wMul") + 48 by
        omega]
      exact hlw k)
  rw [h]
  simp [qpeLoop, FormalRV.Core.Symbolic.NExpr.eval, e "numMults" (by decide)]

#verify_clean bv_driver_body
#verify_clean bv_driver_params
#verify_clean bv_body_subst
#verify_clean bv_width_eval
#verify_clean bv_win_lower
#verify_clean bv_prog_lower

end FormalRV.Audit.Beverland2022.Semantic
