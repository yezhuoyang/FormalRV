/-
  FormalRV.Audit.Gidney2025.Semantic.MeasAdderShared — **`70_Gidney2025.prog`'s MEASURED-ADDER CORE
  IS `30_MeasAdder.prog`'s, AT EVERY WIDTH — AND THAT LANE IS 13 OF 13 PROVED.**

  ## WHY THIS FILE EXISTS

  `70_Gidney2025.prog`'s open rows were being planned as fresh arithmetic — what
  `gidneyAddNoCarry` / `conditionalAddPNC` / `addConstNoCarry` compute — because `Resource/`'s own
  note says `gLoop2Step` is "composable from `addConstNoCarry` + `conditionalAddPNC`, both of which
  reduce to `gidneyAddNoCarry`".  That is a RESOURCE note; nothing said where the SEMANTICS would
  come from.

  ★★★ MEASURED: eleven of `30_MeasAdder.prog`'s twelve gadgets appear in `70_Gidney2025.prog` under
  **the same names with the same bodies** —

      gidneyAddMeasured  gidneyForward  gidneyForwardProp  gidneyFirst  gidneyInterior
      gidneyLast  finalCxCascade  gidneyMeasReverse  gidneyMeasLastRev
      gidneyMeasInteriorRev  gidneyMeasFirstRev

  — and `30_MeasAdder.prog` is **13 of 13 proved** (`survey_basis_rows.py`).  §1 below shows the two
  `prog_env`s emit the SAME `Circ` for each, at **symbolic arguments**.  So the adder core of the
  Gidney lane is a TRANSPORT in the sense [[three-ways-two-artifacts-state-one-obligation]] means,
  and not a second proof.

  ## ⚠⚠ THE ONE REAL TEXTUAL DIFFERENCE, AND WHY IT COSTS A CASE SPLIT

  The two files' `gidneyMeasReverse` differ in the loop bound alone:

      30_MeasAdder.prog:241     for 0 ≤ k < n-2:
      70_Gidney2025.prog:1604   for 0 ≤ k < max(0, n-2):

  Equal in `Nat` — `n-2` is already truncated subtraction — but NOT equal as parses, and the
  difference is not a `max` node: `max(0, e)` parses to `GExpr.ifLt 0 e e 0`, whose `<` test does
  not reduce at a symbolic `n`.  (Read off both parsed bodies; `Nat.max 0 n = n` IS `rfl`, so the
  obvious diagnosis is the wrong one.)  §1 therefore splits `n` at `0,1,2,k+3`, which makes the
  comparison concrete in every branch — the same "different ASTs, equal under the guard" shape
  `GidneyEkera2021/Semantic/SegCohTransport.lean` §4 met, one notch harder.

  ## ⚠⚠ WHAT `30_MeasAdder.prog` DOES **NOT** SUPPLY

  Gidney's lane adds six gadgets with no counterpart there, and every one sits between the proved
  core and `gLoop2Step`:

      gidneyAddNoCarry   prepMaskedP   prepConst
      conditionalAddPNC  addConstMeasured  addConstNoCarry

  `gidneyAddNoCarry` is the carry-free sibling of `gidneyAddMeasured` (`gidneyForwardProp(n-1)` and
  a `Meas*Rev` tail instead of `gidneyForward(n)` + `gidneyMeasReverse`); the other five are two-
  and three-line `prep; adder; prep` conjugations over it.

  ⚠ `Arithmetic/ModularAdder/gidney_modadd.prog` has `maAddConst` / `maCondAdd` with EXACTLY that
  conjugation shape AND proved specs — but over `gidAdder`, the **UNMEASURED** adder.  It is a
  template for the argument and **not** a transport source; measured uncomputation is the whole
  point of Gidney's Toffoli count.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.MeasAdder.Proof
import FormalRV.Audit.Gidney2025.Resource.Bindings

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 40000000

namespace FormalRV.Audit.Gidney2025.MeasAdderShared

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.CorpusMeasAdder (maGadgets)
open FormalRV.Audit.Gidney2025.ResourceProof (gGadgets)

/-! ## §1 THE TWO ARTIFACTS EMIT THE SAME ADDER, AT SYMBOLIC ARGUMENTS

⚠ The FUEL is a numeral and the ARGUMENTS are symbolic, and that combination is the point:
`Circ.instantiate` recurses on fuel, which bounds CALL DEPTH — not loop length.  A `for` at a
symbolic bound is produced in ONE step as an `unrollAsc` at that bound, so a fixed numeral fuel
suffices at every width.  Nothing here is instantiated at a concrete `n`.

★ Each statement is the real elaborator on the real parse of BOTH files; nothing is restated as a
Lean `def`. -/

/-- ★★★★ the base cell — `CCX(0,1,2); CX(2,3); CX(2,4)` in both files. -/
theorem gidneyFirst_agrees (aenv : ArrEnv) (env : VarEnv) :
    elabAt maGadgets aenv 4 env (Circ.call "gidneyFirst" [] MapExpr.idM)
      = elabAt gGadgets aenv 4 env (Circ.call "gidneyFirst" [] MapExpr.idM) := rfl

/-- ★★★★ the interior cell, at a SYMBOLIC index. -/
theorem gidneyInterior_agrees (aenv : ArrEnv) (env : VarEnv) (i : Nat) :
    elabAt maGadgets aenv 4 env (Circ.call "gidneyInterior" [.lit i] MapExpr.idM)
      = elabAt gGadgets aenv 4 env (Circ.call "gidneyInterior" [.lit i] MapExpr.idM) := rfl

/-- ★★★★ the guarded last cell.  ⚠ `if i ≠ 0` does NOT decide at a symbolic `i` — and it does not
    need to: both sides emit the same undecided `ite`, so the terms are equal anyway. -/
theorem gidneyLast_agrees (aenv : ArrEnv) (env : VarEnv) (i : Nat) :
    elabAt maGadgets aenv 4 env (Circ.call "gidneyLast" [.lit i] MapExpr.idM)
      = elabAt gGadgets aenv 4 env (Circ.call "gidneyLast" [.lit i] MapExpr.idM) := rfl

/-- ★★★★★ the `for`-loop cascade, at a symbolic trip count. -/
theorem finalCxCascade_agrees (aenv : ArrEnv) (env : VarEnv) (n : Nat) :
    elabAt maGadgets aenv 6 env (Circ.call "finalCxCascade" [.lit n] MapExpr.idM)
      = elabAt gGadgets aenv 6 env (Circ.call "finalCxCascade" [.lit n] MapExpr.idM) := rfl

/-- ★★★★★ the forward half — `gidneyForwardProp(n-1)` then `gidneyLast(n-1)`. -/
theorem gidneyForward_agrees (aenv : ArrEnv) (env : VarEnv) (n : Nat) :
    elabAt maGadgets aenv 12 env (Circ.call "gidneyForward" [.lit n] MapExpr.idM)
      = elabAt gGadgets aenv 12 env (Circ.call "gidneyForward" [.lit n] MapExpr.idM) := rfl

/-- the three measured-uncompute cells. -/
theorem gidneyMeasLastRev_agrees (aenv : ArrEnv) (env : VarEnv) (i cb : Nat) :
    elabAt maGadgets aenv 6 env (Circ.call "gidneyMeasLastRev" [.lit i, .lit cb] MapExpr.idM)
      = elabAt gGadgets aenv 6 env (Circ.call "gidneyMeasLastRev" [.lit i, .lit cb] MapExpr.idM) :=
  rfl

theorem gidneyMeasInteriorRev_agrees (aenv : ArrEnv) (env : VarEnv) (i cb : Nat) :
    elabAt maGadgets aenv 6 env (Circ.call "gidneyMeasInteriorRev" [.lit i, .lit cb] MapExpr.idM)
      = elabAt gGadgets aenv 6 env
          (Circ.call "gidneyMeasInteriorRev" [.lit i, .lit cb] MapExpr.idM) := rfl

theorem gidneyMeasFirstRev_agrees (aenv : ArrEnv) (env : VarEnv) (cb : Nat) :
    elabAt maGadgets aenv 6 env (Circ.call "gidneyMeasFirstRev" [.lit cb] MapExpr.idM)
      = elabAt gGadgets aenv 6 env (Circ.call "gidneyMeasFirstRev" [.lit cb] MapExpr.idM) := rfl

/-- ★★★★★★ **THE MEASURED-UNCOMPUTE TAIL — the one gadget whose TEXT differs.**
    `max(0, n-2)` against `n-2`; see the header.  The split makes the `ifLt`'s comparison concrete
    in each branch, and `n` stays symbolic in every other position. -/
theorem gidneyMeasReverse_agrees (aenv : ArrEnv) (env : VarEnv) (n cb : Nat) :
    elabAt maGadgets aenv 12 env (Circ.call "gidneyMeasReverse" [.lit n, .lit cb] MapExpr.idM)
      = elabAt gGadgets aenv 12 env (Circ.call "gidneyMeasReverse" [.lit n, .lit cb] MapExpr.idM)
  := by match n with | 0 => rfl | 1 => rfl | 2 => rfl | (k + 3) => rfl

/-- ★★★★★★★ **AND THE WHOLE MEASURED ADDER, AT EVERY WIDTH.**  One call pulling in
    `gidneyForward`, `gidneyForwardProp`, `gidneyFirst`, `gidneyInterior`, `gidneyLast`,
    `finalCxCascade`, `gidneyMeasReverse` and the three `Meas*Rev` cells — so it pins the entire
    shared core in ONE equation, and it is the gadget `30_MeasAdder.prog`'s proved row is about. -/
theorem gidneyAddMeasured_agrees (aenv : ArrEnv) (env : VarEnv) (n cb : Nat) :
    elabAt maGadgets aenv 20 env (Circ.call "gidneyAddMeasured" [.lit n, .lit cb] MapExpr.idM)
      = elabAt gGadgets aenv 20 env (Circ.call "gidneyAddMeasured" [.lit n, .lit cb] MapExpr.idM)
  := by match n with | 0 => rfl | 1 => rfl | 2 => rfl | (k + 3) => rfl

/-! ## §2 ★★★★★★★ THE TRANSPORT — `70_Gidney2025.prog` INHERITS THE LOWERINGS

§1 says the two artifacts emit the same `Circ`.  This turns that into USABLE FACTS: every lowering
`Corpus/MeasAdder/Proof.lean` proves — the elaborated gadget as an explicit `BaseCom` — now holds in
`gGadgets` too, by ONE rewrite each.  Not a single circuit is re-lowered.

⚠ The `VarEnv`s here are MeasAdder's, because the arguments are passed as `GExpr.var` and read from
the environment.  That costs nothing on the Gidney side: the env is used only to EVALUATE the
argument, and each gadget then substitutes the value into its OWN parameter name — which is why
`gidneyForwardProp` transports even though `30_MeasAdder.prog` calls its parameter `m` and
`70_Gidney2025.prog` calls it `nSeg`.

★ These four are exactly the callees of `gidneyAddNoCarry`, the carry-free sibling
`30_MeasAdder.prog` does not have.  Assembling them is the next step, and it needs no new circuit
work. -/

open FormalRV.QParamSpec.CorpusMeasAdder
  (finalCxCascade_lower gidneyForwardProp_lower mIntRev_lower gidneyMeasFirstRev_lower
   maAdd_lower fpCell relCom maFwdCom maCasCom maRevComAt)
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail (toBaseCom_unrollAsc)
open FormalRV.QParamSpec.CorpusMeasAdder (fpCell maIntRevComAt maFirstRevComAt
  maIntRevCom maFirstRevCom maIntRevComAt_zero maFirstRevComAt_zero
  MxLC MxLC_seq' MxLC_revLoop MxLC_maIntRev MxLC_maFirstRev)
open FormalRV.QParamSpec.MeasAdder (vRevSeg vMFirst Frames_vRevSeg Frames_vMFirst)

/-- ★★★★★ the `for`-loop cascade, lowered, in Gidney's environment. -/
theorem g_finalCxCascade_lower (dim off N : Nat) :
    (elabAt gGadgets [] 8 [("n", N)]
        (Circ.call "finalCxCascade" [GExpr.var "n"] MapExpr.idM)).toBaseCom [] dim [("n", N)] off
      = some ((List.range N).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1)))))
          Com.cskip) := by
  rw [show elabAt gGadgets [] 8 [("n", N)] (Circ.call "finalCxCascade" [GExpr.var "n"] MapExpr.idM)
        = elabAt maGadgets [] 8 [("n", N)]
            (Circ.call "finalCxCascade" [GExpr.var "n"] MapExpr.idM) from rfl]
  exact finalCxCascade_lower dim off N

/-- ★★★★★ the forward propagation loop.  ⚠ `m` against `nSeg` — see the section note. -/
theorem g_gidneyForwardProp_lower (dim off M : Nat) :
    (elabAt gGadgets [] 8 [("m", M)]
        (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM)).toBaseCom [] dim [("m", M)] off
      = some ((List.range M).foldl (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip) := by
  rw [show elabAt gGadgets [] 8 [("m", M)]
            (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM)
        = elabAt maGadgets [] 8 [("m", M)]
            (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM) from rfl]
  exact gidneyForwardProp_lower dim off M

/-- ★★★★★ the measured interior-reverse cell. -/
theorem g_mIntRev_lower (dim off I CB : Nat) :
    (elabAt gGadgets [] 8 [("i", I), ("cb", CB)]
        (Circ.call "gidneyMeasInteriorRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("i", I), ("cb", CB)] off
      = some
        (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * I + 2)) (off + (3 * (I + 1) + 1))))
         (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * I + 2)) (off + (3 * (I + 1)))))
          (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * (I - 1) + 2)) (off + (3 * I + 2))))
           (relCom dim (off + (3 * I)) (off + (3 * I + 1)) (off + (3 * I + 2)) CB
             (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))))))) := by
  rw [show elabAt gGadgets [] 8 [("i", I), ("cb", CB)]
            (Circ.call "gidneyMeasInteriorRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)
        = elabAt maGadgets [] 8 [("i", I), ("cb", CB)]
            (Circ.call "gidneyMeasInteriorRev" [GExpr.var "i", GExpr.var "cb"] MapExpr.idM)
      from rfl]
  exact mIntRev_lower dim off I CB

/-- ★★★★★ the measured first-reverse cell — the fourth and last callee of `gidneyAddNoCarry`. -/
theorem g_gidneyMeasFirstRev_lower (dim off CB : Nat) :
    (elabAt gGadgets [] 8 [("cb", CB)]
        (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("cb", CB)] off
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (off + 2) (off + 4)))
               (Com.useq (Com.embedU (BaseUCom.CNOT (off + 2) (off + 3)))
                 (Com.useq (Com.embedU (BaseUCom.H (off + 2)))
                   (Com.useq (Com.meas (off + 2) (Com.embedU (BaseUCom.X CB)) Com.cskip)
                     (Com.meas CB
                       (Com.useq (Com.embedU (BaseUCom.X (off + 1)))
                         (Com.useq (Com.embedU
                             (FormalRV.SQIRPort.controlled_Rz (off + 0) (off + 1)
                               (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                           (Com.useq (Com.embedU (BaseUCom.X (off + 1)))
                                     (Com.embedU (BaseUCom.X (off + 2))))))
                       Com.cskip))))) := by
  rw [show elabAt gGadgets [] 8 [("cb", CB)]
            (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM)
        = elabAt maGadgets [] 8 [("cb", CB)]
            (Circ.call "gidneyMeasFirstRev" [GExpr.var "cb"] MapExpr.idM) from rfl]
  exact gidneyMeasFirstRev_lower dim off CB

/-- ★★★★★★★ **AND THE WHOLE MEASURED ADDER, LOWERED, IN GIDNEY'S ENVIRONMENT.**

⚠ The `match J` is the `max(0, n-2)` split of §1 pushed one level down: here `n` is already `J+2`,
so the residual comparison is on `J` itself. -/
theorem g_maAdd_lower (dim off J CB : Nat) :
    (elabAt gGadgets [] 24 [("n", J + 2), ("cb", CB)]
        (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("n", J + 2), ("cb", CB)] off
      = some (Com.useq (maFwdCom dim off J)
          (Com.useq (maCasCom dim off (J + 2)) (maRevComAt dim off J CB))) := by
  rw [show elabAt gGadgets [] 24 [("n", J + 2), ("cb", CB)]
            (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)
        = elabAt maGadgets [] 24 [("n", J + 2), ("cb", CB)]
            (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)
      from by match J with | 0 => rfl | (k + 1) => rfl]
  exact maAdd_lower dim off J CB


/-! ## §3 ★★★★★★★ `gidneyAddNoCarry`, LOWERED — the first gadget MeasAdder does NOT have

`70_Gidney2025.prog`'s carry-free adder is `gidneyForwardProp(n-1)`, `finalCxCascade(n)`, and a
measured-uncompute loop whose cell is an `if`.  All four callees are SHARED with
`30_MeasAdder.prog` (§1), so this needs no new circuit reasoning — only the plumbing that puts the
three parts together.

⚠ **THE LOOP CELL'S GUARD CANNOT BE RESOLVED STRUCTURALLY.**  `gidneyForwardProp`'s cell tests
`i ≠ 0`, so `cases k` decides it; here the test is `n-2-k ≠ 0`, which depends on BOTH the symbolic
width and the trip.  So the cell is DEFINED with the `if` and the lowering splits on it — the
honest shape, and the reason `ncCell` is an `if` rather than a match on `k`. -/

/-- the measured-uncompute cell of `gidneyAddNoCarry` at trip `k`: the interior release while
    `n-2-k` is still positive, the first-cell release when it reaches `0`. -/
noncomputable def ncCell (dim off N CB k : Nat) : BaseCom dim :=
  if N - 2 - k = 0 then
    Com.useq (Com.embedU (BaseUCom.CNOT (off + 2) (off + 4)))
      (Com.useq (Com.embedU (BaseUCom.CNOT (off + 2) (off + 3)))
        (Com.useq (Com.embedU (BaseUCom.H (off + 2)))
          (Com.useq (Com.meas (off + 2) (Com.embedU (BaseUCom.X (CB + k))) Com.cskip)
            (Com.meas (CB + k)
              (Com.useq (Com.embedU (BaseUCom.X (off + 1)))
                (Com.useq (Com.embedU
                    (FormalRV.SQIRPort.controlled_Rz (off + 0) (off + 1)
                      (-(Real.pi / (2 : ℝ) ^ (0 : Nat)))))
                  (Com.useq (Com.embedU (BaseUCom.X (off + 1)))
                            (Com.embedU (BaseUCom.X (off + 2))))))
              Com.cskip))))
  else
    Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * (N - 2 - k) + 2))
                                        (off + (3 * ((N - 2 - k) + 1) + 1))))
     (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * (N - 2 - k) + 2))
                                          (off + (3 * ((N - 2 - k) + 1)))))
      (Com.useq (Com.embedU (BaseUCom.CNOT (off + (3 * ((N - 2 - k) - 1) + 2))
                                           (off + (3 * (N - 2 - k) + 2))))
       (relCom dim (off + (3 * (N - 2 - k))) (off + (3 * (N - 2 - k) + 1))
               (off + (3 * (N - 2 - k) + 2)) (CB + k)
               (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))))))

/-- ★★★★★★★ **THE CARRY-FREE ADDER, LOWERED, AT A SYMBOLIC WIDTH.**

The three parts are `30_MeasAdder.prog`'s own `fpCell` and `relCom` — nothing is re-derived.  This
is the fact `addConstNoCarry` and `conditionalAddPNC` sit on, and through them `gLoop2Step`. -/
theorem g_addNoCarry_lower (dim off N CB F : Nat) (env venv : List (String × Nat)) :
    (elabAt gGadgets [] (F + 20) env
        (Circ.call "gidneyAddNoCarry" [GExpr.lit N, GExpr.lit CB] MapExpr.idM)).toBaseCom
          [] dim venv off
      = some (Com.useq
          ((List.range (N - 1)).foldl (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip)
          (Com.useq
            ((List.range N).foldl
              (fun acc k => Com.useq acc
                (Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1))))) Com.cskip)
            ((List.range (N - 1)).foldl
              (fun acc k => Com.useq acc (ncCell dim off N CB k)) Com.cskip))) := by
  -- the forward propagation loop
  have h1 : (elabAt gGadgets [] (F + 18) env
        (Circ.call "gidneyForwardProp" [GExpr.sub (.lit N) (.lit 1)] MapExpr.idM)).toBaseCom
          [] dim venv off
      = some ((List.range (N - 1)).foldl
          (fun acc k => Com.useq acc (fpCell dim off k)) Com.cskip) := by
    show (FormalRV.QParam.unrollAsc
            (fun k => elabAt gGadgets [] (F + 16) (("i", 0 + k) :: env)
              (Circ.ite (GPred.nonzero (GExpr.var "i"))
                (Circ.call "gidneyInterior" [GExpr.var "i"] MapExpr.idM)
                (Circ.call "gidneyFirst" [] MapExpr.idM))) (N - 1 - 0)).toBaseCom
          [] dim venv off = _
    rw [Nat.sub_zero]
    refine toBaseCom_unrollAsc [] dim venv off _ _ ?_ (N - 1)
    intro k
    rw [Nat.zero_add]
    cases k with
    | zero => rfl
    | succ J => rfl
  -- the CX cascade
  have h2 : (elabAt gGadgets [] (F + 17) env
        (Circ.call "finalCxCascade" [GExpr.lit N] MapExpr.idM)).toBaseCom
          [] dim venv off
      = some ((List.range N).foldl
          (fun acc k => Com.useq acc
            (Com.embedU (BaseUCom.CNOT (off + 3 * k) (off + (3 * k + 1))))) Com.cskip) := by
    show (FormalRV.QParam.unrollAsc
            (fun k => elabAt gGadgets [] (F + 15) (("i", 0 + k) :: env)
              (Circ.CX (GExpr.mul (.lit 3) (.var "i"))
                       (GExpr.add (GExpr.mul (.lit 3) (.var "i")) (.lit 1)))) (N - 0)).toBaseCom
          [] dim venv off = _
    rw [Nat.sub_zero]
    refine toBaseCom_unrollAsc [] dim venv off _ _ ?_ N
    intro k
    show some (Com.embedU (BaseUCom.CNOT (off + 3 * (0 + k)) (off + (3 * (0 + k) + 1)))) = _
    rw [Nat.zero_add]
  -- the measured-uncompute loop
  have h3 : (elabAt gGadgets [] (F + 17) env
        (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit N) (.lit 1))
          (Circ.ite (GPred.nonzero (GExpr.sub (GExpr.sub (.lit N) (.lit 2)) (.var "k")))
            (Circ.call "gidneyMeasInteriorRev"
              [GExpr.sub (GExpr.sub (.lit N) (.lit 2)) (.var "k"),
               GExpr.add (.lit CB) (.var "k")] MapExpr.idM)
            (Circ.call "gidneyMeasFirstRev"
              [GExpr.add (.lit CB) (.var "k")] MapExpr.idM)))).toBaseCom
          [] dim venv off
      = some ((List.range (N - 1)).foldl
          (fun acc k => Com.useq acc (ncCell dim off N CB k)) Com.cskip) := by
    show (FormalRV.QParam.unrollAsc
            (fun k => elabAt gGadgets [] (F + 16) (("k", 0 + k) :: env)
              (Circ.ite (GPred.nonzero (GExpr.sub (GExpr.sub (.lit N) (.lit 2)) (.var "k")))
                (Circ.call "gidneyMeasInteriorRev"
                  [GExpr.sub (GExpr.sub (.lit N) (.lit 2)) (.var "k"),
                   GExpr.add (.lit CB) (.var "k")] MapExpr.idM)
                (Circ.call "gidneyMeasFirstRev"
                  [GExpr.add (.lit CB) (.var "k")] MapExpr.idM))) (N - 1 - 0)).toBaseCom
          [] dim venv off = _
    rw [Nat.sub_zero]
    refine toBaseCom_unrollAsc [] dim venv off _ _ ?_ (N - 1)
    intro k
    rw [Nat.zero_add]
    by_cases h : N - 2 - k = 0
    · have hp : GPred.eval (("k", k) :: env) []
          (GPred.nonzero (GExpr.sub (GExpr.sub (.lit N) (.lit 2)) (.var "k"))) = false := by
        show (N - 2 - k != 0) = false
        rw [h]; rfl
      rw [FormalRV.QParam.elab_ite_false (genv := gGadgets) (aenv := []) (f := F + 15)
            (env := (("k", k) :: env)) hp, ncCell, if_pos h]
      rfl
    · have hp : GPred.eval (("k", k) :: env) []
          (GPred.nonzero (GExpr.sub (GExpr.sub (.lit N) (.lit 2)) (.var "k"))) = true := by
        show (N - 2 - k != 0) = true
        simp [h]
      rw [FormalRV.QParam.elab_ite_true (genv := gGadgets) (aenv := []) (f := F + 15)
            (env := (("k", k) :: env)) hp, ncCell, if_neg h]
      rfl
  show (match (elabAt gGadgets [] (F + 18) env
                (Circ.call "gidneyForwardProp" [GExpr.sub (.lit N) (.lit 1)] MapExpr.idM)).toBaseCom
                  [] dim venv off,
              (match (elabAt gGadgets [] (F + 17) env
                       (Circ.call "finalCxCascade" [GExpr.lit N] MapExpr.idM)).toBaseCom
                         [] dim venv off,
                     (elabAt gGadgets [] (F + 17) env
                       (Circ.forRange "k" (.lit 0) (GExpr.sub (.lit N) (.lit 1))
                         (Circ.ite
                           (GPred.nonzero (GExpr.sub (GExpr.sub (.lit N) (.lit 2)) (.var "k")))
                           (Circ.call "gidneyMeasInteriorRev"
                             [GExpr.sub (GExpr.sub (.lit N) (.lit 2)) (.var "k"),
                              GExpr.add (.lit CB) (.var "k")] MapExpr.idM)
                           (Circ.call "gidneyMeasFirstRev"
                             [GExpr.add (.lit CB) (.var "k")] MapExpr.idM)))).toBaseCom
                         [] dim venv off with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [h1, h2, h3]


/-! ## §4 ★★★★★★★ THE SEMANTICS — `70_Gidney2025.prog`'s MEASURED ADDER **ADDS**

Everything above is circuits.  This is the first SEMANTIC fact to cross into the Gidney lane, and
it costs two lines, because `Corpus/MeasAdder/Proof.lean`'s rows are stated over the very
`BaseCom` §2's `g_maAdd_lower` produces:

    measAdder_correct … : specTriple maMeasAdderReq maDefs F c dim
                            (Com.useq (maFwdCom dim 0 J) (Com.useq (maCasCom …) (maRevComAt …)))

and `30_MeasAdder.prog`'s `measAdder` block is

    assumes  {{ |a⟩_q[0,3n:3) ⊗ |b⟩_q[1,3n:3) ⊗ |0⟩_q[2,3n:3) }}
    ensures  {{ |a⟩_q[0,3n:3) ⊗ |(a+b) % 2^n⟩_q[1,3n:3) ⊗ |0⟩_q[2,3n:3) }}

— addition mod `2^n`, with the carry band returning to `|0⟩`.  So the circuit `70_Gidney2025.prog`
emits for `gidneyAddMeasured` satisfies that obligation.

⚠⚠ **READ THE CONCLUSION EXACTLY.**  It is `specTriple maMeasAdderReq` — `30_MeasAdder.prog`'s
block, not a Gidney one, because `70_Gidney2025.prog` DECLARES NO `spec` for this gadget.  This is
not a row and the ledger does not move.  What it is: the addition property, available in Gidney's
environment, for whatever downstream row needs it.

⚠⚠⚠ **AND IT IS THE *CARRY-COMPUTING* ADDER, WHICH IS NOT THE ONE `gLoop2Step` USES.**
`gLoop2Step` goes through `addConstNoCarry` / `conditionalAddPNC`, both of which call
`gidneyAddNoCarry` — the carry-FREE sibling, which `30_MeasAdder.prog` does not have and for which
NO addition property is proved anywhere.  `70_Gidney2025.prog:1658` says the two forms "are
interchangeable HERE, and that was checked rather than asserted:
`.recycle_design/validate_gidney_carry_and_width_fix.py` enumerates every `x < 2^(n+2)` at every
`(n, cl, modulus)` for `n = 2..5`".  **That is a numerical validation, not a theorem** — and it is
now the single remaining gap between this file and `gLoop2Step`. -/

open FormalRV.QParamSpec.QParamSpec (Ctx)
open FormalRV.QParamSpec.QParamSpec.Meaning (specTriple)
open FormalRV.QParamSpec.CorpusMeasAdder (maMeasAdderReq maDefs measAdder_correct)

/-- ★★★★★★★ **THE CIRCUIT `70_Gidney2025.prog` EMITS FOR `gidneyAddMeasured` ADDS.**

`|a⟩ ⊗ |b⟩ ⊗ |0⟩ → |a⟩ ⊗ |(a+b) % 2^n⟩ ⊗ |0⟩` on the three interleaved stride-3 bands, at every
width `n = J+2`, with the carry band released — `30_MeasAdder.prog`'s `measAdder` obligation,
discharged by Gidney's own parse. -/
theorem g_addMeasured_adds (F : Nat) (c : Ctx) (dim J : Nat)
    (hNc : c.lookupVar "n" = (((J + 2 : Nat) : Nat) : ℂ)) (hdim : 4 * (J + 2) ≤ dim)
    (C : BaseCom dim)
    (hC : (elabAt gGadgets [] 24 [("n", J + 2), ("cb", 3 * (J + 2))]
        (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)).toBaseCom
          [] dim [("n", J + 2), ("cb", 3 * (J + 2))] 0 = some C) :
    specTriple maMeasAdderReq maDefs F c dim C := by
  rw [g_maAdd_lower dim 0 J (3 * (J + 2))] at hC
  cases hC
  exact measAdder_correct F c dim J hNc hdim


/-! ## §5 ★★★★★★ `ncCell` IS `30_MeasAdder.prog`'s OWN CELL COMMAND

⚠⚠ §3's `ncCell` was written out by hand from `mIntRev_lower` / `gidneyMeasFirstRev_lower`'s
right-hand sides, which is how a lane quietly acquires a private copy of a shared definition.  It
did not: the two branches ARE `Corpus/MeasAdder/Proof.lean`'s `maIntRevComAt` and
`maFirstRevComAt`, and this is the `rfl` that says so.

★ **AND THAT IS WHAT UNLOCKS THE MIXTURE LEDGER.**  `MxLC dim base k C F` says a channel `C` acts
as the basis map `F` with a mixture over `k` record slots at `base`, and `Corpus/MeasAdder` proves
it for exactly these two cells (`MxLC_maIntRev`, `MxLC_maFirstRev`) and composes them with
`MxLC_seq'` / `MxLC_revLoop`.  With this identity those entries apply to `gidneyAddNoCarry`'s loop
unchanged — the measured release does not have to be re-analysed. -/

theorem ncCell_eq_maCells (dim off N CB k : Nat) :
    ncCell dim off N CB k
      = if N - 2 - k = 0 then maFirstRevComAt dim off (CB + k)
        else maIntRevComAt dim off (N - 2 - k) (CB + k) := by
  by_cases h : N - 2 - k = 0
  · rw [ncCell, if_pos h, if_pos h]; rfl
  · rw [ncCell, if_neg h, if_neg h]; rfl


/-! ## §6 ★★★★★★★ THE CARRY-FREE TAIL'S MIXTURE LEDGER

`Corpus/MeasAdder/Proof.lean:MxLC_maRev` is the same theorem for the carry-COMPUTING tail.  This is
that proof minus its `MxLC_maLastRev` step, with the record base at `CB` rather than `CB+1` — which
is precisely the difference between the two artifacts' tails (`gidneyMeasReverse` opens with a
`MeasLastRev` on slot `cb`; `gidneyAddNoCarry`'s loop does not).

★ Nothing about the measured release is re-analysed.  `MxLC_revLoop` is already generic over the
cell, and §5's `ncCell_eq_maCells` makes `MxLC_maIntRev` / `MxLC_maFirstRev` apply verbatim. -/

/-- ★ two cell families agreeing below the trip count fold alike.  ⚠ `ncCell` carries its guard, so
    it is not syntactically `maIntRevCom` at any trip; it only AGREES with it for `k < J`, and the
    fold over `List.range J` never looks further. -/
theorem foldl_useq_congr {dim : Nat} (g h : Nat → BaseCom dim) (m : Nat)
    (H : ∀ k, k < m → g k = h k) :
    ∀ acc : BaseCom dim,
      (List.range m).foldl (fun a k => Com.useq a (g k)) acc
        = (List.range m).foldl (fun a k => Com.useq a (h k)) acc := by
  induction m with
  | zero => intro acc; rfl
  | succ p ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_nil,
          ih (fun k hk => H k (by omega)) acc, H p (by omega)]

/-- ★★★★★★★ **THE CARRY-FREE MEASURED TAIL, AS A MIXTURE LEDGER ENTRY.**  `J+1` record slots from
    `CB`, acting on the data as `vMFirst ∘ vRevSeg J J` — the carry-computing tail's map without
    its `vMLast`. -/
theorem MxLC_ncTail (dim J CB : Nat) (hdim : 3 * J + 6 ≤ dim) (hcb : 3 * J + 6 ≤ CB)
    (hcbd : CB + (J + 1) ≤ dim) :
    MxLC dim CB (J + 1)
      ((List.range (J + 1)).foldl
        (fun acc k => Com.useq acc (ncCell dim 0 (J + 2) CB k)) Com.cskip)
      (fun f => vMFirst (vRevSeg J J f)) := by
  obtain ⟨CB', rfl⟩ : ∃ c, CB = c + 1 := ⟨CB - 1, by omega⟩
  -- the interior trips: `ncCell` at `k < J` IS `maIntRevCom`
  have hcell : ∀ k, k < J →
      ncCell dim 0 (J + 2) (CB' + 1) k = maIntRevCom dim (J - k) (CB' + 1 + k) := by
    intro k hk
    rw [ncCell_eq_maCells, if_neg (by omega), maIntRevComAt_zero]
    rw [show J + 2 - 2 - k = J - k from by omega]
  have hloop : MxLC dim (CB' + 1) J
      ((List.range J).foldl
        (fun acc k => Com.useq acc (ncCell dim 0 (J + 2) (CB' + 1) k)) Com.cskip)
      (vRevSeg J J) := by
    rw [foldl_useq_congr _ (fun k => maIntRevCom dim (J - k) (CB' + 1 + k)) J hcell]
    exact MxLC_revLoop (dim := dim) (fun k => maIntRevCom dim (J - k) (CB' + 1 + k)) CB' J
      (by omega)
      (fun k _ => MxLC_maIntRev dim (J - k) (CB' + 1 + k) (by omega) (by omega) (by omega)
        (by omega))
      J (le_refl J)
  -- the last trip: the guard fails, and `ncCell` IS `maFirstRevCom`
  have hfr : MxLC dim (CB' + 1 + J) 1 (ncCell dim 0 (J + 2) (CB' + 1) J) vMFirst := by
    have he : ncCell dim 0 (J + 2) (CB' + 1) J = maFirstRevCom dim (CB' + 1 + J) := by
      rw [ncCell_eq_maCells, if_pos (by omega), maFirstRevComAt_zero]
    rw [he]
    exact MxLC_maFirstRev dim (CB' + 1 + J) (by omega) (by omega) (by omega)
  -- and the fold splits at the last trip
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact MxLC_seq' (dim := dim) CB' (CB' + 1) J 1 (J + 1) _ _ (vRevSeg J J) vMFirst
    (by omega) rfl hloop hfr
    (Frames_vRevSeg CB' J (by omega) J) (Frames_vMFirst CB' (by omega))


/-! ## §V ANTI-VACUITY

⚠ Two circuits that both elaborated to `Circ.skip` — or that were both still UN-INLINED calls —
would satisfy §1 and mean nothing.  At fuel `0` elaboration is the IDENTITY, not a failure
(`elab_fuel_zero`), so the second control is not redundant with the first. -/

theorem gidneyAddMeasured_is_not_trivial :
    elabAt gGadgets [] 20 [] (Circ.call "gidneyAddMeasured" [.lit 4, .lit 30] MapExpr.idM)
      ≠ Circ.skip := by
  intro h; exact Circ.noConfusion h

theorem gidneyAddMeasured_really_inlined :
    elabAt gGadgets [] 20 [] (Circ.call "gidneyAddMeasured" [.lit 4, .lit 30] MapExpr.idM)
      ≠ Circ.call "gidneyAddMeasured" [.lit 4, .lit 30] MapExpr.idM := by
  intro h; exact Circ.noConfusion h

end FormalRV.Audit.Gidney2025.MeasAdderShared
