import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Affine
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Lookup

/-!
# The point addition `iqAffineAdd` on words

The point addition is the chain of `Run/Affine` with these steps, then the phase repair:

* the lookup of `Tx`, `Ty` at the window into the mask register `M` and `u`, `x − Tx`, `M`
  cleared, `y − Ty`, `u` cleared;
* the recorded GCD of `x`, the division of `y` by it, the record undone, the mask `Rp` added to
  `x`, the lookup of `T3` into `M`, `x + T3`, `M` cleared;
* the square-subtract, the mask `Rn` added, the recorded GCD, the multiplication, the record
  undone, the lookup of `Tx`, `Ty` again, `y − Ty`, `x − Tx`, `x` negated, `M` and `u` cleared;
* the repair of the clearings' phases (`Run/PhaseFix`).

The registers: `y` on `[0, nb + 1)`, `x` (`w`) on `[nb + 1, nb + 1 + gM)`, `u` on
`[nb + 1 + gM, nb + 1 + 2·gM)`, six flags, the carries on `[nb + 7 + 2·gM, 2·nb + 9 + 2·gM)`,
`M` on `nb` wires from `2·nb + 9 + 2·gM`, the address of `wWin` wires from `3·nb + 9 + 2·gM`,
the lookups' ancillas from `w0` wires on, the control; the records from `cb`.

* `affSteps`: the steps, the statements given; `affDesc`: the same steps, for the description;
  `affDesc_shape`: their data and conditions do not read the tape.
* `affCx`, `affTab`: the clearings' first record and the tables the repair reads; `AffEnv`,
  `AffParams`: the constants read from the caller and the sizes it runs at;
* `affSteps_cx`: the far record wire after the steps; `affEnt`, `affSteps_par`: the entries the
  cleared registers hold, by far block, and the clearings' parities `par5`; `AffHold`: each cleared
  register holds the control and its entry at the address the data ends with;
* `affineAdd_run`: the point addition on words, by `steps_run_trk` and `phaseFix_run`; under
  `AffHold` the clearings' signs and the repair's are the same (`steps_sign`, `phaseFix_sign`) and
  cancel: the coefficient is `(√2/2)^r` with `r` a function of the tape positions alone.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.Symbolic (tableOf)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-- **The steps of `iqAffineAdd`**, its statements `c1`, …, `c23` given. -/
noncomputable def affSteps (nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq
    vw zw wi tOff : Nat) (sg t : Nat → Nat)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : Circ) :
    List AStep :=
  [.part c1 (lookPart tape (fun a ↦ tableOf ae "Tx" (tOff + 0 + a))
      (fun a ↦ tableOf ae "Ty" (tOff + 0 + a)) wWin nb nb (3 * nb + 9 + 2 * gM)
      (3 * nb + 9 + 2 * gM + w0) (2 * nb + 9 + 2 * gM) (nb + 1 + gM)
      (3 * nb + 9 + 2 * gM + 2 * w0)),
    .part c2 (subAtPart tape nb kap del K (2 * nb + 9 + 2 * gM) (nb + 1)),
    .clear c3 (2 * nb + 9 + 2 * gM) nb,
    .part c4 (subAtPart tape nb kap del K (nb + 1 + gM) 0),
    .clear c5 (nb + 1 + gM) nb,
    .part c6 ((recPart tape nb gPad gTr gM gG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)).inSlot
      bRec),
    .part c7 ((gcdDivPart tape nb kap del tau gFix K gM gG (nb + 1 + gM) (nb + 1)
      (nb + 1 + 2 * gM) (2 * nb + 9 + 2 * gM) 0).inSlot bRpl),
    .part c8 ((unrecPart tape nb gPad gTr gM gG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)).inSlot
      bRec),
    .part c9 (maskPart ae tape 0 wi nb gM kap del K),
    .part c10 (lookPart tape (fun a ↦ tableOf ae "T3" (tOff + 0 + a)) (fun _ ↦ 0) wWin nb 0
      (3 * nb + 9 + 2 * gM) (3 * nb + 9 + 2 * gM + w0) (2 * nb + 9 + 2 * gM) 0
      (3 * nb + 9 + 2 * gM + 2 * w0)),
    .part c11 (addAtPart tape nb kap del K (2 * nb + 9 + 2 * gM) (nb + 1)),
    .clear c12 (2 * nb + 9 + 2 * gM) nb,
    .part c13 ((sqSubPart tape sg t nb kap del K gwid hwid rho 0 (nb + 1 + gM + nb + 2)
      (nb + 1 + gM) (nb + 1) (nb + 1 + gM + nb + 4) (nb + 1 + nb) (2 * nb + 9 + 2 * gM) vw
      zw).inSlot bSq),
    .part c14 (maskPart ae tape 1 wi nb gM kap del K),
    .part c15 ((recPart tape nb gPad gTr gM gG K (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)).inSlot
      bRec),
    .part c16 ((gcdMulPart tape nb kap del tau gFix K gM gG (nb + 1 + gM) (nb + 1)
      (nb + 1 + 2 * gM) (2 * nb + 9 + 2 * gM) 0).inSlot bRpl),
    .part c17 ((unrecPart tape nb gPad gTr gM gG K (nb + 1 + gM) (nb + 1)
      (nb + 1 + 2 * gM)).inSlot bRec),
    .part c18 (lookPart tape (fun a ↦ tableOf ae "Tx" (tOff + 0 + a))
      (fun a ↦ tableOf ae "Ty" (tOff + 0 + a)) wWin nb nb (3 * nb + 9 + 2 * gM)
      (3 * nb + 9 + 2 * gM + w0) (2 * nb + 9 + 2 * gM) (nb + 1 + gM)
      (3 * nb + 9 + 2 * gM + 2 * w0)),
    .part c19 (subAtPart tape nb kap del K (nb + 1 + gM) 0),
    .part c20 (subAtPart tape nb kap del K (2 * nb + 9 + 2 * gM) (nb + 1)),
    .part c21 (negPart tape nb kap tau K (nb + 1)),
    .clear c22 (2 * nb + 9 + 2 * gM) nb,
    .clear c23 (nb + 1 + gM) nb]

/-- The steps of `iqAffineAdd` for its description: the statements do not enter it. -/
noncomputable abbrev affDesc (nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl
    bSq vw zw wi tOff : Nat) (sg t : Nat → Nat) : List AStep :=
  affSteps ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq vw zw
    wi tOff sg t .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip .skip
    .skip .skip .skip .skip .skip .skip .skip .skip .skip

set_option maxHeartbeats 1000000 in
/-- **The steps' shape does not depend on the tape**: neither their data nor their conditions
read it. -/
theorem affDesc_shape (tape' : Nat → Bool) (nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid
    hwid bRec bRpl bSq vw zw wi tOff : Nat) (sg t : Nat → Nat) :
    (affDesc ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq vw zw
      wi tOff sg t).map AStep.shape =
    (affDesc ae tape' nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq vw
      zw wi tOff sg t).map AStep.shape := by
  have hd := gcdDivPart_shape tape tape' nb kap del tau gFix K gM gG (nb + 1 + gM) (nb + 1)
    (nb + 1 + 2 * gM) (2 * nb + 9 + 2 * gM) 0
  have hm := gcdMulPart_shape tape tape' nb kap del tau gFix K gM gG (nb + 1 + gM) (nb + 1)
    (nb + 1 + 2 * gM) (2 * nb + 9 + 2 * gM) 0
  simp only [affSteps, List.map, AStep.shape, Part.inSlot, hd.1, hd.2, hm.1, hm.2]
  rfl

/-- The first record of the clearings' block of `iqAffineAdd`. -/
def affCx (cb nb wWin kap del tau bRec bRpl bSq : Nat) : Nat :=
  cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del - 1) +
    (2 ^ wWin - 1) + (nb + kap + del - 1) + bSq + (nb + kap + del - 1) + bRec + bRpl + bRec +
    (2 ^ wWin - 1) + (nb + 3 * kap + del - 3) + (nb + 3 * kap + del - 3) + (kap + tau - 2)

/-- The clearings' first record lies `affCx 0` records above the record base. -/
theorem affCx_base (cb nb wWin kap del tau bRec bRpl bSq : Nat) :
    affCx cb nb wWin kap del tau bRec bRpl bSq =
      cb + affCx 0 nb wWin kap del tau bRec bRpl bSq := by
  unfold affCx; omega

/-- The table entries the repair reads at the counter `k`: `name[tOff + 2·(2^L − 1 − k) + b]`. -/
noncomputable def affTab (name : String) (tOff L b : Nat) : Nat → Nat :=
  fun k ↦ tableOf ae name (tOff + 2 * (2 ^ L - 1 - k) + b)

/-- **The values of the program's constants** that `iqAffineAdd` reads from its caller. -/
structure AffEnv (env : VarEnv) (nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec
    bRpl bSq : Nat) (sg t : Nat → Nat) : Prop where
  enb : (GExpr.var "nb").eval env ae = nb
  egM : (GExpr.var "gM").eval env ae = gM
  ew0 : (GExpr.var "w0").eval env ae = w0
  ewWin : (GExpr.var "wWin").eval env ae = wWin
  ekap : (GExpr.var "kappa").eval env ae = kap
  edel : (GExpr.var "delta").eval env ae = del
  etau : (GExpr.var "tauz").eval env ae = tau
  erho : (GExpr.var "rho").eval env ae = rho
  ecc : (GExpr.var "cc").eval env ae = K
  egPad : (GExpr.var "gPad").eval env ae = gPad
  egTr : (GExpr.var "gTr").eval env ae = gTr
  egG : (GExpr.var "gG").eval env ae = gG
  egFix : (GExpr.var "gFix").eval env ae = gFix
  egwid : (GExpr.var "gwid").eval env ae = gwid
  ehwid : (GExpr.var "hwid").eval env ae = hwid
  ebRec : (GExpr.var "bRec").eval env ae = bRec
  ebRpl : (GExpr.var "bRpl").eval env ae = bRpl
  ebSq : (GExpr.var "bSq").eval env ae = bSq
  eE0 : (GExpr.var "tcE0").eval env ae = sg 0
  eE1 : (GExpr.var "tcE1").eval env ae = sg 1
  eE2 : (GExpr.var "tcE2").eval env ae = sg 2
  eE3 : (GExpr.var "tcE3").eval env ae = sg 3
  eE4 : (GExpr.var "tcE4").eval env ae = sg 4
  eD0 : (GExpr.var "tcD0").eval env ae = t 0
  eD1 : (GExpr.var "tcD1").eval env ae = t 1
  eD2 : (GExpr.var "tcD2").eval env ae = t 2
  eD3 : (GExpr.var "tcD3").eval env ae = t 3
  eD4 : (GExpr.var "tcD4").eval env ae = t 4

/-- **The sizes `iqAffineAdd` runs at**: its gadgets' conditions, the slots of records at least
as wide as the gadgets use, and the record region. -/
structure AffParams (nb gM w0 wWin kap del tau rho K gPad gTr gG gwid hwid bRec bRpl bSq bAff vw
    zw : Nat) (t : Nat → Nat) : Prop where
  kap2 : 2 ≤ kap
  kapn : 2 * kap + 1 ≤ nb
  del2 : 2 ≤ del
  deln : del ≤ nb
  tau3 : 3 ≤ tau
  taun : tau + 1 ≤ nb
  w2 : 2 ≤ wWin
  ww : wWin ≤ w0
  tr2 : 2 ≤ gTr
  trn : gTr ≤ nb + 2
  gG2 : 2 ≤ gG
  hj : ∀ j < gG, 1000 * (3 * j + 2) / 1413 ≤ nb + gPad
  hjM : ∀ j < gG, (5 * j + 4) / 2 < gM
  hP : ∀ j, nb - tau ≤ j → j < nb → (2 ^ nb - K).testBit j = (2 ^ nb - K).testBit 0
  sqn : nb / 2 + nb / 2 = nb
  sqh : 2 ≤ nb / 2
  sqkh : kap ≤ nb / 2
  sqdh : del ≤ nb / 2
  sqtn : ∀ k < 5, t k + (nb + 2 - nb / 2 + rho) ≤ nb
  sqkw : ∀ k < 5, kap ≤ nb - t k
  sqdw : ∀ k < 5, del ≤ nb - t k
  sqth : ∀ k < 5, t k ≤ hwid
  sqhw : 2 ≤ hwid
  sqdg : ∀ k < 5, hwid + t k ≤ gwid
  sqgw : ∀ k < 5, 2 ≤ gwid - t k
  sqgr : gwid + rho ≤ nb
  vwEq : vw = nb + 2
  zwk : kap ≤ zw
  zwr : rho ≤ zw
  zwg : gwid ≤ zw
  zwFit : nb + 4 + zw ≤ gM
  gwFit : nb + gwid ≤ gM
  hwFit : hwid ≤ nb
  bRecW : nb + 1 + gG * (3 * (nb + 2 + gTr)) ≤ bRec
  bRplW : (3 * gG - 1) * (nb + 2 * kap + del + tau - 2) ≤ bRpl
  bSqW : squareSubK nb kap del gwid hwid rho ≤ bSq
  bAffW : affCx 0 nb wWin kap del tau bRec bRpl bSq + 5 * nb + 2 ^ (wWin - 1) * (wWin - 1) +
    (wWin - 1) ≤ bAff

/-- The far record wire after the steps of `iqAffineAdd`: five clearings of `nb` records. -/
theorem affSteps_cx (nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq vw
    zw wi tOff : Nat) (sg t : Nat → Nat)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : Circ)
    (cx : Nat) :
    stepsCx (affSteps ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl
      bSq vw zw wi tOff sg t c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20
      c21 c22 c23) cx = cx + 5 * nb := by
  simp only [affSteps, stepsCx]
  omega

/-- The entries the registers `iqAffineAdd` clears hold, by far block: `Tx`, `Ty`, `T3`, `Tx`,
`Ty`. -/
def affEnt (cx nb tx ty t3 u : Nat) : Nat :=
  if u = cx then tx else if u = cx + nb then ty else if u = cx + nb + nb then t3
  else if u = cx + nb + nb + nb then tx else ty

/-- **The clearings' parities of `iqAffineAdd`** are the five parities `par5`. -/
theorem affSteps_par (nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq
    vw zw wi tOff : Nat) (sg t : Nat → Nat)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : Circ)
    (R : Word) (c : Bool) (cx tx ty t3 : Nat) (hn : 1 ≤ nb) :
    stepsPar R c (affEnt cx nb tx ty t3) (affSteps ae tape nb gM w0 wWin kap del tau rho K gPad
      gTr gG gFix gwid hwid bRec bRpl bSq vw zw wi tOff sg t c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
      c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23) cx = (c && par5 R cx nb tx ty t3) := by
  have e1 : affEnt cx nb tx ty t3 (cx + nb) = ty := by
    simp only [affEnt, ite_eq_right (show cx + nb ≠ cx by omega), ite_eq_left]
  have e2 : affEnt cx nb tx ty t3 (cx + 2 * nb) = t3 := by
    simp only [affEnt, ite_eq_right (show cx + 2 * nb ≠ cx by omega),
      ite_eq_right (show cx + 2 * nb ≠ cx + nb by omega),
      ite_eq_left (show cx + 2 * nb = cx + nb + nb by omega)]
  have e3 : affEnt cx nb tx ty t3 (cx + 3 * nb) = tx := by
    simp only [affEnt, ite_eq_right (show cx + 3 * nb ≠ cx by omega),
      ite_eq_right (show cx + 3 * nb ≠ cx + nb by omega),
      ite_eq_right (show cx + 3 * nb ≠ cx + nb + nb by omega),
      ite_eq_left (show cx + 3 * nb = cx + nb + nb + nb by omega)]
  have e4 : affEnt cx nb tx ty t3 (cx + 4 * nb) = ty := by
    simp only [affEnt, ite_eq_right (show cx + 4 * nb ≠ cx by omega),
      ite_eq_right (show cx + 4 * nb ≠ cx + nb by omega),
      ite_eq_right (show cx + 4 * nb ≠ cx + nb + nb by omega),
      ite_eq_right (show cx + 4 * nb ≠ cx + nb + nb + nb by omega)]
  simp only [affSteps, stepsPar, e1, par5, show cx + nb + nb = cx + 2 * nb by omega,
    show cx + 2 * nb + nb = cx + 3 * nb by omega, show cx + 3 * nb + nb = cx + 4 * nb by omega]
  rw [e2, e3, e4]
  simp only [affEnt, ite_eq_left]
  cases c <;> simp

/-- **The registers `iqAffineAdd` clears hold their entries**: before each clearing, the cleared
register holds the control and its table's entry at the address the data ends with. -/
def AffHold (nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq vw zw wi
    tOff cb : Nat) (sg t : Nat → Nat) (T : Word) : Prop :=
  let S := affDesc ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq
    vw zw wi tOff sg t
  let a := regVal (3 * nb + 9 + 2 * gM) wWin (stepsT S T)
  stepsHold (stepsT S T (3 * nb + 9 + 2 * gM + 2 * w0))
    (affEnt (affCx cb nb wWin kap del tau bRec bRpl bSq) nb (tableOf ae "Tx" (tOff + a))
      (tableOf ae "Ty" (tOff + a)) (tableOf ae "T3" (tOff + a))) S
    (affCx cb nb wWin kap del tau bRec bRpl bSq) T

set_option maxHeartbeats 16000000 in
/-- **`iqAffineAdd` on words**: from a word whose carries and records are clear, whose data meets
the parts' conditions, leaves the lookups' ancillas clear and holds the entries where it is
cleared (`AffHold`), the chain of its steps, then the phase repair (`phaseFix_run`) from the word
the chain leaves: their description, their releases with no sign (the repair's sign is the
clearings'), and the records. -/
theorem affineAdd_run (dd : Nat) (env : VarEnv) (args : List GExpr)
    (wi tOff cb qb nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq bAff
      vw zw : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [wi, tOff, cb])
    (hE : AffEnv ae env nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq
      sg t)
    (hA : AffParams nb gM w0 wWin kap del tau rho K gPad gTr gG gwid hwid bRec bRpl bSq bAff vw
      zw t)
    (hdd : wWin + 12 ≤ dd) (hqQ : 3 * nb + 10 + 2 * gM + 2 * w0 ≤ qb) (hqb : qb ≤ cb)
    (hdim : cb + bAff ≤ dim)
    (st : WState) (hst : st.pend = none)
    (hC : ∀ i < nb + 2, st.word (nb + 7 + 2 * gM + i) = false)
    (hR : ∀ u, cb ≤ u → u < dim → st.word u = false)
    (hP : stepsP (affDesc ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec
      bRpl bSq vw zw wi tOff sg t) st.word)
    (hN : ∀ i < wWin - 1, stepsT (affDesc ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix
      gwid hwid bRec bRpl bSq vw zw wi tOff sg t) st.word (3 * nb + 9 + 2 * gM + w0 + i) = false)
    (hH : AffHold ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl bSq
      vw zw wi tOff cb sg t st.word) :
    let S := affDesc ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec bRpl
      bSq vw zw wi tOff sg t
    let CX := affCx cb nb wWin kap del tau bRec bRpl bSq
    let W23 := stepsW tape S st.pos cb CX st.word
    let P23 := st.pos + stepsN S st.pos cb
    let L := wWin - 1
    let PCN := pfCn L nb (affTab ae "Tx" tOff L 0) (affTab ae "Ty" tOff L 0)
      (affTab ae "T3" tOff L 0) (affTab ae "Tx" tOff L 1) (affTab ae "Ty" tOff L 1)
      (affTab ae "T3" tOff L 1)
    (exec iqGadgets ae dim true tape (dd + 2) (.call "iqAffineAdd" args MapExpr.idM) env
        (fun w ↦ w) st).Is st
      (stepsL tape S st.pos cb ∧
        ((∀ k < 2 ^ L, pfLive tape L CX nb W23 (affTab ae "Tx" tOff L 0) (affTab ae "Ty" tOff L 0)
            (affTab ae "T3" tOff L 0) (affTab ae "Tx" tOff L 1) (affTab ae "Ty" tOff L 1)
            (affTab ae "T3" tOff L 1) k (P23 + relSum PCN k)) ∧
          relLive tape (P23 + relSum PCN (2 ^ L)) L))
      ((Real.sqrt 2 / 2 : ℂ) ^ stepsR S st.pos cb *
        (Real.sqrt 2 / 2 : ℂ) ^ (relSum (fun k ↦ pfT k L) (2 ^ L) + L))
      (seg (CX + 5 * nb + 2 ^ L * L) L (relOut tape (P23 + relSum PCN (2 ^ L)))
        (seg (3 * nb + 9 + 2 * gM + w0) L (fun _ ↦ false)
          (pfRecs tape (CX + 5 * nb) L P23 PCN (2 ^ L) W23)))
      (stepsN S st.pos cb + (relSum PCN (2 ^ L) + 2 * L)) ∧
      PartsOk qb (dim - qb) S cb CX ∧
      ∀ u, CX ≤ u → u < CX + 5 * nb → W23 u = stepsO tape S st.pos cb CX u := by
  intro S CX W23 P23 L PCN
  have hQ : 3 * nb + 10 + 2 * gM + 2 * w0 ≤ cb := by omega
  have hCX : CX = cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec +
      (nb + kap + del - 1) + (2 ^ wWin - 1) + (nb + kap + del - 1) + bSq + (nb + kap + del - 1) +
      bRec + bRpl + bRec + (2 ^ wWin - 1) + (nb + 3 * kap + del - 3) + (nb + 3 * kap + del - 3) +
      (kap + tau - 2) := rfl
  have hAff := hA.bAffW
  unfold affCx at hAff
  have hp1 : 1 ≤ 2 ^ wWin := Nat.one_le_two_pow
  have hk2 := hA.kap2
  have hd2 := hA.del2
  have ht3 := hA.tau3
  have hw2 := hA.w2
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = 2 ^ wWin - 1 := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B3, B3 = nb + 3 * kap + del - 3 := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = nb + kap + del - 1 := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = kap + tau - 2 := ⟨_, rfl⟩
  obtain ⟨PL, hPL⟩ : ∃ PL, PL = 2 ^ (wWin - 1) * (wWin - 1) := ⟨_, rfl⟩
  rw [← hA1, ← hB3, ← hC1, ← hD2] at hCX
  rw [← hA1, ← hB3, ← hC1, ← hD2, ← hPL] at hAff
  have hA1' : A1 + 1 = 2 ^ wWin := by omega
  have hB3' : B3 + 3 = nb + 3 * kap + del := by omega
  have hC1' : C1 + 1 = nb + kap + del := by omega
  have hD2' : D2 + 2 = kap + tau := by omega
  clear hA1 hB3 hC1 hD2
  obtain ⟨kap2, kapn, del2, deln, tau3, taun, w2, ww, tr2, trn, gG2, hj, hjM, hPK, sqn, sqh, sqkh,
    sqdh, sqtn, sqkw, sqdw, sqth, sqhw, sqdg, sqgw, sqgr, vwEq, zwk, zwr, zwg, zwFit, gwFit, hwFit,
    bRecW, bRplW, bSqW, -⟩ := hA
  have lay1 : LookLay (3 * nb + 10 + 2 * gM + 2 * w0) dim wWin nb nb (3 * nb + 9 + 2 * gM) (3 * nb +
      9 + 2 * gM + w0) (2 * nb + 9 + 2 * gM) (nb + 1 + gM) (3 * nb + 9 + 2 * gM + 2 * w0)
      (cb) := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have lay10 : LookLay (3 * nb + 10 + 2 * gM + 2 * w0) dim wWin nb 0 (3 * nb + 9 + 2 * gM) (3 * nb +
      9 + 2 * gM + w0) (2 * nb + 9 + 2 * gM) 0 (3 * nb + 9 + 2 * gM + 2 * w0)
      (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del -
          1)) := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have lay18 : LookLay (3 * nb + 10 + 2 * gM + 2 * w0) dim wWin nb nb (3 * nb + 9 + 2 * gM) (3 * nb
      + 9 + 2 * gM + w0) (2 * nb + 9 + 2 * gM) (nb + 1 + gM) (3 * nb + 9 + 2 * gM + 2 * w0)
      (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del -
          1) + (2 ^ wWin - 1) + (nb + kap + del - 1) + bSq + (nb + kap + del - 1) + bRec + bRpl +
          bRec) := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have mlay2 : ModLay nb (nb + 3 * kap + del - 3) (2 * nb + 9 + 2 * gM) (nb + 1) (nb + 7 + 2 * gM)
      (cb + (2 ^ wWin - 1)) dim := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have mlay4 : ModLay nb (nb + 3 * kap + del - 3) (nb + 1 + gM) 0 (nb + 7 + 2 * gM) (cb + (2 ^ wWin
      - 1) + (nb + 3 * kap + del - 3)) dim := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have mlay9 : ModLay nb (nb + kap + del - 1) (2 * nb + 9 + 2 * gM) (nb + 1) (nb + 7 + 2 * gM) (cb +
      (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec) dim := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have mlay11 : ModLay nb (nb + kap + del - 1) (2 * nb + 9 + 2 * gM) (nb + 1) (nb + 7 + 2 * gM) (cb
      + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del - 1) +
      (2 ^ wWin - 1)) dim := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have mlay14 : ModLay nb (nb + kap + del - 1) (2 * nb + 9 + 2 * gM) (nb + 1) (nb + 7 + 2 * gM) (cb
      + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del - 1) +
      (2 ^ wWin - 1) + (nb + kap + del - 1) + bSq) dim := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have mlay19 : ModLay nb (nb + 3 * kap + del - 3) (nb + 1 + gM) 0 (nb + 7 + 2 * gM) (cb + (2 ^ wWin
      - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del - 1) + (2 ^ wWin -
      1) + (nb + kap + del - 1) + bSq + (nb + kap + del - 1) + bRec + bRpl + bRec + (2 ^ wWin - 1))
      dim := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have mlay20 : ModLay nb (nb + 3 * kap + del - 3) (2 * nb + 9 + 2 * gM) (nb + 1) (nb + 7 + 2 * gM)
      (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del -
      1) + (2 ^ wWin - 1) + (nb + kap + del - 1) + bSq + (nb + kap + del - 1) + bRec + bRpl + bRec +
      (2 ^ wWin - 1) + (nb + 3 * kap + del - 3)) dim := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have gglay : GGLay gM (nb + 2) (dim - qb) (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM)
      (nb + 7 + 2 * gM) qb dim := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    constructor <;> omega
  have gdlay : GDLay nb gM (dim - qb) (nb + 1 + gM) (nb + 1) (nb + 1 + 2 * gM) (2 * nb + 9 + 2 * gM)
      0 (nb + 7 + 2 * gM) qb dim := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor <;> omega
    all_goals omega
  have sslay : SSLay nb vw (nb + 2) zw gwid hwid (squareSubK nb kap del gwid hwid rho) 0
      ((nb + 1 + gM) + nb + 2) (nb + 1 + gM) (nb + 1) (nb + 7 + 2 * gM) ((nb + 1 + gM) + nb + 4)
          ((nb + 1) + nb) (2 * nb + 9 + 2 * gM) (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3)
          + bRec + bRpl + bRec + (nb + kap + del - 1) + (2 ^ wWin - 1) + (nb + kap + del - 1)) dim
          := by
    clear * - hQ hqQ hqb hdim hAff hCX hA1' hB3' hC1' hD2' ww zwFit vwEq zwk zwr zwg gwFit hwFit
        bSqW
    constructor <;> omega
  have hX0' : cb ≤ CX := by clear * - hCX; omega
  have hX0 : qb ≤ CX := by clear * - hX0' hqb; omega
  have hX5 : CX + 5 * nb ≤ qb + (dim - qb) := by clear * - hCX hAff hdim hqb; omega

  obtain ⟨enb, egM, ew0, ewWin, ekap, edel, etau, erho, ecc, egPad, egTr, egG, egFix, egwid, ehwid,
    ebRec, ebRpl, ebSq, eE0, eE1, eE2, eE3, eE4, eD0, eD1, eD2, eD3, eD4⟩ := hE
  simp [nexpr_eval] at enb egM ew0 ewWin ekap edel etau erho ecc egPad egTr egG egFix egwid
  simp [nexpr_eval] at ehwid ebRec ebRpl ebSq eE0 eE1 eE2 eE3 eE4 eD0 eD1 eD2 eD3 eD4
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqAffineAdd" = some d0 := ⟨_, rfl⟩
  rw [exec_call_id iqGadgets ae dim true tape (dd + 1) env (fun w ↦ w) st hd0 (by decide) args]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  show (exec iqGadgets ae dim true tape (dd + 1)
    (stepsCirc (affSteps ae tape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec
      bRpl bSq vw zw wi tOff sg t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (.seq _ _))
    _ (fun w ↦ w) st).Is st _ _ _ _ ∧ _ ∧ _
  have key : ∀ (B : Bool) (x y : ℂ), x * y = x * sgn B * (y * sgn B) := fun B x y ↦ by
    rw [show x * sgn B * (y * sgn B) = x * y * (sgn B * sgn B) by ring, sgn_sq, mul_one]
  rw [key (stepsB tape S st.pos cb st.word) ((Real.sqrt 2 / 2 : ℂ) ^ stepsR S st.pos cb)]
  refine ⟨steps_run_trk ae dim tape iqGadgets dd _ (cB := nb + 7 + 2 * gM) (cw := nb + 2)
    (cb := qb) (tot := dim - qb) (hi := CX) hX0 _ st.pos cb CX st st.word ?ok
    hst rfl ?trk (Nat.le_refl _) ?far hP ?cont,
    steps_parts ae dim tape iqGadgets dd _ _ cb CX ?ok (by clear * - hX5; omega) hX0
      (Nat.le_refl _),
    fun u h1 h2 ↦ steps_far ae dim tape iqGadgets dd _ (cB := nb + 7 + 2 * gM) (cw := nb + 2)
      (cb := qb) (tot := dim - qb) (hi := CX) hX0 _ st.pos cb CX st.word st.word ?ok ?trk
      (Nat.le_refl _) u h1 (by rw [affSteps_cx]; exact h2)⟩
  · simp only [affSteps, StepsOk]
    refine ⟨?r1, ?w1, ?r2, ?w2, ?k3, ?b3, ?d3, ?x3, ?r4, ?w4, ?k5, ?b5, ?d5, ?x5, ?r6, ?w6, ?r7,
        ?w7,
      ?r8, ?w8, ?r9, ?w9, ?r10, ?w10, ?r11, ?w11, ?k12, ?b12, ?d12, ?x12, ?r13, ?w13, ?r14, ?w14,
      ?r15, ?w15, ?r16, ?w16, ?r17, ?w17, ?r18, ?w18, ?r19, ?w19, ?r20, ?w20, ?r21, ?w21, ?k22,
          ?b22,
      ?d22, ?x22, ?k23, ?b23, ?d23, ?x23, trivial⟩
    case r1 =>
      rw [show dd + 1 = (dd - wWin - 1) + wWin + 2 by omega]
      refine (qrom2_runs ae dim tape (3 * nb + 10 + 2 * gM + 2 * w0) wWin (dd - wWin - 1) _ _ _ _ nb
          (3 * nb + 9 + 2 * gM) (3 * nb + 9 + 2 * gM + w0) (2 * nb + 9 + 2 * gM) (nb + 1 + gM) (3 *
          nb + 9 + 2 * gM + 2 * w0) 0
        tOff (cb) (nb + 7 + 2 * gM) (nb + 2) qb (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) lay1 hqQ
        (Or.inr (by omega)) (Or.inl (by omega))).at ?_
      · simp [nexpr_eval, enb, egM, ew0, ewWin]
      · clear * - hQ
        simp only
    case r2 =>
      rw [show dd + 1 = (dd - 6) + 7 by omega]
      refine (subAt_runs ae dim tape (dd - 6) _ _ _ _ nb kap del K (cb + (2 ^ wWin - 1)) (2 * nb + 9
          + 2 * gM) (nb + 1) (nb + 7 + 2 * gM) (nb + 2) qb
        (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) kap2 kapn del2 deln mlay2 (by omega) (Or.inl (by
            omega))
        (Or.inl (by omega)) (Or.inl (by omega))).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, ecc]
      · clear * - hQ
        simp only [lookPart]
    case k3 =>
      intro lo t' T ht hT hfar
      rw [show dd + 1 = (dd - 1) + 2 by omega]
      refine xClear_trk ae dim tape (dd - 1) _ _ _ _ nb (2 * nb + 9 + 2 * gM) _ ?_ (fun u ↦
          idxVar_eval ae u _)
        (by omega) (by clear * - hX0; omega) (by clear * - hX5; omega) (by omega) t' ht T hT hfar
      simp [nexpr_eval, enb, egM, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq, CX, affCx]
      try omega
    case r4 =>
      rw [show dd + 1 = (dd - 6) + 7 by omega]
      refine (subAt_runs ae dim tape (dd - 6) _ _ _ _ nb kap del K (cb + (2 ^ wWin - 1) + (nb + 3 *
          kap + del - 3)) (nb + 1 + gM) 0 (nb + 7 + 2 * gM) (nb + 2) qb
        (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) kap2 kapn del2 deln mlay4 (by omega) (Or.inl (by
            omega))
        (Or.inl (by omega)) (Or.inl (by omega))).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, ecc]
      · clear * - hQ
        simp only [lookPart, subAtPart]
    case k5 =>
      intro lo t' T ht hT hfar
      rw [show dd + 1 = (dd - 1) + 2 by omega]
      refine xClear_trk ae dim tape (dd - 1) _ _ _ _ nb (nb + 1 + gM) _ ?_ (fun u ↦ idxVar_eval ae u
          _)
        (by omega) (by clear * - hX0; omega) (by clear * - hX5; omega) (by omega) t' ht T hT hfar
      simp [nexpr_eval, enb, egM, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq, CX, affCx]
      try omega
    case r6 =>
      rw [show dd + 1 = (dd - 7) + 8 by omega]
      refine ((gcdRecord_runs ae dim tape (dd - 7) _ _ _ _ nb gPad gTr gM gG K (nb + 1 + gM) (nb +
          1) (nb + 1 + 2 * gM) (nb + 7 + 2 * gM)
        (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3)) (nb + 2) qb (dim - qb) ?_ (fun u ↦
            idxVar_eval ae u _) tr2 trn hj (by omega) hjM (by omega)
        (by omega) gglay).inSlot bRecW).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, ecc, egPad, egTr, egG]
      · clear * - hQ
        simp only [lookPart, subAtPart]
        omega
    case r7 =>
      rw [show dd + 1 = (dd - 9) + 10 by omega]
      refine ((gcdDiv_runsW ae dim tape (dd - 9) _ _ _ _ nb kap del tau gFix K gM gG (nb + 1 + gM)
          (nb + 1) (nb + 1 + 2 * gM) (2 * nb + 9 + 2 * gM) 0
        (nb + 7 + 2 * gM) (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec) (nb + 2) (dim
            - qb)
            qb ?_ (fun u ↦ idxVar_eval ae u _) kap2 kapn del2 deln (by omega)
        (by omega) (by omega) hjM gdlay hPK (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by
            omega))
        (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))).inSlot
        (by rw [gcdDivPart_w tape _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]; exact bRplW)).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, etau, ecc, egG, egFix, ebRec]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, Part.inSlot]
        omega
    case r8 =>
      rw [show dd + 1 = (dd - 7) + 8 by omega]
      refine ((gcdUnrecord_runs ae dim tape (dd - 7) _ _ _ _ nb gPad gTr gM gG K (nb + 1 + gM) (nb +
          1) (nb + 1 + 2 * gM) (nb + 7 + 2 * gM)
        (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl) (nb + 2) qb (dim - qb) ?_
            (fun
            u ↦ idxVar_eval ae u _) tr2 trn (by omega) hj (by omega) hjM
        (by omega) (by omega) gglay).inSlot (by clear * - bRecW; simp only [unrecPart]; omega)).at
            ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, ecc, egPad, egTr, egG, ebRec, ebRpl]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, Part.inSlot]
        omega
    case r9 =>
      rw [show dd + 1 = (dd - 8) + 9 by omega]
      refine (addMask_runs ae dim tape (dd - 8) _ _ _ _ 0 wi (cb + (2 ^ wWin - 1) + 2 * (nb + 3 *
          kap + del - 3) + bRec + bRpl + bRec) nb gM kap del K (nb + 7 + 2 * gM) (nb + 2) qb
        (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) (by simp [nexpr_eval, enb]) (by simp [nexpr_eval,
            egM])
        (by simp [nexpr_eval, ekap]) (by simp [nexpr_eval, edel]) (by simp [nexpr_eval, ecc]) kap2
        kapn del2 deln rfl mlay9 (by omega) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega))).at ?_
      · simp [nexpr_eval, enb, ewWin, ekap, edel, ebRec, ebRpl]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, Part.inSlot]
        omega
    case r10 =>
      rw [show dd + 1 = (dd - wWin - 1) + wWin + 2 by omega]
      refine (qrom1_runs ae dim tape (3 * nb + 10 + 2 * gM + 2 * w0) wWin (dd - wWin - 1) _ _ _ _ nb
          (3 * nb + 9 + 2 * gM) (3 * nb + 9 + 2 * gM + w0) (2 * nb + 9 + 2 * gM) (3 * nb + 9 + 2 *
          gM + 2 * w0) 0 tOff
        (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del -
            1)) (nb + 7 + 2 * gM) (nb + 2) qb (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) lay10 hqQ
        (Or.inr (by omega))).at ?_
      · simp [nexpr_eval, enb, egM, ew0, ewWin, ekap, edel, ebRec, ebRpl]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, Part.inSlot]
        omega
    case r11 =>
      rw [show dd + 1 = (dd - 6) + 7 by omega]
      refine (modAddAt_runs ae dim tape (dd - 6) _ _ _ _ nb kap del K (cb + (2 ^ wWin - 1) + 2 * (nb
          + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del - 1) + (2 ^ wWin - 1)) (2 * nb
          + 9 + 2 * gM) (nb + 1) (nb + 7 + 2 * gM) (nb + 2) qb
        (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) kap2 kapn del2 deln mlay11 (by omega) (Or.inl (by
            omega))
        (Or.inl (by omega)) (Or.inl (by omega))).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, ecc, ebRec, ebRpl]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, Part.inSlot]
        omega
    case k12 =>
      intro lo t' T ht hT hfar
      rw [show dd + 1 = (dd - 1) + 2 by omega]
      refine xClear_trk ae dim tape (dd - 1) _ _ _ _ nb (2 * nb + 9 + 2 * gM) _ ?_ (fun u ↦
          idxVar_eval ae u _)
        (by omega) (by clear * - hX0; omega) (by clear * - hX5; omega) (by omega) t' ht T hT hfar
      simp [nexpr_eval, enb, egM, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq, CX, affCx]
      try omega
    case r13 =>
      rw [show dd + 1 = (dd - 10) + 11 by omega]
      refine ((squareSub_runs ae dim tape (dd - 10) _ _ _ _ nb kap del rho K gwid hwid 0
        ((nb + 1 + gM) + nb + 2) (nb + 1 + gM) (nb + 1) (nb + 7 + 2 * gM) ((nb + 1 + gM) + nb + 4)
            ((nb + 1) + nb) (2 * nb + 9 + 2 * gM) (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del -
            3) + bRec + bRpl + bRec + (nb + kap + del - 1) + (2 ^ wWin - 1) + (nb + kap + del - 1))
            vw (nb + 2) zw qb (dim - qb) sg t ?_
        (fun u ↦ idxVar_eval ae u _) (by simp [nexpr_eval, eE0]) (by simp [nexpr_eval, eE1])
        (by simp [nexpr_eval, eE2]) (by simp [nexpr_eval, eE3]) (by simp [nexpr_eval, eE4])
        (by simp [nexpr_eval, eD0]) (by simp [nexpr_eval, eD1]) (by simp [nexpr_eval, eD2])
        (by simp [nexpr_eval, eD3]) (by simp [nexpr_eval, eD4]) sqn sqh kap2 sqkh del2 sqdh sqtn
            sqkw
        sqdw sqth sqhw sqdg sqgw sqgr (by omega) (by omega) zwk zwr zwg sslay (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))).inSlot bSqW).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, erho, ecc, egwid, ehwid, ebRec, ebRpl]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, addAtPart, Part.inSlot]
        omega
    case r14 =>
      rw [show dd + 1 = (dd - 8) + 9 by omega]
      refine (addMask_runs ae dim tape (dd - 8) _ _ _ _ 1 wi (cb + (2 ^ wWin - 1) + 2 * (nb + 3 *
          kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del - 1) + (2 ^ wWin - 1) + (nb + kap +
          del - 1) + bSq) nb gM kap del K (nb + 7 + 2 * gM) (nb + 2) qb
        (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) (by simp [nexpr_eval, enb]) (by simp [nexpr_eval,
            egM])
        (by simp [nexpr_eval, ekap]) (by simp [nexpr_eval, edel]) (by simp [nexpr_eval, ecc]) kap2
        kapn del2 deln rfl mlay14 (by omega) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega))).at ?_
      · simp [nexpr_eval, enb, ewWin, ekap, edel, ebRec, ebRpl, ebSq]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, addAtPart, sqSubPart,
            Part.inSlot]
        omega
    case r15 =>
      rw [show dd + 1 = (dd - 7) + 8 by omega]
      refine ((gcdRecord_runs ae dim tape (dd - 7) _ _ _ _ nb gPad gTr gM gG K (nb + 1 + gM) (nb +
          1) (nb + 1 + 2 * gM) (nb + 7 + 2 * gM)
        (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del -
            1) + (2 ^ wWin - 1) + (nb + kap + del - 1) + bSq + (nb + kap + del - 1)) (nb + 2) qb
            (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) tr2 trn hj (by omega) hjM (by omega)
        (by omega) gglay).inSlot bRecW).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, ecc, egPad, egTr, egG, ebRec, ebRpl, ebSq]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, addAtPart, sqSubPart,
            Part.inSlot]
        omega
    case r16 =>
      rw [show dd + 1 = (dd - 8) + 9 by omega]
      refine ((gcdMul_runsW ae dim tape (dd - 8) _ _ _ _ nb kap del tau gFix K gM gG (nb + 1 + gM)
          (nb + 1) (nb + 1 + 2 * gM) (2 * nb + 9 + 2 * gM) 0
        (nb + 7 + 2 * gM) (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec +
            (nb + kap + del - 1) + (2 ^ wWin - 1) + (nb + kap + del - 1) + bSq + (nb + kap + del -
            1) + bRec) (nb + 2) (dim - qb) qb ?_ (fun u ↦ idxVar_eval ae u _) kap2 kapn del2 deln
                (by
            omega)
        (by omega) gG2 hjM gdlay hPK (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))).inSlot
        (by rw [gcdMulPart_w tape _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]; exact bRplW)).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, etau, ecc, egG, egFix, ebRec, ebRpl, ebSq]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, addAtPart, sqSubPart,
            Part.inSlot]
        omega
    case r17 =>
      rw [show dd + 1 = (dd - 7) + 8 by omega]
      refine ((gcdUnrecord_runs ae dim tape (dd - 7) _ _ _ _ nb gPad gTr gM gG K (nb + 1 + gM) (nb +
          1) (nb + 1 + 2 * gM) (nb + 7 + 2 * gM)
        (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del -
            1) + (2 ^ wWin - 1) + (nb + kap + del - 1) + bSq + (nb + kap + del - 1) + bRec + bRpl)
            (nb + 2) qb (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) tr2 trn (by omega) hj (by omega)
                hjM
        (by omega) (by omega) gglay).inSlot (by clear * - bRecW; simp only [unrecPart]; omega)).at
            ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, ecc, egPad, egTr, egG, ebRec, ebRpl, ebSq]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, addAtPart, sqSubPart,
            Part.inSlot]
        omega
    case r18 =>
      rw [show dd + 1 = (dd - wWin - 1) + wWin + 2 by omega]
      refine (qrom2_runs ae dim tape (3 * nb + 10 + 2 * gM + 2 * w0) wWin (dd - wWin - 1) _ _ _ _ nb
          (3 * nb + 9 + 2 * gM) (3 * nb + 9 + 2 * gM + w0) (2 * nb + 9 + 2 * gM) (nb + 1 + gM) (3 *
          nb + 9 + 2 * gM + 2 * w0) 0
        tOff (cb + (2 ^ wWin - 1) + 2 * (nb + 3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap +
            del - 1) + (2 ^ wWin - 1) + (nb + kap + del - 1) + bSq + (nb + kap + del - 1) + bRec +
            bRpl + bRec) (nb + 7 + 2 * gM) (nb + 2) qb (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _)
                lay18 hqQ
        (Or.inr (by omega)) (Or.inl (by omega))).at ?_
      · simp [nexpr_eval, enb, egM, ew0, ewWin, ekap, edel, ebRec, ebRpl, ebSq]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, addAtPart, sqSubPart,
            Part.inSlot]
        omega
    case r19 =>
      rw [show dd + 1 = (dd - 6) + 7 by omega]
      refine (subAt_runs ae dim tape (dd - 6) _ _ _ _ nb kap del K (cb + (2 ^ wWin - 1) + 2 * (nb +
          3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del - 1) + (2 ^ wWin - 1) + (nb +
          kap + del - 1) + bSq + (nb + kap + del - 1) + bRec + bRpl + bRec + (2 ^ wWin - 1)) (nb + 1
          + gM) 0 (nb + 7 + 2 * gM) (nb + 2) qb
        (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) kap2 kapn del2 deln mlay19 (by omega) (Or.inl (by
            omega))
        (Or.inl (by omega)) (Or.inl (by omega))).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, ecc, ebRec, ebRpl, ebSq]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, addAtPart, sqSubPart,
            Part.inSlot]
        omega
    case r20 =>
      rw [show dd + 1 = (dd - 6) + 7 by omega]
      refine (subAt_runs ae dim tape (dd - 6) _ _ _ _ nb kap del K (cb + (2 ^ wWin - 1) + 2 * (nb +
          3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del - 1) + (2 ^ wWin - 1) + (nb +
          kap + del - 1) + bSq + (nb + kap + del - 1) + bRec + bRpl + bRec + (2 ^ wWin - 1) + (nb +
          3 * kap + del - 3)) (2 * nb + 9 + 2 * gM) (nb + 1) (nb + 7 + 2 * gM) (nb + 2) qb
        (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) kap2 kapn del2 deln mlay20 (by omega) (Or.inl (by
            omega))
        (Or.inl (by omega)) (Or.inl (by omega))).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, ecc, ebRec, ebRpl, ebSq]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, addAtPart, sqSubPart,
            Part.inSlot]
        omega
    case r21 =>
      rw [show dd + 1 = (dd - 5) + 6 by omega]
      refine (negAt_runs ae dim tape (dd - 5) _ _ _ _ nb kap tau K (cb + (2 ^ wWin - 1) + 2 * (nb +
          3 * kap + del - 3) + bRec + bRpl + bRec + (nb + kap + del - 1) + (2 ^ wWin - 1) + (nb +
          kap + del - 1) + bSq + (nb + kap + del - 1) + bRec + bRpl + bRec + (2 ^ wWin - 1) + (nb +
          3 * kap + del - 3) + (nb + 3 * kap + del - 3)) (2 * nb + 9 + 2 * gM) (nb + 1) (nb + 7 + 2
          * gM) (nb + 2) qb
        (dim - qb) ?_ (fun u ↦ idxVar_eval ae u _) kap2 (by omega) tau3 taun (by omega) (by omega)
        (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hPK (by omega)
        (Or.inl (by omega)) (Or.inl (by omega))).at ?_
      · simp [nexpr_eval, enb, egM, ewWin, ekap, edel, etau, ecc, ebRec, ebRpl, ebSq]
      · clear * - hQ
        simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, addAtPart, sqSubPart,
            Part.inSlot]
        omega
    case k22 =>
      intro lo t' T ht hT hfar
      rw [show dd + 1 = (dd - 1) + 2 by omega]
      refine xClear_trk ae dim tape (dd - 1) _ _ _ _ nb (2 * nb + 9 + 2 * gM) _ ?_ (fun u ↦
          idxVar_eval ae u _)
        (by omega) (by clear * - hX0; omega) (by clear * - hX5; omega) (by omega) t' ht T hT hfar
      simp [nexpr_eval, enb, egM, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq, CX, affCx]
      try omega
    case k23 =>
      intro lo t' T ht hT hfar
      rw [show dd + 1 = (dd - 1) + 2 by omega]
      refine xClear_trk ae dim tape (dd - 1) _ _ _ _ nb (nb + 1 + gM) _ ?_ (fun u ↦ idxVar_eval ae u
          _)
        (by omega) (by clear * - hX0; omega) (by clear * - hX5; omega) (by omega) t' ht T hT hfar
      simp [nexpr_eval, enb, egM, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq, CX, affCx]
      try omega
    all_goals first
      | (simp only [lookPart, subAtPart, recPart, unrecPart, maskPart, addAtPart, sqSubPart,
          negPart, Part.inSlot]; clear * - hCX hA1' hB3' hC1' hD2'; omega)
      | omega
  · exact ⟨hqb, by clear * - hX5; omega, Or.inl (by clear * - hqQ; omega), fun _ _ ↦ rfl, hC,
      fun u hu1 hu2 ↦ hR u hu1 (by clear * - hu2 hX5 hdim hqb; omega)⟩
  · exact fun u h1 h2 ↦ hR u (by clear * - h1 hX0'; omega) (by clear * - h2 hqb hdim; omega)
  · intro hT23 hfar23 hO23 c0
    have hL : L = wWin - 1 := rfl
    have hPL' : 2 ^ L * L = PL := hPL.symm
    have hsign : stepsB tape S st.pos cb st.word =
        xorUpTo (pfSign L (3 * nb + 9 + 2 * gM + wWin - 1) (3 * nb + 9 + 2 * gM + 2 * w0)
          (3 * nb + 9 + 2 * gM) CX nb W23 (affTab ae "Tx" tOff L 0) (affTab ae "Ty" tOff L 0)
          (affTab ae "T3" tOff L 0) (affTab ae "Tx" tOff L 1) (affTab ae "Ty" tOff L 1)
          (affTab ae "T3" tOff L 1)) (2 ^ L) := by
      refine Eq.trans ?_ (phaseFix_sign (L := L) (aTop := 3 * nb + 9 + 2 * gM + wWin - 1)
        (ctl := 3 * nb + 9 + 2 * gM + 2 * w0) (a0 := 3 * nb + 9 + 2 * gM) (cbC := CX) (nb := nb)
        (f := W23) (fun i ↦ tableOf ae "Tx" (tOff + i)) (fun i ↦ tableOf ae "Ty" (tOff + i))
        (fun i ↦ tableOf ae "T3" (tOff + i)) (by omega) (by omega)).symm
      have hctl : W23 (3 * nb + 9 + 2 * gM + 2 * w0) =
          stepsT S st.word (3 * nb + 9 + 2 * gM + 2 * w0) :=
        hT23.eq _ (Or.inl (by clear * - hqQ; omega))
      have hadr : regVal (3 * nb + 9 + 2 * gM) (L + 1) W23 =
          regVal (3 * nb + 9 + 2 * gM) wWin (stepsT S st.word) := by
        rw [show L + 1 = wWin by omega]
        exact regVal_congr fun i hi ↦ hT23.eq _ (Or.inl (by clear * - hqQ hi ww; omega))
      have hn1 : 1 ≤ nb := by omega
      rw [steps_sign tape S st.pos cb CX st.word (R := W23) hH hO23,
        affSteps_par ae tape (hn := hn1), hctl, hadr]
    rw [affSteps_cx] at hfar23
    have hw : stepsW tape S st.pos cb CX st.word =
        seg (3 * nb + 9 + 2 * gM + w0) L (fun _ ↦ false) (stepsW tape S st.pos cb CX st.word) :=
      (seg_self fun i hi ↦ (hT23.eq _ (Or.inl (by clear * - hqQ hi hL ww; omega))).trans
        (hN i (by omega))).symm
    rw [hsign, show dd + 1 = (dd - 4) + 5 by omega]
    refine phaseFix_run ae dim tape (dd - 4) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (L := L) (aTop := 3 * nb + 9 + 2 * gM + wWin - 1) (ancB := 3 * nb + 9 + 2 * gM + w0)
      (ctl := 3 * nb + 9 + 2 * gM + 2 * w0) (a0 := 3 * nb + 9 + 2 * gM) (cbC := CX) (nb := nb)
      (f := stepsW tape S st.pos cb CX st.word) ?pf_lay ?pf_lo ?pf_top ?pf_args
      (fun _ u ↦ idxVar_eval ae u _) ?pf_xa ?pf_ne ?pf_ce ?pf_te ?pf_k0 ?pf_k1 ?pf_k2 ?pf_k3
      ?pf_k4 ?pf_q0 ?pf_q1 ?pf_q2 ?pf_q3 ?pf_q4 ?pf_r0 ?pf_r1 ?pf_r2 ?pf_r3 ?pf_r4 ?pf_fargs
      (fun u ↦ idxVar_eval ae u _) ?pf_rec _ rfl hw
    case pf_lay =>
      clear * - hQ hdim hAff hCX hA1' hB3' hC1' hD2' ww hw2 hL hPL'
      constructor <;> omega
    case pf_rec =>
      intro i hi
      exact hfar23 _ (by omega)
        (by clear * - hi hAff hCX hA1' hB3' hC1' hD2' hPL' hdim hqb; omega)
    case pf_lo => simp [nexpr_eval]
    case pf_top => simp [nexpr_eval, ewWin, hL]
    case pf_args =>
      intro k
      simp [nexpr_eval, enb, egM, ew0, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq, hL]
      rfl
    case pf_xa => intro k; simp [nexpr_eval, enb, egM]
    case pf_ne => intro k; simp [nexpr_eval, enb]
    case pf_ce => intro k j; simp [nexpr_eval, enb, egM, ew0, ewWin, hL]; omega
    case pf_te => intro k j; simp [nexpr_eval, enb, egM]
    case pf_k0 =>
      intro k j
      simp [nexpr_eval, enb, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq]
      rfl
    case pf_k1 =>
      intro k j
      simp [nexpr_eval, enb, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq]
      rfl
    case pf_k2 =>
      intro k j
      simp [nexpr_eval, enb, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq]
      rfl
    case pf_k3 =>
      intro k j
      simp [nexpr_eval, enb, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq]
      rfl
    case pf_k4 =>
      intro k j
      simp [nexpr_eval, enb, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq]
      rfl
    case pf_q0 =>
      intro k j
      simp [GPred.eval, nexpr_eval, affTab, ewWin, hL, FormalRV.Symbolic.NExpr.eval_idx]
    case pf_q1 =>
      intro k j
      simp [GPred.eval, nexpr_eval, affTab, ewWin, hL, FormalRV.Symbolic.NExpr.eval_idx]
    case pf_q2 =>
      intro k j
      simp [GPred.eval, nexpr_eval, affTab, ewWin, hL, FormalRV.Symbolic.NExpr.eval_idx]
    case pf_q3 =>
      intro k j
      simp [GPred.eval, nexpr_eval, affTab, ewWin, hL, FormalRV.Symbolic.NExpr.eval_idx]
    case pf_q4 =>
      intro k j
      simp [GPred.eval, nexpr_eval, affTab, ewWin, hL, FormalRV.Symbolic.NExpr.eval_idx]
    case pf_r0 =>
      intro k j
      simp [GPred.eval, nexpr_eval, affTab, ewWin, hL, FormalRV.Symbolic.NExpr.eval_idx]
    case pf_r1 =>
      intro k j
      simp [GPred.eval, nexpr_eval, affTab, ewWin, hL, FormalRV.Symbolic.NExpr.eval_idx]
    case pf_r2 =>
      intro k j
      simp [GPred.eval, nexpr_eval, affTab, ewWin, hL, FormalRV.Symbolic.NExpr.eval_idx]
    case pf_r3 =>
      intro k j
      simp [GPred.eval, nexpr_eval, affTab, ewWin, hL, FormalRV.Symbolic.NExpr.eval_idx]
    case pf_r4 =>
      intro k j
      simp [GPred.eval, nexpr_eval, affTab, ewWin, hL, FormalRV.Symbolic.NExpr.eval_idx]
    case pf_fargs =>
      simp [nexpr_eval, enb, egM, ew0, ewWin, ekap, edel, etau, ebRec, ebRpl, ebSq, hL]
      rfl

#verify_clean affDesc_shape
#verify_clean affCx_base
#verify_clean affSteps_cx
#verify_clean affSteps_par
#verify_clean affineAdd_run

end FormalRV.Audit.IonQ.Compilation.Run
