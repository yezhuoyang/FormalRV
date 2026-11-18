import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Frame
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ProductB
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ProductCMinus
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.SquareValue

/-!
# The square-subtract on words

`iqSquareSub` subtracts the square of the argument from the target modulo the prime, by one
split of the argument in two halves: the squares of the low half, of the high half and of
their sum, each computed in the square register, added into or subtracted from the target with
its multiples of the modulus' constant, and uncomputed.

The wrap additions inside leave a sign when their truncated comparison is not the carry.  The
statements here are for the inputs on which every comparison is the carry (`wrapOk`): on them a
part is a run with a description (`Frame.Desc`) and no sign.

* `wrapOk`, `cdigs5Ok`: the inputs on which a wrap addition, and five wrap digits, leave no
  sign.
* `addBPlusDesc`, `wrapSubDesc`, `addBMinusDesc`, `addCMinusDesc` and `addBPlus_shaped`,
  `wrapSub_shaped`, `addBMinus_shaped`, `addCMinus_shaped`: the parts' callees as shaped runs.
* `SSLay`: the nine registers of the square-subtract, on the device and pairwise apart, and
  the layouts of the callees it gives.
* `sqLow_run`, `sqHigh_run`, `sqCross_run`: the three parts.  Each computes a square in the
  square register (`SquareValue.sqVal_zero`), adds and subtracts it into the target, and
  uncomputes it (`Square.sqInv_sq`); the cross term first adds the argument's low half into
  its high half and subtracts it back at the end.  The words between the calls are followed by
  `Frame.Inv3`.
* `squareSub_run`: `iqSquareSub`, the three parts one after the other: the target becomes
  `squareSubVal`, every other register is left as it was, and the description is
  `squareSubDesc`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open GEWordContract (setRegN testBit_setRegN)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-! ## Inputs without a sign -/

/-- **The wrap addition leaves no sign**: the truncated comparison is the carry. -/
def wrapOk (w kap del t K X T : Nat) : Prop := wrapCarry w t X T = wrapCmp w kap del t K X T

theorem sgn_wrapOk {w kap del t K X T : Nat} (h : wrapOk w kap del t K X T) (b : Bool) :
    sgn (b && xor (wrapCarry w t X T) (wrapCmp w kap del t K X T)) = 1 := by
  rw [show wrapCarry w t X T = wrapCmp w kap del t K X T from h]
  simp

/-- A wrap digit leaves no sign. -/
def cdigOk (sg n kap del K d X T : Nat) : Prop :=
  if sg = 0 then wrapOk (n - d) kap del d K X T
  else wrapOk (n - d) kap del d K X (complCVal (d + (n - d)) kap K T)

theorem cdigBad_ok {sg n kap del K d X T : Nat} (h : cdigOk sg n kap del K d X T) (p : Nat) :
    cdigBad tape sg n kap del K d X T p = false := by
  unfold cdigBad
  unfold cdigOk at h
  split_ifs at h ⊢
  · rw [show wrapCarry (n - d) d X T = wrapCmp (n - d) kap del d K X T from h]
    simp
  · rw [show wrapCarry (n - d) d X (complCVal (d + (n - d)) kap K T) =
      wrapCmp (n - d) kap del d K X (complCVal (d + (n - d)) kap K T) from h]
    simp

/-- **Five wrap digits leave no sign.** -/
def cdigs5Ok (sg t : Nat → Nat) (n kap del K X T : Nat) : Prop :=
  ∀ k < 5, cdigOk (sg k) n kap del K (t k) X (cdigsVal sg t n kap K X k T)

theorem cdigs5Bad_ok {sg t : Nat → Nat} {n kap del K X T : Nat}
    (h : cdigs5Ok sg t n kap del K X T) (p : Nat) :
    cdigs5Bad tape sg t n kap del K X T p = false := by
  unfold cdigs5Bad
  rw [cdigBad_ok tape (h 0 (by omega)), cdigBad_ok tape (h 1 (by omega)),
    cdigBad_ok tape (h 2 (by omega)), cdigBad_ok tape (h 3 (by omega)),
    cdigBad_ok tape (h 4 (by omega))]
  rfl

/-! ## The callees' descriptions -/

/-- `iqAddBPlus`: the wrap addition, then five digits in their slots. -/
def addBPlusDesc (sg : Nat → Nat) (h kap del m : Nat) : Nat → Nat → Desc := fun p cb ↦
  ⟨wrapLive h kap del tape p ∧
      relLive tape (p + (2 * (h + kap + del) - 1)) (digits5R sg kap m),
    h + kap + del - 1 + digits5R sg kap m,
    2 * (h + kap + del) - 1 + 2 * digits5R sg kap m,
    h + kap + del - 1 + 5 * (2 * (kap - 1) + m),
    fun R ↦ digitsRec tape sg kap m cb (h + kap + del - 1) (2 * (kap - 1) + m)
      (p + (2 * (h + kap + del) - 1)) 5
      (seg cb (h + kap + del - 1) (wrapRec h kap (fun j ↦ tape (p + j))) R)⟩

theorem addBPlusDesc_fits (sg : Nat → Nat) (h kap del m : Nat) :
    Desc.Fits (addBPlusDesc tape sg h kap del m) := fun p cb ↦ by
  show RecT cb (h + kap + del - 1 + 5 * (2 * (kap - 1) + m))
    (fun R ↦ digitsRec tape sg kap m cb (h + kap + del - 1) (2 * (kap - 1) + m)
      (p + (2 * (h + kap + del) - 1)) 5
      (seg cb (h + kap + del - 1) (wrapRec h kap (fun j ↦ tape (p + j))) R))
  exact RecT.comp
    ((digitsRec_recT tape sg kap m cb (h + kap + del - 1) (2 * (kap - 1) + m) _
      (Nat.le_refl _) 5).mono (by omega) (by omega))
    (RecT.ofSeg _ (Nat.le_refl _) (by omega))

/-- `iqWrapSub`: `iqComplC`, the wrap addition, `iqComplC`. -/
def wrapSubDesc (w kap del : Nat) : Nat → Nat → Desc := fun p cb ↦
  ⟨(∀ k < kap - 1, tape (p + 2 * k + 1) = tape (p + 2 * k)) ∧
      wrapLive w kap del tape (p + 2 * (kap - 1)) ∧
      ∀ k < kap - 1, tape (p + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k + 1) =
        tape (p + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k),
    3 * kap + w + del - 3,
    2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * (kap - 1),
    3 * kap + w + del - 3,
    fun R ↦ seg (cb + 2 * kap + w + del - 2) (kap - 1)
      (fun k ↦ tape (p + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k))
      (seg (cb + kap - 1) (w + kap + del - 1)
        (wrapRec w kap (fun j ↦ tape (p + 2 * (kap - 1) + j)))
        (seg cb (kap - 1) (fun k ↦ tape (p + 2 * k)) R))⟩

theorem wrapSubDesc_fits (w kap del : Nat) (hkap : 2 ≤ kap) :
    Desc.Fits (wrapSubDesc tape w kap del) := fun p cb ↦ by
  show RecT cb (3 * kap + w + del - 3)
    (fun R ↦ seg (cb + 2 * kap + w + del - 2) (kap - 1)
      (fun k ↦ tape (p + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k))
      (seg (cb + kap - 1) (w + kap + del - 1)
        (wrapRec w kap (fun j ↦ tape (p + 2 * (kap - 1) + j)))
        (seg cb (kap - 1) (fun k ↦ tape (p + 2 * k)) R)))
  exact RecT.comp (RecT.ofSeg _ (by omega) (by omega))
    (RecT.comp (RecT.ofSeg _ (by omega) (by omega)) (RecT.ofSeg _ (Nat.le_refl _) (by omega)))

/-- `iqAddBMinus`: the wrap subtraction, then five digits with their signs flipped. -/
def addBMinusDesc (sg : Nat → Nat) (h kap del m : Nat) : Nat → Nat → Desc := fun p cb ↦
  ⟨(wrapSubDesc tape h kap del p cb).L ∧
      relLive tape (p + (2 * (kap - 1) + (2 * (h + kap + del) - 1) + 2 * (kap - 1)))
        (digits5R (fun i ↦ 1 - sg i) kap m),
    3 * kap + h + del - 3 + digits5R (fun i ↦ 1 - sg i) kap m,
    2 * (kap - 1) + (2 * (h + kap + del) - 1) + 2 * (kap - 1) +
      2 * digits5R (fun i ↦ 1 - sg i) kap m,
    3 * kap + h + del - 3 + 5 * (2 * (kap - 1) + m),
    fun R ↦ digitsRec tape (fun i ↦ 1 - sg i) kap m cb (3 * kap + h + del - 3)
      (2 * (kap - 1) + m) (p + (2 * (kap - 1) + (2 * (h + kap + del) - 1) + 2 * (kap - 1))) 5
      ((wrapSubDesc tape h kap del p cb).F R)⟩

theorem addBMinusDesc_fits (sg : Nat → Nat) (h kap del m : Nat) (hkap : 2 ≤ kap) :
    Desc.Fits (addBMinusDesc tape sg h kap del m) := fun p cb ↦ by
  show RecT cb (3 * kap + h + del - 3 + 5 * (2 * (kap - 1) + m))
    (fun R ↦ digitsRec tape (fun i ↦ 1 - sg i) kap m cb (3 * kap + h + del - 3)
      (2 * (kap - 1) + m) (p + (2 * (kap - 1) + (2 * (h + kap + del) - 1) + 2 * (kap - 1))) 5
      ((wrapSubDesc tape h kap del p cb).F R))
  exact RecT.comp
    ((digitsRec_recT tape _ kap m cb (3 * kap + h + del - 3) (2 * (kap - 1) + m) _
      (Nat.le_refl _) 5).mono (by omega) (by omega))
    ((wrapSubDesc_fits tape h kap del hkap p cb).mono (Nat.le_refl _) (by
      show cb + (3 * kap + h + del - 3) ≤ _
      omega))

/-- Five wrap digits. -/
def addCMinusDesc (sg t : Nat → Nat) (n kap del gw hw rr : Nat) : Nat → Nat → Desc :=
  fun p cb ↦
    ⟨cdigs5Live tape (fun i ↦ 1 - sg i) t n kap del p ∧
        relLive tape (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del) (cmRel t kap gw hw rr),
      cdigs5Cnt (fun i ↦ 1 - sg i) t n kap del + cmRel t kap gw hw rr,
      cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * cmRel t kap gw hw rr,
      5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + (2 * kap + gw + rr - 3) +
        5 * (gw - 1) + 5 * (hw - 1),
      cmRec tape sg t n kap del gw hw rr cb p⟩

theorem addCMinusDesc_fits (sg t : Nat → Nat) (n kap del gw hw rr : Nat) (hkap : 2 ≤ kap)
    (hgw : 1 ≤ gw) : Desc.Fits (addCMinusDesc tape sg t n kap del gw hw rr) := fun p cb ↦
  cmRec_recT tape sg t n kap del gw hw rr cb p _ hkap hgw rfl

/-! ## The callees as shaped runs -/

/-- **`iqAddBPlus` without a sign.** -/
theorem addBPlus_shaped (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n ns kap del rr K sB tB cB zB cb cw zw w tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, ns, kap, del, rr, K, sB, tB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hw : w = ns - n / 2) (hns : n / 2 ≤ ns) (hn : n / 2 + n / 2 = n)
    (htot : tot = n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (w + rr - 1)))
    (hkap : 2 ≤ kap) (hkh : kap ≤ n / 2) (hdel : 2 ≤ del) (hdh : del ≤ n / 2)
    (hwr : 2 ≤ w + rr) (htn : ∀ k < 5, t k + (w + rr) ≤ n) (hcw1 : n / 2 ≤ cw)
    (hcw2 : w + rr - 1 ≤ cw) (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (L : SliceLay ns n cw zw tot sB tB cB zB cb dim) (S T : Nat) (s : WState)
    (hs : s.pend = none) (hS : ∀ i < ns, s.word (sB + i) = S.testBit i)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false) (hR : ∀ k < tot, s.word (cb + k) = false)
    (hok : wrapOk (n / 2) kap del (n / 2) K S T) :
    Shaped (exec iqGadgets ae dim true tape (d + 8) (.call "iqAddBPlus" args (.gen x)) env W s)
      s (addBPlusDesc tape sg (n / 2) kap del (w + rr - 1) s.pos cb)
      (seg tB n (digitsVal sg t n kap K w rr (S >>> (n / 2)) 5
          (wrapVal (n / 2) kap (n / 2) K S T)).testBit
        ((addBPlusDesc tape sg (n / 2) kap del (w + rr - 1) s.pos cb).F s.word)) :=
  Shaped.of_is (addBPlus_run ae dim tape d env W args x n ns kap del rr K sB tB cB zB cb cw zw w
    tot sg t hargs hW hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4 hw hns hn htot hkap hkh hdel hdh
    hwr htn hcw1 hcw2 hzw1 hzw2 L S T s hs hS hT hC hZ hR) _ Iff.rfl
    (by rw [sgn_wrapOk hok, mul_one, ← pow_add]; rfl) rfl

/-- **`iqWrapSub` without a sign.** -/
theorem wrapSub_shaped (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (kap del K w t sA tB cB zB cb cw zw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [t + w, kap, del, K, w, sA, tB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkw : kap ≤ w)
    (hdel : 2 ≤ del) (hdw : del ≤ w) (hcw : w ≤ cw) (hzw : kap ≤ zw)
    (lay : SliceLay w (t + w) cw zw (3 * kap + w + del - 3) sA tB cB zB cb dim) (X T : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hT : ∀ i < t + w, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false)
    (hR : ∀ k < 3 * kap + w + del - 3, s.word (cb + k) = false)
    (hok : wrapOk w kap del t K X (complCVal (t + w) kap K T)) :
    Shaped (exec iqGadgets ae dim true tape (d + 7) (.call "iqWrapSub" args (.gen x)) env W s) s
      (wrapSubDesc tape w kap del s.pos cb)
      (seg tB (t + w) (wrapSubVal w kap t K X T).testBit
        ((wrapSubDesc tape w kap del s.pos cb).F s.word)) :=
  (Shaped.of_is (wrapSub_run ae dim tape d env W args x kap del K w t sA tB cB zB cb cw zw hargs
    hW hkap hkw hdel hdw hcw hzw lay X T s hs hX hT hC hZ hR)
    (wrapSubDesc tape w kap del s.pos cb) Iff.rfl (by rw [sgn_wrapOk hok, mul_one]; rfl)
    rfl).word (RecT.comm (wrapSubDesc_fits tape w kap del hkap s.pos cb) _ _ lay.tR)

/-- **`iqAddBMinus` without a sign.** -/
theorem addBMinus_shaped (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n ns kap del rr K sB tB cB zB cb cw zw w tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, ns, kap, del, rr, K, sB, tB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hw : w = ns - n / 2) (hns : n / 2 ≤ ns) (hn : n / 2 + n / 2 = n)
    (htot : tot = 3 * kap + n / 2 + del - 3 + 5 * (2 * (kap - 1) + (w + rr - 1)))
    (hkap : 2 ≤ kap) (hkh : kap ≤ n / 2) (hdel : 2 ≤ del) (hdh : del ≤ n / 2)
    (hwr : 2 ≤ w + rr) (htn : ∀ k < 5, t k + (w + rr) ≤ n) (hcw1 : n / 2 ≤ cw)
    (hcw2 : w + rr - 1 ≤ cw) (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (L : SliceLay ns n cw zw tot sB tB cB zB cb dim) (S T : Nat) (s : WState)
    (hs : s.pend = none) (hS : ∀ i < ns, s.word (sB + i) = S.testBit i)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false) (hR : ∀ k < tot, s.word (cb + k) = false)
    (hok : wrapOk (n / 2) kap del (n / 2) K S (complCVal (n / 2 + n / 2) kap K T)) :
    Shaped (exec iqGadgets ae dim true tape (d + 8) (.call "iqAddBMinus" args (.gen x)) env W s)
      s (addBMinusDesc tape sg (n / 2) kap del (w + rr - 1) s.pos cb)
      (seg tB n (digitsVal (fun i ↦ 1 - sg i) t n kap K w rr (S >>> (n / 2)) 5
          (wrapSubVal (n / 2) kap (n / 2) K S T)).testBit
        ((addBMinusDesc tape sg (n / 2) kap del (w + rr - 1) s.pos cb).F s.word)) :=
  Shaped.of_is (addBMinus_run ae dim tape d env W args x n ns kap del rr K sB tB cB zB cb cw zw
    w tot sg t hargs hW hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4 hw hns hn htot hkap hkh hdel hdh
    hwr htn hcw1 hcw2 hzw1 hzw2 L S T s hs hS hT hC hZ hR) _ Iff.rfl
    (by rw [sgn_wrapOk hok, mul_one, ← pow_add]; rfl) rfl

/-- **`iqAddCMinus` without a sign.** -/
theorem addCMinus_shaped (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n kap del rr K gw hw sB tB cB zB gB hB cb cw zw tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, rr, K, gw, hw, sB, tB, cB, zB, gB, hB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (htot : tot = 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) +
      (2 * kap + gw + rr - 3) + 5 * (gw - 1) + 5 * (hw - 1))
    (hkap : 2 ≤ kap) (hdel : 2 ≤ del) (hd : ∀ k < 5, t k ≤ n) (hkw : ∀ k < 5, kap ≤ n - t k)
    (hdw : ∀ k < 5, del ≤ n - t k) (hdh : ∀ k < 5, t k ≤ hw) (hhw : 2 ≤ hw)
    (hdg : ∀ k < 5, hw + t k ≤ gw) (hgw : ∀ k < 5, 2 ≤ gw - t k) (hgr : gw + rr ≤ n)
    (hncw : n ≤ cw) (hzw1 : kap ≤ zw) (hzw3 : gw ≤ zw) (hzw4 : rr ≤ zw)
    (L : CMLay n cw zw gw hw tot sB tB cB zB gB hB cb dim) (S T : Nat) (s : WState)
    (hs : s.pend = none) (hS : ∀ i < n, s.word (sB + i) = S.testBit i)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false) (hG : ∀ i < gw, s.word (gB + i) = false)
    (hH : ∀ i < hw, s.word (hB + i) = false) (hR : ∀ k < tot, s.word (cb + k) = false)
    (hok : cdigs5Ok (fun i ↦ 1 - sg i) t n kap del K S T) :
    Shaped (exec iqGadgets ae dim true tape (dp + 9) (.call "iqAddCMinus" args (.gen x)) env W
        s) s (addCMinusDesc tape sg t n kap del gw hw rr s.pos cb)
      (seg tB n (cmVal sg t n kap K gw hw rr S T).testBit
        ((addCMinusDesc tape sg t n kap del gw hw rr s.pos cb).F s.word)) :=
  Shaped.of_is (addCMinus_run ae dim tape dp env W args x n kap del rr K gw hw sB tB cB zB gB hB
    cb cw zw tot sg t hargs hW hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4 htot hkap hdel hd hkw hdw
    hdh hhw hdg hgw hgr hncw hzw1 hzw3 hzw4 L S T s hs hS hT hC hZ hG hH hR) _ Iff.rfl
    (by rw [cdigs5Bad_ok tape hok, sgn_false, mul_one]; rfl) rfl

/-! ## The registers -/

/-- **The nine registers of the square-subtract**: the argument on `n + 1` wires from `xB` (its
top wire is for the carry of the halves' sum), two pad wires from `pB`, the square on `vw` wires
from `vB`, the target on `n` wires from `tB`, `cw` carries, `zw` adder pad wires, the scratch
registers `G` and `H`, and `tot` records, on the device and pairwise apart. -/
structure SSLay (n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim : Nat) : Prop where
  xLt : xB + (n + 1) ≤ dim
  pLt : pB + 2 ≤ dim
  vLt : vB + vw ≤ dim
  tLt : tB + n ≤ dim
  cLt : cB + cw ≤ dim
  zLt : zB + zw ≤ dim
  gLt : gB + gw ≤ dim
  hLt : hB + hw ≤ dim
  rLt : cb + tot ≤ dim
  xP : Disj xB (n + 1) pB 2
  xV : Disj xB (n + 1) vB vw
  xT : Disj xB (n + 1) tB n
  xC : Disj xB (n + 1) cB cw
  xZ : Disj xB (n + 1) zB zw
  xG : Disj xB (n + 1) gB gw
  xH : Disj xB (n + 1) hB hw
  xR : Disj xB (n + 1) cb tot
  pV : Disj pB 2 vB vw
  pT : Disj pB 2 tB n
  pC : Disj pB 2 cB cw
  pZ : Disj pB 2 zB zw
  pG : Disj pB 2 gB gw
  pH : Disj pB 2 hB hw
  pR : Disj pB 2 cb tot
  vT : Disj vB vw tB n
  vC : Disj vB vw cB cw
  vZ : Disj vB vw zB zw
  vG : Disj vB vw gB gw
  vH : Disj vB vw hB hw
  vR : Disj vB vw cb tot
  tC : Disj tB n cB cw
  tZ : Disj tB n zB zw
  tG : Disj tB n gB gw
  tH : Disj tB n hB hw
  tR : Disj tB n cb tot
  cZ : Disj cB cw zB zw
  cG : Disj cB cw gB gw
  cH : Disj cB cw hB hw
  cR : Disj cB cw cb tot
  zG : Disj zB zw gB gw
  zH : Disj zB zw hB hw
  zR : Disj zB zw cb tot
  gH : Disj gB gw hB hw
  gR : Disj gB gw cb tot
  hR : Disj hB hw cb tot

section SSLay

variable {n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb : Nat} {dim}

/-- A squarer on `m` wires of the argument from the wire `o`. -/
theorem SSLay.sq (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim) {o m : Nat}
    (ho : o + m ≤ n + 1) (hm : 2 * m ≤ vw) : SqLay m cw tot (xB + o) pB vB cB cb dim :=
  { xLt := by have := L.xLt; omega
    pLt := L.pLt
    vLt := by have := L.vLt; omega
    cLt := L.cLt
    rLt := L.rLt
    xP := by have := L.xP; omega
    xV := by have := L.xV; omega
    xC := by have := L.xC; omega
    xR := by have := L.xR; omega
    pV := by have := L.pV; omega
    pC := L.pC
    pR := L.pR
    vC := by have := L.vC; omega
    vR := by have := L.vR; omega
    cR := L.cR }

/-- A slice gadget from the square register into the target, its records from `cb'`. -/
theorem SSLay.slice (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim)
    {ns tn r cb' : Nat} (hns : ns ≤ vw) (htn : tn = n) (h1 : cb ≤ cb')
    (h2 : cb' + r ≤ cb + tot) : SliceLay ns tn cw zw r vB tB cB zB cb' dim :=
  { aLt := by have := L.vLt; omega
    tLt := by have := L.tLt; omega
    cLt := L.cLt
    zLt := L.zLt
    rLt := by have := L.rLt; omega
    sT := by have := L.vT; omega
    sC := by have := L.vC; omega
    sZ := by have := L.vZ; omega
    sR := by have := L.vR; omega
    tC := by have := L.tC; omega
    tZ := by have := L.tZ; omega
    tR := by have := L.tR; omega
    cZ := L.cZ
    cR := by have := L.cR; omega
    zR := by have := L.zR; omega }

/-- `iqAddCMinus` from the square register into the target, its records from `cb'`. -/
theorem SSLay.cm (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim) {r cb' : Nat}
    (hvn : n ≤ vw) (h1 : cb ≤ cb') (h2 : cb' + r ≤ cb + tot) :
    CMLay n cw zw gw hw r vB tB cB zB gB hB cb' dim :=
  { sLt := by have := L.vLt; omega
    tLt := L.tLt
    cLt := L.cLt
    zLt := L.zLt
    gLt := L.gLt
    hLt := L.hLt
    rLt := by have := L.rLt; omega
    dST := by have := L.vT; omega
    dSC := by have := L.vC; omega
    dSZ := by have := L.vZ; omega
    dSG := by have := L.vG; omega
    dSH := by have := L.vH; omega
    dSR := by have := L.vR; omega
    dTC := L.tC
    dTZ := L.tZ
    dTG := L.tG
    dTH := L.tH
    dTR := by have := L.tR; omega
    dCZ := L.cZ
    dCG := L.cG
    dCH := L.cH
    dCR := by have := L.cR; omega
    dZG := L.zG
    dZH := L.zH
    dZR := by have := L.zR; omega
    dGH := L.gH
    dGR := by have := L.gR; omega
    dHR := by have := L.hR; omega }

/-- The registers the parts write: the argument's high half with its carry wire, the target and
`m` wires of the square register. -/
theorem SSLay.lay3 (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim) {h m : Nat}
    (hh : h + h = n) (hm : m ≤ vw) : Lay3 (xB + h) (h + 1) tB n vB m cb tot :=
  { aT := by have := L.xT; omega
    aV := by have := L.xV; omega
    aR := by have := L.xR; omega
    tV := by have := L.vT; omega
    tR := L.tR
    vR := by have := L.vR; omega }

/-- The adder of the halves: the low half into the high half and its carry wire. -/
theorem SSLay.cross (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim)
    {h cb' : Nat} (hh : h + h = n) (hcw : h ≤ cw) (h1 : cb ≤ cb') (h2 : cb' + h ≤ cb + tot) :
    SliceLay h (h + 1) (h + 1 - 1) 1 (h + 1 - 1) xB (xB + h) cB pB cb' dim :=
  { aLt := by have := L.xLt; omega
    tLt := by have := L.xLt; omega
    cLt := by have := L.cLt; omega
    zLt := by have := L.pLt; omega
    rLt := by have := L.rLt; omega
    sT := Or.inl (Nat.le_refl _)
    sC := by have := L.xC; omega
    sZ := by have := L.xP; omega
    sR := by have := L.xR; omega
    tC := by have := L.xC; omega
    tZ := by have := L.xP; omega
    tR := by have := L.xR; omega
    cZ := by have := L.pC; omega
    cR := by have := L.cR; omega
    zR := by have := L.pR; omega }

/-- The same registers with fewer records. -/
theorem SSLay.recs (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim)
    {cb' tot' : Nat} (h1 : cb ≤ cb') (h2 : cb' + tot' ≤ cb + tot) :
    SSLay n vw cw zw gw hw tot' xB pB vB tB cB zB gB hB cb' dim :=
  { L with
    rLt := by have := L.rLt; omega
    xR := by have := L.xR; omega
    pR := by have := L.pR; omega
    vR := by have := L.vR; omega
    tR := by have := L.tR; omega
    cR := by have := L.cR; omega
    zR := by have := L.zR; omega
    gR := by have := L.gR; omega
    hR := by have := L.hR; omega }

/-- The target alone, for a gadget whose parts write nothing else. -/
theorem SSLay.lay1 (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim) :
    Lay3 (tB + n) 0 tB n (tB + n) 0 cb tot :=
  { aT := Or.inr (Nat.le_refl _)
    aV := Or.inl (Nat.le_refl _)
    aR := by have := L.tR; omega
    tV := Or.inl (Nat.le_refl _)
    tR := L.tR
    vR := by have := L.tR; omega }

end SSLay

/-! ## The low half -/

/-- The description of `iqSqLow`: the squarer, `iqAddBPlus`, `iqWrapSub`, the inverse
squarer. -/
def sqLowDesc (sg : Nat → Nat) (n kap del rr : Nat) : Nat → Nat → Desc :=
  Desc.then (relDesc tape (sqRel (n / 2)))
    (Desc.then (addBPlusDesc tape sg (n / 2) kap del (n - n / 2 + rr - 1))
      (Desc.then (wrapSubDesc tape n kap del) (relDesc tape (sqRel (n / 2)))))

theorem sqLowDesc_fits (sg : Nat → Nat) (n kap del rr : Nat) (hkap : 2 ≤ kap) :
    Desc.Fits (sqLowDesc tape sg n kap del rr) :=
  (relDesc_fits tape _).then ((addBPlusDesc_fits tape sg _ kap del _).then
    ((wrapSubDesc_fits tape n kap del hkap).then (relDesc_fits tape _)))

/-- The records of `iqSqLow`. -/
def sqLowK (n kap del rr : Nat) : Nat :=
  sqRel (n / 2) + (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1)) +
    (3 * kap + n + del - 3 + sqRel (n / 2)))

theorem sqLowDesc_k (sg : Nat → Nat) (n kap del rr p cb : Nat) :
    (sqLowDesc tape sg n kap del rr p cb).k = sqLowK n kap del rr :=
  rfl

/-- **The target after `iqSqLow`**: the square of the argument's low half, shifted by half the
width, added, and the square subtracted. -/
def sqLowVal (sg t : Nat → Nat) (n kap K rr X T : Nat) : Nat :=
  wrapSubVal n kap 0 K ((X % 2 ^ (n / 2)) ^ 2)
    (digitsVal sg t n kap K (n - n / 2) rr (((X % 2 ^ (n / 2)) ^ 2) >>> (n / 2)) 5
      (wrapVal (n / 2) kap (n / 2) K ((X % 2 ^ (n / 2)) ^ 2) T))

/-- The inputs on which `iqSqLow` leaves no sign. -/
def sqLowOk (sg t : Nat → Nat) (n kap del K rr X T : Nat) : Prop :=
  wrapOk (n / 2) kap del (n / 2) K ((X % 2 ^ (n / 2)) ^ 2) T ∧
    wrapOk n kap del 0 K ((X % 2 ^ (n / 2)) ^ 2)
      (complCVal n kap K
        (digitsVal sg t n kap K (n - n / 2) rr (((X % 2 ^ (n / 2)) ^ 2) >>> (n / 2)) 5
          (wrapVal (n / 2) kap (n / 2) K ((X % 2 ^ (n / 2)) ^ 2) T)))

set_option maxHeartbeats 8000000 in
/-- **`iqSqLow` on words**, called on the caller's wires, on an input without a sign.  With the
argument `X`, the target `T`, and the pad, the square register, the carries, the adder pad and
the records clear, the target becomes `sqLowVal`; every other register is left as it was. -/
theorem sqLow_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del rr K gw hw xB pB vB tB cB zB gB hB cb vw cw zw tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, rr, K, gw, hw, xB, pB, vB, tB, cB, zB, gB, hB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hn : n / 2 + n / 2 = n) (hh : 2 ≤ n / 2) (hkap : 2 ≤ kap) (hkh : kap ≤ n / 2)
    (hdel : 2 ≤ del) (hdh : del ≤ n / 2) (htn : ∀ k < 5, t k + (n - n / 2 + rr) ≤ n)
    (hvw : n ≤ vw) (hcw : n ≤ cw) (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (htot : sqLowK n kap del rr ≤ tot)
    (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim) (X T : Nat) (s : WState)
    (hs : s.pend = none) (hX : ∀ i < n + 1, s.word (xB + i) = X.testBit i)
    (hP : ∀ j < 2, s.word (pB + j) = false) (hV : ∀ i < vw, s.word (vB + i) = false)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false) (hR : ∀ k < tot, s.word (cb + k) = false)
    (hok : sqLowOk sg t n kap del K rr X T) :
    Shaped (exec iqGadgets ae dim true tape (dp + 9) (.call "iqSqLow" args (.gen x)) env W s) s
      (sqLowDesc tape sg n kap del rr s.pos cb)
      (seg tB n (sqLowVal sg t n kap K rr X T).testBit
        ((sqLowDesc tape sg n kap del rr s.pos cb).F s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqSqLow" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 8) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hP hV hT hC hZ hR
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  unfold sqLowK at htot
  have hQ : sqRel (n / 2) = n / 2 * (n / 2 + 3) / 2 - 1 := sqRel_eq (by omega)
  have hQ2 : 2 ≤ n / 2 * (n / 2 + 3) / 2 := by
    have h4 : 4 ≤ n / 2 * (n / 2 + 3) := by nlinarith
    omega
  have hrr := htn 0 (by omega)
  have L3 : Lay3 (xB + n / 2) (n / 2 + 1) tB n vB (2 * (n / 2)) cb tot := L.lay3 hn (by omega)
  -- the values
  obtain ⟨S, hSd⟩ : ∃ S : Nat, S = sqVal (n / 2) X 0 := ⟨_, rfl⟩
  have hSv : S = (X % 2 ^ (n / 2)) ^ 2 := by
    rw [hSd]
    exact sqVal_zero (by omega) X
  obtain ⟨T2, hT2⟩ : ∃ T2 : Nat, T2 = digitsVal sg t n kap K (n - n / 2) rr (S >>> (n / 2)) 5
      (wrapVal (n / 2) kap (n / 2) K S T) := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T3 : Nat, T3 = wrapSubVal n kap 0 K S T2 := ⟨_, rfl⟩
  have hval : sqLowVal sg t n kap K rr X T = T3 := by
    rw [hT3, hT2, hSv]
    rfl
  have hok1 : wrapOk (n / 2) kap del (n / 2) K S T := by
    rw [hSv]
    exact hok.1
  have hok2 : wrapOk n kap del 0 K S (complCVal (0 + n) kap K T2) := by
    rw [Nat.zero_add, hT2, hSv]
    exact hok.2
  -- the word before, and the registers no part writes
  have hA0 : ∀ i < n / 2 + 1, g (xB + n / 2 + i) = (X >>> (n / 2)).testBit i := fun i hi ↦ by
    rw [Nat.testBit_shiftRight, Nat.add_assoc]
    exact hX _ (by omega)
  have hV0 : ∀ i < 2 * (n / 2), g (vB + i) = (0 : Nat).testBit i := fun i hi ↦ by
    rw [Nat.zero_testBit]
    exact hV i (by omega)
  have hoff : ∀ (sb : Nat) (w : Word) (A' T' V' : Nat) (Fc : Word → Word),
      Inv3 (xB + n / 2) (n / 2 + 1) tB n vB (2 * (n / 2)) cb tot sb g w A' T' V' Fc →
      (∀ i < n / 2, w (xB + i) = X.testBit i) ∧ (∀ j < 2, w (pB + j) = false) ∧
        (∀ j < cw, w (cB + j) = false) ∧ ∀ k < zw, w (zB + k) = false := by
    intro sb w A' T' V' Fc inv
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun k hk ↦ ?_⟩
    · rw [inv.off _ (by omega) (by have := L.xT; omega) (by have := L.xV; omega)
        (by have := L.xR; omega)]
      exact hX i (by omega)
    · rw [inv.off _ (by have := L.xP; omega) (by have := L.pT; omega) (by have := L.pV; omega)
        (by have := L.pR; omega)]
      exact hP j hj
    · rw [inv.off _ (by have := L.xC; omega) (by have := L.tC; omega) (by have := L.vC; omega)
        (by have := L.cR; omega)]
      exact hC j hj
    · rw [inv.off _ (by have := L.xZ; omega) (by have := L.tZ; omega) (by have := L.vZ; omega)
        (by have := L.zR; omega)]
      exact hZ k hk
  -- the words between the parts
  have inv0 : Inv3 (xB + n / 2) (n / 2 + 1) tB n vB (2 * (n / 2)) cb tot cb g g
      (X >>> (n / 2)) T 0 (fun R ↦ R) := Inv3.init hA0 hT hV0 hR
  obtain ⟨w1, hw1⟩ : ∃ w1 : Word, w1 = seg vB (2 * (n / 2)) S.testBit
      ((relDesc tape (sqRel (n / 2)) pos cb).F g) := ⟨_, rfl⟩
  have inv1 := inv0.wrV L3 (relDesc_fits tape (sqRel (n / 2)) pos cb)
    (by show cb + sqRel (n / 2) ≤ cb + tot; omega) S
  rw [← hw1] at inv1
  obtain ⟨w2, hw2⟩ : ∃ w2 : Word, w2 = seg tB n T2.testBit
      ((addBPlusDesc tape sg (n / 2) kap del (n - n / 2 + rr - 1) (pos + 2 * sqRel (n / 2))
        (cb + sqRel (n / 2))).F w1) := ⟨_, rfl⟩
  have inv2 := inv1.wrT L3 (addBPlusDesc_fits tape sg (n / 2) kap del (n - n / 2 + rr - 1)
    (pos + 2 * sqRel (n / 2)) (cb + sqRel (n / 2)))
    (by
      show cb + sqRel (n / 2) +
        (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))) ≤ cb + tot
      omega) T2
  rw [← hw2] at inv2
  obtain ⟨w3, hw3⟩ : ∃ w3 : Word, w3 = seg tB n T3.testBit
      ((wrapSubDesc tape n kap del
        (pos + 2 * sqRel (n / 2) +
          (2 * (n / 2 + kap + del) - 1 + 2 * digits5R sg kap (n - n / 2 + rr - 1)))
        (cb + sqRel (n / 2) +
          (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))))).F w2) :=
    ⟨_, rfl⟩
  have inv3 := inv2.wrT L3 (wrapSubDesc_fits tape n kap del hkap
    (pos + 2 * sqRel (n / 2) +
      (2 * (n / 2 + kap + del) - 1 + 2 * digits5R sg kap (n - n / 2 + rr - 1)))
    (cb + sqRel (n / 2) +
      (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1)))))
    (by
      show cb + sqRel (n / 2) +
        (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))) +
        (3 * kap + n + del - 3) ≤ cb + tot
      omega) T3
  rw [← hw3] at inv3
  have inv4 := inv3.wrV L3 (relDesc_fits tape (sqRel (n / 2))
    (pos + 2 * sqRel (n / 2) +
      (2 * (n / 2 + kap + del) - 1 + 2 * digits5R sg kap (n - n / 2 + rr - 1)) +
      (2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * (kap - 1)))
    (cb + sqRel (n / 2) +
      (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))) +
      (3 * kap + n + del - 3)))
    (by
      show cb + sqRel (n / 2) +
        (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))) +
        (3 * kap + n + del - 3) + sqRel (n / 2) ≤ cb + tot
      omega) (sqInvVal (n / 2) X S)
  have hfin := inv4.final L3 hA0 (fun i hi ↦ by
    rw [hSd, sqInv_sq]
    exact hV0 i hi)
  have hrd0 := hoff _ _ _ _ _ _ inv0
  have hrd1 := hoff _ _ _ _ _ _ inv1
  have hrd2 := hoff _ _ _ _ _ _ inv2
  have hrd3 := hoff _ _ _ _ _ _ inv3
  -- the run
  rw [hval]
  unfold sqLowDesc
  rw [exec_seq]
  refine Shaped.bind (cb := cb) (Shaped.word (Rel.shaped tape (square_run ae dim tape (dp + 1) _
    (fun u ↦ u) _ _ (n / 2) xB pB vB cB cb cw tot cb ?_ ?_ (by omega) (by omega)
    (L.sq (o := 0) (by omega) (by omega)) (Nat.le_refl _) (by omega) X 0 ⟨c, g, none, pos⟩ rfl
    hrd0.1 hrd0.2.1 hV0 (fun j hj ↦ hrd0.2.2.1 j (by omega)) (fun k hk ↦ hR k (by omega))))
    (hSd ▸ hw1.symm)) ?_
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.bind (Shaped.word (addBPlus_shaped ae dim tape dp _ (fun u ↦ u) _ _ n n kap del
    rr K vB tB cB zB (cb + sqRel (n / 2)) cw zw (n - n / 2) _ sg t ?_ ?_
    (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
    (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
    (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
    (by simp [nexpr_eval, hD4]) rfl (by omega) hn rfl hkap hkh hdel hdh (by omega) htn
    (by omega) (by omega) hzw1 hzw2 (L.slice hvw rfl (by omega) (by omega)) S T
    ⟨_, w1, none, _⟩ rfl (fun i hi ↦ inv1.v i (by omega)) inv1.t hrd1.2.2.1 hrd1.2.2.2
    (fun k hk ↦ inv1.clr _ (Nat.le_add_right _ _) (by omega)) hok1) (hT2 ▸ hw2.symm)) ?_
  · simp [nexpr_eval]
    omega
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.bind (Shaped.word (wrapSub_shaped ae dim tape (dp + 1) _ (fun u ↦ u) _ _ kap del
    K n 0 vB tB cB zB
    (cb + sqRel (n / 2) + (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))))
    cw zw ?_ ?_ hkap (by omega) hdel (by omega) hcw hzw1
    (L.slice hvw (Nat.zero_add n) (by omega) (by omega)) S T2 ⟨_, w2, none, _⟩ rfl
    (fun i hi ↦ inv2.v i (by omega)) (fun i hi ↦ inv2.t i (by omega)) hrd2.2.2.1 hrd2.2.2.2
    (fun k hk ↦ inv2.clr _ (Nat.le_add_right _ _) (by omega)) hok2)
    (show _ = w3 by
      rw [hw3, hT3, Nat.zero_add]
      rfl)) ?_
  · simp [nexpr_eval]
    omega
  · exact fun u ↦ idxVar_eval ae u _
  refine Shaped.word (Rel.shaped tape (squareInv_run ae dim tape (dp + 1) _ (fun u ↦ u) _ _
    (n / 2) xB pB vB cB
    (cb + sqRel (n / 2) + (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))) +
      (3 * kap + n + del - 3))
    cw tot cb ?_ ?_ hh (by omega) (L.sq (o := 0) (by omega) (by omega)) (by omega) (by omega) X
    S ⟨_, w3, none, _⟩ rfl hrd3.1 hrd3.2.1 inv3.v (fun j hj ↦ hrd3.2.2.1 j (by omega))
    (fun k hk ↦ inv3.clr _ (Nat.le_add_right _ _) (by omega)))) hfin
  · simp [nexpr_eval]
    omega
  · exact fun u ↦ idxVar_eval ae u _

/-! ## The high half -/

/-- The description of `iqSqHigh`: the squarer, `iqAddBPlus`, `iqAddCMinus`, the inverse
squarer. -/
def sqHighDesc (sg t : Nat → Nat) (n kap del gw hw rr : Nat) : Nat → Nat → Desc :=
  Desc.then (relDesc tape (sqRel (n / 2)))
    (Desc.then (addBPlusDesc tape sg (n / 2) kap del (n - n / 2 + rr - 1))
      (Desc.then (addCMinusDesc tape sg t n kap del gw hw rr) (relDesc tape (sqRel (n / 2)))))

theorem sqHighDesc_fits (sg t : Nat → Nat) (n kap del gw hw rr : Nat) (hkap : 2 ≤ kap)
    (hgw : 1 ≤ gw) : Desc.Fits (sqHighDesc tape sg t n kap del gw hw rr) :=
  (relDesc_fits tape _).then ((addBPlusDesc_fits tape sg _ kap del _).then
    ((addCMinusDesc_fits tape sg t n kap del gw hw rr hkap hgw).then (relDesc_fits tape _)))

/-- The records of `iqSqHigh`. -/
def sqHighK (n kap del gw hw rr : Nat) : Nat :=
  sqRel (n / 2) + (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1)) +
    (5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + (2 * kap + gw + rr - 3) +
      5 * (gw - 1) + 5 * (hw - 1) + sqRel (n / 2)))

theorem sqHighDesc_k (sg t : Nat → Nat) (n kap del gw hw rr p cb : Nat) :
    (sqHighDesc tape sg t n kap del gw hw rr p cb).k = sqHighK n kap del gw hw rr :=
  rfl

/-- **The target after `iqSqHigh`**: the square of the argument's high half, shifted by half
the width, added, and the square shifted by the whole width subtracted. -/
def sqHighVal (sg t : Nat → Nat) (n kap K gw hw rr X T : Nat) : Nat :=
  cmVal sg t n kap K gw hw rr (((X >>> (n / 2)) % 2 ^ (n / 2)) ^ 2)
    (digitsVal sg t n kap K (n - n / 2) rr ((((X >>> (n / 2)) % 2 ^ (n / 2)) ^ 2) >>> (n / 2)) 5
      (wrapVal (n / 2) kap (n / 2) K (((X >>> (n / 2)) % 2 ^ (n / 2)) ^ 2) T))

/-- The inputs on which `iqSqHigh` leaves no sign. -/
def sqHighOk (sg t : Nat → Nat) (n kap del K rr X T : Nat) : Prop :=
  wrapOk (n / 2) kap del (n / 2) K (((X >>> (n / 2)) % 2 ^ (n / 2)) ^ 2) T ∧
    cdigs5Ok (fun i ↦ 1 - sg i) t n kap del K (((X >>> (n / 2)) % 2 ^ (n / 2)) ^ 2)
      (digitsVal sg t n kap K (n - n / 2) rr
        ((((X >>> (n / 2)) % 2 ^ (n / 2)) ^ 2) >>> (n / 2)) 5
        (wrapVal (n / 2) kap (n / 2) K (((X >>> (n / 2)) % 2 ^ (n / 2)) ^ 2) T))

set_option maxHeartbeats 8000000 in
/-- **`iqSqHigh` on words**, called on the caller's wires, on an input without a sign: the
target becomes `sqHighVal`; every other register is left as it was. -/
theorem sqHigh_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del rr K gw hw xB pB vB tB cB zB gB hB cb vw cw zw tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, rr, K, gw, hw, xB, pB, vB, tB, cB, zB, gB, hB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hn : n / 2 + n / 2 = n) (hh : 2 ≤ n / 2) (hkap : 2 ≤ kap) (hkh : kap ≤ n / 2)
    (hdel : 2 ≤ del) (hdh : del ≤ n / 2) (htn : ∀ k < 5, t k + (n - n / 2 + rr) ≤ n)
    (hkw : ∀ k < 5, kap ≤ n - t k) (hdw : ∀ k < 5, del ≤ n - t k) (hth : ∀ k < 5, t k ≤ hw)
    (hhw : 2 ≤ hw) (hdg : ∀ k < 5, hw + t k ≤ gw) (hgw : ∀ k < 5, 2 ≤ gw - t k)
    (hgr : gw + rr ≤ n) (hvw : n ≤ vw) (hcw : n ≤ cw) (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (hzw3 : gw ≤ zw) (htot : sqHighK n kap del gw hw rr ≤ tot)
    (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim) (X T : Nat) (s : WState)
    (hs : s.pend = none) (hX : ∀ i < n + 1, s.word (xB + i) = X.testBit i)
    (hP : ∀ j < 2, s.word (pB + j) = false) (hV : ∀ i < vw, s.word (vB + i) = false)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false) (hG : ∀ i < gw, s.word (gB + i) = false)
    (hH : ∀ i < hw, s.word (hB + i) = false) (hR : ∀ k < tot, s.word (cb + k) = false)
    (hok : sqHighOk sg t n kap del K rr X T) :
    Shaped (exec iqGadgets ae dim true tape (dp + 10) (.call "iqSqHigh" args (.gen x)) env W s) s
      (sqHighDesc tape sg t n kap del gw hw rr s.pos cb)
      (seg tB n (sqHighVal sg t n kap K gw hw rr X T).testBit
        ((sqHighDesc tape sg t n kap del gw hw rr s.pos cb).F s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqSqHigh" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 9) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hP hV hT hC hZ hG hH hR
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  unfold sqHighK at htot
  have hQ : sqRel (n / 2) = n / 2 * (n / 2 + 3) / 2 - 1 := sqRel_eq (by omega)
  have hQ2 : 2 ≤ n / 2 * (n / 2 + 3) / 2 := by
    have h4 : 4 ≤ n / 2 * (n / 2 + 3) := by nlinarith
    omega
  have hrr := htn 0 (by omega)
  have hgw0 := hgw 0 (by omega)
  have L3 : Lay3 (xB + n / 2) (n / 2 + 1) tB n vB (2 * (n / 2)) cb tot := L.lay3 hn (by omega)
  -- the values
  obtain ⟨S, hSd⟩ : ∃ S : Nat, S = sqVal (n / 2) (X >>> (n / 2)) 0 := ⟨_, rfl⟩
  have hSv : S = ((X >>> (n / 2)) % 2 ^ (n / 2)) ^ 2 := by
    rw [hSd]
    exact sqVal_zero (by omega) _
  obtain ⟨T2, hT2⟩ : ∃ T2 : Nat, T2 = digitsVal sg t n kap K (n - n / 2) rr (S >>> (n / 2)) 5
      (wrapVal (n / 2) kap (n / 2) K S T) := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T3 : Nat, T3 = cmVal sg t n kap K gw hw rr S T2 := ⟨_, rfl⟩
  have hval : sqHighVal sg t n kap K gw hw rr X T = T3 := by
    rw [hT3, hT2, hSv]
    rfl
  have hok1 : wrapOk (n / 2) kap del (n / 2) K S T := by
    rw [hSv]
    exact hok.1
  have hok2 : cdigs5Ok (fun i ↦ 1 - sg i) t n kap del K S T2 := by
    rw [hT2, hSv]
    exact hok.2
  -- the word before, and the registers no part writes
  have hA0 : ∀ i < n / 2 + 1, g (xB + n / 2 + i) = (X >>> (n / 2)).testBit i := fun i hi ↦ by
    rw [Nat.testBit_shiftRight, Nat.add_assoc]
    exact hX _ (by omega)
  have hV0 : ∀ i < 2 * (n / 2), g (vB + i) = (0 : Nat).testBit i := fun i hi ↦ by
    rw [Nat.zero_testBit]
    exact hV i (by omega)
  have hoff : ∀ (sb : Nat) (w : Word) (A' T' V' : Nat) (Fc : Word → Word),
      Inv3 (xB + n / 2) (n / 2 + 1) tB n vB (2 * (n / 2)) cb tot sb g w A' T' V' Fc →
      (∀ j < 2, w (pB + j) = false) ∧ (∀ j < cw, w (cB + j) = false) ∧
        (∀ k < zw, w (zB + k) = false) ∧ (∀ i < gw, w (gB + i) = false) ∧
        ∀ i < hw, w (hB + i) = false := by
    intro sb w A' T' V' Fc inv
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun k hk ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [inv.off _ (by have := L.xP; omega) (by have := L.pT; omega) (by have := L.pV; omega)
        (by have := L.pR; omega)]
      exact hP j hj
    · rw [inv.off _ (by have := L.xC; omega) (by have := L.tC; omega) (by have := L.vC; omega)
        (by have := L.cR; omega)]
      exact hC j hj
    · rw [inv.off _ (by have := L.xZ; omega) (by have := L.tZ; omega) (by have := L.vZ; omega)
        (by have := L.zR; omega)]
      exact hZ k hk
    · rw [inv.off _ (by have := L.xG; omega) (by have := L.tG; omega) (by have := L.vG; omega)
        (by have := L.gR; omega)]
      exact hG i hi
    · rw [inv.off _ (by have := L.xH; omega) (by have := L.tH; omega) (by have := L.vH; omega)
        (by have := L.hR; omega)]
      exact hH i hi
  -- the words between the parts
  have inv0 : Inv3 (xB + n / 2) (n / 2 + 1) tB n vB (2 * (n / 2)) cb tot cb g g
      (X >>> (n / 2)) T 0 (fun R ↦ R) := Inv3.init hA0 hT hV0 hR
  obtain ⟨w1, hw1⟩ : ∃ w1 : Word, w1 = seg vB (2 * (n / 2)) S.testBit
      ((relDesc tape (sqRel (n / 2)) pos cb).F g) := ⟨_, rfl⟩
  have inv1 := inv0.wrV L3 (relDesc_fits tape (sqRel (n / 2)) pos cb)
    (by show cb + sqRel (n / 2) ≤ cb + tot; omega) S
  rw [← hw1] at inv1
  obtain ⟨w2, hw2⟩ : ∃ w2 : Word, w2 = seg tB n T2.testBit
      ((addBPlusDesc tape sg (n / 2) kap del (n - n / 2 + rr - 1) (pos + 2 * sqRel (n / 2))
        (cb + sqRel (n / 2))).F w1) := ⟨_, rfl⟩
  have inv2 := inv1.wrT L3 (addBPlusDesc_fits tape sg (n / 2) kap del (n - n / 2 + rr - 1)
    (pos + 2 * sqRel (n / 2)) (cb + sqRel (n / 2)))
    (by
      show cb + sqRel (n / 2) +
        (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))) ≤ cb + tot
      omega) T2
  rw [← hw2] at inv2
  obtain ⟨w3, hw3⟩ : ∃ w3 : Word, w3 = seg tB n T3.testBit
      ((addCMinusDesc tape sg t n kap del gw hw rr
        (pos + 2 * sqRel (n / 2) +
          (2 * (n / 2 + kap + del) - 1 + 2 * digits5R sg kap (n - n / 2 + rr - 1)))
        (cb + sqRel (n / 2) +
          (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))))).F w2) :=
    ⟨_, rfl⟩
  have inv3 := inv2.wrT L3 (addCMinusDesc_fits tape sg t n kap del gw hw rr hkap (by omega)
    (pos + 2 * sqRel (n / 2) +
      (2 * (n / 2 + kap + del) - 1 + 2 * digits5R sg kap (n - n / 2 + rr - 1)))
    (cb + sqRel (n / 2) +
      (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1)))))
    (by
      show cb + sqRel (n / 2) +
        (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))) +
        (5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + (2 * kap + gw + rr - 3) +
          5 * (gw - 1) + 5 * (hw - 1)) ≤ cb + tot
      omega) T3
  rw [← hw3] at inv3
  have inv4 := inv3.wrV L3 (relDesc_fits tape (sqRel (n / 2))
    (pos + 2 * sqRel (n / 2) +
      (2 * (n / 2 + kap + del) - 1 + 2 * digits5R sg kap (n - n / 2 + rr - 1)) +
      (cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * cmRel t kap gw hw rr))
    (cb + sqRel (n / 2) +
      (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))) +
      (5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + (2 * kap + gw + rr - 3) +
        5 * (gw - 1) + 5 * (hw - 1))))
    (by
      show cb + sqRel (n / 2) +
        (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))) +
        (5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + (2 * kap + gw + rr - 3) +
          5 * (gw - 1) + 5 * (hw - 1)) + sqRel (n / 2) ≤ cb + tot
      omega) (sqInvVal (n / 2) (X >>> (n / 2)) S)
  have hfin := inv4.final L3 hA0 (fun i hi ↦ by
    rw [hSd, sqInv_sq]
    exact hV0 i hi)
  have hrd0 := hoff _ _ _ _ _ _ inv0
  have hrd1 := hoff _ _ _ _ _ _ inv1
  have hrd2 := hoff _ _ _ _ _ _ inv2
  have hrd3 := hoff _ _ _ _ _ _ inv3
  -- the run
  rw [hval]
  unfold sqHighDesc
  rw [exec_seq]
  refine Shaped.bind (cb := cb) (Shaped.word (Rel.shaped tape (square_run ae dim tape (dp + 2) _
    (fun u ↦ u) _ _ (n / 2) (xB + n / 2) pB vB cB cb cw tot cb ?_ ?_ (by omega) (by omega)
    (L.sq (o := n / 2) (by omega) (by omega)) (Nat.le_refl _) (by omega) (X >>> (n / 2)) 0
    ⟨c, g, none, pos⟩ rfl (fun i hi ↦ hA0 i (by omega)) hrd0.1 hV0
    (fun j hj ↦ hrd0.2.1 j (by omega)) (fun k hk ↦ hR k (by omega)))) (hSd ▸ hw1.symm)) ?_
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.bind (Shaped.word (addBPlus_shaped ae dim tape (dp + 1) _ (fun u ↦ u) _ _ n n
    kap del rr K vB tB cB zB (cb + sqRel (n / 2)) cw zw (n - n / 2) _ sg t ?_ ?_
    (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
    (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
    (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
    (by simp [nexpr_eval, hD4]) rfl (by omega) hn rfl hkap hkh hdel hdh (by omega) htn
    (by omega) (by omega) hzw1 hzw2 (L.slice hvw rfl (by omega) (by omega)) S T
    ⟨_, w1, none, _⟩ rfl (fun i hi ↦ inv1.v i (by omega)) inv1.t hrd1.2.1 hrd1.2.2.1
    (fun k hk ↦ inv1.clr _ (Nat.le_add_right _ _) (by omega)) hok1) (hT2 ▸ hw2.symm)) ?_
  · simp [nexpr_eval]
    omega
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.bind (Shaped.word (addCMinus_shaped ae dim tape dp _ (fun u ↦ u) _ _ n kap del
    rr K gw hw vB tB cB zB gB hB
    (cb + sqRel (n / 2) + (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))))
    cw zw _ sg t ?_ ?_
    (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
    (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
    (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
    (by simp [nexpr_eval, hD4]) rfl hkap hdel
    (fun k hk ↦ by have := htn k hk; omega) hkw hdw hth hhw hdg hgw hgr hcw hzw1 hzw3 hzw2
    (L.cm hvw (by omega) (by omega)) S T2 ⟨_, w2, none, _⟩ rfl
    (fun i hi ↦ inv2.v i (by omega)) inv2.t hrd2.2.1 hrd2.2.2.1 hrd2.2.2.2.1 hrd2.2.2.2.2
    (fun k hk ↦ inv2.clr _ (Nat.le_add_right _ _) (by omega)) hok2) (hT3 ▸ hw3.symm)) ?_
  · simp [nexpr_eval]
    omega
  · exact fun u ↦ idxVar_eval ae u _
  refine Shaped.word (Rel.shaped tape (squareInv_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _
    (n / 2) (xB + n / 2) pB vB cB
    (cb + sqRel (n / 2) + (n / 2 + kap + del - 1 + 5 * (2 * (kap - 1) + (n - n / 2 + rr - 1))) +
      (5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + (2 * kap + gw + rr - 3) +
        5 * (gw - 1) + 5 * (hw - 1)))
    cw tot cb ?_ ?_ hh (by omega) (L.sq (o := n / 2) (by omega) (by omega)) (by omega) (by omega)
    (X >>> (n / 2)) S ⟨_, w3, none, _⟩ rfl (fun i hi ↦ inv3.a i (by omega)) hrd3.1 inv3.v
    (fun j hj ↦ hrd3.2.1 j (by omega))
    (fun k hk ↦ inv3.clr _ (Nat.le_add_right _ _) (by omega)))) hfin
  · simp [nexpr_eval]
    omega
  · exact fun u ↦ idxVar_eval ae u _

/-! ## The cross term -/

/-- The description of `iqSqCross`: the adder of the halves, the squarer, `iqAddBMinus`, the
inverse squarer, and the adder undone. -/
def sqCrossDesc (sg : Nat → Nat) (n kap del rr : Nat) : Nat → Nat → Desc :=
  Desc.then (relDesc tape (n / 2))
    (Desc.then (relDesc tape (sqRel (n / 2 + 1)))
      (Desc.then (addBMinusDesc tape sg (n / 2) kap del (n + 2 - n / 2 + rr - 1))
        (Desc.then (relDesc tape (sqRel (n / 2 + 1))) (relDesc tape (n / 2)))))

theorem sqCrossDesc_fits (sg : Nat → Nat) (n kap del rr : Nat) (hkap : 2 ≤ kap) :
    Desc.Fits (sqCrossDesc tape sg n kap del rr) :=
  (relDesc_fits tape _).then ((relDesc_fits tape _).then
    ((addBMinusDesc_fits tape sg _ kap del _ hkap).then
      ((relDesc_fits tape _).then (relDesc_fits tape _))))

/-- The records of `iqSqCross`. -/
def sqCrossK (n kap del rr : Nat) : Nat :=
  n / 2 + (sqRel (n / 2 + 1) +
    (3 * kap + n / 2 + del - 3 + 5 * (2 * (kap - 1) + (n + 2 - n / 2 + rr - 1)) +
      (sqRel (n / 2 + 1) + n / 2)))

theorem sqCrossDesc_k (sg : Nat → Nat) (n kap del rr p cb : Nat) :
    (sqCrossDesc tape sg n kap del rr p cb).k = sqCrossK n kap del rr :=
  rfl

/-- The square of the sum of the argument's halves. -/
def sqCrossS (n X : Nat) : Nat := ((X % 2 ^ (n / 2) + (X >>> (n / 2))) % 2 ^ (n / 2 + 1)) ^ 2

/-- **The target after `iqSqCross`**: the square of the sum of the argument's halves, shifted
by half the width, subtracted. -/
def sqCrossVal (sg t : Nat → Nat) (n kap K rr X T : Nat) : Nat :=
  digitsVal (fun i ↦ 1 - sg i) t n kap K (n + 2 - n / 2) rr (sqCrossS n X >>> (n / 2)) 5
    (wrapSubVal (n / 2) kap (n / 2) K (sqCrossS n X) T)

/-- The inputs on which `iqSqCross` leaves no sign. -/
def sqCrossOk (n kap del K X T : Nat) : Prop :=
  wrapOk (n / 2) kap del (n / 2) K (sqCrossS n X) (complCVal (n / 2 + n / 2) kap K T)

set_option maxHeartbeats 8000000 in
/-- **`iqSqCross` on words**, called on the caller's wires, on an input without a sign: the
target becomes `sqCrossVal`; the argument's high half, into which the low half is added for the
squarer, is restored, and every other register is left as it was. -/
theorem sqCross_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del rr K gw hw xB pB vB tB cB zB gB hB cb vw cw zw tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, rr, K, gw, hw, xB, pB, vB, tB, cB, zB, gB, hB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hn : n / 2 + n / 2 = n) (hh : 2 ≤ n / 2) (hkap : 2 ≤ kap) (hkh : kap ≤ n / 2)
    (hdel : 2 ≤ del) (hdh : del ≤ n / 2) (htn : ∀ k < 5, t k + (n + 2 - n / 2 + rr) ≤ n)
    (hvw : n + 2 ≤ vw) (hcw : n ≤ cw) (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (htot : sqCrossK n kap del rr ≤ tot)
    (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim) (X T : Nat) (s : WState)
    (hs : s.pend = none) (hX : ∀ i < n + 1, s.word (xB + i) = X.testBit i)
    (hP : ∀ j < 2, s.word (pB + j) = false) (hV : ∀ i < vw, s.word (vB + i) = false)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false) (hR : ∀ k < tot, s.word (cb + k) = false)
    (hok : sqCrossOk n kap del K X T) :
    Shaped (exec iqGadgets ae dim true tape (dp + 9) (.call "iqSqCross" args (.gen x)) env W s) s
      (sqCrossDesc tape sg n kap del rr s.pos cb)
      (seg tB n (sqCrossVal sg t n kap K rr X T).testBit
        ((sqCrossDesc tape sg n kap del rr s.pos cb).F s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqSqCross" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 8) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hP hV hT hC hZ hR
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  unfold sqCrossK at htot
  have hQ : sqRel (n / 2 + 1) = (n / 2 + 1) * (n / 2 + 1 + 3) / 2 - 1 := sqRel_eq (by omega)
  have hQ2 : 2 ≤ (n / 2 + 1) * (n / 2 + 1 + 3) / 2 := by
    have h4 : 4 ≤ (n / 2 + 1) * (n / 2 + 1 + 3) := by nlinarith
    omega
  have hrr := htn 0 (by omega)
  have L3 : Lay3 (xB + n / 2) (n / 2 + 1) tB n vB (2 * (n / 2 + 1)) cb tot :=
    L.lay3 hn (by omega)
  -- the values
  obtain ⟨A1, hA1⟩ : ∃ A1 : Nat, A1 = X % 2 ^ (n / 2) + (X >>> (n / 2)) := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : Nat, S = sqVal (n / 2 + 1) A1 0 := ⟨_, rfl⟩
  have hSv : S = sqCrossS n X := by
    rw [hSd, hA1]
    exact sqVal_zero (by omega) _
  obtain ⟨T2, hT2⟩ : ∃ T2 : Nat, T2 = digitsVal (fun i ↦ 1 - sg i) t n kap K (n + 2 - n / 2) rr
      (S >>> (n / 2)) 5 (wrapSubVal (n / 2) kap (n / 2) K S T) := ⟨_, rfl⟩
  obtain ⟨A5, hA5⟩ : ∃ A5 : Nat,
      A5 = cmplN (n / 2 + 1) (X % 2 ^ (n / 2) + cmplN (n / 2 + 1) A1) := ⟨_, rfl⟩
  have hval : sqCrossVal sg t n kap K rr X T = T2 := by
    rw [hT2, hSv]
    rfl
  have hok1 : wrapOk (n / 2) kap del (n / 2) K S (complCVal (n / 2 + n / 2) kap K T) := by
    rw [hSv]
    exact hok
  -- the word before, and the registers no part writes
  have hA0 : ∀ i < n / 2 + 1, g (xB + n / 2 + i) = (X >>> (n / 2)).testBit i := fun i hi ↦ by
    rw [Nat.testBit_shiftRight, Nat.add_assoc]
    exact hX _ (by omega)
  have hA0' : ∀ i < n / 2 + 1, g (xB + n / 2 + i) = A5.testBit i := fun i hi ↦ by
    have hinv := acc_inv 0 (n / 2) 1 X (X >>> (n / 2))
    unfold accVal at hinv
    rw [if_neg (show ¬ (1 - 0 = 0) by omega), if_pos rfl, ← hA1, ← hA5] at hinv
    exact (hA0 i hi).trans (testBit_of_mod_eq hinv hi).symm
  have hV0 : ∀ i < 2 * (n / 2 + 1), g (vB + i) = (0 : Nat).testBit i := fun i hi ↦ by
    rw [Nat.zero_testBit]
    exact hV i (by omega)
  have hoff : ∀ (sb : Nat) (w : Word) (A' T' V' : Nat) (Fc : Word → Word),
      Inv3 (xB + n / 2) (n / 2 + 1) tB n vB (2 * (n / 2 + 1)) cb tot sb g w A' T' V' Fc →
      (∀ i < n / 2, w (xB + i) = X.testBit i) ∧ (∀ j < 2, w (pB + j) = false) ∧
        (∀ j < cw, w (cB + j) = false) ∧ ∀ k < zw, w (zB + k) = false := by
    intro sb w A' T' V' Fc inv
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun k hk ↦ ?_⟩
    · rw [inv.off _ (by omega) (by have := L.xT; omega) (by have := L.xV; omega)
        (by have := L.xR; omega)]
      exact hX i (by omega)
    · rw [inv.off _ (by have := L.xP; omega) (by have := L.pT; omega) (by have := L.pV; omega)
        (by have := L.pR; omega)]
      exact hP j hj
    · rw [inv.off _ (by have := L.xC; omega) (by have := L.tC; omega) (by have := L.vC; omega)
        (by have := L.cR; omega)]
      exact hC j hj
    · rw [inv.off _ (by have := L.xZ; omega) (by have := L.tZ; omega) (by have := L.vZ; omega)
        (by have := L.zR; omega)]
      exact hZ k hk
  -- the words between the parts
  have inv0 : Inv3 (xB + n / 2) (n / 2 + 1) tB n vB (2 * (n / 2 + 1)) cb tot cb g g
      (X >>> (n / 2)) T 0 (fun R ↦ R) := Inv3.init hA0 hT hV0 hR
  obtain ⟨w1, hw1⟩ : ∃ w1 : Word, w1 = seg (xB + n / 2) (n / 2 + 1) A1.testBit
      ((relDesc tape (n / 2) pos cb).F g) := ⟨_, rfl⟩
  have inv1 := inv0.wrA L3 (relDesc_fits tape (n / 2) pos cb)
    (by show cb + n / 2 ≤ cb + tot; omega) A1
  rw [← hw1] at inv1
  obtain ⟨w2, hw2⟩ : ∃ w2 : Word, w2 = seg vB (2 * (n / 2 + 1)) S.testBit
      ((relDesc tape (sqRel (n / 2 + 1)) (pos + 2 * (n / 2)) (cb + n / 2)).F w1) := ⟨_, rfl⟩
  have inv2 := inv1.wrV L3 (relDesc_fits tape (sqRel (n / 2 + 1)) (pos + 2 * (n / 2))
    (cb + n / 2)) (by show cb + n / 2 + sqRel (n / 2 + 1) ≤ cb + tot; omega) S
  rw [← hw2] at inv2
  obtain ⟨w3, hw3⟩ : ∃ w3 : Word, w3 = seg tB n T2.testBit
      ((addBMinusDesc tape sg (n / 2) kap del (n + 2 - n / 2 + rr - 1)
        (pos + 2 * (n / 2) + 2 * sqRel (n / 2 + 1)) (cb + n / 2 + sqRel (n / 2 + 1))).F w2) :=
    ⟨_, rfl⟩
  have inv3 := inv2.wrT L3 (addBMinusDesc_fits tape sg (n / 2) kap del (n + 2 - n / 2 + rr - 1)
    hkap (pos + 2 * (n / 2) + 2 * sqRel (n / 2 + 1)) (cb + n / 2 + sqRel (n / 2 + 1)))
    (by
      show cb + n / 2 + sqRel (n / 2 + 1) +
        (3 * kap + n / 2 + del - 3 + 5 * (2 * (kap - 1) + (n + 2 - n / 2 + rr - 1))) ≤ cb + tot
      omega) T2
  rw [← hw3] at inv3
  obtain ⟨w4, hw4⟩ : ∃ w4 : Word, w4 = seg vB (2 * (n / 2 + 1))
      (sqInvVal (n / 2 + 1) A1 S).testBit
      ((relDesc tape (sqRel (n / 2 + 1))
        (pos + 2 * (n / 2) + 2 * sqRel (n / 2 + 1) +
          (2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * (kap - 1) +
            2 * digits5R (fun i ↦ 1 - sg i) kap (n + 2 - n / 2 + rr - 1)))
        (cb + n / 2 + sqRel (n / 2 + 1) +
          (3 * kap + n / 2 + del - 3 +
            5 * (2 * (kap - 1) + (n + 2 - n / 2 + rr - 1))))).F w3) := ⟨_, rfl⟩
  have inv4 := inv3.wrV L3 (relDesc_fits tape (sqRel (n / 2 + 1))
    (pos + 2 * (n / 2) + 2 * sqRel (n / 2 + 1) +
      (2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * (kap - 1) +
        2 * digits5R (fun i ↦ 1 - sg i) kap (n + 2 - n / 2 + rr - 1)))
    (cb + n / 2 + sqRel (n / 2 + 1) +
      (3 * kap + n / 2 + del - 3 + 5 * (2 * (kap - 1) + (n + 2 - n / 2 + rr - 1)))))
    (by
      show cb + n / 2 + sqRel (n / 2 + 1) +
        (3 * kap + n / 2 + del - 3 + 5 * (2 * (kap - 1) + (n + 2 - n / 2 + rr - 1))) +
        sqRel (n / 2 + 1) ≤ cb + tot
      omega) (sqInvVal (n / 2 + 1) A1 S)
  rw [← hw4] at inv4
  have inv5 := inv4.wrA L3 (relDesc_fits tape (n / 2)
    (pos + 2 * (n / 2) + 2 * sqRel (n / 2 + 1) +
      (2 * (kap - 1) + (2 * (n / 2 + kap + del) - 1) + 2 * (kap - 1) +
        2 * digits5R (fun i ↦ 1 - sg i) kap (n + 2 - n / 2 + rr - 1)) +
      2 * sqRel (n / 2 + 1))
    (cb + n / 2 + sqRel (n / 2 + 1) +
      (3 * kap + n / 2 + del - 3 + 5 * (2 * (kap - 1) + (n + 2 - n / 2 + rr - 1))) +
      sqRel (n / 2 + 1)))
    (by
      show cb + n / 2 + sqRel (n / 2 + 1) +
        (3 * kap + n / 2 + del - 3 + 5 * (2 * (kap - 1) + (n + 2 - n / 2 + rr - 1))) +
        sqRel (n / 2 + 1) + n / 2 ≤ cb + tot
      omega) A5
  have hfin := inv5.final L3 hA0' (fun i hi ↦ by
    rw [hSd, sqInv_sq]
    exact hV0 i hi)
  have hrd0 := hoff _ _ _ _ _ _ inv0
  have hrd1 := hoff _ _ _ _ _ _ inv1
  have hrd2 := hoff _ _ _ _ _ _ inv2
  have hrd3 := hoff _ _ _ _ _ _ inv3
  have hrd4 := hoff _ _ _ _ _ _ inv4
  -- the run
  rw [hval]
  unfold sqCrossDesc
  rw [exec_seq]
  refine Shaped.bind (cb := cb) (Rel.shaped tape (Rel.cast tape (padAdd_run ae dim tape (dp + 4)
    _ (fun u ↦ u) _ _ (n / 2) 1 xB (xB + n / 2) cB pB cb ?_ ?_ (by omega)
    (L.cross hn (by omega) (Nat.le_refl _) (by omega)) X (X >>> (n / 2)) ⟨c, g, none, pos⟩ rfl
    hrd0.1 hA0 (fun j hj ↦ hrd0.2.2.1 j (by omega)) (fun j hj ↦ hrd0.2.1 j (by omega))
    (fun k hk ↦ hR k (by omega))) (Nat.add_sub_cancel (n / 2) 1)
    (show _ = w1 by
      rw [hw1, hA1, Nat.add_sub_cancel]
      rfl))) ?_
  · simp [nexpr_eval]
  · intro z
    simp [nexpr_eval, triPad, idxVar]
  rw [exec_seq]
  refine Shaped.bind (Shaped.word (Rel.shaped tape (square_run ae dim tape (dp + 1) _
    (fun u ↦ u) _ _ (n / 2 + 1) (xB + n / 2) pB vB cB (cb + n / 2) cw tot cb ?_ ?_ (by omega)
    (by omega) (L.sq (o := n / 2) (by omega) (by omega)) (by omega) (by omega) A1 0
    ⟨_, w1, none, _⟩ rfl inv1.a hrd1.2.1 inv1.v (fun j hj ↦ hrd1.2.2.1 j (by omega))
    (fun k hk ↦ inv1.clr _ (Nat.le_add_right _ _) (by omega)))) (hSd ▸ hw2.symm)) ?_
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.bind (Shaped.word (addBMinus_shaped ae dim tape dp _ (fun u ↦ u) _ _ n (n + 2)
    kap del rr K vB tB cB zB (cb + n / 2 + sqRel (n / 2 + 1)) cw zw (n + 2 - n / 2) _ sg t ?_ ?_
    (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
    (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
    (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
    (by simp [nexpr_eval, hD4]) rfl (by omega) hn rfl hkap hkh hdel hdh (by omega) htn
    (by omega) (by omega) hzw1 hzw2 (L.slice hvw rfl (by omega) (by omega)) S T
    ⟨_, w2, none, _⟩ rfl (fun i hi ↦ inv2.v i (by omega)) inv2.t hrd2.2.2.1 hrd2.2.2.2
    (fun k hk ↦ inv2.clr _ (Nat.le_add_right _ _) (by omega)) hok1) (hT2 ▸ hw3.symm)) ?_
  · simp [nexpr_eval]
    omega
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.bind (Shaped.word (Rel.shaped tape (squareInv_run ae dim tape (dp + 1) _
    (fun u ↦ u) _ _ (n / 2 + 1) (xB + n / 2) pB vB cB
    (cb + n / 2 + sqRel (n / 2 + 1) +
      (3 * kap + n / 2 + del - 3 + 5 * (2 * (kap - 1) + (n + 2 - n / 2 + rr - 1))))
    cw tot cb ?_ ?_ (by omega) (by omega) (L.sq (o := n / 2) (by omega) (by omega)) (by omega)
    (by omega) A1 S ⟨_, w3, none, _⟩ rfl inv3.a hrd3.2.1 inv3.v
    (fun j hj ↦ hrd3.2.2.1 j (by omega))
    (fun k hk ↦ inv3.clr _ (Nat.le_add_right _ _) (by omega)))) hw4.symm) ?_
  · simp [nexpr_eval]
    omega
  · exact fun u ↦ idxVar_eval ae u _
  refine Rel.shaped tape (Rel.cast tape (padSub_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ _ _ _
    _ (n / 2) 1 xB (xB + n / 2) cB pB
    (cb + n / 2 + sqRel (n / 2 + 1) +
      (3 * kap + n / 2 + del - 3 + 5 * (2 * (kap - 1) + (n + 2 - n / 2 + rr - 1))) +
      sqRel (n / 2 + 1))
    ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (L.cross hn (by omega) (by omega) (by omega)) X A1
    ⟨_, w4, none, _⟩ rfl hrd4.1 inv4.a (fun j hj ↦ hrd4.2.2.1 j (by omega))
    (fun j hj ↦ hrd4.2.1 j (by omega))
    (fun k hk ↦ inv4.clr _ (Nat.le_add_right _ _) (by omega))) (Nat.add_sub_cancel (n / 2) 1)
    (Eq.trans (by
      rw [hA5, Nat.add_sub_cancel]
      rfl) hfin))
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _
  · simp [nexpr_eval]
    omega
  · intro z
    simp [nexpr_eval, triPad, idxVar]
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _

/-! ## The square-subtract -/

/-- The description of `iqSquareSub`: its three parts. -/
def squareSubDesc (sg t : Nat → Nat) (n kap del gw hw rr : Nat) : Nat → Nat → Desc :=
  Desc.then (sqLowDesc tape sg n kap del rr)
    (Desc.then (sqHighDesc tape sg t n kap del gw hw rr) (sqCrossDesc tape sg n kap del rr))

theorem squareSubDesc_fits (sg t : Nat → Nat) (n kap del gw hw rr : Nat) (hkap : 2 ≤ kap)
    (hgw : 1 ≤ gw) : Desc.Fits (squareSubDesc tape sg t n kap del gw hw rr) :=
  (sqLowDesc_fits tape sg n kap del rr hkap).then
    ((sqHighDesc_fits tape sg t n kap del gw hw rr hkap hgw).then
      (sqCrossDesc_fits tape sg n kap del rr hkap))

/-- The records of `iqSquareSub`. -/
def squareSubK (n kap del gw hw rr : Nat) : Nat :=
  sqLowK n kap del rr + (sqHighK n kap del gw hw rr + sqCrossK n kap del rr)

theorem squareSubDesc_k (sg t : Nat → Nat) (n kap del gw hw rr p cb : Nat) :
    (squareSubDesc tape sg t n kap del gw hw rr p cb).k = squareSubK n kap del gw hw rr :=
  rfl

/-- **The target after `iqSquareSub`**: the three parts one after the other. -/
def squareSubVal (sg t : Nat → Nat) (n kap K gw hw rr X T : Nat) : Nat :=
  sqCrossVal sg t n kap K rr X
    (sqHighVal sg t n kap K gw hw rr X (sqLowVal sg t n kap K rr X T))

/-- The inputs on which `iqSquareSub` leaves no sign. -/
def squareSubOk (sg t : Nat → Nat) (n kap del K gw hw rr X T : Nat) : Prop :=
  sqLowOk sg t n kap del K rr X T ∧
    sqHighOk sg t n kap del K rr X (sqLowVal sg t n kap K rr X T) ∧
    sqCrossOk n kap del K X (sqHighVal sg t n kap K gw hw rr X (sqLowVal sg t n kap K rr X T))

set_option maxHeartbeats 8000000 in
/-- **`iqSquareSub` on words**, called on the caller's wires, on an input without a sign.  With
the argument `X` on `n + 1` wires, the target `T`, and the pad, the square register, the
carries, the adder pad, `G`, `H` and the records clear, the target becomes `squareSubVal`;
every other register is left as it was, and the records hold the outcomes. -/
theorem squareSub_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del rr K gw hw xB pB vB tB cB zB gB hB cb vw cw zw tot : Nat) (sg t : Nat → Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, rr, K, gw, hw, xB, pB, vB, tB, cB, zB, gB, hB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (hE0 : (GExpr.var "tcE0").eval env ae = sg 0) (hE1 : (GExpr.var "tcE1").eval env ae = sg 1)
    (hE2 : (GExpr.var "tcE2").eval env ae = sg 2) (hE3 : (GExpr.var "tcE3").eval env ae = sg 3)
    (hE4 : (GExpr.var "tcE4").eval env ae = sg 4) (hD0 : (GExpr.var "tcD0").eval env ae = t 0)
    (hD1 : (GExpr.var "tcD1").eval env ae = t 1) (hD2 : (GExpr.var "tcD2").eval env ae = t 2)
    (hD3 : (GExpr.var "tcD3").eval env ae = t 3) (hD4 : (GExpr.var "tcD4").eval env ae = t 4)
    (hn : n / 2 + n / 2 = n) (hh : 2 ≤ n / 2) (hkap : 2 ≤ kap) (hkh : kap ≤ n / 2)
    (hdel : 2 ≤ del) (hdh : del ≤ n / 2) (htn : ∀ k < 5, t k + (n + 2 - n / 2 + rr) ≤ n)
    (hkw : ∀ k < 5, kap ≤ n - t k) (hdw : ∀ k < 5, del ≤ n - t k) (hth : ∀ k < 5, t k ≤ hw)
    (hhw : 2 ≤ hw) (hdg : ∀ k < 5, hw + t k ≤ gw) (hgw : ∀ k < 5, 2 ≤ gw - t k)
    (hgr : gw + rr ≤ n) (hvw : n + 2 ≤ vw) (hcw : n ≤ cw) (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (hzw3 : gw ≤ zw) (htot : squareSubK n kap del gw hw rr ≤ tot)
    (L : SSLay n vw cw zw gw hw tot xB pB vB tB cB zB gB hB cb dim) (X T : Nat) (s : WState)
    (hs : s.pend = none) (hX : ∀ i < n + 1, s.word (xB + i) = X.testBit i)
    (hP : ∀ j < 2, s.word (pB + j) = false) (hV : ∀ i < vw, s.word (vB + i) = false)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false) (hG : ∀ i < gw, s.word (gB + i) = false)
    (hH : ∀ i < hw, s.word (hB + i) = false) (hR : ∀ k < tot, s.word (cb + k) = false)
    (hok : squareSubOk sg t n kap del K gw hw rr X T) :
    Shaped (exec iqGadgets ae dim true tape (dp + 11) (.call "iqSquareSub" args (.gen x)) env W
        s) s (squareSubDesc tape sg t n kap del gw hw rr s.pos cb)
      (seg tB n (squareSubVal sg t n kap K gw hw rr X T).testBit
        ((squareSubDesc tape sg t n kap del gw hw rr s.pos cb).F s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqSquareSub" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 10) env W s hg0 (by decide) args x
    (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hP hV hT hC hZ hG hH hR
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  unfold squareSubK at htot
  have hQ : sqRel (n / 2) = n / 2 * (n / 2 + 3) / 2 - 1 := sqRel_eq (by omega)
  have hQ2 : 2 ≤ n / 2 * (n / 2 + 3) / 2 := by
    have h4 : 4 ≤ n / 2 * (n / 2 + 3) := by nlinarith
    omega
  have hgw0 := hgw 0 (by omega)
  have htnL : ∀ k < 5, t k + (n - n / 2 + rr) ≤ n := fun k hk ↦ by
    have := htn k hk
    omega
  have L3 : Lay3 (tB + n) 0 tB n (tB + n) 0 cb tot := L.lay1
  obtain ⟨T1, hT1⟩ : ∃ T1 : Nat, T1 = sqLowVal sg t n kap K rr X T := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2 : Nat, T2 = sqHighVal sg t n kap K gw hw rr X T1 := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T3 : Nat, T3 = sqCrossVal sg t n kap K rr X T2 := ⟨_, rfl⟩
  have hval : squareSubVal sg t n kap K gw hw rr X T = T3 := by
    rw [hT3, hT2, hT1]
    rfl
  have hok1 : sqLowOk sg t n kap del K rr X T := hok.1
  have hok2 : sqHighOk sg t n kap del K rr X T1 := by
    rw [hT1]
    exact hok.2.1
  have hok3 : sqCrossOk n kap del K X T2 := by
    rw [hT2, hT1]
    exact hok.2.2
  -- the registers no part writes
  have hoff : ∀ (sb : Nat) (w : Word) (A' T' V' : Nat) (Fc : Word → Word),
      Inv3 (tB + n) 0 tB n (tB + n) 0 cb tot sb g w A' T' V' Fc →
      (∀ i < n + 1, w (xB + i) = X.testBit i) ∧ (∀ j < 2, w (pB + j) = false) ∧
        (∀ i < vw, w (vB + i) = false) ∧ (∀ j < cw, w (cB + j) = false) ∧
        (∀ k < zw, w (zB + k) = false) ∧ (∀ i < gw, w (gB + i) = false) ∧
        ∀ i < hw, w (hB + i) = false := by
    intro sb w A' T' V' Fc inv
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun k hk ↦ ?_,
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [inv.off _ (by omega) (by have := L.xT; omega) (by omega) (by have := L.xR; omega)]
      exact hX i hi
    · rw [inv.off _ (by omega) (by have := L.pT; omega) (by omega) (by have := L.pR; omega)]
      exact hP j hj
    · rw [inv.off _ (by omega) (by have := L.vT; omega) (by omega) (by have := L.vR; omega)]
      exact hV i hi
    · rw [inv.off _ (by omega) (by have := L.tC; omega) (by omega) (by have := L.cR; omega)]
      exact hC j hj
    · rw [inv.off _ (by omega) (by have := L.tZ; omega) (by omega) (by have := L.zR; omega)]
      exact hZ k hk
    · rw [inv.off _ (by omega) (by have := L.tG; omega) (by omega) (by have := L.gR; omega)]
      exact hG i hi
    · rw [inv.off _ (by omega) (by have := L.tH; omega) (by omega) (by have := L.hR; omega)]
      exact hH i hi
  -- the words between the parts
  have inv0 : Inv3 (tB + n) 0 tB n (tB + n) 0 cb tot cb g g 0 T 0 (fun R ↦ R) :=
    Inv3.init (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hT
      (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hR
  obtain ⟨w1, hw1⟩ : ∃ w1 : Word, w1 = seg tB n T1.testBit
      ((sqLowDesc tape sg n kap del rr pos cb).F g) := ⟨_, rfl⟩
  have inv1 := inv0.wrT L3 (sqLowDesc_fits tape sg n kap del rr hkap pos cb)
    (by show cb + sqLowK n kap del rr ≤ cb + tot; omega) T1
  rw [← hw1] at inv1
  obtain ⟨w2, hw2⟩ : ∃ w2 : Word, w2 = seg tB n T2.testBit
      ((sqHighDesc tape sg t n kap del gw hw rr
        (pos + (sqLowDesc tape sg n kap del rr pos cb).n) (cb + sqLowK n kap del rr)).F w1) :=
    ⟨_, rfl⟩
  have inv2 := inv1.wrT L3 (sqHighDesc_fits tape sg t n kap del gw hw rr hkap (by omega)
    (pos + (sqLowDesc tape sg n kap del rr pos cb).n) (cb + sqLowK n kap del rr))
    (by show cb + sqLowK n kap del rr + sqHighK n kap del gw hw rr ≤ cb + tot; omega) T2
  rw [← hw2] at inv2
  have inv3 := inv2.wrT L3 (sqCrossDesc_fits tape sg n kap del rr hkap
    (pos + (sqLowDesc tape sg n kap del rr pos cb).n +
      (sqHighDesc tape sg t n kap del gw hw rr (pos + (sqLowDesc tape sg n kap del rr pos cb).n)
        (cb + sqLowK n kap del rr)).n)
    (cb + sqLowK n kap del rr + sqHighK n kap del gw hw rr))
    (by
      show cb + sqLowK n kap del rr + sqHighK n kap del gw hw rr + sqCrossK n kap del rr ≤
        cb + tot
      omega) T3
  have hfin := inv3.final L3 (fun i hi ↦ absurd hi (Nat.not_lt_zero i))
    (fun i hi ↦ absurd hi (Nat.not_lt_zero i))
  have hrd0 := hoff _ _ _ _ _ _ inv0
  have hrd1 := hoff _ _ _ _ _ _ inv1
  have hrd2 := hoff _ _ _ _ _ _ inv2
  -- the run
  rw [hval]
  unfold squareSubDesc
  rw [exec_seq]
  refine Shaped.bind (cb := cb) (Shaped.word (sqLow_run ae dim tape (dp + 1) _ (fun u ↦ u) _ _ n
    kap del rr K gw hw xB pB vB tB cB zB gB hB cb vw cw zw tot sg t ?_ ?_
    (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
    (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
    (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
    (by simp [nexpr_eval, hD4]) hn hh hkap hkh hdel hdh htnL (by omega) hcw hzw1 hzw2
    (by omega) L X T ⟨c, g, none, pos⟩ rfl hX hP hV hT hC hZ hR hok1) (hT1 ▸ hw1.symm)) ?_
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.bind (Shaped.word (sqHigh_run ae dim tape dp _ (fun u ↦ u) _ _ n kap del rr K gw
    hw xB pB vB tB cB zB gB hB (cb + sqLowK n kap del rr) vw cw zw
    (tot - sqLowK n kap del rr) sg t ?_ ?_
    (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
    (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
    (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
    (by simp [nexpr_eval, hD4]) hn hh hkap hkh hdel hdh htnL hkw hdw hth hhw hdg hgw hgr
    (by omega) hcw hzw1 hzw2 hzw3 (by omega) (L.recs (by omega) (by omega)) X T1
    ⟨_, w1, none, _⟩ rfl hrd1.1 hrd1.2.1 hrd1.2.2.1 inv1.t hrd1.2.2.2.1 hrd1.2.2.2.2.1
    hrd1.2.2.2.2.2.1 hrd1.2.2.2.2.2.2
    (fun k hk ↦ inv1.clr _ (Nat.le_add_right _ _) (by omega)) hok2) (hT2 ▸ hw2.symm)) ?_
  · simp [nexpr_eval]
    unfold sqLowK
    omega
  · exact fun u ↦ idxVar_eval ae u _
  refine Shaped.word (sqCross_run ae dim tape (dp + 1) _ (fun u ↦ u) _ _ n kap del rr K gw hw xB
    pB vB tB cB zB gB hB (cb + sqLowK n kap del rr + sqHighK n kap del gw hw rr) vw cw zw
    (tot - sqLowK n kap del rr - sqHighK n kap del gw hw rr) sg t ?_ ?_
    (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
    (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
    (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
    (by simp [nexpr_eval, hD4]) hn hh hkap hkh hdel hdh htn hvw hcw hzw1 hzw2 (by omega)
    (L.recs (by omega) (by omega)) X T2 ⟨_, w2, none, _⟩ rfl hrd2.1 hrd2.2.1 hrd2.2.2.1 inv2.t
    hrd2.2.2.2.1 hrd2.2.2.2.2.1 (fun k hk ↦ inv2.clr _ (Nat.le_add_right _ _) (by omega))
    hok3) (Eq.trans (by subst hT3; rfl) hfin)
  · simp [nexpr_eval]
    unfold sqLowK sqHighK
    omega
  · exact fun u ↦ idxVar_eval ae u _

#verify_clean addBPlus_shaped
#verify_clean wrapSub_shaped
#verify_clean addBMinus_shaped
#verify_clean addCMinus_shaped
#verify_clean sqLow_run
#verify_clean sqHigh_run
#verify_clean sqCross_run
#verify_clean squareSub_run

end FormalRV.Audit.IonQ.Compilation.Run
