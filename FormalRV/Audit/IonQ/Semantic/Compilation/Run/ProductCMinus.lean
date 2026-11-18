import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ProductC
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.HsG

/-!
# The run of the high half's subtraction on words

`iqAddCMinus` subtracts `K·S` from the target, `S` the high half of a square: the five wrap
digits with their signs flipped (`ProductC.addCDigits5_run`), then the bits of `S` that fell
off the top, collected in `H` (`HsG.hsCompute_run`), multiplied by `K` into `G`
(`gCompute_run`), subtracted from the target (`Slices.localSub_rel`), and `G` and `H` emptied
again.

* `CMLay`: the seven registers on the device.
* `cmH`, `cmG`, `cmVal`, `cmRel`, `cmRec`: the scratch values, the target after the gadget, its
  releases after the wrap digits and its records.
* `addCMinus_run`: **`iqAddCMinus`**: the target becomes `cmVal`, the registers `G` and `H` are
  clear before and after (`g_roundtrip`, `hs_roundtrip`), and the sign is the wrap digits'.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open GEWordContract (setRegN testBit_setRegN)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-! ## The registers -/

/-- **The registers of `iqAddCMinus` on the device**: the slice `[sB, sB + n)`, the target
`[tB, tB + n)`, the carries `[cB, cB + cw)`, the pad `[zB, zB + zw)`, the scratch registers
`G = [gB, gB + gw)` and `H = [hB, hB + hw)` and the records `[cb, cb + tot)`, pairwise
disjoint. -/
structure CMLay (n cw zw gw hw tot sB tB cB zB gB hB cb dim : Nat) : Prop where
  sLt : sB + n ≤ dim
  tLt : tB + n ≤ dim
  cLt : cB + cw ≤ dim
  zLt : zB + zw ≤ dim
  gLt : gB + gw ≤ dim
  hLt : hB + hw ≤ dim
  rLt : cb + tot ≤ dim
  dST : sB + n ≤ tB ∨ tB + n ≤ sB
  dSC : sB + n ≤ cB ∨ cB + cw ≤ sB
  dSZ : sB + n ≤ zB ∨ zB + zw ≤ sB
  dSG : sB + n ≤ gB ∨ gB + gw ≤ sB
  dSH : sB + n ≤ hB ∨ hB + hw ≤ sB
  dSR : sB + n ≤ cb ∨ cb + tot ≤ sB
  dTC : tB + n ≤ cB ∨ cB + cw ≤ tB
  dTZ : tB + n ≤ zB ∨ zB + zw ≤ tB
  dTG : tB + n ≤ gB ∨ gB + gw ≤ tB
  dTH : tB + n ≤ hB ∨ hB + hw ≤ tB
  dTR : tB + n ≤ cb ∨ cb + tot ≤ tB
  dCZ : cB + cw ≤ zB ∨ zB + zw ≤ cB
  dCG : cB + cw ≤ gB ∨ gB + gw ≤ cB
  dCH : cB + cw ≤ hB ∨ hB + hw ≤ cB
  dCR : cB + cw ≤ cb ∨ cb + tot ≤ cB
  dZG : zB + zw ≤ gB ∨ gB + gw ≤ zB
  dZH : zB + zw ≤ hB ∨ hB + hw ≤ zB
  dZR : zB + zw ≤ cb ∨ cb + tot ≤ zB
  dGH : gB + gw ≤ hB ∨ hB + hw ≤ gB
  dGR : gB + gw ≤ cb ∨ cb + tot ≤ gB
  dHR : hB + hw ≤ cb ∨ cb + tot ≤ hB

section Lay

variable {n cw zw gw hw tot sB tB cB zB gB hB cb dim : Nat}

/-- The slice into the target. -/
theorem CMLay.cLay (L : CMLay n cw zw gw hw tot sB tB cB zB gB hB cb dim) :
    SliceLay n n cw zw tot sB tB cB zB cb dim :=
  ⟨L.sLt, L.tLt, L.cLt, L.zLt, L.rLt, L.dST, L.dSC, L.dSZ, L.dSR, L.dTC, L.dTZ, L.dTR, L.dCZ,
    L.dCR, L.dZR⟩

/-- The slice into `H`, with some of the records. -/
theorem CMLay.hLay (L : CMLay n cw zw gw hw tot sB tB cB zB gB hB cb dim) {cb' r' : Nat}
    (h1 : cb ≤ cb') (h2 : cb' + r' ≤ cb + tot) : SliceLay n hw cw zw r' sB hB cB zB cb' dim :=
  { aLt := L.sLt
    tLt := L.hLt
    cLt := L.cLt
    zLt := L.zLt
    rLt := by have := L.rLt; omega
    sT := L.dSH
    sC := L.dSC
    sZ := L.dSZ
    sR := by have := L.dSR; omega
    tC := by have := L.dCH; omega
    tZ := by have := L.dZH; omega
    tR := by have := L.dHR; omega
    cZ := L.dCZ
    cR := by have := L.dCR; omega
    zR := by have := L.dZR; omega }

/-- `H` into `G`, with some of the records. -/
theorem CMLay.gLay (L : CMLay n cw zw gw hw tot sB tB cB zB gB hB cb dim) {cb' r' : Nat}
    (h1 : cb ≤ cb') (h2 : cb' + r' ≤ cb + tot) : SliceLay hw gw cw zw r' hB gB cB zB cb' dim :=
  { aLt := L.hLt
    tLt := L.gLt
    cLt := L.cLt
    zLt := L.zLt
    rLt := by have := L.rLt; omega
    sT := by have := L.dGH; omega
    sC := by have := L.dCH; omega
    sZ := by have := L.dZH; omega
    sR := by have := L.dHR; omega
    tC := by have := L.dCG; omega
    tZ := by have := L.dZG; omega
    tR := by have := L.dGR; omega
    cZ := L.dCZ
    cR := by have := L.dCR; omega
    zR := by have := L.dZR; omega }

/-- `G` into the target, with some of the records. -/
theorem CMLay.lLay (L : CMLay n cw zw gw hw tot sB tB cB zB gB hB cb dim) {cb' r' : Nat}
    (h1 : cb ≤ cb') (h2 : cb' + r' ≤ cb + tot) : SliceLay gw n cw zw r' gB tB cB zB cb' dim :=
  { aLt := L.gLt
    tLt := L.tLt
    cLt := L.cLt
    zLt := L.zLt
    rLt := by have := L.rLt; omega
    sT := by have := L.dTG; omega
    sC := by have := L.dCG; omega
    sZ := by have := L.dZG; omega
    sR := by have := L.dGR; omega
    tC := L.dTC
    tZ := L.dTZ
    tR := by have := L.dTR; omega
    cZ := L.dCZ
    cR := by have := L.dCR; omega
    zR := by have := L.dZR; omega }

end Lay

/-! ## The values -/

/-- `H` after its compute: the bits of `S` that fall off the top, digit by digit. -/
def cmH (sg t : Nat → Nat) (n hw S : Nat) : Nat :=
  chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) 5 0

/-- `G` after its compute: the constant times `H`. -/
def cmG (sg t : Nat → Nat) (n gw hw S : Nat) : Nat :=
  chainVal (fun i ↦ gVal (sg i) gw hw (t i) (cmH sg t n hw S)) 5 0

/-- **The target after `iqAddCMinus`**: the five wrap digits with their signs flipped, then `G`
subtracted. -/
def cmVal (sg t : Nat → Nat) (n kap K gw hw rr S T : Nat) : Nat :=
  localSubVal n kap K gw rr 0 (cmG sg t n gw hw S)
    (cdigsVal (fun i ↦ 1 - sg i) t n kap K S 5 T)

/-- The releases of `iqAddCMinus` after its wrap digits. -/
def cmRel (t : Nat → Nat) (kap gw hw rr : Nat) : Nat :=
  hs5R t hw + (g5R t gw + (2 * (kap - 1) + (gw + rr - 1) +
    (g5R (fun i ↦ t (4 - i)) gw + hs5R (fun i ↦ t (4 - i)) hw)))

/-- The records of `iqAddCMinus`, from the wire `cb` and the tape position `p`. -/
def cmRec (sg t : Nat → Nat) (n kap del gw hw rr cb p : Nat) (R : Word) : Word :=
  chainRec tape (fun i ↦ hsR (t (4 - i)) hw)
    (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 2 * 5 * (gw - 1) + 2 * kap + gw + rr - 3)
    0 (hw - 1)
    (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * hs5R t hw + 2 * g5R t gw +
      2 * (2 * (kap - 1) + (gw + rr - 1)) + 2 * g5R (fun i ↦ t (4 - i)) gw) 5
    (chainRec tape (fun i ↦ gw - t (4 - i) - 1)
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + 2 * kap + gw + rr - 3)
      0 (gw - 1)
      (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * hs5R t hw + 2 * g5R t gw +
        2 * (2 * (kap - 1) + (gw + rr - 1))) 5
      (seg (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1))
        (2 * (kap - 1) + (gw + rr - 1))
        (relOut tape
          (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * hs5R t hw + 2 * g5R t gw))
        (chainRec tape (fun i ↦ gw - t i - 1)
          (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1)) 0 (gw - 1)
          (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * hs5R t hw) 5
          (chainRec tape (fun i ↦ hsR (t i) hw) (cb + 5 * (3 * kap + n + del - 3)) 0 (hw - 1)
            (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del) 5
            (cdigsRec tape (fun i ↦ 1 - sg i) t n kap del cb 0 (3 * kap + n + del - 3) p 5
              R)))))

/-- The records of `iqAddCMinus` are a change of its `tot` records only. -/
theorem cmRec_recT (sg t : Nat → Nat) (n kap del gw hw rr cb p tot : Nat) (hkap : 2 ≤ kap)
    (hgw : 1 ≤ gw) (htot : tot = 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) +
      (2 * kap + gw + rr - 3) + 5 * (gw - 1) + 5 * (hw - 1)) :
    RecT cb tot (cmRec tape sg t n kap del gw hw rr cb p) := by
  have r1 : RecT cb tot
      (cdigsRec tape (fun i ↦ 1 - sg i) t n kap del cb 0 (3 * kap + n + del - 3) p 5) :=
    (cdigsRec_recT tape (fun i ↦ 1 - sg i) t n kap del cb 0 (3 * kap + n + del - 3) p hkap
      (fun j ↦ by omega) 5).mono (Nat.le_refl _) (by omega)
  have r2 : RecT cb tot (chainRec tape (fun i ↦ hsR (t i) hw) (cb + 5 * (3 * kap + n + del - 3))
      0 (hw - 1) (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del) 5) :=
    (chainRec_recT tape _ _ 0 _ _ (fun j ↦ hsR_le (t j) hw) 5).mono (by omega) (by omega)
  have r3 : RecT cb tot (chainRec tape (fun i ↦ gw - t i - 1)
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1)) 0 (gw - 1)
      (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * hs5R t hw) 5) :=
    (chainRec_recT tape _ _ 0 _ _ (fun j ↦ by show gw - t j - 1 ≤ gw - 1; omega) 5).mono
      (by omega) (by omega)
  have r4 : RecT cb tot (seg (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1))
      (2 * (kap - 1) + (gw + rr - 1))
      (relOut tape
        (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * hs5R t hw + 2 * g5R t gw))) :=
    RecT.ofSeg _ (by omega) (by omega)
  have r5 : RecT cb tot (chainRec tape (fun i ↦ gw - t (4 - i) - 1)
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + 2 * kap + gw + rr - 3)
      0 (gw - 1)
      (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * hs5R t hw + 2 * g5R t gw +
        2 * (2 * (kap - 1) + (gw + rr - 1))) 5) :=
    (chainRec_recT tape _ _ 0 _ _ (fun j ↦ by show gw - t (4 - j) - 1 ≤ gw - 1; omega) 5).mono
      (by omega) (by omega)
  have r6 : RecT cb tot (chainRec tape (fun i ↦ hsR (t (4 - i)) hw)
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 2 * 5 * (gw - 1) + 2 * kap + gw + rr - 3)
      0 (hw - 1)
      (p + cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * hs5R t hw + 2 * g5R t gw +
        2 * (2 * (kap - 1) + (gw + rr - 1)) + 2 * g5R (fun i ↦ t (4 - i)) gw) 5) :=
    (chainRec_recT tape _ _ 0 _ _ (fun j ↦ hsR_le (t (4 - j)) hw) 5).mono (by omega) (by omega)
  show RecT cb tot (fun R ↦ cmRec tape sg t n kap del gw hw rr cb p R)
  unfold cmRec
  exact RecT.comp r6 (RecT.comp r5 (RecT.comp r4 (RecT.comp r3 (RecT.comp r2 r1))))

/-! ## The gadget -/

set_option maxHeartbeats 8000000 in
/-- **`iqAddCMinus(n, kap, del, rr, K, gw, hw, sB, tB, cB, zB, gB, hB, cb)` on words**, called on
the caller's wires.  From the slice `S`, the target `T`, and clear carries, pad, `G`, `H` and
records, the target becomes `cmVal`, every other register is left as it was (`G` and `H`
clear again), and the records hold the outcomes.  The sign is the wrap digits'. -/
theorem addCMinus_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del rr K gw hw sB tB cB zB gB hB cb cw zw tot : Nat) (sg t : Nat → Nat)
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
    (hH : ∀ i < hw, s.word (hB + i) = false) (hR : ∀ k < tot, s.word (cb + k) = false) :
    SRel (exec iqGadgets ae dim true tape (dp + 9) (.call "iqAddCMinus" args (.gen x)) env W s) s
      (cdigs5Live tape (fun i ↦ 1 - sg i) t n kap del s.pos ∧
        relLive tape (s.pos + cdigs5Len (fun i ↦ 1 - sg i) t n kap del) (cmRel t kap gw hw rr))
      (cdigs5Cnt (fun i ↦ 1 - sg i) t n kap del + cmRel t kap gw hw rr)
      (cdigs5Bad tape (fun i ↦ 1 - sg i) t n kap del K S T s.pos)
      (seg tB n (cmVal sg t n kap K gw hw rr S T).testBit
        (cmRec tape sg t n kap del gw hw rr cb s.pos s.word))
      (cdigs5Len (fun i ↦ 1 - sg i) t n kap del + 2 * cmRel t kap gw hw rr) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqAddCMinus" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 8) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hS hT hC hZ hG hH hR
  simp [nexpr_eval] at hE0 hE1 hE2 hE3 hE4 hD0 hD1 hD2 hD3 hD4
  have hkn : kap ≤ n := by
    have := hkw 0 (by omega)
    omega
  have hgw2 : 2 ≤ gw := by
    have := hgw 0 (by omega)
    omega
  have hhg : hw ≤ gw := by
    have := hdg 0 (by omega)
    omega
  have hR' : ∀ v, cb ≤ v → v < cb + tot → g v = false := fun v h1 h2 ↦ by
    have := hR (v - cb) (by omega)
    rwa [show cb + (v - cb) = v by omega] at this
  -- the values
  obtain ⟨T5, hT5⟩ : ∃ T5 : Nat, T5 = cdigsVal (fun i ↦ 1 - sg i) t n kap K S 5 T := ⟨_, rfl⟩
  obtain ⟨H5, hH5⟩ : ∃ H5 : Nat, H5 = chainVal (fun i ↦ hsVal (sg i) (t i) n hw S) 5 0 :=
    ⟨_, rfl⟩
  obtain ⟨G5, hG5⟩ : ∃ G5 : Nat, G5 = chainVal (fun i ↦ gVal (sg i) gw hw (t i) H5) 5 0 :=
    ⟨_, rfl⟩
  obtain ⟨T6, hT6⟩ : ∃ T6 : Nat, T6 = localSubVal n kap K gw rr 0 G5 T5 := ⟨_, rfl⟩
  obtain ⟨G10, hG10⟩ : ∃ G10 : Nat,
      G10 = chainVal (fun i ↦ gVal (1 - sg (4 - i)) gw hw (t (4 - i)) H5) 5 G5 := ⟨_, rfl⟩
  obtain ⟨H10, hH10⟩ : ∃ H10 : Nat,
      H10 = chainVal (fun i ↦ hsVal (1 - sg (4 - i)) (t (4 - i)) n hw S) 5 H5 := ⟨_, rfl⟩
  have hval : cmVal sg t n kap K gw hw rr S T = T6 := by
    rw [hT6, hG5, hH5, hT5]
    rfl
  have bG10 : ∀ i < gw, G10.testBit i = false := fun i hi ↦ by
    have h := g_roundtrip sg t gw hw H5 0 (fun k hk ↦ hdg k hk)
    rw [← hG5, ← hG10] at h
    rw [testBit_of_mod_eq h hi]
    exact Nat.zero_testBit i
  have bH10 : ∀ i < hw, H10.testBit i = false := fun i hi ↦ by
    have h := hs_roundtrip sg t n hw S 0 hdh
    rw [← hH5, ← hH10] at h
    rw [testBit_of_mod_eq h hi]
    exact Nat.zero_testBit i
  -- the records of the six phases, and the tape positions between them
  obtain ⟨F1, hF1⟩ : ∃ F1 : Word → Word, F1 = cdigsRec tape (fun i ↦ 1 - sg i) t n kap del cb 0
      (3 * kap + n + del - 3) pos 5 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ p1 : Nat, p1 = pos + cdigs5Len (fun i ↦ 1 - sg i) t n kap del :=
    ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2 : Word → Word, F2 = chainRec tape (fun i ↦ hsR (t i) hw)
      (cb + 5 * (3 * kap + n + del - 3)) 0 (hw - 1) p1 5 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2 : Nat, p2 = p1 + 2 * hs5R t hw := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F3 : Word → Word, F3 = chainRec tape (fun i ↦ gw - t i - 1)
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1)) 0 (gw - 1) p2 5 := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p3 : Nat, p3 = p2 + 2 * g5R t gw := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F4 : Word → Word,
      F4 = seg (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1))
        (2 * (kap - 1) + (gw + rr - 1)) (relOut tape p3) := ⟨_, rfl⟩
  obtain ⟨p4, hp4⟩ : ∃ p4 : Nat, p4 = p3 + 2 * (2 * (kap - 1) + (gw + rr - 1)) := ⟨_, rfl⟩
  obtain ⟨F5, hF5⟩ : ∃ F5 : Word → Word, F5 = chainRec tape (fun i ↦ gw - t (4 - i) - 1)
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + 2 * kap + gw + rr - 3)
      0 (gw - 1) p4 5 := ⟨_, rfl⟩
  obtain ⟨p5, hp5⟩ : ∃ p5 : Nat, p5 = p4 + 2 * g5R (fun i ↦ t (4 - i)) gw := ⟨_, rfl⟩
  obtain ⟨F6, hF6⟩ : ∃ F6 : Word → Word, F6 = chainRec tape (fun i ↦ hsR (t (4 - i)) hw)
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 2 * 5 * (gw - 1) + 2 * kap + gw + rr - 3)
      0 (hw - 1) p5 5 := ⟨_, rfl⟩
  have rF1 : RecT cb (5 * (3 * kap + n + del - 3)) F1 := by
    rw [hF1]
    exact cdigsRec_recT tape _ t n kap del cb 0 _ pos hkap (fun j ↦ by omega) 5
  have rF2 : RecT (cb + 5 * (3 * kap + n + del - 3)) (5 * (hw - 1)) F2 := by
    rw [hF2]
    exact chainRec_recT tape _ _ 0 _ p1 (fun j ↦ hsR_le (t j) hw) 5
  have rF3 : RecT (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1)) (5 * (gw - 1)) F3 := by
    rw [hF3]
    exact chainRec_recT tape _ _ 0 _ p2 (fun j ↦ by show gw - t j - 1 ≤ gw - 1; omega) 5
  have rF4 : RecT (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1))
      (2 * (kap - 1) + (gw + rr - 1)) F4 := by
    rw [hF4]
    exact RecT.ofSeg _ (Nat.le_refl _) (Nat.le_refl _)
  have rF5 : RecT
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + 2 * kap + gw + rr - 3)
      (5 * (gw - 1)) F5 := by
    rw [hF5]
    exact chainRec_recT tape _ _ 0 _ p4
      (fun j ↦ by show gw - t (4 - j) - 1 ≤ gw - 1; omega) 5
  have rF6 : RecT
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 2 * 5 * (gw - 1) + 2 * kap + gw + rr - 3)
      (5 * (hw - 1)) F6 := by
    rw [hF6]
    exact chainRec_recT tape _ _ 0 _ p5 (fun j ↦ hsR_le (t (4 - j)) hw) 5
  have rF1' : RecT cb tot F1 := rF1.mono (Nat.le_refl _) (by omega)
  have rF2' : RecT cb tot F2 := rF2.mono (by omega) (by omega)
  have rF3' : RecT cb tot F3 := rF3.mono (by omega) (by omega)
  have rF4' : RecT cb tot F4 := rF4.mono (by omega) (by omega)
  have rF5' : RecT cb tot F5 := rF5.mono (by omega) (by omega)
  have rF6' : RecT cb tot F6 := rF6.mono (by omega) (by omega)
  have rFF : RecT cb tot (fun R ↦ F6 (F5 (F4 (F3 (F2 (F1 R)))))) :=
    RecT.comp rF6' (RecT.comp rF5' (RecT.comp rF4' (RecT.comp rF3' (RecT.comp rF2' rF1'))))
  have hFFoff : ∀ u, (u < cb ∨ cb + tot ≤ u) → F6 (F5 (F4 (F3 (F2 (F1 g))))) u = g u :=
    fun u h ↦ rFF.off g u h
  -- the words between the phases
  obtain ⟨w1, hw1⟩ : ∃ w1 : Word, w1 = seg tB n T5.testBit (F1 g) := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w2 : Word, w2 = seg hB hw H5.testBit (F2 w1) := ⟨_, rfl⟩
  obtain ⟨w3, hw3⟩ : ∃ w3 : Word, w3 = seg gB gw G5.testBit (F3 w2) := ⟨_, rfl⟩
  obtain ⟨w4, hw4⟩ : ∃ w4 : Word, w4 = seg tB n T6.testBit (F4 w3) := ⟨_, rfl⟩
  obtain ⟨w5, hw5⟩ : ∃ w5 : Word, w5 = seg gB gw G10.testBit (F5 w4) := ⟨_, rfl⟩
  -- off the three registers and the records, every word is the first
  have off1 : ∀ u, (u < tB ∨ tB + n ≤ u) → (u < cb ∨ cb + tot ≤ u) → w1 u = g u :=
    fun u h1 h4 ↦ by rw [hw1, seg_out h1, rF1'.off g u h4]
  have off2 : ∀ u, (u < tB ∨ tB + n ≤ u) → (u < hB ∨ hB + hw ≤ u) → (u < cb ∨ cb + tot ≤ u) →
      w2 u = g u := fun u h1 h2 h4 ↦ by rw [hw2, seg_out h2, rF2'.off w1 u h4, off1 u h1 h4]
  have off3 : ∀ u, (u < tB ∨ tB + n ≤ u) → (u < hB ∨ hB + hw ≤ u) → (u < gB ∨ gB + gw ≤ u) →
      (u < cb ∨ cb + tot ≤ u) → w3 u = g u := fun u h1 h2 h3 h4 ↦ by
    rw [hw3, seg_out h3, rF3'.off w2 u h4, off2 u h1 h2 h4]
  have off4 : ∀ u, (u < tB ∨ tB + n ≤ u) → (u < hB ∨ hB + hw ≤ u) → (u < gB ∨ gB + gw ≤ u) →
      (u < cb ∨ cb + tot ≤ u) → w4 u = g u := fun u h1 h2 h3 h4 ↦ by
    rw [hw4, seg_out h1, rF4'.off w3 u h4, off3 u h1 h2 h3 h4]
  have off5 : ∀ u, (u < tB ∨ tB + n ≤ u) → (u < hB ∨ hB + hw ≤ u) → (u < gB ∨ gB + gw ≤ u) →
      (u < cb ∨ cb + tot ≤ u) → w5 u = g u := fun u h1 h2 h3 h4 ↦ by
    rw [hw5, seg_out h3, rF5'.off w4 u h4, off4 u h1 h2 h3 h4]
  -- the records not yet used are clear
  have rec1 : ∀ v, cb + 5 * (3 * kap + n + del - 3) ≤ v → v < cb + tot → w1 v = false :=
    fun v h1 h2 ↦ by
      have := L.dTR
      rw [hw1, seg_out (by omega), rF1.off g v (by omega)]
      exact hR' v (by omega) h2
  have rec2 : ∀ v, cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) ≤ v → v < cb + tot →
      w2 v = false := fun v h1 h2 ↦ by
    have := L.dHR
    rw [hw2, seg_out (by omega), rF2.off w1 v (by omega)]
    exact rec1 v (by omega) h2
  have rec3 : ∀ v, cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) ≤ v →
      v < cb + tot → w3 v = false := fun v h1 h2 ↦ by
    have := L.dGR
    rw [hw3, seg_out (by omega), rF3.off w2 v (by omega)]
    exact rec2 v (by omega) h2
  have rec4 : ∀ v,
      cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + 2 * kap + gw + rr - 3 ≤ v →
      v < cb + tot → w4 v = false := fun v h1 h2 ↦ by
    have := L.dTR
    rw [hw4, seg_out (by omega), rF4.off w3 v (by omega)]
    exact rec3 v (by omega) h2
  have rec5 : ∀ v,
      cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 2 * 5 * (gw - 1) + 2 * kap + gw + rr - 3 ≤
        v → v < cb + tot → w5 v = false := fun v h1 h2 ↦ by
    have := L.dGR
    rw [hw5, seg_out (by omega), rF5.off w4 v (by omega)]
    exact rec4 v (by omega) h2
  -- the three registers, word by word
  have rT1 : ∀ i < n, w1 (tB + i) = T5.testBit i := fun i hi ↦ by rw [hw1, seg_at hi]
  have rT2 : ∀ i < n, w2 (tB + i) = T5.testBit i := fun i hi ↦ by
    have := L.dTH
    have := L.dTR
    rw [hw2, seg_out (by omega), rF2'.off w1 _ (by omega)]
    exact rT1 i hi
  have rT3 : ∀ i < n, w3 (tB + i) = T5.testBit i := fun i hi ↦ by
    have := L.dTG
    have := L.dTR
    rw [hw3, seg_out (by omega), rF3'.off w2 _ (by omega)]
    exact rT2 i hi
  have rH2 : ∀ i < hw, w2 (hB + i) = H5.testBit i := fun i hi ↦ by rw [hw2, seg_at hi]
  have rH3 : ∀ i < hw, w3 (hB + i) = H5.testBit i := fun i hi ↦ by
    have := L.dGH
    have := L.dHR
    rw [hw3, seg_out (by omega), rF3'.off w2 _ (by omega)]
    exact rH2 i hi
  have rH4 : ∀ i < hw, w4 (hB + i) = H5.testBit i := fun i hi ↦ by
    have := L.dTH
    have := L.dHR
    rw [hw4, seg_out (by omega), rF4'.off w3 _ (by omega)]
    exact rH3 i hi
  have rH5 : ∀ i < hw, w5 (hB + i) = H5.testBit i := fun i hi ↦ by
    have := L.dGH
    have := L.dHR
    rw [hw5, seg_out (by omega), rF5'.off w4 _ (by omega)]
    exact rH4 i hi
  have rG3 : ∀ i < gw, w3 (gB + i) = G5.testBit i := fun i hi ↦ by rw [hw3, seg_at hi]
  have rG4 : ∀ i < gw, w4 (gB + i) = G5.testBit i := fun i hi ↦ by
    have := L.dTG
    have := L.dGR
    rw [hw4, seg_out (by omega), rF4'.off w3 _ (by omega)]
    exact rG3 i hi
  have rT4 : ∀ i < n, w4 (tB + i) = T6.testBit i := fun i hi ↦ by rw [hw4, seg_at hi]
  have rT5 : ∀ i < n, w5 (tB + i) = T6.testBit i := fun i hi ↦ by
    have := L.dTG
    have := L.dTR
    rw [hw5, seg_out (by omega), rF5'.off w4 _ (by omega)]
    exact rT4 i hi
  have rG5 : ∀ i < gw, w5 (gB + i) = G10.testBit i := fun i hi ↦ by rw [hw5, seg_at hi]
  -- what each phase needs of the word before it
  have inv1 : SliceInv n cw zw tot sB cB zB cb 0 S g := ⟨hS, hC, hZ, fun k _ hk ↦ hR k hk⟩
  have hword2 : w1 = seg hB hw (0 : Nat).testBit w1 :=
    (seg_self fun i hi ↦ by
      have := L.dTH
      have := L.dHR
      rw [off1 _ (by omega) (by omega), hH i hi]
      exact (Nat.zero_testBit i).symm).symm
  have inv2 : SliceInv n cw zw (5 * (hw - 1)) sB cB zB (cb + 5 * (3 * kap + n + del - 3)) 0 S
      w1 := by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun k _ hk ↦ ?_⟩
    · have := L.dST
      have := L.dSR
      rw [off1 _ (by omega) (by omega)]
      exact hS j hj
    · have := L.dTC
      have := L.dCR
      rw [off1 _ (by omega) (by omega)]
      exact hC j hj
    · have := L.dTZ
      have := L.dZR
      rw [off1 _ (by omega) (by omega)]
      exact hZ j hj
    · exact rec1 _ (by omega) (by omega)
  have hword3 : w2 = seg gB gw (0 : Nat).testBit w2 :=
    (seg_self fun i hi ↦ by
      have := L.dTG
      have := L.dGH
      have := L.dGR
      rw [off2 _ (by omega) (by omega) (by omega), hG i hi]
      exact (Nat.zero_testBit i).symm).symm
  have inv3 : SliceInv hw cw zw (5 * (gw - 1)) hB cB zB
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1)) 0 H5 w2 := by
    refine ⟨rH2, fun j hj ↦ ?_, fun j hj ↦ ?_, fun k _ hk ↦ ?_⟩
    · have := L.dTC
      have := L.dCH
      have := L.dCR
      rw [off2 _ (by omega) (by omega) (by omega)]
      exact hC j hj
    · have := L.dTZ
      have := L.dZH
      have := L.dZR
      rw [off2 _ (by omega) (by omega) (by omega)]
      exact hZ j hj
    · exact rec2 _ (by omega) (by omega)
  have hC3 : ∀ j < cw, w3 (cB + j) = false := fun j hj ↦ by
    have := L.dTC
    have := L.dCH
    have := L.dCG
    have := L.dCR
    rw [off3 _ (by omega) (by omega) (by omega) (by omega)]
    exact hC j hj
  have hZ3 : ∀ j < zw, w3 (zB + j) = false := fun j hj ↦ by
    have := L.dTZ
    have := L.dZH
    have := L.dZG
    have := L.dZR
    rw [off3 _ (by omega) (by omega) (by omega) (by omega)]
    exact hZ j hj
  have hword5 : w4 = seg gB gw G5.testBit w4 := (seg_self rG4).symm
  have inv5 : SliceInv hw cw zw (5 * (gw - 1)) hB cB zB
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + 2 * kap + gw + rr - 3) 0
      H5 w4 := by
    refine ⟨rH4, fun j hj ↦ ?_, fun j hj ↦ ?_, fun k _ hk ↦ ?_⟩
    · have := L.dTC
      have := L.dCH
      have := L.dCG
      have := L.dCR
      rw [off4 _ (by omega) (by omega) (by omega) (by omega)]
      exact hC j hj
    · have := L.dTZ
      have := L.dZH
      have := L.dZG
      have := L.dZR
      rw [off4 _ (by omega) (by omega) (by omega) (by omega)]
      exact hZ j hj
    · exact rec4 _ (by omega) (by omega)
  have hword6 : w5 = seg hB hw H5.testBit w5 := (seg_self rH5).symm
  have inv6 : SliceInv n cw zw (5 * (hw - 1)) sB cB zB
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 2 * 5 * (gw - 1) + 2 * kap + gw + rr - 3)
      0 S w5 := by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun k _ hk ↦ ?_⟩
    · have := L.dST
      have := L.dSH
      have := L.dSG
      have := L.dSR
      rw [off5 _ (by omega) (by omega) (by omega) (by omega)]
      exact hS j hj
    · have := L.dTC
      have := L.dCH
      have := L.dCG
      have := L.dCR
      rw [off5 _ (by omega) (by omega) (by omega) (by omega)]
      exact hC j hj
    · have := L.dTZ
      have := L.dZH
      have := L.dZG
      have := L.dZR
      rw [off5 _ (by omega) (by omega) (by omega) (by omega)]
      exact hZ j hj
    · exact rec5 _ (by omega) (by omega)
  -- the last word, in order
  have hfinal : seg hB hw H10.testBit (F6 w5) =
      seg tB n T6.testBit (F6 (F5 (F4 (F3 (F2 (F1 g)))))) := by
    have agr1 : ∀ v, cb ≤ v → v < cb + tot → w1 v = F1 g v := fun v h1 h2 ↦ by
      have := L.dTR
      rw [hw1, seg_out (by omega)]
    have agr2 : ∀ v, cb ≤ v → v < cb + tot → w2 v = F2 (F1 g) v := fun v h1 h2 ↦ by
      have := L.dHR
      rw [hw2, seg_out (by omega)]
      exact rF2'.on w1 (F1 g) agr1 v h1 h2
    have agr3 : ∀ v, cb ≤ v → v < cb + tot → w3 v = F3 (F2 (F1 g)) v := fun v h1 h2 ↦ by
      have := L.dGR
      rw [hw3, seg_out (by omega)]
      exact rF3'.on w2 _ agr2 v h1 h2
    have agr4 : ∀ v, cb ≤ v → v < cb + tot → w4 v = F4 (F3 (F2 (F1 g))) v := fun v h1 h2 ↦ by
      have := L.dTR
      rw [hw4, seg_out (by omega)]
      exact rF4'.on w3 _ agr3 v h1 h2
    have agr5 : ∀ v, cb ≤ v → v < cb + tot → w5 v = F5 (F4 (F3 (F2 (F1 g)))) v :=
      fun v h1 h2 ↦ by
        have := L.dGR
        rw [hw5, seg_out (by omega)]
        exact rF5'.on w4 _ agr4 v h1 h2
    funext u
    by_cases hrec : cb ≤ u ∧ u < cb + tot
    · have := L.dHR
      have := L.dTR
      rw [seg_out (by omega), seg_out (by omega)]
      exact rF6'.on w5 _ agr5 u hrec.1 hrec.2
    · have hoff : u < cb ∨ cb + tot ≤ u := by omega
      by_cases hTu : tB ≤ u ∧ u < tB + n
      · have := L.dTH
        rw [seg_out (by omega), rF6'.off w5 u hoff, seg_in hTu.1 hTu.2]
        have h5 := rT5 (u - tB) (by omega)
        rw [show tB + (u - tB) = u by omega] at h5
        exact h5
      · have hTo : u < tB ∨ tB + n ≤ u := by omega
        by_cases hGu : gB ≤ u ∧ u < gB + gw
        · have := L.dGH
          rw [seg_out (by omega), rF6'.off w5 u hoff, seg_out hTo, hFFoff u hoff]
          have h5 := rG5 (u - gB) (by omega)
          rw [show gB + (u - gB) = u by omega] at h5
          have hg := hG (u - gB) (by omega)
          rw [show gB + (u - gB) = u by omega] at hg
          rw [h5, bG10 _ (by omega), hg]
        · by_cases hHu : hB ≤ u ∧ u < hB + hw
          · rw [seg_in hHu.1 hHu.2, bH10 _ (by omega), seg_out hTo, hFFoff u hoff]
            have hg := hH (u - hB) (by omega)
            rw [show hB + (u - hB) = u by omega] at hg
            exact hg.symm
          · rw [seg_out (by omega), rF6'.off w5 u hoff,
              off5 u hTo (by omega) (by omega) hoff, seg_out hTo, hFFoff u hoff]
  have hfin2 : seg tB n T6.testBit (F6 (F5 (F4 (F3 (F2 (F1 g)))))) =
      seg tB n (cmVal sg t n kap K gw hw rr S T).testBit
        (cmRec tape sg t n kap del gw hw rr cb pos g) := by
    rw [hval]
    simp only [cmRec, hF1, hF2, hF3, hF4, hF5, hF6, hp1, hp2, hp3, hp4, hp5]
  -- the run, phase by phase
  unfold SRel cmRel
  rw [exec_seq5]
  refine WRun.Is.congr
    (L := cdigs5Live tape (fun i ↦ 1 - sg i) t n kap del pos ∧
      relLive tape (pos + cdigs5Len (fun i ↦ 1 - sg i) t n kap del)
        (hs5R t hw + (g5R t gw + (2 * (kap - 1) + (gw + rr - 1) +
          (g5R (fun i ↦ t (4 - i)) gw + hs5R (fun i ↦ t (4 - i)) hw)))))
    (c := (Real.sqrt 2 / 2 : ℂ) ^ cdigs5Cnt (fun i ↦ 1 - sg i) t n kap del *
        sgn (cdigs5Bad tape (fun i ↦ 1 - sg i) t n kap del K S T pos) *
      (Real.sqrt 2 / 2 : ℂ) ^ (hs5R t hw + (g5R t gw + (2 * (kap - 1) + (gw + rr - 1) +
        (g5R (fun i ↦ t (4 - i)) gw + hs5R (fun i ↦ t (4 - i)) hw)))))
    (f := seg tB n T6.testBit (F6 (F5 (F4 (F3 (F2 (F1 g)))))))
    (n := cdigs5Len (fun i ↦ 1 - sg i) t n kap del +
      2 * (hs5R t hw + (g5R t gw + (2 * (kap - 1) + (gw + rr - 1) +
        (g5R (fun i ↦ t (4 - i)) gw + hs5R (fun i ↦ t (4 - i)) hw)))))
    (WRun.Is.bind
      (WRun.Is.congr (addCDigits5_run ae dim tape dp _ (fun u ↦ u) _ _ _ _ _ _ _ _ _ _ n kap del K
        sB tB cB zB cb cw zw n tot 0 (3 * kap + n + del - 3) (fun i ↦ 1 - sg i) t
        (fun k ↦ cb + k * (3 * kap + n + del - 3)) ?_ ?_ ?_ ?_ ?_ ?_ (fun j ↦ by omega) ?_ ?_ ?_
        ?_ ?_ hd (fun k hk ↦ Nat.sub_le n (t k)) hkap hkw hdel hdw
        (fun k hk ↦ Nat.le_trans (Nat.sub_le n (t k)) hncw) hzw1 L.cLay (by omega) S T g inv1
        ⟨c, g, none, pos⟩ rfl (seg_self hT).symm) Iff.rfl (fun _ ↦ rfl)
        (fun _ ↦ show _ = w1 by simp only [hw1, hT5, hF1]) rfl)
      (fun _ ↦ ?_)) Iff.rfl (fun _ ↦ ?_) (fun _ ↦ hfin2) rfl
  · simp [nexpr_eval, hE0, hD0]
  · simp [nexpr_eval, hE1, hD1]
  · simp [nexpr_eval, hE2, hD2]
  · simp [nexpr_eval, hE3, hD3]
  · simp [nexpr_eval, hE4, hD4]
  · intro k hk
    show cb + k * (3 * kap + n + del - 3) = cb + (0 + k * (3 * kap + n + del - 3))
    omega
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · exact fun u ↦ idxVar_eval ae u _
  · -- the five phases after the wrap digits
    rw [exec_seq]
    refine Rel.bind tape (Rel.word tape (f' := w2) (hsCompute_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _ n hw sB hB cB zB
      (cb + 5 * (3 * kap + n + del - 3)) cw zw (5 * (hw - 1)) sg t ?_ ?_
      (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
      (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
      (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
      (by simp [nexpr_eval, hD4]) hd hdh hhw (by omega) (by omega)
      (L.hLay (by omega) (by omega)) (Nat.le_refl _) S 0 w1 inv2 ⟨_, w1, none, _⟩ rfl
      hword2) (by simp only [hw2, hH5, hF2, hp1])) ?_
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine Rel.bind tape (Rel.word tape (f' := w3) (gCompute_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _ gw hw hB gB cB zB
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1)) cw zw (5 * (gw - 1)) sg t ?_ ?_
      (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
      (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
      (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
      (by simp [nexpr_eval, hD4]) hdg hgw (by omega) hzw3 (L.gLay (by omega) (by omega))
      (Nat.le_refl _) H5 0 w2 inv3 ⟨_, w2, none, _⟩ rfl hword3)
      (by simp only [hw3, hG5, hF3, hp2, hp1])) ?_
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine Rel.bind tape (Rel.word tape (f' := w4) (localSub_rel ae dim tape (dp + 2) _ (fun u ↦ u) _ _ n kap K gw rr gB
      tB 0 cB zB (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1)) cw zw ?_ ?_
      hkap hkn (by omega) (by omega) (by omega) (by omega) hzw1 hzw4
      (L.lLay (by omega) (by omega)) G5 T5 ⟨_, w3, none, _⟩ rfl rG3 rT3 hC3 hZ3
      (fun k hk ↦ rec3 _ (by omega) (by omega)))
      (by simp only [hw4, hT6, hF4, hp3, hp2, hp1])) ?_
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine Rel.bind tape (Rel.word tape (f' := w5) (gUncompute_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _ gw hw hB gB cB
      zB (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 5 * (gw - 1) + 2 * kap + gw + rr - 3)
      cw zw (5 * (gw - 1)) sg t ?_ ?_
      (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
      (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
      (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
      (by simp [nexpr_eval, hD4]) hdg hgw (by omega) hzw3 (L.gLay (by omega) (by omega))
      (Nat.le_refl _) H5 G5 w4 inv5 ⟨_, w4, none, _⟩ rfl hword5)
      (by simp only [hw5, hG10, hF5, hp4, hp3, hp2, hp1])) ?_
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    refine Rel.word tape (f' := seg tB n T6.testBit (F6 (F5 (F4 (F3 (F2 (F1 g)))))))
      (hsUncompute_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _ n hw sB hB cB zB
      (cb + 5 * (3 * kap + n + del - 3) + 5 * (hw - 1) + 2 * 5 * (gw - 1) + 2 * kap + gw + rr - 3)
      cw zw (5 * (hw - 1)) sg t ?_ ?_
      (by simp [nexpr_eval, hE0]) (by simp [nexpr_eval, hE1]) (by simp [nexpr_eval, hE2])
      (by simp [nexpr_eval, hE3]) (by simp [nexpr_eval, hE4]) (by simp [nexpr_eval, hD0])
      (by simp [nexpr_eval, hD1]) (by simp [nexpr_eval, hD2]) (by simp [nexpr_eval, hD3])
      (by simp [nexpr_eval, hD4]) hd hdh hhw (by omega) (by omega)
      (L.hLay (by omega) (by omega)) (Nat.le_refl _) S H5 w5 inv6 ⟨_, w5, none, _⟩ rfl
      hword6)
      ((show _ = seg hB hw H10.testBit (F6 w5) by
        simp only [hH10, hF6, hp5, hp4, hp3, hp2, hp1]).trans hfinal)
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
  · rw [pow_add]
    ring

#verify_clean addCMinus_run

end FormalRV.Audit.IonQ.Compilation.Run
