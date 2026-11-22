import FormalRV.Audit.IonQ.Semantic.Compilation.Run.AffineAdd

/-!
# The point addition is live on the all-false tape

A run is zero on a tape whose tags disagree with its outcomes; the descriptions name the tapes
on which a run is live.  Every condition the point addition's descriptions put on the tape is an
equality of two of its bits, so the tape whose bits are all `false` (`falseTape`) is live for
each of them: some tape is live, as `Exact/Contracts.IqAdd` asks.

* `wrapLive_false`, `cdigLive_false`, `cdigs5Live_false`, `parLive_false`, `live5_false`: the
  conditions;
* `…Desc_live`, `…Part_live`: the descriptions and the parts of `iqAffineAdd`;
* `affDesc_live`: the chain's description; `pfLive_false`: the repair's steps.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.Shared.MeasAdder

/-- The tape whose bits are all `false`. -/
def falseTape : Nat → Bool := fun _ ↦ false

theorem falseTape_eq (i j : Nat) : falseTape i = falseTape j := rfl

/-! ## The conditions -/

theorem relLive_false (p r : Nat) : relLive falseTape p r := fun _ _ ↦ rfl

theorem wrapLive_false (w kap del p : Nat) : wrapLive w kap del falseTape p :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl, fun _ _ ↦ rfl⟩

theorem cdigLive_false (sg n kap del d p : Nat) : cdigLive falseTape sg n kap del d p := by
  unfold cdigLive
  split
  · exact wrapLive_false _ _ _ _
  · exact ⟨fun _ _ ↦ rfl, wrapLive_false _ _ _ _, fun _ _ ↦ rfl⟩

theorem cdigs5Live_false (sg t : Nat → Nat) (n kap del p : Nat) :
    cdigs5Live falseTape sg t n kap del p :=
  ⟨cdigLive_false _ _ _ _ _ _, cdigLive_false _ _ _ _ _ _, cdigLive_false _ _ _ _ _ _,
    cdigLive_false _ _ _ _ _ _, cdigLive_false _ _ _ _ _ _⟩

theorem parLive_false (p : Nat) (R : Word) (hR : ∀ u, R u = false) (cbX T : Nat) :
    ∀ n, parLive falseTape p R cbX T n
  | 0 => trivial
  | n + 1 => ⟨parLive_false p R hR cbX T n, fun _ ↦ (hR _).symm⟩

theorem live5_false (p : Nat) (R : Word) (hR : ∀ u, R u = false) (cbC nb tx ty t3 : Nat)
    {Q : Prop} (hQ : Q) : live5 falseTape p R cbC nb tx ty t3 Q :=
  ⟨parLive_false _ R hR _ _ _, parLive_false _ R hR _ _ _, parLive_false _ R hR _ _ _,
    parLive_false _ R hR _ _ _, parLive_false _ R hR _ _ _, hQ⟩

/-- **Each step of the phase repair is live** when the records it reads are clear. -/
theorem pfLive_false (L cbC nb : Nat) (f : Word) (hf : ∀ u, f u = false)
    (TX TY T3 UX UY U3 : Nat → Nat) (k p : Nat) : pfLive falseTape L cbC nb f TX TY T3 UX UY U3 k p :=
  ⟨relLive_false _ _, live5_false _ f hf _ _ _ _ _ (live5_false _ f hf _ _ _ _ _ trivial)⟩

/-- On the all-false tape the clearings' outcomes are all `false`. -/
theorem stepsO_false : ∀ (ss : List AStep) (p lo cx u : Nat), stepsO falseTape ss p lo cx u = false
  | [], _, _, _, _ => rfl
  | .part _ A :: ss, p, lo, cx, u => stepsO_false ss _ _ cx u
  | .clear _ _ n :: ss, p, lo, cx, u => by
      show (if u < cx + n then falseTape _ else stepsO falseTape ss (p + 2 * n) lo (cx + n) u) = false
      split
      · rfl
      · exact stepsO_false ss _ _ _ u

/-! ## The descriptions -/

theorem slotDesc_live (r w : Nat) : Desc.Live (slotDesc falseTape r w) :=
  fun _ _ ↦ relLive_false _ _

theorem wrapDesc_live (w kap del : Nat) : Desc.Live (wrapDesc falseTape w kap del) :=
  fun _ _ ↦ wrapLive_false _ _ _ _

theorem subAtDesc_live (n kap del : Nat) : Desc.Live (subAtDesc falseTape n kap del) :=
  fun _ _ ↦ ⟨fun _ _ ↦ rfl, wrapLive_false _ _ _ _, fun _ _ ↦ rfl⟩

theorem negDesc_live (kap tau : Nat) : Desc.Live (negDesc falseTape kap tau) :=
  fun _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem wrapSubDesc_live (w kap del : Nat) : Desc.Live (wrapSubDesc falseTape w kap del) :=
  fun _ _ ↦ ⟨fun _ _ ↦ rfl, wrapLive_false _ _ _ _, fun _ _ ↦ rfl⟩

theorem addBPlusDesc_live (sg : Nat → Nat) (h kap del m : Nat) :
    Desc.Live (addBPlusDesc falseTape sg h kap del m) :=
  fun _ _ ↦ ⟨wrapLive_false _ _ _ _, relLive_false _ _⟩

theorem addBMinusDesc_live (sg : Nat → Nat) (h kap del m : Nat) :
    Desc.Live (addBMinusDesc falseTape sg h kap del m) :=
  fun p cb ↦ ⟨wrapSubDesc_live _ _ _ p cb, relLive_false _ _⟩

theorem addCMinusDesc_live (sg t : Nat → Nat) (n kap del gw hw rr : Nat) :
    Desc.Live (addCMinusDesc falseTape sg t n kap del gw hw rr) :=
  fun _ _ ↦ ⟨cdigs5Live_false _ _ _ _ _ _, relLive_false _ _⟩

theorem squareSubDesc_live (sg t : Nat → Nat) (n kap del gw hw rr : Nat) :
    Desc.Live (squareSubDesc falseTape sg t n kap del gw hw rr) :=
  ((relDesc_live _ falseTape_eq _).then ((addBPlusDesc_live _ _ _ _ _).then
      ((wrapSubDesc_live _ _ _).then (relDesc_live _ falseTape_eq _)))).then
    (((relDesc_live _ falseTape_eq _).then ((addBPlusDesc_live _ _ _ _ _).then
      ((addCMinusDesc_live _ _ _ _ _ _ _ _).then (relDesc_live _ falseTape_eq _)))).then
    ((relDesc_live _ falseTape_eq _).then ((relDesc_live _ falseTape_eq _).then
      ((addBMinusDesc_live _ _ _ _ _).then ((relDesc_live _ falseTape_eq _).then
        (relDesc_live _ falseTape_eq _))))))

theorem divAddDesc_live (n kap del : Nat) : Desc.Live (divAddDesc falseTape n kap del) :=
  (wrapDesc_live _ _ _).then (relDesc_live _ falseTape_eq _)

theorem divStepDesc_live (n kap del tau fix : Nat) :
    Desc.Live (divStepDesc falseTape n kap del tau fix) := by
  unfold divStepDesc
  split
  · exact divAddDesc_live _ _ _
  · exact (relDesc_live _ falseTape_eq _).then (divAddDesc_live _ _ _)

theorem mulStepDesc_live (n kap del tau fix : Nat) :
    Desc.Live (mulStepDesc falseTape n kap del tau fix) := by
  refine (relDesc_live _ falseTape_eq _).then ?_
  unfold mulTailDesc
  split
  · exact wrapDesc_live _ _ _
  · exact (wrapDesc_live _ _ _).then (relDesc_live _ falseTape_eq _)

theorem gcdGroupDesc_live (n pad tr j : Nat) : Desc.Live (gcdGroupDesc falseTape n pad tr j) :=
  (slotDesc_live _ _).then ((slotDesc_live _ _).then (slotDesc_live _ _))

theorem gcdUngroupDesc_live (n pad tr j : Nat) :
    Desc.Live (gcdUngroupDesc falseTape n pad tr j) :=
  (slotDesc_live _ _).then ((slotDesc_live _ _).then (slotDesc_live _ _))

theorem gcdRecordDesc_live (n pad tr nG : Nat) : Desc.Live (gcdRecordDesc falseTape n pad tr nG) :=
  (relDesc_live _ falseTape_eq _).then (Desc.Live.iter (fun _ ↦ gcdGroupDesc_live _ _ _ _) _)

theorem gcdUnrecordDesc_live (n pad tr nG : Nat) :
    Desc.Live (gcdUnrecordDesc falseTape n pad tr nG) :=
  (gcdUngroupDesc_live _ _ _ _).then ((Desc.Live.iter (fun _ ↦ gcdUngroupDesc_live _ _ _ _) _).then
    (relDesc_live _ falseTape_eq _))

/-! ## The parts -/

theorem divGroupPart_live (n kap del tau nFix K M uB wB zB aB bB j : Nat) :
    Desc.Live (divGroupPart falseTape n kap del tau nFix K M uB wB zB aB bB j).G :=
  Part.iter_live (S := fun t ↦ divPart falseTape n kap del tau (nFix + 1 - (3 * j + t)) K aB bB
    (zB + 2 * t) (zB + 2 * t + 1)) (fun _ ↦ (divStepDesc_live _ _ _ _ _).inSlot _) 3

theorem mulGroupPart_live (n kap del tau nFix K M uB wB zB aB bB j : Nat) :
    Desc.Live (mulGroupPart falseTape n kap del tau nFix K M uB wB zB aB bB j).G :=
  Part.iter_live (S := fun t ↦ mulPart falseTape n kap del tau (nFix + 1 - (3 * j + 2 - t)) K aB
    bB (zB + 4 - 2 * t) (zB + 5 - 2 * t)) (fun _ ↦ (mulStepDesc_live _ _ _ _ _).inSlot _) 3

theorem gcdDivPart_live (n kap del tau nFix K M nG uB wB zB aB bB : Nat) :
    Desc.Live (gcdDivPart falseTape n kap del tau nFix K M nG uB wB zB aB bB).G :=
  ((divStepDesc_live _ _ _ _ _).inSlot _).then (((divStepDesc_live _ _ _ _ _).inSlot _).then
    (Part.iter_live (S := fun k ↦ divGroupPart falseTape n kap del tau nFix K M uB wB zB aB bB
      (1 + k)) (fun _ ↦ divGroupPart_live _ _ _ _ _ _ _ _ _ _ _ _ _) _))

theorem gcdMulPart_live (n kap del tau nFix K M nG uB wB zB aB bB : Nat) :
    Desc.Live (gcdMulPart falseTape n kap del tau nFix K M nG uB wB zB aB bB).G :=
  ((mulStepDesc_live _ _ _ _ _).inSlot _).then (((mulStepDesc_live _ _ _ _ _).inSlot _).then
    (((mulStepDesc_live _ _ _ _ _).inSlot _).then
      ((Part.iter_live (S := fun k ↦ mulGroupPart falseTape n kap del tau nFix K M uB wB zB aB bB
        (nG - 1 - (1 + k))) (fun _ ↦ mulGroupPart_live _ _ _ _ _ _ _ _ _ _ _ _ _) _).then
        (((mulStepDesc_live _ _ _ _ _).inSlot _).then ((mulStepDesc_live _ _ _ _ _).inSlot _)))))

/-! ## The chain -/

/-- **Every part of the point addition is live** on the all-false tape. -/
theorem affDesc_live (ae : ArrEnv) (nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid
    bRec bRpl bSq vw zw wi tOff : Nat) (sg t : Nat → Nat) :
    stepsLive (affDesc ae falseTape nb gM w0 wWin kap del tau rho K gPad gTr gG gFix gwid hwid bRec
      bRpl bSq vw zw wi tOff sg t) := by
  simp only [affSteps, stepsLive]
  exact ⟨relDesc_live _ falseTape_eq _, subAtDesc_live _ _ _, subAtDesc_live _ _ _,
    (gcdRecordDesc_live _ _ _ _).inSlot _,
    (gcdDivPart_live _ _ _ _ _ _ _ _ _ _ _ _ _).inSlot _, (gcdUnrecordDesc_live _ _ _ _).inSlot _,
    wrapDesc_live _ _ _, relDesc_live _ falseTape_eq _, wrapDesc_live _ _ _,
    (squareSubDesc_live _ _ _ _ _ _ _ _).inSlot _, wrapDesc_live _ _ _,
    (gcdRecordDesc_live _ _ _ _).inSlot _, (gcdMulPart_live _ _ _ _ _ _ _ _ _ _ _ _ _).inSlot _,
    (gcdUnrecordDesc_live _ _ _ _).inSlot _, relDesc_live _ falseTape_eq _, subAtDesc_live _ _ _,
    subAtDesc_live _ _ _, negDesc_live _ _, trivial⟩

#verify_clean stepsO_false
#verify_clean pfLive_false
#verify_clean squareSubDesc_live
#verify_clean gcdDivPart_live
#verify_clean gcdMulPart_live
#verify_clean affDesc_live

end FormalRV.Audit.IonQ.Compilation.Run
