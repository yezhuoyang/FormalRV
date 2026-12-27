import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModNeg
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Release

/-!
# The runs of the squarer's slice arithmetic on words

The square-subtract adds slices of a product into a target register, and subtracts one by
complementing the target, adding, and complementing again.

* `complCVal`, `ComplCLay`, `complC_run`: **`iqComplC(n, kap, K, tB, cB, zB, cb)`**: `K` is added
  into the target's `kap` low bits, the carries out of them dropped, and every bit of the
  target is complemented.  The carries and the pad are left clear, the `kap − 1` records hold
  the outcomes, and the coefficient is `(√2/2)^(kap − 1)`: no sign.
* `SliceLay`: the five registers of a slice gadget (addend, target, carries, pad, records), with
  the layouts of its parts (`SliceLay.sub`, `.complC`, `.wrap`).
* `localAddAt_run`: **`iqLocalAdd`** on the caller's wires: the slice, padded by clear wires, is
  added into a window of the target, the carry out of the window dropped
  (`Adder.localAdd_run` on segments, `Segments.lab3_segPad`).
* `localSubVal`, `localSub_run`: **`iqLocalSub`**: `iqComplC`, the slice addition, `iqComplC`; no
  sign.
* `wrapSubVal`, `wrapSub_run`: **`iqWrapSub`**: `iqComplC`, the wrap addition into the target's
  top bits, `iqComplC`; the only sign is the wrap addition's, at the complemented target.
* `complC_rel`, `localAdd_rel`, `localSub_rel`: the sign-free steps as runs of releases
  (`Release.Rel`), the target written over one segment of records.
* `SliceInv`: what a chain of slice steps keeps of the word under the target (the slice register,
  the clear carries and pad, the records not yet used); `SliceInv.step`.
* `digitR`, `digitVal`, `addBDigit_run`: **`iqAddBDigit`**: the slice added into the window from
  the digit's position, or subtracted, by the program constant `sg`.
* `digitsVal`, `digitsPos`, `digitsRec`, `addBDigit_step`, `addBDigits5_run`: the digits one after
  the other, each with its records in its own slot.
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

/-- **A window written inside the register of a number**: the number with the window set. -/
theorem seg_window {b n t m : Nat} (h : t + m ≤ n) (V v : Nat) (R : Word) :
    seg (b + t) m v.testBit (seg b n V.testBit R) = seg b n (setRegN V t m v).testBit R :=
  (seg_sub h).trans (seg_congr fun i _ ↦ (testBit_setRegN V t m v i).symm)

/-! ## The complement after the constant -/

/-- **The target after `iqComplC`**: `K` added into the `kap` low bits, the carries out of them
dropped, then every bit complemented. -/
def complCVal (n kap K T : Nat) : Nat := cmplN n (setRegN T 0 kap (K + T))


/-- **The registers of `iqComplC` on the device**: the target `[tB, tB + n)`, the carries
`[cB, cB + kap − 1)`, the pad `[zB, zB + kap)` and the records `[cb, cb + kap − 1)`, pairwise
disjoint. -/
structure ComplCLay (n kap tB cB zB cb dim : Nat) : Prop where
  tLt : tB + n ≤ dim
  cLt : cB + (kap - 1) ≤ dim
  zLt : zB + kap ≤ dim
  rLt : cb + (kap - 1) ≤ dim
  tc : tB + n ≤ cB ∨ cB + (kap - 1) ≤ tB
  tz : tB + n ≤ zB ∨ zB + kap ≤ tB
  tr : tB + n ≤ cb ∨ cb + (kap - 1) ≤ tB
  cz : cB + (kap - 1) ≤ zB ∨ zB + kap ≤ cB
  cr : cB + (kap - 1) ≤ cb ∨ cb + (kap - 1) ≤ cB
  zr : zB + kap ≤ cb ∨ cb + (kap - 1) ≤ zB

set_option maxHeartbeats 2000000 in
/-- **`iqComplC(n, kap, K, tB, cB, zB, cb)` on words**, called on the caller's wires.  The
target `T` on `[tB, tB + n)` becomes `complCVal n kap K T`; the carries and the pad are clear
before and after, the records hold the outcomes of the constant's addition, and the coefficient
is `(√2/2)^(kap − 1)`. -/
theorem complC_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap K tB cB zB cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, K, tB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (lay : ComplCLay n kap tB cB zB cb dim) (T : Nat) (s : WState) (hs : s.pend = none)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i)
    (hC : ∀ j < kap - 1, s.word (cB + j) = false) (hZ : ∀ k < kap, s.word (zB + k) = false)
    (hR : ∀ k < kap - 1, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 5) (.call "iqComplC" args (.gen x)) env W s).Is s
      (∀ k < kap - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (kap - 1))
      (seg cb (kap - 1) (fun k ↦ tape (s.pos + 2 * k))
        (seg tB n (complCVal n kap K T).testBit s.word))
      (2 * (kap - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqComplC" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 4) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hT hC hZ hR
  have tLt := lay.tLt
  have cLt := lay.cLt
  have zLt := lay.zLt
  have rLt := lay.rLt
  have hC' : ∀ u, cB ≤ u → u < cB + (kap - 1) → g u = false := fun u h1 h2 ↦ by
    have := hC (u - cB) (by omega)
    rwa [show cB + (u - cB) = u by omega] at this
  have hZ' : ∀ u, zB ≤ u → u < zB + kap → g u = false := fun u h1 h2 ↦ by
    have := hZ (u - zB) (by omega)
    rwa [show zB + (u - zB) = u by omega] at this
  -- the words between the statements
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg zB kap K.testBit g := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg tB kap (K + T).testBit
      (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) g1) := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3 : Word, g3 = seg tB kap (K + T).testBit
      (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) g) := ⟨_, rfl⟩
  -- the constant on the pad
  have conv1 : wr (fun k ↦ zB + k) (fun k ↦ xor (g (zB + k)) (K.testBit k)) kap g = g1 := by
    rw [wr_seg, hg1]
    exact seg_congr fun k hk ↦ by rw [hZ k hk, Bool.false_xor]
  -- the constant's addition
  have hr2 : Rails (tri zB tB cB) kap (kap - 1) dim := by
    have tc := lay.tc
    have tz := lay.tz
    have cz := lay.cz
    exact rails_tri dim (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrc2 : RecsOff (tri zB tB cB) kap (kap - 1) cb (kap - 1) dim := by
    have tr := lay.tr
    have cr := lay.cr
    have zr := lay.zr
    exact recsOff_tri dim (by omega) (by omega) (by omega) (by omega)
  have hw2 : g1 = lab3 (wA (tri zB tB cB)) (wB (tri zB tB cB)) (wC (tri zB tB cB)) kap
      (kap - 1) g1 K.testBit T.testBit (fun _ ↦ false) :=
    lab3_of_reads (fun i hi ↦ by rw [wA_tri]; seg_read [hg1])
      (fun i hi ↦ by
        have tz := lay.tz
        rw [wB_tri]
        seg_read [hg1]
        exact hT i (by omega))
      (fun j hj ↦ by
        have cz := lay.cz
        rw [wC_tri]
        seg_read [hg1]
        exact hC j hj)
  have hclr2 : ∀ k < kap - 1, g1 (cb + k) = false := fun k hk ↦ by
    have zr := lay.zr
    seg_read [hg1]
    exact hR k hk
  have conv2 : lab3 (wA (tri zB tB cB)) (wB (tri zB tB cB)) (wC (tri zB tB cB)) kap (kap - 1)
      (wr (fun k ↦ cb + k) (fun k ↦ tape (pos + 2 * k)) (kap - 1) g1) K.testBit
      (K + T).testBit (fun _ ↦ false) = g2 := by
    rw [lab3_seg (fun i _ ↦ wA_tri _ _ _ i) (fun i _ ↦ wB_tri _ _ _ i)
      (fun j _ ↦ wC_tri _ _ _ j), wr_seg, hg2]
    have tc := lay.tc
    have tz := lay.tz
    have cz := lay.cz
    have cr := lay.cr
    have zr := lay.zr
    funext u
    have hcase : (cB ≤ u ∧ u < cB + (kap - 1)) ∨ (tB ≤ u ∧ u < tB + kap) ∨
        (zB ≤ u ∧ u < zB + kap) ∨ (¬ (cB ≤ u ∧ u < cB + (kap - 1)) ∧
          ¬ (tB ≤ u ∧ u < tB + kap) ∧ ¬ (zB ≤ u ∧ u < zB + kap)) := by omega
    rcases hcase with hu | hu | hu | hu
    · seg_read [hg1]
      exact (hC' u hu.1 hu.2).symm
    · seg_read []
    · seg_read [hg1]
    · seg_read []
  -- the constant off the pad
  have r2pad : ∀ k < kap, g2 (zB + k) = K.testBit k := fun k hk ↦ by
    have tz := lay.tz
    have zr := lay.zr
    seg_read [hg2, hg1]
  have conv3 : wr (fun k ↦ zB + k) (fun k ↦ xor (g2 (zB + k)) (K.testBit k)) kap g2 = g3 := by
    rw [wr_seg]
    have tz := lay.tz
    have zr := lay.zr
    funext u
    by_cases hu : zB ≤ u ∧ u < zB + kap
    · rw [seg_in hu.1 hu.2, r2pad (u - zB) (by omega), Bool.xor_self]
      seg_read [hg3]
      exact (hZ' u hu.1 hu.2).symm
    · have hu' : u < zB ∨ zB + kap ≤ u := by omega
      rw [seg_out hu', hg2, hg3, hg1]
      simp only [seg, hu, ite_false]
  -- the complement
  have r3 : ∀ i < n, g3 (tB + i) = (setRegN T 0 kap (K + T)).testBit i := fun i hi ↦ by
    have tr := lay.tr
    rw [testBit_setRegN]
    by_cases hik : i < kap
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
      seg_read [hg3]
    · rw [ite_eq_right (by omega)]
      seg_read [hg3]
      exact hT i hi
  have conv4 : wr (fun k ↦ tB + k) (fun k ↦ !g3 (tB + k)) n g3 =
      seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
        (seg tB n (complCVal n kap K T).testBit g) := by
    rw [wr_seg]
    have tr := lay.tr
    funext u
    by_cases hu : tB ≤ u ∧ u < tB + n
    · rw [seg_in hu.1 hu.2, r3 (u - tB) (by omega)]
      seg_read []
      exact (testBit_cmplN (by omega)).symm
    · have hu' : u < tB ∨ tB + n ≤ u := by omega
      have hu2 : ¬ (tB ≤ u ∧ u < tB + kap) := by omega
      rw [seg_out hu', hg3]
      simp only [seg, hu, hu2, ite_false]
  -- the run, statement by statement
  rw [exec_seq]
  refine WRun.Is.after_word ((xorConst_run ae dim tape (d + 2) _ (fun u ↦ u) _ _ zB 1 kap K ?_
    (fun u ↦ u) ?_ (fun k ↦ zB + k) ?_ ?_ ?_ ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv1)) ?_
  · simp [nexpr_eval]
  · exact funext fun u ↦ (idxVar_eval ae u _).symm
  · intro k _
    show zB + 1 * k = zB + k
    rw [Nat.one_mul]
  · exact fun i j _ _ e ↦ Nat.add_left_cancel e
  · intro k hk
    show zB + k < dim
    omega
  rw [exec_seq]
  refine WRun.Is.then_word ((addNoCarry_run ae dim tape hr2 hkap cb hrc2 K T g1 d _ (fun u ↦ u)
    _ _ ?_ ?_ ⟨c, g1, none, pos⟩ rfl hw2 hclr2).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ conv2) rfl)
    ((exec_seq_st iqGadgets ae dim true tape (d + 3) _ (fun u ↦ u) _ _ _
      ((xorConst_run ae dim tape (d + 2) _ (fun u ↦ u) _ _ zB 1 kap K ?_ (fun u ↦ u) ?_
        (fun k ↦ zB + k) ?_ ?_ ?_
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g2, none, pos + 2 * (kap - 1)⟩ rfl).trans
        (congrArg (fun G ↦ WRun.st (WState.setWord
          ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g2, none, pos + 2 * (kap - 1)⟩ G)) conv3))).trans
      ((xLoop_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ _ n ?_ (fun k ↦ tB + k) ?_ ?_ ?_
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g3, none, pos + 2 * (kap - 1)⟩ rfl).trans
        (congrArg (fun G ↦ WRun.st (WState.setWord
          ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g3, none, pos + 2 * (kap - 1)⟩ G)) conv4)))
  · simp [nexpr_eval]
  · funext z
    simp [nexpr_eval, tri, idxVar]
  · simp [nexpr_eval]
  · exact funext fun u ↦ (idxVar_eval ae u _).symm
  · intro k _
    show zB + 1 * k = zB + k
    rw [Nat.one_mul]
  · exact fun i j _ _ e ↦ Nat.add_left_cancel e
  · intro k hk
    show zB + k < dim
    omega
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · exact fun i j _ _ e ↦ Nat.add_left_cancel e
  · intro k hk
    show tB + k < dim
    omega

/-! ## The registers of a slice gadget -/

/-- **The registers of a slice gadget on the device**: the addend `[sA, sA + sw)`, the target
`[tB, tB + n)`, the carries `[cB, cB + cw)`, the pad `[zB, zB + zw)` and the records
`[cb, cb + rw)`, pairwise disjoint. -/
structure SliceLay (sw n cw zw rw sA tB cB zB cb dim : Nat) : Prop where
  aLt : sA + sw ≤ dim
  tLt : tB + n ≤ dim
  cLt : cB + cw ≤ dim
  zLt : zB + zw ≤ dim
  rLt : cb + rw ≤ dim
  sT : sA + sw ≤ tB ∨ tB + n ≤ sA
  sC : sA + sw ≤ cB ∨ cB + cw ≤ sA
  sZ : sA + sw ≤ zB ∨ zB + zw ≤ sA
  sR : sA + sw ≤ cb ∨ cb + rw ≤ sA
  tC : tB + n ≤ cB ∨ cB + cw ≤ tB
  tZ : tB + n ≤ zB ∨ zB + zw ≤ tB
  tR : tB + n ≤ cb ∨ cb + rw ≤ tB
  cZ : cB + cw ≤ zB ∨ zB + zw ≤ cB
  cR : cB + cw ≤ cb ∨ cb + rw ≤ cB
  zR : zB + zw ≤ cb ∨ cb + rw ≤ zB

/-- A window of the target, fewer carries, pad wires and records. -/
theorem SliceLay.sub {sw n cw zw rw sA tB cB zB cb dim : Nat}
    (L : SliceLay sw n cw zw rw sA tB cB zB cb dim) {t n' cw' zw' cb' rw' : Nat}
    (ht : t + n' ≤ n) (hc : cw' ≤ cw) (hz : zw' ≤ zw) (hr1 : cb ≤ cb')
    (hr2 : cb' + rw' ≤ cb + rw) : SliceLay sw n' cw' zw' rw' sA (tB + t) cB zB cb' dim :=
  { aLt := L.aLt
    tLt := by have := L.tLt; omega
    cLt := by have := L.cLt; omega
    zLt := by have := L.zLt; omega
    rLt := by have := L.rLt; omega
    sT := by have := L.sT; omega
    sC := by have := L.sC; omega
    sZ := by have := L.sZ; omega
    sR := by have := L.sR; omega
    tC := by have := L.tC; omega
    tZ := by have := L.tZ; omega
    tR := by have := L.tR; omega
    cZ := by have := L.cZ; omega
    cR := by have := L.cR; omega
    zR := by have := L.zR; omega }

/-- A part of the addend. -/
theorem SliceLay.slice {sw n cw zw rw sA tB cB zB cb dim : Nat}
    (L : SliceLay sw n cw zw rw sA tB cB zB cb dim) {a sw' : Nat} (ha : a + sw' ≤ sw) :
    SliceLay sw' n cw zw rw (sA + a) tB cB zB cb dim :=
  { aLt := by have := L.aLt; omega
    tLt := L.tLt
    cLt := L.cLt
    zLt := L.zLt
    rLt := L.rLt
    sT := by have := L.sT; omega
    sC := by have := L.sC; omega
    sZ := by have := L.sZ; omega
    sR := by have := L.sR; omega
    tC := L.tC
    tZ := L.tZ
    tR := L.tR
    cZ := L.cZ
    cR := L.cR
    zR := L.zR }

/-- A slice gadget's registers are a complement's. -/
theorem SliceLay.complC {sw n cw zw rw sA tB cB zB cb dim : Nat}
    (L : SliceLay sw n cw zw rw sA tB cB zB cb dim) {kap cb' : Nat} (hc : kap - 1 ≤ cw)
    (hz : kap ≤ zw) (hr1 : cb ≤ cb') (hr2 : cb' + (kap - 1) ≤ cb + rw) :
    ComplCLay n kap tB cB zB cb' dim :=
  { tLt := L.tLt
    cLt := by have := L.cLt; omega
    zLt := by have := L.zLt; omega
    rLt := by have := L.rLt; omega
    tc := by have := L.tC; omega
    tz := by have := L.tZ; omega
    tr := by have := L.tR; omega
    cz := by have := L.cZ; omega
    cr := by have := L.cR; omega
    zr := by have := L.zR; omega }

/-- A slice gadget's registers are a wrap addition's, the window at the target's top. -/
theorem SliceLay.wrap {w t cw zw rw sA tB cB zB cb dim : Nat}
    (L : SliceLay w (t + w) cw zw rw sA tB cB zB cb dim) {kap del cb' : Nat} (hc : w ≤ cw)
    (hz : kap ≤ zw) (hr1 : cb ≤ cb') (hr2 : cb' + (w + kap + del - 1) ≤ cb + rw) :
    WrapLay w kap del t sA tB cB zB cb' dim :=
  { aLt := L.aLt
    tLt := L.tLt
    cLt := by have := L.cLt; omega
    zLt := by have := L.zLt; omega
    rLt := by have := L.rLt; omega
    sT := L.sT
    sC := by have := L.sC; omega
    sZ := by have := L.sZ; omega
    sR := by have := L.sR; omega
    tC := by have := L.tC; omega
    tZ := by have := L.tZ; omega
    tR := by have := L.tR; omega
    cR := by have := L.cR; omega
    zR := by have := L.zR; omega
    zC := by have := L.cZ; omega }

/-! ## The slice addition without wrap -/

theorem wA_triPad (w sA tW cB zB i : Nat) :
    wA (triPad w sA tW cB zB) i = if i < w then sA + i else zB + (i - w) :=
  triPad_a w sA tW cB zB i

theorem wB_triPad (w sA tW cB zB i : Nat) : wB (triPad w sA tW cB zB) i = tW + i :=
  triPad_b w sA tW cB zB i

theorem wC_triPad (w sA tW cB zB i : Nat) : wC (triPad w sA tW cB zB) i = cB + i :=
  triPad_c w sA tW cB zB i

/-- The padded placement's rails are on the device and distinct. -/
theorem rails_triPad {w rr sA tW cB zB cb : Nat}
    (L : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA tW cB zB cb dim) :
    Rails (triPad w sA tW cB zB) (w + rr) (w + rr - 1) dim := by
  have aLt := L.aLt
  have tLt := L.tLt
  have cLt := L.cLt
  have zLt := L.zLt
  have sT := L.sT
  have sC := L.sC
  have sZ := L.sZ
  have tC := L.tC
  have tZ := L.tZ
  have cZ := L.cZ
  exact
    { sep :=
        { injA := fun i j hi hj e ↦ by
            rw [wA_triPad, wA_triPad] at e
            split_ifs at e <;> omega
          injB := fun i j _ _ e ↦ by rw [wB_triPad, wB_triPad] at e; omega
          injC := fun i j _ _ e ↦ by rw [wC_triPad, wC_triPad] at e; omega
          ab := fun i j hi hj ↦ by
            rw [wA_triPad, wB_triPad]
            split_ifs <;> omega
          ac := fun i j hi hj ↦ by
            rw [wA_triPad, wC_triPad]
            split_ifs <;> omega
          bc := fun i j hi hj ↦ by rw [wB_triPad, wC_triPad]; omega }
      aLt := fun i hi ↦ by
        rw [wA_triPad]
        split_ifs <;> omega
      bLt := fun i hi ↦ by rw [wB_triPad]; omega
      cLt := fun j hj ↦ by rw [wC_triPad]; omega }

/-- The records are off the padded placement's rails. -/
theorem recsOff_triPad {w rr sA tW cB zB cb : Nat}
    (L : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA tW cB zB cb dim) :
    RecsOff (triPad w sA tW cB zB) (w + rr) (w + rr - 1) cb (w + rr - 1) dim := by
  have rLt := L.rLt
  have sR := L.sR
  have tR := L.tR
  have cR := L.cR
  have zR := L.zR
  exact
    { lt := rLt
      a := fun j hj k hk ↦ by
        rw [wA_triPad]
        split_ifs <;> omega
      b := fun j hj k hk ↦ by rw [wB_triPad]; omega
      c := fun j hj k hk ↦ by rw [wC_triPad]; omega }

/-- A word that holds an addend on the slice wires and the pad, the window and clear carries is
the padded adder's three registers over itself. -/
theorem triPad_readsA {w rr sA tW cB zB : Nat} (A Y : Nat) (g : Word)
    (hX : ∀ i < w, g (sA + i) = A.testBit i) (hZ : ∀ j < rr, g (zB + j) = A.testBit (w + j))
    (hY : ∀ i < w + rr, g (tW + i) = Y.testBit i)
    (hC : ∀ j < w + rr - 1, g (cB + j) = false) :
    g = lab3 (wA (triPad w sA tW cB zB)) (wB (triPad w sA tW cB zB))
      (wC (triPad w sA tW cB zB)) (w + rr) (w + rr - 1) g A.testBit Y.testBit (fun _ ↦ false) :=
  lab3_of_reads
    (fun i hi ↦ by
      rw [wA_triPad]
      by_cases hiw : i < w
      · rw [ite_eq_left hiw, hX i hiw]
      · rw [ite_eq_right hiw, hZ (i - w) (by omega), show w + (i - w) = i by omega])
    (fun i hi ↦ by rw [wB_triPad]; exact hY i hi)
    (fun j hj ↦ by rw [wC_triPad]; exact hC j hj)

/-- The padded adder's output word: the window written over the records `o`; the slice, the
pad and the carries are as they were. -/
theorem triPad_convA {w rr sA tW cB zB cb : Nat}
    (lay : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA tW cB zB cb dim) (A Y : Nat)
    (g : Word) (o : Nat → Bool) (hX : ∀ i < w, g (sA + i) = A.testBit i)
    (hZ : ∀ j < rr, g (zB + j) = A.testBit (w + j))
    (hC : ∀ j < w + rr - 1, g (cB + j) = false) :
    lab3 (wA (triPad w sA tW cB zB)) (wB (triPad w sA tW cB zB)) (wC (triPad w sA tW cB zB))
        (w + rr) (w + rr - 1) (wr (fun k ↦ cb + k) o (w + rr - 1) g) A.testBit
        (A + Y).testBit (fun _ ↦ false) =
      seg cb (w + rr - 1) o (seg tW (w + rr) (A + Y).testBit g) := by
  rw [lab3_segPad (fun i hi ↦ by rw [wA_triPad, ite_eq_left hi])
    (fun j _ ↦ by rw [wA_triPad, ite_eq_right (by omega), Nat.add_sub_cancel_left])
    (fun i _ ↦ wB_triPad _ _ _ _ _ i) (fun j _ ↦ wC_triPad _ _ _ _ _ j), wr_seg]
  have h1 : seg sA w A.testBit (seg cb (w + rr - 1) o g) = seg cb (w + rr - 1) o g :=
    seg_self fun i hi ↦ by
      have sR := lay.sR
      seg_read []
      exact hX i hi
  have h2 : seg zB rr (fun j ↦ A.testBit (w + j)) (seg cb (w + rr - 1) o g) =
      seg cb (w + rr - 1) o g :=
    seg_self fun j hj ↦ by
      have zR := lay.zR
      seg_read []
      exact hZ j hj
  have h3 : seg cB (w + rr - 1) (fun _ ↦ false) (seg tW (w + rr) (A + Y).testBit g) =
      seg tW (w + rr) (A + Y).testBit g :=
    seg_self fun j hj ↦ by
      have tC := lay.tC
      seg_read []
      exact hC j hj
  rw [h1, h2, seg_comm lay.tR, seg_comm lay.cR, h3]

/-- **`gidneyAddNoCarry(w + rr, cb)` placed by `triPad` on the caller's wires**: the addend `A`
on the slice wires and the pad is added into a window; `w + rr − 1` releases. -/
theorem padAddA_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (w rr sA tW cB zB cb : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [w + rr, cb])
    (hx : ∀ z, W (x.eval ((idxVar, z) :: env) ae) = triPad w sA tW cB zB z) (hn : 2 ≤ w + rr)
    (lay : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA tW cB zB cb dim) (A Y : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = A.testBit i)
    (hZ : ∀ j < rr, s.word (zB + j) = A.testBit (w + j))
    (hY : ∀ i < w + rr, s.word (tW + i) = Y.testBit i)
    (hC : ∀ j < w + rr - 1, s.word (cB + j) = false)
    (hR : ∀ k < w + rr - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 4) (.call "gidneyAddNoCarry" args (.gen x))
        env W s) s (w + rr - 1)
      (seg tW (w + rr) (A + Y).testBit (seg cb (w + rr - 1) (relOut tape s.pos) s.word)) :=
  (addNoCarry_run ae dim tape (rails_triPad dim lay) hn cb (recsOff_triPad dim lay) A Y
    s.word d env W args x hargs (funext hx).symm s hs (triPad_readsA A Y s.word hX hZ hY hC)
    (fun k hk ↦ hR k hk)).congr Iff.rfl (fun _ ↦ rfl)
    (fun _ ↦ (triPad_convA dim lay A Y s.word _ hX hZ hC).trans (seg_comm lay.tR.symm)) rfl

/-- The slice below `2^w` has the slice's bits, and no bit on the pad. -/
theorem slice_bits (w X : Nat) :
    (∀ i < w, (X % 2 ^ w).testBit i = X.testBit i) ∧
      ∀ j, (X % 2 ^ w).testBit (w + j) = false :=
  ⟨fun i hi ↦ by rw [Nat.testBit_mod_two_pow]; simp [hi],
    fun j ↦ by rw [Nat.testBit_mod_two_pow]; simp⟩

/-- A word that holds the slice, the window, clear carries and a clear pad is the padded
adder's three registers over itself. -/
theorem triPad_reads {w rr sA tW cB zB : Nat} (X Y : Nat) (g : Word)
    (hX : ∀ i < w, g (sA + i) = X.testBit i) (hY : ∀ i < w + rr, g (tW + i) = Y.testBit i)
    (hC : ∀ j < w + rr - 1, g (cB + j) = false) (hZ : ∀ j < rr, g (zB + j) = false) :
    g = lab3 (wA (triPad w sA tW cB zB)) (wB (triPad w sA tW cB zB))
      (wC (triPad w sA tW cB zB)) (w + rr) (w + rr - 1) g (X % 2 ^ w).testBit Y.testBit
      (fun _ ↦ false) :=
  triPad_readsA (X % 2 ^ w) Y g (fun i hi ↦ (hX i hi).trans ((slice_bits w X).1 i hi).symm)
    (fun j hj ↦ (hZ j hj).trans ((slice_bits w X).2 j).symm) hY hC

/-- The padded adder's output word: the window written over the records `o`; the slice, the
pad and the carries are as they were. -/
theorem triPad_conv {w rr sA tW cB zB cb : Nat}
    (lay : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA tW cB zB cb dim) (X Y : Nat)
    (g : Word) (o : Nat → Bool) (hX : ∀ i < w, g (sA + i) = X.testBit i)
    (hC : ∀ j < w + rr - 1, g (cB + j) = false) (hZ : ∀ j < rr, g (zB + j) = false) :
    lab3 (wA (triPad w sA tW cB zB)) (wB (triPad w sA tW cB zB)) (wC (triPad w sA tW cB zB))
        (w + rr) (w + rr - 1) (wr (fun k ↦ cb + k) o (w + rr - 1) g) (X % 2 ^ w).testBit
        (X % 2 ^ w + Y).testBit (fun _ ↦ false) =
      seg cb (w + rr - 1) o (seg tW (w + rr) (X % 2 ^ w + Y).testBit g) :=
  triPad_convA dim lay (X % 2 ^ w) Y g o
    (fun i hi ↦ (hX i hi).trans ((slice_bits w X).1 i hi).symm)
    (fun j hj ↦ (hZ j hj).trans ((slice_bits w X).2 j).symm) hC

/-- **`gidneyAddNoCarry(w + rr, cb)` placed by `triPad` on the caller's wires**: the slice,
padded by clear wires, added into a window; `w + rr − 1` releases. -/
theorem padAdd_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (w rr sA tW cB zB cb : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [w + rr, cb])
    (hx : ∀ z, W (x.eval ((idxVar, z) :: env) ae) = triPad w sA tW cB zB z) (hn : 2 ≤ w + rr)
    (lay : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA tW cB zB cb dim) (X Y : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hY : ∀ i < w + rr, s.word (tW + i) = Y.testBit i)
    (hC : ∀ j < w + rr - 1, s.word (cB + j) = false) (hZ : ∀ j < rr, s.word (zB + j) = false)
    (hR : ∀ k < w + rr - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 4) (.call "gidneyAddNoCarry" args (.gen x))
        env W s) s (w + rr - 1)
      (seg tW (w + rr) (X % 2 ^ w + Y).testBit
        (seg cb (w + rr - 1) (relOut tape s.pos) s.word)) :=
  padAddA_run ae dim tape d env W args x w rr sA tW cB zB cb hargs hx hn lay (X % 2 ^ w) Y s hs
    (fun i hi ↦ (hX i hi).trans ((slice_bits w X).1 i hi).symm)
    (fun j hj ↦ (hZ j hj).trans ((slice_bits w X).2 j).symm) hY hC hR

set_option maxHeartbeats 2000000 in
/-- **`iqLocalAdd(w, rr, sA, tW, cB, zB, cb)` on words**, called on the caller's wires.  The
`w` bits `X` on `[sA, sA + w)`, padded by the `rr` clear wires from `zB`, are added into the
window `Y` of `w + rr` wires from `tW`; the carry out of the window is dropped.  The carries
and the records are clear before; the records hold the outcomes after. -/
theorem localAddAt_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (w rr sA tW cB zB cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [w, rr, sA, tW, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hn : 2 ≤ w + rr)
    (lay : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA tW cB zB cb dim) (X Y : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hY : ∀ i < w + rr, s.word (tW + i) = Y.testBit i)
    (hC : ∀ j < w + rr - 1, s.word (cB + j) = false) (hZ : ∀ j < rr, s.word (zB + j) = false)
    (hR : ∀ k < w + rr - 1, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 5) (.call "iqLocalAdd" args (.gen x)) env W s).Is s
      (∀ k < w + rr - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (w + rr - 1))
      (seg cb (w + rr - 1) (fun k ↦ tape (s.pos + 2 * k))
        (seg tW (w + rr) (X % 2 ^ w + Y).testBit s.word))
      (2 * (w + rr - 1)) := by
  have hw := triPad_reads X Y s.word hX hY hC hZ
  have conv := triPad_conv dim lay X Y s.word (fun k ↦ tape (s.pos + 2 * k)) hX hC hZ
  exact (localAdd_run ae dim tape d env W args x w rr sA tW cB zB cb hargs (fun u ↦ u)
    (funext hW).symm (triPad w sA tW cB zB) rfl (rails_triPad dim lay) hn
    (recsOff_triPad dim lay) (X % 2 ^ w) Y s.word s hs hw (fun k hk ↦ hR k hk)).congr Iff.rfl
    (fun _ ↦ rfl) (fun _ ↦ conv) rfl

/-! ## The slice subtractions -/

/-- **The target after `iqLocalSub`**: complemented, the slice added into its window from `t`,
complemented. -/
def localSubVal (n kap K w rr t X T : Nat) : Nat :=
  complCVal n kap K
    (setRegN (complCVal n kap K T) t (w + rr) (X % 2 ^ w + (complCVal n kap K T >>> t)))

set_option maxHeartbeats 2000000 in
/-- **`iqLocalSub(n, kap, K, w, rr, sA, tB, t, cB, zB, cb)` on words**, called on the caller's
wires: `iqComplC`, the slice addition into the window from `t`, `iqComplC`.  The target `T` on
`[tB, tB + n)` becomes `localSubVal`; the `cw` carries and the `zw` pad wires are clear before
and after, the `2·kap + w + rr − 3` records hold the outcomes, and no sign is left. -/
theorem localSub_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap K w rr sA tB t cB zB cb cw zw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, K, w, rr, sA, tB, t, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (hwr : 2 ≤ w + rr) (htn : t + (w + rr) ≤ n) (hcw1 : kap - 1 ≤ cw) (hcw2 : w + rr - 1 ≤ cw)
    (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (lay : SliceLay w n cw zw (2 * kap + w + rr - 3) sA tB cB zB cb dim) (X T : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false)
    (hR : ∀ k < 2 * kap + w + rr - 3, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 6) (.call "iqLocalSub" args (.gen x)) env W s).Is s
      ((∀ k < kap - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k)) ∧
        (∀ k < w + rr - 1, tape (s.pos + 2 * (kap - 1) + 2 * k + 1) =
          tape (s.pos + 2 * (kap - 1) + 2 * k)) ∧
        ∀ k < kap - 1, tape (s.pos + 2 * (kap - 1) + 2 * (w + rr - 1) + 2 * k + 1) =
          tape (s.pos + 2 * (kap - 1) + 2 * (w + rr - 1) + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (2 * kap + w + rr - 3))
      (seg (cb + kap + w + rr - 2) (kap - 1)
        (fun k ↦ tape (s.pos + 2 * (kap - 1) + 2 * (w + rr - 1) + 2 * k))
        (seg (cb + kap - 1) (w + rr - 1) (fun k ↦ tape (s.pos + 2 * (kap - 1) + 2 * k))
          (seg cb (kap - 1) (fun k ↦ tape (s.pos + 2 * k))
            (seg tB n (localSubVal n kap K w rr t X T).testBit s.word))))
      (2 * (kap - 1) + 2 * (w + rr - 1) + 2 * (kap - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqLocalSub" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 5) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hT hC hZ hR
  -- the layouts of the three calls
  have lay1 : ComplCLay n kap tB cB zB cb dim :=
    lay.complC hcw1 hzw1 (Nat.le_refl _) (by omega)
  have lay2 : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA (tB + t) cB zB (cb + kap - 1)
      dim := lay.sub htn hcw2 hzw2 (by omega) (by omega)
  have lay3 : ComplCLay n kap tB cB zB (cb + kap + w + rr - 2) dim :=
    lay.complC hcw1 hzw1 (by omega) (by omega)
  -- the values and the words between the calls
  obtain ⟨T1, hT1⟩ : ∃ T1 : Nat, T1 = complCVal n kap K T := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2 : Nat, T2 = setRegN T1 t (w + rr) (X % 2 ^ w + (T1 >>> t)) :=
    ⟨_, rfl⟩
  have bT2 : ∀ i, T2.testBit i = if t ≤ i ∧ i < t + (w + rr) then
      (X % 2 ^ w + (T1 >>> t)).testBit (i - t) else T1.testBit i := fun i ↦ by
    rw [hT2]
    exact testBit_setRegN _ _ _ _ _
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
      (seg tB n T1.testBit g) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg (cb + kap - 1) (w + rr - 1)
      (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * k))
      (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) (seg tB n T2.testBit g)) := ⟨_, rfl⟩
  have conv1 : seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
      (seg tB n (complCVal n kap K T).testBit g) = g1 := by rw [hg1, hT1]
  have hX1 : ∀ i < w, g1 (sA + i) = X.testBit i := fun i hi ↦ by
    have sT := lay.sT
    have sR := lay.sR
    seg_read [hg1]
    exact hX i hi
  have hY1 : ∀ i < w + rr, g1 (tB + t + i) = (T1 >>> t).testBit i := fun i hi ↦ by
    have tR := lay.tR
    seg_read [hg1]
    rw [Nat.testBit_shiftRight]
    congr 1
    omega
  have hC1 : ∀ j < w + rr - 1, g1 (cB + j) = false := fun j hj ↦ by
    have tC := lay.tC
    have cR := lay.cR
    seg_read [hg1]
    exact hC j (by omega)
  have hZ1 : ∀ j < rr, g1 (zB + j) = false := fun j hj ↦ by
    have tZ := lay.tZ
    have zR := lay.zR
    seg_read [hg1]
    exact hZ j (by omega)
  have hR1 : ∀ k < w + rr - 1, g1 (cb + kap - 1 + k) = false := fun k hk ↦ by
    have tR := lay.tR
    seg_read [hg1]
    rw [show cb + kap - 1 + k = cb + (kap - 1 + k) by omega]
    exact hR _ (by omega)
  have conv2 : seg (cb + kap - 1) (w + rr - 1) (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * k))
      (seg (tB + t) (w + rr) (X % 2 ^ w + (T1 >>> t)).testBit g1) = g2 := by
    have br : tB + t + (w + rr) ≤ cb ∨ cb + (kap - 1) ≤ tB + t := by
      have := lay.tR
      omega
    rw [hg1, hg2, seg_comm br, seg_sub htn]
    exact congrArg (fun G ↦ seg (cb + kap - 1) (w + rr - 1)
      (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * k))
      (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) G)) (seg_congr fun i hi ↦ (bT2 i).symm)
  have hT2' : ∀ i < n, g2 (tB + i) = T2.testBit i := fun i hi ↦ by
    have tR := lay.tR
    seg_read [hg2]
  have hC2 : ∀ j < kap - 1, g2 (cB + j) = false := fun j hj ↦ by
    have tC := lay.tC
    have cR := lay.cR
    seg_read [hg2]
    exact hC j (by omega)
  have hZ2 : ∀ k < kap, g2 (zB + k) = false := fun k hk ↦ by
    have tZ := lay.tZ
    have zR := lay.zR
    seg_read [hg2]
    exact hZ k (by omega)
  have hR2 : ∀ k < kap - 1, g2 (cb + kap + w + rr - 2 + k) = false := fun k hk ↦ by
    have tR := lay.tR
    seg_read [hg2]
    rw [show cb + kap + w + rr - 2 + k = cb + (kap + w + rr - 2 + k) by omega]
    exact hR _ (by omega)
  -- the run, call by call
  refine WRun.Is.congr
    (L := (∀ k < kap - 1, tape (pos + 2 * k + 1) = tape (pos + 2 * k)) ∧
      (∀ k < w + rr - 1, tape (pos + 2 * (kap - 1) + 2 * k + 1) =
        tape (pos + 2 * (kap - 1) + 2 * k)) ∧
      ∀ k < kap - 1, tape (pos + 2 * (kap - 1) + 2 * (w + rr - 1) + 2 * k + 1) =
        tape (pos + 2 * (kap - 1) + 2 * (w + rr - 1) + 2 * k))
    (c := (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1) *
      ((Real.sqrt 2 / 2 : ℂ) ^ (w + rr - 1) * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1)))
    (f := seg (cb + kap + w + rr - 2) (kap - 1)
      (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * (w + rr - 1) + 2 * k))
      (seg tB n (complCVal n kap K T2).testBit g2))
    (n := 2 * (kap - 1) + (2 * (w + rr - 1) + 2 * (kap - 1))) ?_ Iff.rfl (fun _ ↦ ?_)
    (fun _ ↦ ?_) (by omega)
  · rw [exec_seq]
    refine WRun.Is.bind ((complC_run ae dim tape d _ (fun u ↦ u) _ _ n kap K tB cB zB cb ?_ ?_
      hkap hkn lay1 T ⟨c, g, none, pos⟩ rfl hT (fun j hj ↦ hC j (by omega))
      (fun k hk ↦ hZ k (by omega)) (fun k hk ↦ hR k (by omega))).congr Iff.rfl (fun _ ↦ rfl)
      (fun _ ↦ conv1) rfl) (fun _ ↦ ?_)
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine WRun.Is.bind ((localAddAt_run ae dim tape d _ (fun u ↦ u) _ _ w rr sA (tB + t) cB zB
      (cb + kap - 1) ?_ ?_ hwr lay2 X (T1 >>> t)
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g1, none, pos + 2 * (kap - 1)⟩ rfl hX1 hY1 hC1
      hZ1 hR1).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ conv2) rfl) (fun _ ↦ ?_)
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    refine (complC_run ae dim tape d _ (fun u ↦ u) _ _ n kap K tB cB zB
      (cb + kap + w + rr - 2) ?_ ?_ hkap hkn lay3 T2
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1) * (Real.sqrt 2 / 2 : ℂ) ^ (w + rr - 1), g2, none,
        pos + 2 * (kap - 1) + 2 * (w + rr - 1)⟩ rfl hT2' hC2 hZ2 hR2).congr Iff.rfl
      (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
  · rw [show 2 * kap + w + rr - 3 = (kap - 1) + ((w + rr - 1) + (kap - 1)) by omega, pow_add,
      pow_add]
  · show _ = seg (cb + kap + w + rr - 2) (kap - 1)
      (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * (w + rr - 1) + 2 * k))
      (seg (cb + kap - 1) (w + rr - 1) (fun k ↦ tape (pos + 2 * (kap - 1) + 2 * k))
        (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
          (seg tB n (localSubVal n kap K w rr t X T).testBit g)))
    have hsub : localSubVal n kap K w rr t X T = complCVal n kap K T2 := by
      rw [hT2, hT1]
      rfl
    have br1 : tB + n ≤ cb ∨ cb + (kap - 1) ≤ tB := by
      have := lay.tR
      omega
    have br2 : tB + n ≤ cb + kap - 1 ∨ cb + kap - 1 + (w + rr - 1) ≤ tB := by
      have := lay.tR
      omega
    rw [hsub, hg2, seg_comm br2, seg_comm br1, seg_idem]

/-- **The target after `iqWrapSub`**: complemented, the wrap addition of the slice into its top
`w` bits, complemented. -/
def wrapSubVal (w kap t K X T : Nat) : Nat :=
  complCVal (t + w) kap K (wrapVal w kap t K X (complCVal (t + w) kap K T))

set_option maxHeartbeats 2000000 in
/-- **`iqWrapSub(n, kap, del, K, w, sA, tB, cB, zB, cb)` on words**, `n = t + w`, called on the
caller's wires: `iqComplC`, the wrap addition into the target's top `w` bits, `iqComplC`.  The
target becomes `wrapSubVal`; the carries and the pad are clear before and after, and the only
sign is the wrap addition's, at the complemented target. -/
theorem wrapSub_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (kap del K w t sA tB cB zB cb cw zw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [t + w, kap, del, K, w, sA, tB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkw : kap ≤ w)
    (hdel : 2 ≤ del) (hdw : del ≤ w) (hcw : w ≤ cw) (hzw : kap ≤ zw)
    (lay : SliceLay w (t + w) cw zw (3 * kap + w + del - 3) sA tB cB zB cb dim) (X T : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hT : ∀ i < t + w, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false)
    (hR : ∀ k < 3 * kap + w + del - 3, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 7) (.call "iqWrapSub" args (.gen x)) env W s).Is s
      ((∀ k < kap - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k)) ∧
        wrapLive w kap del tape (s.pos + 2 * (kap - 1)) ∧
        ∀ k < kap - 1, tape (s.pos + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k + 1) =
          tape (s.pos + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (3 * kap + w + del - 3) *
        sgn (tape (s.pos + 2 * (kap - 1) + 2 * (w + kap - 2)) &&
          xor (wrapCarry w t X (complCVal (t + w) kap K T))
            (wrapCmp w kap del t K X (complCVal (t + w) kap K T))))
      (seg (cb + 2 * kap + w + del - 2) (kap - 1)
        (fun k ↦ tape (s.pos + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k))
        (seg (cb + kap - 1) (w + kap + del - 1)
          (wrapRec w kap (fun j ↦ tape (s.pos + 2 * (kap - 1) + j)))
          (seg cb (kap - 1) (fun k ↦ tape (s.pos + 2 * k))
            (seg tB (t + w) (wrapSubVal w kap t K X T).testBit s.word))))
      (2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * (kap - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqWrapSub" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 6) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hT hC hZ hR
  -- the layouts of the three calls
  have lay1 : ComplCLay (t + w) kap tB cB zB cb dim :=
    lay.complC (by omega) hzw (Nat.le_refl _) (by omega)
  have lay2 : WrapLay w kap del t sA tB cB zB (cb + kap - 1) dim :=
    lay.wrap hcw hzw (by omega) (by omega)
  have lay3 : ComplCLay (t + w) kap tB cB zB (cb + 2 * kap + w + del - 2) dim :=
    lay.complC (by omega) hzw (by omega) (by omega)
  -- the values and the words between the calls
  obtain ⟨T1, hT1⟩ : ∃ T1 : Nat, T1 = complCVal (t + w) kap K T := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2 : Nat, T2 = wrapVal w kap t K X T1 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, σ = (Real.sqrt 2 / 2 : ℂ) ^ (w + kap + del - 1) *
      sgn (tape (pos + 2 * (kap - 1) + 2 * (w + kap - 2)) &&
        xor (wrapCarry w t X T1) (wrapCmp w kap del t K X T1)) := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
      (seg tB (t + w) T1.testBit g) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg (cb + kap - 1) (w + kap + del - 1)
      (wrapRec w kap (fun j ↦ tape (pos + 2 * (kap - 1) + j)))
      (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) (seg tB (t + w) T2.testBit g)) := ⟨_, rfl⟩
  have br1 : tB + (t + w) ≤ cb ∨ cb + (kap - 1) ≤ tB := by
    have := lay.tR
    omega
  have br2 : tB + (t + w) ≤ cb + kap - 1 ∨ cb + kap - 1 + (w + kap + del - 1) ≤ tB := by
    have := lay.tR
    omega
  have conv1 : seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
      (seg tB (t + w) (complCVal (t + w) kap K T).testBit g) = g1 := by rw [hg1, hT1]
  have hX1 : ∀ i < w, g1 (sA + i) = X.testBit i := fun i hi ↦ by
    have sT := lay.sT
    have sR := lay.sR
    seg_read [hg1]
    exact hX i hi
  have hT1' : ∀ i < t + w, g1 (tB + i) = T1.testBit i := fun i hi ↦ by
    have tR := lay.tR
    seg_read [hg1]
  have hC1 : ∀ j < w, g1 (cB + j) = false := fun j hj ↦ by
    have tC := lay.tC
    have cR := lay.cR
    seg_read [hg1]
    exact hC j (by omega)
  have hZ1 : ∀ k < kap, g1 (zB + k) = false := fun k hk ↦ by
    have tZ := lay.tZ
    have zR := lay.zR
    seg_read [hg1]
    exact hZ k (by omega)
  have hR1 : ∀ k < w + kap + del - 1, g1 (cb + kap - 1 + k) = false := fun k hk ↦ by
    have tR := lay.tR
    seg_read [hg1]
    rw [show cb + kap - 1 + k = cb + (kap - 1 + k) by omega]
    exact hR _ (by omega)
  have conv2 : seg (cb + kap - 1) (w + kap + del - 1)
      (wrapRec w kap (fun j ↦ tape (pos + 2 * (kap - 1) + j)))
      (seg tB (t + w) (wrapVal w kap t K X T1).testBit g1) = g2 := by
    rw [hg1, hg2, hT2, seg_comm br1, seg_idem]
  have hT2' : ∀ i < t + w, g2 (tB + i) = T2.testBit i := fun i hi ↦ by
    have tR := lay.tR
    seg_read [hg2]
  have hC2 : ∀ j < kap - 1, g2 (cB + j) = false := fun j hj ↦ by
    have tC := lay.tC
    have cR := lay.cR
    seg_read [hg2]
    exact hC j (by omega)
  have hZ2 : ∀ k < kap, g2 (zB + k) = false := fun k hk ↦ by
    have tZ := lay.tZ
    have zR := lay.zR
    seg_read [hg2]
    exact hZ k (by omega)
  have hR2 : ∀ k < kap - 1, g2 (cb + 2 * kap + w + del - 2 + k) = false := fun k hk ↦ by
    have tR := lay.tR
    seg_read [hg2]
    rw [show cb + 2 * kap + w + del - 2 + k = cb + (2 * kap + w + del - 2 + k) by omega]
    exact hR _ (by omega)
  -- the run, call by call
  refine WRun.Is.congr
    (L := (∀ k < kap - 1, tape (pos + 2 * k + 1) = tape (pos + 2 * k)) ∧
      wrapLive w kap del tape (pos + 2 * (kap - 1)) ∧
      ∀ k < kap - 1, tape (pos + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k + 1) =
        tape (pos + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k))
    (c := (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1) * (σ * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1)))
    (f := seg (cb + 2 * kap + w + del - 2) (kap - 1)
      (fun k ↦ tape (pos + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k))
      (seg tB (t + w) (complCVal (t + w) kap K T2).testBit g2))
    (n := 2 * (kap - 1) + ((2 * (w + kap + del) - 1) + 2 * (kap - 1))) ?_ Iff.rfl (fun _ ↦ ?_)
    (fun _ ↦ ?_) (by omega)
  · rw [exec_seq]
    refine WRun.Is.bind ((complC_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ (t + w) kap K tB cB
      zB cb ?_ ?_ hkap (by omega) lay1 T ⟨c, g, none, pos⟩ rfl hT (fun j hj ↦ hC j (by omega))
      (fun k hk ↦ hZ k (by omega)) (fun k hk ↦ hR k (by omega))).congr Iff.rfl (fun _ ↦ rfl)
      (fun _ ↦ conv1) rfl) (fun _ ↦ ?_)
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine WRun.Is.bind ((wrapAdd_run ae dim tape d _ (fun u ↦ u) _ _ w kap del K sA t tB cB zB
      (cb + kap - 1) ?_ ?_ hkap hkw hdel hdw lay2 X T1
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g1, none, pos + 2 * (kap - 1)⟩ rfl hX1 hT1' hC1
      hZ1 hR1).congr Iff.rfl (fun _ ↦ hσ.symm) (fun _ ↦ conv2) rfl) (fun _ ↦ ?_)
    · simp [nexpr_eval]
      omega
    · exact fun u ↦ idxVar_eval ae u _
    refine (complC_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ (t + w) kap K tB cB zB
      (cb + 2 * kap + w + del - 2) ?_ ?_ hkap (by omega) lay3 T2
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1) * σ, g2, none,
        pos + 2 * (kap - 1) + (2 * (w + kap + del) - 1)⟩ rfl hT2' hC2 hZ2 hR2).congr Iff.rfl
      (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
  · subst hσ hT1
    show _ = (Real.sqrt 2 / 2 : ℂ) ^ (3 * kap + w + del - 3) *
      sgn (tape (pos + 2 * (kap - 1) + 2 * (w + kap - 2)) &&
        xor (wrapCarry w t X (complCVal (t + w) kap K T))
          (wrapCmp w kap del t K X (complCVal (t + w) kap K T)))
    rw [show 3 * kap + w + del - 3 = (kap - 1) + (w + kap + del - 1) + (kap - 1) by omega,
      pow_add, pow_add]
    ring
  · show _ = seg (cb + 2 * kap + w + del - 2) (kap - 1)
      (fun k ↦ tape (pos + 2 * (kap - 1) + (2 * (w + kap + del) - 1) + 2 * k))
      (seg (cb + kap - 1) (w + kap + del - 1)
        (wrapRec w kap (fun j ↦ tape (pos + 2 * (kap - 1) + j)))
        (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
          (seg tB (t + w) (wrapSubVal w kap t K X T).testBit g)))
    have hsub : wrapSubVal w kap t K X T = complCVal (t + w) kap K T2 := by
      rw [hT2, hT1]
      rfl
    rw [hsub, hg2, seg_comm br2, seg_comm br1, seg_idem]

/-! ## The slice steps as runs of releases -/

/-- `iqComplC` is `kap − 1` releases (`Release.Rel`), the target written over the records. -/
theorem complC_rel (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap K tB cB zB cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, K, tB, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (lay : ComplCLay n kap tB cB zB cb dim) (T : Nat) (s : WState) (hs : s.pend = none)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i)
    (hC : ∀ j < kap - 1, s.word (cB + j) = false) (hZ : ∀ k < kap, s.word (zB + k) = false)
    (hR : ∀ k < kap - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 5) (.call "iqComplC" args (.gen x)) env W s)
      s (kap - 1)
      (seg tB n (complCVal n kap K T).testBit (seg cb (kap - 1) (relOut tape s.pos) s.word)) :=
  (complC_run ae dim tape d env W args x n kap K tB cB zB cb hargs hW hkap hkn lay T s hs hT hC
    hZ hR).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ seg_comm lay.tr.symm) rfl

/-- **The target after a slice addition**: the slice `X` of `w` bits added into the window of
`w + rr` bits from `t`, the carry out of the window dropped. -/
def localAddVal (w rr t X T : Nat) : Nat := setRegN T t (w + rr) (X % 2 ^ w + (T >>> t))

/-- `iqLocalAdd` into the window from `t` of a target register is `w + rr − 1` releases, the
target written over the records. -/
theorem localAdd_rel (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (w rr sA tB t cB zB cb n : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [w, rr, sA, tB + t, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hwr : 2 ≤ w + rr)
    (htn : t + (w + rr) ≤ n)
    (lay : SliceLay w n (w + rr - 1) rr (w + rr - 1) sA tB cB zB cb dim) (X T : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i)
    (hC : ∀ j < w + rr - 1, s.word (cB + j) = false) (hZ : ∀ j < rr, s.word (zB + j) = false)
    (hR : ∀ k < w + rr - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 5) (.call "iqLocalAdd" args (.gen x)) env W s)
      s (w + rr - 1)
      (seg tB n (localAddVal w rr t X T).testBit
        (seg cb (w + rr - 1) (relOut tape s.pos) s.word)) := by
  have lay' : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA (tB + t) cB zB cb dim :=
    lay.sub htn (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  have hY : ∀ i < w + rr, s.word (tB + t + i) = (T >>> t).testBit i := fun i hi ↦ by
    rw [Nat.testBit_shiftRight, Nat.add_assoc]
    exact hT (t + i) (by omega)
  have tR := lay.tR
  have h1 : tB + t + (w + rr) ≤ cb ∨ cb + (w + rr - 1) ≤ tB + t := by omega
  have h2 : seg tB n T.testBit (seg cb (w + rr - 1) (relOut tape s.pos) s.word) =
      seg cb (w + rr - 1) (relOut tape s.pos) s.word :=
    seg_self fun i hi ↦ by
      seg_read []
      exact hT i hi
  unfold Rel
  refine (localAddAt_run ae dim tape d env W args x w rr sA (tB + t) cB zB cb hargs hW hwr lay' X
    (T >>> t) s hs hX hY hC hZ hR).congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
  exact (seg_comm h1).symm.trans
    ((congrArg (seg (tB + t) (w + rr) (X % 2 ^ w + (T >>> t)).testBit) h2.symm).trans
      ((seg_sub htn).trans (seg_congr fun i hi ↦ (testBit_setRegN T t (w + rr) _ i).symm)))

/-- `iqLocalSub` is `2·(kap − 1) + (w + rr − 1)` releases, the target written over the
records. -/
theorem localSub_rel (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap K w rr sA tB t cB zB cb cw zw : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, K, w, rr, sA, tB, t, cB, zB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (hwr : 2 ≤ w + rr) (htn : t + (w + rr) ≤ n) (hcw1 : kap - 1 ≤ cw) (hcw2 : w + rr - 1 ≤ cw)
    (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (lay : SliceLay w n cw zw (2 * kap + w + rr - 3) sA tB cB zB cb dim) (X T : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false)
    (hR : ∀ k < 2 * kap + w + rr - 3, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 6) (.call "iqLocalSub" args (.gen x)) env W s)
      s (2 * (kap - 1) + (w + rr - 1))
      (seg tB n (localSubVal n kap K w rr t X T).testBit
        (seg cb (2 * (kap - 1) + (w + rr - 1)) (relOut tape s.pos) s.word)) := by
  have tR := lay.tR
  have hbr : cb + (kap - 1 + (w + rr - 1) + (kap - 1)) ≤ tB ∨ tB + n ≤ cb := by omega
  unfold Rel
  refine (localSub_run ae dim tape d env W args x n kap K w rr sA tB t cB zB cb cw zw hargs hW
    hkap hkn hwr htn hcw1 hcw2 hzw1 hzw2 lay X T s hs hX hT hC hZ hR).congr ?_ (fun _ ↦ ?_)
    (fun _ ↦ ?_) (by omega)
  · rw [show 2 * (kap - 1) + (w + rr - 1) = (kap - 1) + ((w + rr - 1) + (kap - 1)) by omega,
      relLive_add, relLive_add]
    exact Iff.rfl
  · congr 1
    omega
  · show seg (cb + kap + w + rr - 2) (kap - 1)
      (relOut tape (s.pos + 2 * (kap - 1) + 2 * (w + rr - 1)))
      (seg (cb + kap - 1) (w + rr - 1) (relOut tape (s.pos + 2 * (kap - 1)))
        (seg cb (kap - 1) (relOut tape s.pos)
          (seg tB n (localSubVal n kap K w rr t X T).testBit s.word))) = _
    rw [show cb + kap - 1 = cb + (kap - 1) by omega, seg_relOut_append,
      show cb + kap + w + rr - 2 = cb + (kap - 1 + (w + rr - 1)) by omega,
      show s.pos + 2 * (kap - 1) + 2 * (w + rr - 1) = s.pos + 2 * (kap - 1 + (w + rr - 1)) by
        omega,
      seg_relOut_append, seg_comm hbr,
      show kap - 1 + (w + rr - 1) + (kap - 1) = 2 * (kap - 1) + (w + rr - 1) by omega]

/-! ## A chain of slice steps -/

/-- **What a chain of slice steps keeps of the word under the target**: the slice register, the
clear carries and pad, and the records from `lo` on, not yet used. -/
structure SliceInv (sw cw zw tot sA cB zB cb lo : Nat) (S : Nat) (R : Word) : Prop where
  x : ∀ j < sw, R (sA + j) = S.testBit j
  c : ∀ j < cw, R (cB + j) = false
  z : ∀ j < zw, R (zB + j) = false
  r : ∀ k, lo ≤ k → k < tot → R (cb + k) = false

/-- A step that writes `m` records from `lo` keeps the rest. -/
theorem SliceInv.step {sw n cw zw tot sA tB cB zB cb dim lo S : Nat} {R : Word}
    (L : SliceLay sw n cw zw tot sA tB cB zB cb dim)
    (h : SliceInv sw cw zw tot sA cB zB cb lo S R) {m lo' : Nat} (o : Nat → Bool)
    (hlo : lo + m ≤ lo') (hm : lo + m ≤ tot) :
    SliceInv sw cw zw tot sA cB zB cb lo' S (seg (cb + lo) m o R) :=
  { x := fun j hj ↦ by
      have := L.sR
      rw [seg_out (by omega)]
      exact h.x j hj
    c := fun j hj ↦ by
      have := L.cR
      rw [seg_out (by omega)]
      exact h.c j hj
    z := fun j hj ↦ by
      have := L.zR
      rw [seg_out (by omega)]
      exact h.z j hj
    r := fun k hk1 hk2 ↦ by
      rw [seg_out (by omega)]
      exact h.r k (by omega) hk2 }

/-- The invariant from a later record on. -/
theorem SliceInv.mono {sw cw zw tot sA cB zB cb lo S : Nat} {R : Word}
    (h : SliceInv sw cw zw tot sA cB zB cb lo S R) {lo' : Nat} (hlo : lo ≤ lo') :
    SliceInv sw cw zw tot sA cB zB cb lo' S R :=
  ⟨h.x, h.c, h.z, fun k hk1 hk2 ↦ h.r k (by omega) hk2⟩

/-- Records written below `lo` keep the invariant. -/
theorem SliceInv.below {sw n cw zw tot sA tB cB zB cb dim lo S : Nat} {R : Word}
    (L : SliceLay sw n cw zw tot sA tB cB zB cb dim)
    (h : SliceInv sw cw zw tot sA cB zB cb lo S R) {b m : Nat} (o : Nat → Bool) (hb : cb ≤ b)
    (hm : b + m ≤ cb + lo) (hlo : lo ≤ tot) :
    SliceInv sw cw zw tot sA cB zB cb lo S (seg b m o R) :=
  { x := fun j hj ↦ by
      have := L.sR
      rw [seg_out (by omega)]
      exact h.x j hj
    c := fun j hj ↦ by
      have := L.cR
      rw [seg_out (by omega)]
      exact h.c j hj
    z := fun j hj ↦ by
      have := L.zR
      rw [seg_out (by omega)]
      exact h.z j hj
    r := fun k hk1 hk2 ↦ by
      rw [seg_out (by omega)]
      exact h.r k hk1 hk2 }

/-! ## A digit of the product's slice -/

/-- The records a digit uses: the adder's `m`, and the two complements' when it subtracts. -/
def digitR (sg kap m : Nat) : Nat := if sg = 0 then m else 2 * (kap - 1) + m

/-- The target after a digit: the slice added into the window from `t`, or subtracted. -/
def digitVal (sg n kap K w rr t X T : Nat) : Nat :=
  if sg = 0 then localAddVal w rr t X T else localSubVal n kap K w rr t X T

/-- **`iqAddBDigit(n, ns, kap, rr, K, sg, d, sB, tB, cB, zB, cb)` on words**, called on the
caller's wires, `w = ns − n/2` the slice's width and `sA = sB + n/2` its first wire: the slice
is added into the window from `d` when `sg = 0` and subtracted otherwise.  A run of
`digitR sg kap (w + rr − 1)` releases. -/
theorem addBDigit_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n ns kap rr K sg t sB tB cB zB cb cw zw w sA : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, ns, kap, rr, K, sg, t, sB, tB, cB, zB, cb])
    (hw : w = ns - n / 2) (hsA : sA = sB + n / 2)
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (hwr : 2 ≤ w + rr) (htn : t + (w + rr) ≤ n) (hcw1 : kap - 1 ≤ cw) (hcw2 : w + rr - 1 ≤ cw)
    (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (lay : SliceLay w n cw zw (2 * kap + w + rr - 3) sA tB cB zB cb dim) (X T : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = X.testBit i)
    (hT : ∀ i < n, s.word (tB + i) = T.testBit i) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hZ : ∀ k < zw, s.word (zB + k) = false)
    (hR : ∀ k < 2 * kap + w + rr - 3, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 7) (.call "iqAddBDigit" args (.gen x)) env W
        s) s (digitR sg kap (w + rr - 1))
      (seg tB n (digitVal sg n kap K w rr t X T).testBit
        (seg cb (digitR sg kap (w + rr - 1)) (relOut tape s.pos) s.word)) := by
  subst hw hsA
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqAddBDigit" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 6) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  have hp : (GPred.isZero (.var "sg")).eval
      (List.zip ["n", "ns", "kap", "rr", "K", "sg", "d", "sB", "tB", "cB", "zB", "cb"]
        [n, ns, kap, rr, K, sg, t, sB, tB, cB, zB, cb] ++ env) ae = (sg == 0) := by
    simp [GPred.eval, nexpr_eval]
  rw [exec_ite, hp]
  by_cases h0 : sg = 0
  · have lay' : SliceLay (ns - n / 2) n (ns - n / 2 + rr - 1) rr (ns - n / 2 + rr - 1)
        (sB + n / 2) tB cB zB cb dim :=
      lay.sub (t := 0) (Nat.le_of_eq (Nat.zero_add n)) hcw2 hzw2 (Nat.le_refl _) (by omega)
    rw [ite_eq_left (by simp [h0]), digitR, digitVal, ite_eq_left h0, ite_eq_left h0]
    exact localAdd_rel ae dim tape (d + 1) _ (fun u ↦ u) _ _ (ns - n / 2) rr (sB + n / 2) tB t cB
      zB cb n (by simp [nexpr_eval]) (fun u ↦ idxVar_eval ae u _) hwr htn lay' X T s hs hX hT
      (fun j hj ↦ hC j (by omega)) (fun j hj ↦ hZ j (by omega)) (fun k hk ↦ hR k (by omega))
  · rw [ite_eq_right (by simp [h0]), digitR, digitVal, ite_eq_right h0, ite_eq_right h0]
    exact localSub_rel ae dim tape d _ (fun u ↦ u) _ _ n kap K (ns - n / 2) rr (sB + n / 2) tB t
      cB zB cb cw zw (by simp [nexpr_eval]) (fun u ↦ idxVar_eval ae u _) hkap hkn hwr htn hcw1
      hcw2 hzw1 hzw2 lay X T s hs hX hT hC hZ hR

/-! ## The digits of a product's slice, one after the other -/

/-- The target after the first `k` digits: digit `i` adds the slice `X` into the window from
`t i` when `sg i = 0` and subtracts it otherwise. -/
def digitsVal (sg t : Nat → Nat) (n kap K w rr X : Nat) : Nat → Nat → Nat
  | 0, T => T
  | k + 1, T => digitVal (sg k) n kap K w rr (t k) X (digitsVal sg t n kap K w rr X k T)

/-- The tape position after the first `k` digits from `p`. -/
def digitsPos (sg : Nat → Nat) (kap m p : Nat) : Nat → Nat
  | 0 => p
  | k + 1 => digitsPos sg kap m p k + 2 * digitR (sg k) kap m

/-- The records of the first `k` digits over the word `R`: digit `i` in the slot of `stride`
wires from `cb + lo + i·stride`. -/
def digitsRec (sg : Nat → Nat) (kap m cb lo stride p : Nat) : Nat → Word → Word
  | 0, R => R
  | k + 1, R => seg (cb + (lo + k * stride)) (digitR (sg k) kap m)
      (relOut tape (digitsPos sg kap m p k)) (digitsRec sg kap m cb lo stride p k R)

theorem digitR_le (sg kap m : Nat) : digitR sg kap m ≤ 2 * (kap - 1) + m := by
  unfold digitR
  split_ifs <;> omega

/-- The digits' records are a change of the records `[cb + lo, cb + lo + k·stride)` only. -/
theorem digitsRec_recT (sg : Nat → Nat) (kap m cb lo stride p : Nat)
    (hst : 2 * (kap - 1) + m ≤ stride) :
    ∀ k, RecT (cb + lo) (k * stride) (digitsRec tape sg kap m cb lo stride p k)
  | 0 => ⟨fun _ _ _ ↦ rfl, fun _ _ h u h1 h2 ↦ h u h1 h2⟩
  | k + 1 => by
      have hmul : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
      have hc := digitR_le (sg k) kap m
      have h1 : RecT (cb + lo) ((k + 1) * stride)
          (seg (cb + (lo + k * stride)) (digitR (sg k) kap m)
            (relOut tape (digitsPos sg kap m p k))) :=
        RecT.ofSeg _ (by omega) (by omega)
      have h2 : RecT (cb + lo) ((k + 1) * stride) (digitsRec tape sg kap m cb lo stride p k) :=
        (digitsRec_recT sg kap m cb lo stride p hst k).mono (Nat.le_refl _) (by omega)
      show RecT (cb + lo) ((k + 1) * stride)
        (fun R ↦ seg (cb + (lo + k * stride)) (digitR (sg k) kap m)
          (relOut tape (digitsPos sg kap m p k)) (digitsRec tape sg kap m cb lo stride p k R))
      exact RecT.comp h1 h2

/-- The digits' records keep the slice register, the carries, the pad and the later slots. -/
theorem digitsRec_inv {sw n cw zw tot sA tB cB zB cb dim lo S : Nat} {R : Word}
    (L : SliceLay sw n cw zw tot sA tB cB zB cb dim)
    (h : SliceInv sw cw zw tot sA cB zB cb lo S R) (sg : Nat → Nat) (kap m stride p : Nat)
    (hst : 2 * (kap - 1) + m ≤ stride) :
    ∀ k, lo + k * stride ≤ tot →
      SliceInv sw cw zw tot sA cB zB cb (lo + k * stride) S
        (digitsRec tape sg kap m cb lo stride p k R)
  | 0, _ => by
      rw [Nat.zero_mul, Nat.add_zero]
      exact h
  | k + 1, hk => by
      have hmul : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
      have hdr := digitR_le (sg k) kap m
      exact (digitsRec_inv L h sg kap m stride p hst k (by omega)).step L
        (relOut tape (digitsPos sg kap m p k)) (by omega) (by omega)

set_option maxHeartbeats 1000000 in
/-- **Digit `k` of a chain**, from the word the first `k` digits leave: the target holds
`digitsVal … k T` over their records (`digitsRec`), and the digit is a run of
`digitR (sg k) kap (w + rr − 1)` releases to the same word for `k + 1`. -/
theorem addBDigit_step (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n ns kap rr K sB tB cB zB cb cw zw w sA tot lo stride p0 slot : Nat) (sg t : Nat → Nat)
    (k : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, ns, kap, rr, K, sg k, t k, sB, tB, cB, zB, slot])
    (hslot : slot = cb + (lo + k * stride)) (hw : w = ns - n / 2) (hsA : sA = sB + n / 2)
    (hns : n / 2 ≤ ns) (hstride : stride = 2 * (kap - 1) + (w + rr - 1))
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (hwr : 2 ≤ w + rr) (htn : t k + (w + rr) ≤ n) (hcw1 : kap - 1 ≤ cw) (hcw2 : w + rr - 1 ≤ cw)
    (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw) (L : SliceLay ns n cw zw tot sB tB cB zB cb dim)
    (hk : lo + (k + 1) * stride ≤ tot) (S T : Nat) (R0 : Word)
    (inv : SliceInv ns cw zw tot sB cB zB cb lo S R0) (s : WState) (hs : s.pend = none)
    (hword : s.word = seg tB n (digitsVal sg t n kap K w rr (S >>> (n / 2)) k T).testBit
      (digitsRec tape sg kap (w + rr - 1) cb lo stride p0 k R0))
    (hpos : s.pos = digitsPos sg kap (w + rr - 1) p0 k) :
    Rel tape (exec iqGadgets ae dim true tape (d + 7) (.call "iqAddBDigit" args (.gen x)) env W
        s) s (digitR (sg k) kap (w + rr - 1))
      (seg tB n (digitsVal sg t n kap K w rr (S >>> (n / 2)) (k + 1) T).testBit
        (digitsRec tape sg kap (w + rr - 1) cb lo stride p0 (k + 1) R0)) := by
  subst hslot
  have hmul : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
  have hdr := digitR_le (sg k) kap (w + rr - 1)
  have invk := digitsRec_inv tape L inv sg kap (w + rr - 1) stride p0 (by omega) k (by omega)
  obtain ⟨Rk, hRk⟩ : ∃ Rk : Word,
      Rk = digitsRec tape sg kap (w + rr - 1) cb lo stride p0 k R0 := ⟨_, rfl⟩
  obtain ⟨Tk, hTk⟩ : ∃ Tk : Nat, Tk = digitsVal sg t n kap K w rr (S >>> (n / 2)) k T :=
    ⟨_, rfl⟩
  rw [← hRk] at invk hword
  rw [← hTk] at hword
  have lay : SliceLay w n cw zw (2 * kap + w + rr - 3) sA tB cB zB (cb + (lo + k * stride))
      dim := by
    subst hw hsA
    exact (L.slice (a := n / 2) (by omega)).sub (t := 0) (Nat.le_of_eq (Nat.zero_add n))
      (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
  have sT := L.sT
  have tC := L.tC
  have tZ := L.tZ
  have tR := L.tR
  have hX : ∀ i < w, s.word (sA + i) = (S >>> (n / 2)).testBit i := fun i hi ↦ by
    rw [hword, hsA, seg_out (by omega), Nat.add_assoc, invk.x _ (by omega),
      Nat.testBit_shiftRight]
  have hT : ∀ i < n, s.word (tB + i) = Tk.testBit i := fun i hi ↦ by rw [hword, seg_at hi]
  have hC : ∀ j < cw, s.word (cB + j) = false := fun j hj ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.c j hj
  have hZ : ∀ j < zw, s.word (zB + j) = false := fun j hj ↦ by
    rw [hword, seg_out (by omega)]
    exact invk.z j hj
  have hR : ∀ j < 2 * kap + w + rr - 3, s.word (cb + (lo + k * stride) + j) = false :=
    fun j hj ↦ by
      rw [hword, seg_out (by omega), Nat.add_assoc]
      exact invk.r _ (by omega) (by omega)
  have key := addBDigit_run ae dim tape d env W args x n ns kap rr K (sg k) (t k) sB tB cB zB
    (cb + (lo + k * stride)) cw zw w sA hargs hw hsA hW hkap hkn hwr htn hcw1 hcw2 hzw1 hzw2 lay
    (S >>> (n / 2)) Tk s hs hX hT hC hZ hR
  unfold Rel at key ⊢
  refine key.congr Iff.rfl (fun _ ↦ rfl) (fun _ ↦ ?_) rfl
  rw [hword, hpos, hTk, hRk]
  exact seg_absorb (by omega)

/-- The releases of five digits. -/
def digits5R (sg : Nat → Nat) (kap m : Nat) : Nat :=
  digitR (sg 0) kap m + (digitR (sg 1) kap m + (digitR (sg 2) kap m +
    (digitR (sg 3) kap m + digitR (sg 4) kap m)))

set_option maxHeartbeats 2000000 in
/-- **Five digits one after the other**, from a word whose target holds `T` over `R0`: a run of
releases to the word with the target `digitsVal … 5 T` over the five digits' records. -/
theorem addBDigits5_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (a0 a1 a2 a3 a4 : List GExpr)
    (x0 x1 x2 x3 x4 : GExpr)
    (n ns kap rr K sB tB cB zB cb cw zw w sA tot lo stride : Nat) (sg t slot : Nat → Nat)
    (h0 : a0.map (fun e ↦ e.eval env ae) =
      [n, ns, kap, rr, K, sg 0, t 0, sB, tB, cB, zB, slot 0])
    (h1 : a1.map (fun e ↦ e.eval env ae) =
      [n, ns, kap, rr, K, sg 1, t 1, sB, tB, cB, zB, slot 1])
    (h2 : a2.map (fun e ↦ e.eval env ae) =
      [n, ns, kap, rr, K, sg 2, t 2, sB, tB, cB, zB, slot 2])
    (h3 : a3.map (fun e ↦ e.eval env ae) =
      [n, ns, kap, rr, K, sg 3, t 3, sB, tB, cB, zB, slot 3])
    (h4 : a4.map (fun e ↦ e.eval env ae) =
      [n, ns, kap, rr, K, sg 4, t 4, sB, tB, cB, zB, slot 4])
    (hslot : ∀ k < 5, slot k = cb + (lo + k * stride)) (hw : w = ns - n / 2)
    (hsA : sA = sB + n / 2) (hns : n / 2 ≤ ns) (hstride : stride = 2 * (kap - 1) + (w + rr - 1))
    (hW0 : ∀ u, W (x0.eval ((idxVar, u) :: env) ae) = u)
    (hW1 : ∀ u, W (x1.eval ((idxVar, u) :: env) ae) = u)
    (hW2 : ∀ u, W (x2.eval ((idxVar, u) :: env) ae) = u)
    (hW3 : ∀ u, W (x3.eval ((idxVar, u) :: env) ae) = u)
    (hW4 : ∀ u, W (x4.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (hwr : 2 ≤ w + rr) (htn : ∀ k < 5, t k + (w + rr) ≤ n) (hcw1 : kap - 1 ≤ cw)
    (hcw2 : w + rr - 1 ≤ cw) (hzw1 : kap ≤ zw) (hzw2 : rr ≤ zw)
    (L : SliceLay ns n cw zw tot sB tB cB zB cb dim) (htot : lo + 5 * stride ≤ tot)
    (S T : Nat) (R0 : Word) (inv : SliceInv ns cw zw tot sB cB zB cb lo S R0) (s : WState)
    (hs : s.pend = none) (hword : s.word = seg tB n T.testBit R0) :
    Rel tape (exec iqGadgets ae dim true tape (d + 7)
        (.seq (.call "iqAddBDigit" a0 (.gen x0)) (.seq (.call "iqAddBDigit" a1 (.gen x1))
          (.seq (.call "iqAddBDigit" a2 (.gen x2)) (.seq (.call "iqAddBDigit" a3 (.gen x3))
            (.call "iqAddBDigit" a4 (.gen x4)))))) env W s) s
      (digits5R sg kap (w + rr - 1))
      (seg tB n (digitsVal sg t n kap K w rr (S >>> (n / 2)) 5 T).testBit
        (digitsRec tape sg kap (w + rr - 1) cb lo stride s.pos 5 R0)) := by
  unfold digits5R
  rw [exec_seq]
  refine Rel.bind tape (addBDigit_step ae dim tape d env W a0 x0 n ns kap rr K sB tB cB zB cb cw
    zw w sA tot lo stride s.pos (slot 0) sg t 0 h0 (hslot 0 (by omega)) hw hsA hns hstride hW0
    hkap hkn hwr (htn 0 (by omega)) hcw1 hcw2 hzw1 hzw2 L (by omega) S T R0 inv s hs hword rfl)
    ?_
  rw [exec_seq]
  refine Rel.bind tape (addBDigit_step ae dim tape d env W a1 x1 n ns kap rr K sB tB cB zB cb cw
    zw w sA tot lo stride s.pos (slot 1) sg t 1 h1 (hslot 1 (by omega)) hw hsA hns hstride hW1
    hkap hkn hwr (htn 1 (by omega)) hcw1 hcw2 hzw1 hzw2 L (by omega) S T R0 inv _ rfl rfl rfl)
    ?_
  rw [exec_seq]
  refine Rel.bind tape (addBDigit_step ae dim tape d env W a2 x2 n ns kap rr K sB tB cB zB cb cw
    zw w sA tot lo stride s.pos (slot 2) sg t 2 h2 (hslot 2 (by omega)) hw hsA hns hstride hW2
    hkap hkn hwr (htn 2 (by omega)) hcw1 hcw2 hzw1 hzw2 L (by omega) S T R0 inv _ rfl rfl rfl)
    ?_
  rw [exec_seq]
  refine Rel.bind tape (addBDigit_step ae dim tape d env W a3 x3 n ns kap rr K sB tB cB zB cb cw
    zw w sA tot lo stride s.pos (slot 3) sg t 3 h3 (hslot 3 (by omega)) hw hsA hns hstride hW3
    hkap hkn hwr (htn 3 (by omega)) hcw1 hcw2 hzw1 hzw2 L (by omega) S T R0 inv _ rfl rfl rfl)
    ?_
  exact addBDigit_step ae dim tape d env W a4 x4 n ns kap rr K sB tB cB zB cb cw zw w sA tot lo
    stride s.pos (slot 4) sg t 4 h4 (hslot 4 (by omega)) hw hsA hns hstride hW4 hkap hkn hwr
    (htn 4 (by omega)) hcw1 hcw2 hzw1 hzw2 L (by omega) S T R0 inv _ rfl rfl rfl

#verify_clean complC_run
#verify_clean rails_triPad
#verify_clean recsOff_triPad
#verify_clean localAddAt_run
#verify_clean triPad_conv
#verify_clean padAdd_run
#verify_clean localSub_run
#verify_clean wrapSub_run
#verify_clean complC_rel
#verify_clean localAdd_rel
#verify_clean localSub_rel
#verify_clean SliceInv.step
#verify_clean addBDigit_run
#verify_clean digitsRec_inv
#verify_clean addBDigit_step
#verify_clean addBDigits5_run

end FormalRV.Audit.IonQ.Compilation.Run
