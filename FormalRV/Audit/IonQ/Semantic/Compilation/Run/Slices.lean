import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModNeg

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
      simp only [seg, hu, if_false]
  -- the complement
  have r3 : ∀ i < n, g3 (tB + i) = (setRegN T 0 kap (K + T)).testBit i := fun i hi ↦ by
    have tr := lay.tr
    rw [testBit_setRegN]
    by_cases hik : i < kap
    · rw [if_pos ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero]
      seg_read [hg3]
    · rw [if_neg (by omega)]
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
      simp only [seg, hu, hu2, if_false]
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
  have hw : s.word = lab3 (wA (triPad w sA tW cB zB)) (wB (triPad w sA tW cB zB))
      (wC (triPad w sA tW cB zB)) (w + rr) (w + rr - 1) s.word (X % 2 ^ w).testBit Y.testBit
      (fun _ ↦ false) :=
    lab3_of_reads
      (fun i hi ↦ by
        rw [wA_triPad, Nat.testBit_mod_two_pow]
        by_cases hiw : i < w
        · rw [if_pos hiw, hX i hiw]
          simp [hiw]
        · rw [if_neg hiw, hZ (i - w) (by omega)]
          simp [hiw])
      (fun i hi ↦ by rw [wB_triPad]; exact hY i hi)
      (fun j hj ↦ by rw [wC_triPad]; exact hC j hj)
  have conv : lab3 (wA (triPad w sA tW cB zB)) (wB (triPad w sA tW cB zB))
      (wC (triPad w sA tW cB zB)) (w + rr) (w + rr - 1)
      (wr (fun k ↦ cb + k) (fun k ↦ tape (s.pos + 2 * k)) (w + rr - 1) s.word)
      (X % 2 ^ w).testBit (X % 2 ^ w + Y).testBit (fun _ ↦ false) =
      seg cb (w + rr - 1) (fun k ↦ tape (s.pos + 2 * k))
        (seg tW (w + rr) (X % 2 ^ w + Y).testBit s.word) := by
    rw [lab3_segPad (fun i hi ↦ by rw [wA_triPad, if_pos hi])
      (fun j _ ↦ by rw [wA_triPad, if_neg (by omega), Nat.add_sub_cancel_left])
      (fun i _ ↦ wB_triPad _ _ _ _ _ i) (fun j _ ↦ wC_triPad _ _ _ _ _ j), wr_seg]
    have h1 : seg sA w (X % 2 ^ w).testBit
        (seg cb (w + rr - 1) (fun k ↦ tape (s.pos + 2 * k)) s.word) =
        seg cb (w + rr - 1) (fun k ↦ tape (s.pos + 2 * k)) s.word :=
      seg_self fun i hi ↦ by
        have sR := lay.sR
        seg_read []
        rw [hX i hi, Nat.testBit_mod_two_pow]
        simp [hi]
    have h2 : seg zB rr (fun j ↦ (X % 2 ^ w).testBit (w + j))
        (seg cb (w + rr - 1) (fun k ↦ tape (s.pos + 2 * k)) s.word) =
        seg cb (w + rr - 1) (fun k ↦ tape (s.pos + 2 * k)) s.word :=
      seg_self fun j hj ↦ by
        have zR := lay.zR
        have hnot : ¬ (w + j < w) := by omega
        seg_read []
        rw [hZ j hj, Nat.testBit_mod_two_pow]
        simp [hnot]
    have h3 : seg cB (w + rr - 1) (fun _ ↦ false)
        (seg tW (w + rr) (X % 2 ^ w + Y).testBit s.word) =
        seg tW (w + rr) (X % 2 ^ w + Y).testBit s.word :=
      seg_self fun j hj ↦ by
        have tC := lay.tC
        seg_read []
        exact hC j hj
    rw [h1, h2, seg_comm lay.tR, seg_comm lay.cR, h3]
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

#verify_clean complC_run
#verify_clean rails_triPad
#verify_clean recsOff_triPad
#verify_clean localAddAt_run
#verify_clean localSub_run
#verify_clean wrapSub_run

end FormalRV.Audit.IonQ.Compilation.Run
