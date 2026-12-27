import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ModAdd

/-!
# The runs of the modular complement and subtraction on words

`iqModComplAt(n, kap, K, cb, bB, cB)` complements a register and adds `2^kap − K` into its
`kap` low bits, the carries out of them dropped: the approximate complement modulo `2^n − K`.
`iqModSubAt` is a complement, the wrap addition and a complement.

* `complVal`, `ComplLay`, `complAt_run`: **`iqModComplAt`**: the register becomes `complVal`,
  the carries and the pad are left clear, the `kap − 1` records hold the outcomes, and the
  coefficient is `(√2/2)^(kap − 1)`: no sign.
* `ModLay.sub`, `ModLay.compl`: the layouts of the parts of a modular gadget.
* `subVal`, `subAt_run`: **`iqModSubAt`**: the second operand becomes `subVal`, and the only
  sign is the wrap addition's, at the complemented operand.  The words between the three calls
  are put in order by `Segments.seg_comm` and `seg_idem`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.QParamSpec.BasisCarryTree (carryAtB)
open GEWordContract (setRegN testBit_setRegN)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-! ## The complement -/

/-- **The register after `iqModComplAt`**: every bit complemented, then `2^kap − K` added into
the `kap` low bits, the carries out of them dropped. -/
def complVal (n kap K T : Nat) : Nat :=
  setRegN (cmplN n T) 0 kap ((2 ^ kap - K) + cmplN n T)

theorem testBit_complVal (n kap K T q : Nat) :
    (complVal n kap K T).testBit q =
      if q < kap then ((2 ^ kap - K) + cmplN n T).testBit q else (cmplN n T).testBit q := by
  unfold complVal
  rw [testBit_setRegN]
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]

/-- **The registers of `iqModComplAt` on the device**: the operand `[bB, bB + n)`, the carries
and the pad `[cB, cB + 2·kap)` and the records `[cb, cb + kap − 1)`, pairwise disjoint. -/
structure ComplLay (n kap bB cB cb dim : Nat) : Prop where
  bLt : bB + n ≤ dim
  cLt : cB + 2 * kap ≤ dim
  rLt : cb + (kap - 1) ≤ dim
  bc : bB + n ≤ cB ∨ cB + 2 * kap ≤ bB
  br : bB + n ≤ cb ∨ cb + (kap - 1) ≤ bB
  cr : cB + 2 * kap ≤ cb ∨ cb + (kap - 1) ≤ cB

set_option maxHeartbeats 2000000 in
/-- **`iqModComplAt(n, kap, K, cb, bB, cB)` on words**, called on the caller's wires.  The
register `T` on `[bB, bB + n)` becomes `complVal n kap K T`; the carries `[cB, cB + kap − 1)`
and the pad `[cB + kap, cB + 2·kap)` are clear before and after, the records hold the outcomes
of the constant's addition, and the coefficient is `(√2/2)^(kap − 1)`. -/
theorem complAt_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap K cb bB cB : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, K, cb, bB, cB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (lay : ComplLay n kap bB cB cb dim) (T : Nat) (s : WState) (hs : s.pend = none)
    (hT : ∀ i < n, s.word (bB + i) = T.testBit i)
    (hC : ∀ j < 2 * kap, s.word (cB + j) = false)
    (hR : ∀ k < kap - 1, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 5) (.call "iqModComplAt" args (.gen x)) env W s).Is s
      (∀ k < kap - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (kap - 1))
      (seg cb (kap - 1) (fun k ↦ tape (s.pos + 2 * k))
        (seg bB n (complVal n kap K T).testBit s.word))
      (2 * (kap - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqModComplAt" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 4) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hT hC hR
  have bLt := lay.bLt
  have cLt := lay.cLt
  have rLt := lay.rLt
  have hC' : ∀ u, cB ≤ u → u < cB + 2 * kap → g u = false := fun u h1 h2 ↦ by
    have := hC (u - cB) (by omega)
    rwa [show cB + (u - cB) = u by omega] at this
  -- the words between the statements
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg bB n (cmplN n T).testBit g := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg (cB + kap) kap (2 ^ kap - K).testBit g1 := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3 : Word, g3 = seg bB kap ((2 ^ kap - K) + cmplN n T).testBit
      (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k)) g2) := ⟨_, rfl⟩
  -- the complement
  have conv1 : wr (fun k ↦ bB + k) (fun k ↦ !g (bB + k)) n g = g1 := by
    rw [wr_seg, hg1]
    exact seg_congr fun i hi ↦ by rw [hT i hi, testBit_cmplN hi]
  -- the constant on the pad
  have r1pad : ∀ k < kap, g1 (cB + kap + k) = false := fun k hk ↦ by
    have bc := lay.bc
    seg_read [hg1]
    rw [Nat.add_assoc]
    exact hC _ (by omega)
  have conv2 : wr (fun k ↦ cB + kap + k)
      (fun k ↦ xor (g1 (cB + kap + k)) ((2 ^ kap - K).testBit k)) kap g1 = g2 := by
    rw [wr_seg, hg2]
    exact seg_congr fun k hk ↦ by rw [r1pad k hk, Bool.false_xor]
  -- the constant's addition
  have hr3 : Rails (tri (cB + kap) bB cB) kap (kap - 1) dim := by
    have bc := lay.bc
    exact rails_tri dim (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrc3 : RecsOff (tri (cB + kap) bB cB) kap (kap - 1) cb (kap - 1) dim := by
    have br := lay.br
    have cr := lay.cr
    exact recsOff_tri dim (by omega) (by omega) (by omega) (by omega)
  have hw3 : g2 = lab3 (wA (tri (cB + kap) bB cB)) (wB (tri (cB + kap) bB cB))
      (wC (tri (cB + kap) bB cB)) kap (kap - 1) g2 (2 ^ kap - K).testBit (cmplN n T).testBit
      (fun _ ↦ false) :=
    lab3_of_reads (fun i hi ↦ by rw [wA_tri]; seg_read [hg2])
      (fun i hi ↦ by
        have bc := lay.bc
        rw [wB_tri]
        seg_read [hg2, hg1])
      (fun j hj ↦ by
        have bc := lay.bc
        rw [wC_tri]
        seg_read [hg2, hg1]
        exact hC j (by omega))
  have hclr3 : ∀ k < kap - 1, g2 (cb + k) = false := fun k hk ↦ by
    have br := lay.br
    have cr := lay.cr
    seg_read [hg2, hg1]
    exact hR k hk
  have conv3 : lab3 (wA (tri (cB + kap) bB cB)) (wB (tri (cB + kap) bB cB))
      (wC (tri (cB + kap) bB cB)) kap (kap - 1)
      (wr (fun k ↦ cb + k) (fun k ↦ tape (pos + 2 * k)) (kap - 1) g2) (2 ^ kap - K).testBit
      ((2 ^ kap - K) + cmplN n T).testBit (fun _ ↦ false) = g3 := by
    rw [lab3_seg (fun i _ ↦ wA_tri _ _ _ i) (fun i _ ↦ wB_tri _ _ _ i)
      (fun j _ ↦ wC_tri _ _ _ j), wr_seg, hg3]
    have bc := lay.bc
    have br := lay.br
    have cr := lay.cr
    funext u
    have hcase : (cB ≤ u ∧ u < cB + (kap - 1)) ∨ (bB ≤ u ∧ u < bB + kap) ∨
        (cB + kap ≤ u ∧ u < cB + kap + kap) ∨ (¬ (cB ≤ u ∧ u < cB + (kap - 1)) ∧
          ¬ (bB ≤ u ∧ u < bB + kap) ∧ ¬ (cB + kap ≤ u ∧ u < cB + kap + kap)) := by omega
    rcases hcase with hu | hu | hu | hu
    · seg_read [hg2, hg1]
      exact (hC' u (by omega) (by omega)).symm
    · seg_read []
    · seg_read [hg2]
    · seg_read []
  -- the constant off the pad
  have r3pad : ∀ k < kap, g3 (cB + kap + k) = (2 ^ kap - K).testBit k := fun k hk ↦ by
    have bc := lay.bc
    have cr := lay.cr
    seg_read [hg3, hg2]
  have conv4 : wr (fun k ↦ cB + kap + k)
      (fun k ↦ xor (g3 (cB + kap + k)) ((2 ^ kap - K).testBit k)) kap g3 =
      seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
        (seg bB n (complVal n kap K T).testBit g) := by
    rw [wr_seg]
    have bc := lay.bc
    have br := lay.br
    have cr := lay.cr
    funext u
    by_cases hu : cB + kap ≤ u ∧ u < cB + kap + kap
    · rw [seg_in hu.1 hu.2, r3pad (u - (cB + kap)) (by omega), Bool.xor_self]
      seg_read []
      exact (hC' u (by omega) (by omega)).symm
    · have hu' : u < cB + kap ∨ cB + kap + kap ≤ u := by omega
      rw [seg_out hu']
      have hcase : (cb ≤ u ∧ u < cb + (kap - 1)) ∨ (bB ≤ u ∧ u < bB + kap) ∨
          (bB + kap ≤ u ∧ u < bB + n) ∨ (¬ (cb ≤ u ∧ u < cb + (kap - 1)) ∧
            ¬ (bB ≤ u ∧ u < bB + n)) := by omega
      rcases hcase with hv | hv | hv | hv
      · seg_read [hg3]
      · seg_read [hg3]
        rw [testBit_complVal, ite_eq_left (by omega)]
      · seg_read [hg3, hg2, hg1]
        rw [testBit_complVal, ite_eq_right (by omega)]
      · seg_read [hg3, hg2, hg1]
  -- the run, statement by statement
  rw [exec_seq]
  refine WRun.Is.after_word ((xLoop_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ _ n ?_
    (fun k ↦ bB + k) ?_ ?_ ?_ ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv1)) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · exact fun i j _ _ e ↦ Nat.add_left_cancel e
  · intro k hk
    show bB + k < dim
    omega
  rw [exec_seq]
  refine WRun.Is.after_word ((xorConst_run ae dim tape (d + 2) _ (fun u ↦ u) _ _ (cB + kap) 1 kap
    (2 ^ kap - K) ?_ (fun u ↦ u) ?_ (fun k ↦ cB + kap + k) ?_ ?_ ?_ ⟨c, g1, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g1, none, pos⟩ G)) conv2)) ?_
  · simp [nexpr_eval]
  · exact funext fun u ↦ (idxVar_eval ae u _).symm
  · intro k _
    show cB + kap + 1 * k = cB + kap + k
    rw [Nat.one_mul]
  · exact fun i j _ _ e ↦ Nat.add_left_cancel e
  · intro k hk
    show cB + kap + k < dim
    omega
  rw [exec_seq]
  refine WRun.Is.then_word ((addNoCarry_run ae dim tape hr3 hkap cb hrc3 (2 ^ kap - K)
    (cmplN n T) g2 d _ (fun u ↦ u) _ _ ?_ ?_ ⟨c, g2, none, pos⟩ rfl hw3 hclr3).congr Iff.rfl
    (fun _ ↦ rfl) (fun _ ↦ conv3) rfl)
    ((xorConst_run ae dim tape (d + 2) _ (fun u ↦ u) _ _ (cB + kap) 1 kap (2 ^ kap - K) ?_
      (fun u ↦ u) ?_ (fun k ↦ cB + kap + k) ?_ ?_ ?_
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g3, none, pos + 2 * (kap - 1)⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g3, none, pos + 2 * (kap - 1)⟩ G)) conv4))
  · simp [nexpr_eval]
  · funext z
    simp [nexpr_eval, tri, idxVar]
  · simp [nexpr_eval]
  · exact funext fun u ↦ (idxVar_eval ae u _).symm
  · intro k _
    show cB + kap + 1 * k = cB + kap + k
    rw [Nat.one_mul]
  · exact fun i j _ _ e ↦ Nat.add_left_cancel e
  · intro k hk
    show cB + kap + k < dim
    omega

/-! ## The subtraction -/

/-- The layout with some of its records. -/
theorem ModLay.sub {n r aB bB cB cb dim : Nat} (L : ModLay n r aB bB cB cb dim) {cb' r' : Nat}
    (h1 : cb ≤ cb') (h2 : cb' + r' ≤ cb + r) : ModLay n r' aB bB cB cb' dim :=
  { aLt := L.aLt
    bLt := L.bLt
    cLt := L.cLt
    rLt := by have := L.rLt; omega
    ab := L.ab
    ac := L.ac
    ar := by have := L.ar; omega
    bc := L.bc
    br := by have := L.br; omega
    cr := by have := L.cr; omega }

/-- A modular gadget's registers are a complement's. -/
theorem ModLay.compl {n r aB bB cB cb dim : Nat} (L : ModLay n r aB bB cB cb dim) {kap : Nat}
    (hk : 2 * kap ≤ n) (hr : kap - 1 ≤ r) : ComplLay n kap bB cB cb dim :=
  { bLt := L.bLt
    cLt := by have := L.cLt; omega
    rLt := by have := L.rLt; omega
    bc := by have := L.bc; omega
    br := by have := L.br; omega
    cr := by have := L.cr; omega }

/-- **The register after `iqModSubAt`**: complemented, the first operand added, complemented. -/
def subVal (n kap K X T : Nat) : Nat :=
  complVal n kap K (wrapVal n kap 0 K X (complVal n kap K T))

set_option maxHeartbeats 2000000 in
/-- **`iqModSubAt(n, kap, del, K, cb, aB, bB, cB)` on words**, called on the caller's wires: a
complement, the wrap addition of the first operand `X`, a complement.  The second operand `T`
on `[bB, bB + n)` becomes `subVal n kap K X T`; the carries are clear before and after and the
`n + 3·kap + del − 3` records hold the outcomes of the three calls.  The only sign is the wrap
addition's, at the complemented operand. -/
theorem subAt_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap del K cb aB bB cB : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, del, K, cb, aB, bB, cB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (lay : ModLay n (n + 3 * kap + del - 3) aB bB cB cb dim)
    (X T : Nat) (s : WState) (hs : s.pend = none)
    (hX : ∀ i < n, s.word (aB + i) = X.testBit i) (hT : ∀ i < n, s.word (bB + i) = T.testBit i)
    (hC : ∀ j < n, s.word (cB + j) = false)
    (hR : ∀ k < n + 3 * kap + del - 3, s.word (cb + k) = false) :
    (exec iqGadgets ae dim true tape (d + 7) (.call "iqModSubAt" args (.gen x)) env W s).Is s
      ((∀ k < kap - 1, tape (s.pos + 2 * k + 1) = tape (s.pos + 2 * k)) ∧
        wrapLive n kap del tape (s.pos + 2 * (kap - 1)) ∧
        ∀ k < kap - 1, tape (s.pos + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k + 1) =
          tape (s.pos + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k))
      ((Real.sqrt 2 / 2 : ℂ) ^ (n + 3 * kap + del - 3) *
        sgn (tape (s.pos + 2 * (kap - 1) + 2 * (n + kap - 2)) &&
          xor (wrapCarry n 0 X (complVal n kap K T))
            (wrapCmp n kap del 0 K X (complVal n kap K T))))
      (seg (cb + n + 2 * kap + del - 2) (kap - 1)
        (fun k ↦ tape (s.pos + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k))
        (seg (cb + kap - 1) (n + kap + del - 1)
          (wrapRec n kap (fun j ↦ tape (s.pos + 2 * (kap - 1) + j)))
          (seg cb (kap - 1) (fun k ↦ tape (s.pos + 2 * k))
            (seg bB n (subVal n kap K X T).testBit s.word))))
      (2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * (kap - 1)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqModSubAt" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 6) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hT hC hR
  -- the layouts of the three calls
  have lay1 : ComplLay n kap bB cB cb dim := lay.compl (by omega) (by omega)
  have lay2 : WrapLay n kap del 0 aB bB cB (cB + kap) (cb + kap - 1) dim :=
    (lay.sub (cb' := cb + kap - 1) (r' := n + kap + del - 1) (by omega) (by omega)).wrap hk
  have lay3 : ComplLay n kap bB cB (cb + n + 2 * kap + del - 2) dim :=
    (lay.sub (cb' := cb + n + 2 * kap + del - 2) (r' := kap - 1) (by omega) (by omega)).compl
      (by omega) (by omega)
  -- the values and the words between the calls
  obtain ⟨T1, hT1⟩ : ∃ T1 : Nat, T1 = complVal n kap K T := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2 : Nat, T2 = wrapVal n kap 0 K X T1 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, σ = (Real.sqrt 2 / 2 : ℂ) ^ (n + kap + del - 1) *
      sgn (tape (pos + 2 * (kap - 1) + 2 * (n + kap - 2)) &&
        xor (wrapCarry n 0 X T1) (wrapCmp n kap del 0 K X T1)) := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
      (seg bB n T1.testBit g) := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg (cb + kap - 1) (n + kap + del - 1)
      (wrapRec n kap (fun j ↦ tape (pos + 2 * (kap - 1) + j))) (seg bB n T2.testBit g1) :=
    ⟨_, rfl⟩
  have hX1 : ∀ i < n, g1 (aB + i) = X.testBit i := fun i hi ↦ by
    have ab := lay.ab
    have ar := lay.ar
    seg_read [hg1]
    exact hX i hi
  have hT1' : ∀ i < 0 + n, g1 (bB + i) = T1.testBit i := fun i hi ↦ by
    have br := lay.br
    seg_read [hg1]
  have hC1 : ∀ j < n, g1 (cB + j) = false := fun j hj ↦ by
    have bc := lay.bc
    have cr := lay.cr
    seg_read [hg1]
    exact hC j hj
  have hZ1 : ∀ k < kap, g1 (cB + kap + k) = false := fun k hk' ↦ by
    rw [Nat.add_assoc]
    exact hC1 _ (by omega)
  have hR1 : ∀ k < n + kap + del - 1, g1 (cb + kap - 1 + k) = false := fun k hk' ↦ by
    have br := lay.br
    seg_read [hg1]
    rw [show cb + kap - 1 + k = cb + (kap - 1 + k) by omega]
    exact hR _ (by omega)
  have hT2' : ∀ i < n, g2 (bB + i) = T2.testBit i := fun i hi ↦ by
    have br := lay.br
    seg_read [hg2]
  have hC2 : ∀ j < 2 * kap, g2 (cB + j) = false := fun j hj ↦ by
    have bc := lay.bc
    have cr := lay.cr
    seg_read [hg2]
    exact hC1 j (by omega)
  have hR2 : ∀ k < kap - 1, g2 (cb + n + 2 * kap + del - 2 + k) = false := fun k hk' ↦ by
    have br := lay.br
    seg_read [hg2, hg1]
    rw [show cb + n + 2 * kap + del - 2 + k = cb + (n + 2 * kap + del - 2 + k) by omega]
    exact hR _ (by omega)
  have conv1 : seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
      (seg bB n (complVal n kap K T).testBit g) = g1 := by rw [hg1, hT1]
  have conv2 : seg (cb + kap - 1) (n + kap + del - 1)
      (wrapRec n kap (fun j ↦ tape (pos + 2 * (kap - 1) + j)))
      (seg bB (0 + n) (wrapVal n kap 0 K X T1).testBit g1) = g2 := by
    rw [Nat.zero_add, hg2, hT2]
  -- the run, call by call
  refine WRun.Is.congr
    (L := (∀ k < kap - 1, tape (pos + 2 * k + 1) = tape (pos + 2 * k)) ∧
      wrapLive n kap del tape (pos + 2 * (kap - 1)) ∧
      ∀ k < kap - 1, tape (pos + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k + 1) =
        tape (pos + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k))
    (c := (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1) * (σ * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1)))
    (f := seg (cb + n + 2 * kap + del - 2) (kap - 1)
      (fun k ↦ tape (pos + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k))
      (seg bB n (complVal n kap K T2).testBit g2))
    (n := 2 * (kap - 1) + ((2 * (n + kap + del) - 1) + 2 * (kap - 1))) ?_ Iff.rfl (fun _ ↦ ?_)
    (fun _ ↦ ?_) (by omega)
  · rw [exec_seq]
    refine WRun.Is.bind ((complAt_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ n kap K cb bB cB ?_
      ?_ hkap (by omega) lay1 T ⟨c, g, none, pos⟩ rfl hT (fun j hj ↦ hC j (by omega))
      (fun k hk' ↦ hR k (by omega))).congr Iff.rfl (fun _ ↦ rfl)
      (fun _ ↦ conv1) rfl) (fun _ ↦ ?_)
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    rw [exec_seq]
    refine WRun.Is.bind ((wrapAdd_run ae dim tape d _ (fun u ↦ u) _ _ n kap del K aB 0 bB cB
      (cB + kap) (cb + kap - 1) ?_ ?_ hkap (by omega) hdel hdw lay2 X T1
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1), g1, none, pos + 2 * (kap - 1)⟩ rfl hX1 hT1' hC1
      hZ1 hR1).congr Iff.rfl (fun _ ↦ hσ.symm)
      (fun _ ↦ conv2) rfl) (fun _ ↦ ?_)
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
    refine (complAt_run ae dim tape (d + 1) _ (fun u ↦ u) _ _ n kap K
      (cb + n + 2 * kap + del - 2) bB cB ?_ ?_ hkap (by omega) lay3 T2
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (kap - 1) * σ, g2, none,
        pos + 2 * (kap - 1) + (2 * (n + kap + del) - 1)⟩ rfl hT2' hC2 hR2).congr Iff.rfl
      (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
    · simp [nexpr_eval]
    · exact fun u ↦ idxVar_eval ae u _
  · subst hσ hT1
    show _ = (Real.sqrt 2 / 2 : ℂ) ^ (n + 3 * kap + del - 3) *
      sgn (tape (pos + 2 * (kap - 1) + 2 * (n + kap - 2)) &&
        xor (wrapCarry n 0 X (complVal n kap K T))
          (wrapCmp n kap del 0 K X (complVal n kap K T)))
    rw [show n + 3 * kap + del - 3 = (kap - 1) + (n + kap + del - 1) + (kap - 1) by omega,
      pow_add, pow_add]
    ring
  · show _ = seg (cb + n + 2 * kap + del - 2) (kap - 1)
      (fun k ↦ tape (pos + 2 * (kap - 1) + (2 * (n + kap + del) - 1) + 2 * k))
      (seg (cb + kap - 1) (n + kap + del - 1)
        (wrapRec n kap (fun j ↦ tape (pos + 2 * (kap - 1) + j)))
        (seg cb (kap - 1) (fun k ↦ tape (pos + 2 * k))
          (seg bB n (subVal n kap K X T).testBit g)))
    have hsub : subVal n kap K X T = complVal n kap K T2 := by
      rw [hT2, hT1]
      rfl
    have br1 : bB + n ≤ cb ∨ cb + (kap - 1) ≤ bB := by
      have := lay.br
      omega
    have br2 : bB + n ≤ cb + kap - 1 ∨ cb + kap - 1 + (n + kap + del - 1) ≤ bB := by
      have := lay.br
      omega
    rw [hsub, hg2, hg1, seg_comm br1, seg_idem, seg_comm br2, seg_comm br1, seg_idem]

#verify_clean complAt_run
#verify_clean subAt_run

end FormalRV.Audit.IonQ.Compilation.Run
