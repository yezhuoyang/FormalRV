import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdStep

/-!
# The modular halving and doubling, on words

`iqHalveMod(n, kap, K, bB, cB, cb)` halves a register modulo `2^n − K`.  The register has
`n + 1` wires, the top one a flag.  The flag takes the register's bit 0; under the flag `K` is
subtracted from the `kap` low bits (the constant written on scratch wires, a measured adder
between two complements of the low bits); the chain of `CX` pairs shifts the `n` low wires down
by one; and two `CX` gates move the flag into the top bit.  `iqDoubleMod` is the same in
reverse, with `K` added.

* `seg_flip_self`, `seg_window_self`: a `CX` onto a wire, and a window written, in a register
  that holds a number.
* `HLay`: the register, the `2·kap` carry and scratch wires, the records.
* `halveVal`, `halveMod_run`: the register of `n + 1` wires after `iqHalveMod`; a run of
  `kap − 1` releases with no sign.
* `doubleVal`, `doubleMod_run`: the same for `iqDoubleMod`.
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

/-! ## Writes in a register that holds a number -/

/-- A `CX` onto wire `t` of a register that holds a number. -/
theorem seg_flip_self {b m t : Nat} (ht : t < m) (g : Word) (V : Nat)
    (hV : ∀ i < m, g (b + i) = V.testBit i) (c : Bool) :
    update g (b + t) (xor (g (b + t)) c) = seg b m (flipIf c t V).testBit g := by
  have h := seg_flip (b := b) ht V c g
  rw [seg_self hV] at h
  rw [hV t ht]
  exact h

/-- A window written in a register that holds a number. -/
theorem seg_window_self {b n t k : Nat} (h : t + k ≤ n) (g : Word) (V v : Nat)
    (hV : ∀ i < n, g (b + i) = V.testBit i) :
    seg (b + t) k v.testBit g = seg b n (setRegN V t k v).testBit g := by
  have h1 := seg_window (b := b) h V v g
  rwa [seg_self hV] at h1

/-! ## The registers and the values -/

/-- **The registers of the modular halving**: the register on `n + 1` wires from `bB`, `2·kap`
carry and scratch wires from `cB`, and `rw` records, on the device and pairwise apart. -/
structure HLay (n kap rw bB cB cb dim : Nat) : Prop where
  bLt : bB + (n + 1) ≤ dim
  cLt : cB + 2 * kap ≤ dim
  rLt : cb + rw ≤ dim
  bC : Disj bB (n + 1) cB (2 * kap)
  bR : Disj bB (n + 1) cb rw
  cR : Disj cB (2 * kap) cb rw

/-- A register with its `kap` low bits complemented. -/
def cmplLow (kap V : Nat) : Nat := setRegN V 0 kap (cmplN kap V)

/-- `K` subtracted from the `kap` low bits of a register when its bit `n` is set: the low bits
complemented, the constant added, the low bits complemented. -/
def hmSub (n kap K V : Nat) : Nat :=
  cmplLow kap (setRegN (cmplLow kap V) 0 kap
    ((if (cmplLow kap V).testBit n = true then K else 0) + cmplLow kap V))

/-- The `n` low bits of a register after the ascending chain of `CX` pairs. -/
def hmShr (n V : Nat) : Nat := setRegN V 0 n (shrVal n V)

/-- The halving's two last gates: bit `n − 1` XORed by bit `n`, then bit `n` by bit `n − 1`. -/
def hmEnd (n V : Nat) : Nat :=
  flipIf ((flipIf (V.testBit n) (n - 1) V).testBit (n - 1)) n (flipIf (V.testBit n) (n - 1) V)

/-- **The register of `n + 1` wires after `iqHalveMod`.** -/
def halveVal (n kap K B : Nat) : Nat :=
  hmEnd n (hmShr n (hmSub n kap K (flipIf (B.testBit 0) n B)))

/-! ## The halving -/

set_option maxHeartbeats 8000000 in
/-- **`iqHalveMod(n, kap, K, bB, cB, cb)` on words**, called on the caller's wires.  From the
register `B` on the `n + 1` wires from `bB`, and the carry and scratch wires and the `kap − 1`
records clear, the register becomes `halveVal n kap K B`; the carry and scratch wires are left
clear and the records hold the outcomes.  A run of `kap − 1` releases with no sign. -/
theorem halveMod_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap K bB cB cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, K, bB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (L : HLay n kap rw bB cB cb0 dim) (hcb1 : cb0 ≤ cb) (hcb2 : cb + (kap - 1) ≤ cb0 + rw)
    (B : Nat) (s : WState) (hs : s.pend = none)
    (hB : ∀ i < n + 1, s.word (bB + i) = B.testBit i)
    (hC : ∀ j < 2 * kap, s.word (cB + j) = false)
    (hR : ∀ k < kap - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 5) (.call "iqHalveMod" args (.gen x)) env W
        s) s (kap - 1)
      (seg bB (n + 1) (halveVal n kap K B).testBit
        (seg cb (kap - 1) (relOut tape s.pos) s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqHalveMod" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 4) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hB hC hR
  have bLt := L.bLt
  have cLt := L.cLt
  have bC := L.bC
  have L3 : Lay3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) :=
    { aT := Or.inr (Nat.le_refl _)
      aV := by omega
      aR := by have := L.bR; omega
      tV := by omega
      tR := by have := L.bR; omega
      vR := by have := L.cR; omega }
  -- the values
  obtain ⟨B1, hB1⟩ : ∃ B1 : Nat, B1 = flipIf (B.testBit 0) n B := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : Nat, B2 = cmplLow kap B1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Nat, S = if B2.testBit n = true then K else 0 := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B3 : Nat, B3 = setRegN B2 0 kap (S + B2) := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ B4 : Nat, B4 = cmplLow kap B3 := ⟨_, rfl⟩
  obtain ⟨B5, hB5⟩ : ∃ B5 : Nat, B5 = setRegN B4 0 n (shrVal n B4) := ⟨_, rfl⟩
  obtain ⟨B6, hB6⟩ : ∃ B6 : Nat, B6 = flipIf (B5.testBit n) (n - 1) B5 := ⟨_, rfl⟩
  have hval : halveVal n kap K B = flipIf (B6.testBit (n - 1)) n B6 := by
    rw [hB6, hB5, hB4, hB3, hS, hB2, hB1]
    rfl
  rw [hval]
  -- the carries, which no part writes
  have hoffC : ∀ (sb : Nat) (w : Word) (A' T' V' : Nat) (Fc : Word → Word),
      Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) sb g w A' T' V' Fc →
        ∀ j < kap - 1, w (cB + j) = false := by
    intro sb w A' T' V' Fc inv j hj
    rw [inv.off _ (by omega) (by omega) (by omega) (by have := L.cR; omega)]
    exact hC j (by omega)
  -- the words between the parts
  have hV0 : ∀ i < kap, g (cB + kap + i) = (0 : Nat).testBit i := fun i hi ↦ by
    rw [Nat.zero_testBit, Nat.add_assoc]
    exact hC _ (by omega)
  have inv0 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) cb g g 0 B 0
      (fun R ↦ R) := Inv3.init (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hB hV0 hR
  obtain ⟨w1, hw1⟩ : ∃ w1 : Word, w1 = seg bB (n + 1) B1.testBit g := ⟨_, rfl⟩
  have inv1 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) cb g w1 0 B1 0
      (fun R ↦ R) := by
    rw [hw1]
    exact inv0.wrT L3 (RecT.id cb 0) (by omega) B1
  obtain ⟨w2, hw2⟩ : ∃ w2 : Word, w2 = seg bB (n + 1) B2.testBit w1 := ⟨_, rfl⟩
  have inv2 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) cb g w2 0 B2 0
      (fun R ↦ R) := by
    rw [hw2]
    exact inv1.wrT L3 (RecT.id cb 0) (by omega) B2
  obtain ⟨w3, hw3⟩ : ∃ w3 : Word, w3 = seg (cB + kap) kap S.testBit w2 := ⟨_, rfl⟩
  have inv3 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) cb g w3 0 B2 S
      (fun R ↦ R) := by
    rw [hw3]
    exact inv2.wrV L3 (RecT.id cb 0) (by omega) S
  obtain ⟨w4, hw4⟩ : ∃ w4 : Word,
      w4 = seg bB (n + 1) B3.testBit (seg cb (kap - 1) (relOut tape pos) w3) := ⟨_, rfl⟩
  have inv4 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) (cb + (kap - 1)) g w4
      0 B3 S (fun R ↦ seg cb (kap - 1) (relOut tape pos) R) := by
    rw [hw4]
    exact inv3.wrT L3 (RecT.ofSeg (relOut tape pos) (Nat.le_refl _) (Nat.le_refl _)) (by omega)
      B3
  obtain ⟨w5, hw5⟩ : ∃ w5 : Word, w5 = seg (cB + kap) kap (0 : Nat).testBit w4 := ⟨_, rfl⟩
  have inv5 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) (cb + (kap - 1)) g w5
      0 B3 0 (fun R ↦ seg cb (kap - 1) (relOut tape pos) R) := by
    rw [hw5]
    exact inv4.wrV L3 (RecT.id _ 0) (by omega) 0
  obtain ⟨w6, hw6⟩ : ∃ w6 : Word, w6 = seg bB (n + 1) B4.testBit w5 := ⟨_, rfl⟩
  have inv6 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) (cb + (kap - 1)) g w6
      0 B4 0 (fun R ↦ seg cb (kap - 1) (relOut tape pos) R) := by
    rw [hw6]
    exact inv5.wrT L3 (RecT.id _ 0) (by omega) B4
  obtain ⟨w7, hw7⟩ : ∃ w7 : Word, w7 = seg bB (n + 1) B5.testBit w6 := ⟨_, rfl⟩
  have inv7 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) (cb + (kap - 1)) g w7
      0 B5 0 (fun R ↦ seg cb (kap - 1) (relOut tape pos) R) := by
    rw [hw7]
    exact inv6.wrT L3 (RecT.id _ 0) (by omega) B5
  obtain ⟨w8, hw8⟩ : ∃ w8 : Word, w8 = seg bB (n + 1) B6.testBit w7 := ⟨_, rfl⟩
  have inv8 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) (cb + (kap - 1)) g w8
      0 B6 0 (fun R ↦ seg cb (kap - 1) (relOut tape pos) R) := by
    rw [hw8]
    exact inv7.wrT L3 (RecT.id _ 0) (by omega) B6
  have inv9 := inv8.wrT L3 (RecT.id _ 0) (by omega) (flipIf (B6.testBit (n - 1)) n B6)
  have hfin := inv9.final L3 (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hV0
  -- the conversions of the parts' words
  have conv1 : update g (bB + n) (xor (g (bB + n)) (g bB)) = w1 := by
    rw [show g bB = B.testBit 0 from hB 0 (by omega), hw1, hB1]
    exact seg_flip_self (by omega) g B hB _
  have conv2 : wr (fun k ↦ bB + k) (fun k ↦ !w1 (bB + k)) kap w1 = w2 := by
    rw [wr_seg, hw2, hB2]
    refine (seg_congr fun k hk ↦ ?_).trans
      (seg_window_self (t := 0) (by omega) w1 B1 (cmplN kap B1) inv1.t)
    show (!w1 (bB + k)) = _
    rw [inv1.t k (by omega), testBit_cmplN hk]
  have conv3 : wr (fun k ↦ cB + kap + k)
      (fun k ↦ xor (w2 (cB + kap + k)) (w2 (bB + n) && K.testBit k)) kap w2 = w3 := by
    rw [wr_seg, hw3]
    exact seg_congr fun k hk ↦ by
      show xor (w2 (cB + kap + k)) (w2 (bB + n) && K.testBit k) = S.testBit k
      rw [inv2.v k hk, inv2.t n (by omega), hS, Nat.zero_testBit, Bool.false_xor]
      by_cases hf : B2.testBit n = true
      · rw [ite_eq_left hf, hf, Bool.true_and]
      · rw [ite_eq_right hf, Nat.zero_testBit]
        simp [hf]
  have conv4 : seg bB kap (S + B2).testBit (seg cb (kap - 1) (relOut tape pos) w3) = w4 := by
    rw [hw4, hB3]
    exact seg_window_self (t := 0) (by omega) _ B2 (S + B2) (fun i hi ↦ by
      have := L.bR
      rw [seg_out (by omega)]
      exact inv3.t i hi)
  have conv5 : wr (fun k ↦ cB + kap + k)
      (fun k ↦ xor (w4 (cB + kap + k)) (w4 (bB + n) && K.testBit k)) kap w4 = w5 := by
    have hfl : B3.testBit n = B2.testBit n := by
      rw [hB3, testBit_setRegN, ite_eq_right (by omega)]
    rw [wr_seg, hw5]
    exact seg_congr fun k hk ↦ by
      show xor (w4 (cB + kap + k)) (w4 (bB + n) && K.testBit k) = (0 : Nat).testBit k
      rw [inv4.v k hk, inv4.t n (by omega), hfl, hS, Nat.zero_testBit]
      by_cases hf : B2.testBit n = true
      · rw [ite_eq_left hf, hf, Bool.true_and, Bool.xor_self]
      · rw [ite_eq_right hf, Nat.zero_testBit]
        simp [hf]
  have conv6 : wr (fun k ↦ bB + k) (fun k ↦ !w5 (bB + k)) kap w5 = w6 := by
    rw [wr_seg, hw6, hB4]
    refine (seg_congr fun k hk ↦ ?_).trans
      (seg_window_self (t := 0) (by omega) w5 B3 (cmplN kap B3) inv5.t)
    show (!w5 (bB + k)) = _
    rw [inv5.t k (by omega), testBit_cmplN hk]
  have conv7 : shrW bB (n - 1) w6 = w7 := by
    rw [shrW_val w6 B4 (fun i hi ↦ inv6.t i (by omega)), Nat.sub_add_cancel (by omega), hw7,
      hB5]
    exact seg_window_self (t := 0) (by omega) w6 B4 (shrVal n B4) inv6.t
  have conv8 : update w7 (bB + (n - 1)) (xor (w7 (bB + (n - 1))) (w7 (bB + n))) = w8 := by
    rw [inv7.t n (by omega), hw8, hB6]
    exact seg_flip_self (by omega) w7 B5 inv7.t _
  have conv9 : update w8 (bB + n) (xor (w8 (bB + n)) (w8 (bB + (n - 1)))) =
      seg bB (n + 1) (flipIf (B6.testBit (n - 1)) n B6).testBit
        (seg cb (kap - 1) (relOut tape pos) g) := by
    rw [inv8.t (n - 1) (by omega)]
    exact (seg_flip_self (by omega) w8 B6 inv8.t _).trans hfin
  -- the run
  refine Rel.cast tape (r := kap - 1 + 0) ?_ (by omega) rfl
  rw [exec_seq]
  refine Rel.after_word tape ((cx_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ bB (bB + n) ?_ ?_
    (by omega) (by omega) (by omega) ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv1)) ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((xLoop_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ _ kap ?_
    (fun k ↦ bB + k) ?_ (fun i j _ _ e ↦ Nat.add_left_cancel e)
    (fun k hk ↦ by show bB + k < dim; omega) ⟨c, w1, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, w1, none, pos⟩ G)) conv2)) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((cxConst_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _ (bB + n)
    (cB + kap) 1 kap K ?_ (fun u ↦ u) (funext fun u ↦ (idxVar_eval ae u _).symm) (bB + n) rfl
    (fun k ↦ cB + kap + k) (fun k _ ↦ by show cB + kap + 1 * k = cB + kap + k; rw [Nat.one_mul])
    (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show cB + kap + k < dim; omega)
    (by omega) (fun k hk ↦ by show bB + n ≠ cB + kap + k; omega) ⟨c, w2, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, w2, none, pos⟩ G)) conv3)) ?_
  · simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.bind tape (Rel.word tape (triAdd_run ae dim tape dp _ (fun u ↦ u) _ _ kap
    (cB + kap) bB cB cb ?_ ?_ hkap (by omega) (by omega) (by omega)
    (by have := L.rLt; omega) (by omega) (by omega) (by omega) (by have := L.cR; omega)
    (by have := L.bR; omega) (by have := L.cR; omega) S B2 ⟨c, w3, none, pos⟩ rfl inv3.v
    (fun i hi ↦ inv3.t i (by omega)) (fun j hj ↦ hoffC _ _ _ _ _ _ inv3 j hj)
    (fun k hk ↦ inv3.clr _ (Nat.le_add_right _ _) (by omega))) conv4) ?_
  · simp [nexpr_eval]
  · intro z
    simp [nexpr_eval, tri, idxVar]
  rw [exec_seq]
  refine Rel.after_word tape ((cxConst_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _ (bB + n)
    (cB + kap) 1 kap K ?_ (fun u ↦ u) (funext fun u ↦ (idxVar_eval ae u _).symm) (bB + n) rfl
    (fun k ↦ cB + kap + k) (fun k _ ↦ by show cB + kap + 1 * k = cB + kap + k; rw [Nat.one_mul])
    (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show cB + kap + k < dim; omega)
    (by omega) (fun k hk ↦ by show bB + n ≠ cB + kap + k; omega) ⟨_, w4, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, w4, none, _⟩ G)) conv5)) ?_
  · simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((xLoop_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ _ kap ?_
    (fun k ↦ bB + k) ?_ (fun i j _ _ e ↦ Nat.add_left_cancel e)
    (fun k hk ↦ by show bB + k < dim; omega) ⟨_, w5, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, w5, none, _⟩ G)) conv6)) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((shrLoop_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ _ _ _ _ bB
    (n - 1) ?_ ?_ ?_ ?_ ?_ (by omega) ⟨_, w6, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, w6, none, _⟩ G)) conv7)) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((cx_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ (bB + n)
    (bB + (n - 1)) ?_ ?_ (by omega) (by omega) (by omega) ⟨_, w7, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, w7, none, _⟩ G)) conv8)) ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
    omega
  refine Rel.of_word tape rfl ((cx_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ (bB + (n - 1))
    (bB + n) ?_ ?_ (by omega) (by omega) (by omega) ⟨_, w8, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, w8, none, _⟩ G)) conv9))
  · simp [nexpr_eval]
    omega
  · simp [nexpr_eval]

#verify_clean halveMod_run

/-! ## The doubling -/

/-- The doubling's two first gates: bit `n` XORed by bit `n − 1`, then bit `n − 1` by bit `n`. -/
def dmStart (n V : Nat) : Nat :=
  flipIf ((flipIf (V.testBit (n - 1)) n V).testBit n) (n - 1) (flipIf (V.testBit (n - 1)) n V)

/-- The `n` low bits of a register after the descending chain of `CX` pairs. -/
def dmShl (n V : Nat) : Nat := setRegN V 0 n (shlVal n V)

/-- `K` added to the `kap` low bits of a register when its bit `n` is set. -/
def dmAdd (n kap K V : Nat) : Nat :=
  setRegN V 0 kap ((if V.testBit n = true then K else 0) + V)

/-- **The register of `n + 1` wires after `iqDoubleMod`.** -/
def doubleVal (n kap K B : Nat) : Nat :=
  flipIf ((dmAdd n kap K (dmShl n (dmStart n B))).testBit 0) n
    (dmAdd n kap K (dmShl n (dmStart n B)))

set_option maxHeartbeats 8000000 in
/-- **`iqDoubleMod(n, kap, K, bB, cB, cb)` on words**, called on the caller's wires.  From the
register `B` on the `n + 1` wires from `bB`, and the carry and scratch wires and the `kap − 1`
records clear, the register becomes `doubleVal n kap K B`; the carry and scratch wires are left
clear and the records hold the outcomes.  A run of `kap − 1` releases with no sign. -/
theorem doubleMod_run (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n kap K bB cB cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, K, bB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hkn : kap ≤ n)
    (L : HLay n kap rw bB cB cb0 dim) (hcb1 : cb0 ≤ cb) (hcb2 : cb + (kap - 1) ≤ cb0 + rw)
    (B : Nat) (s : WState) (hs : s.pend = none)
    (hB : ∀ i < n + 1, s.word (bB + i) = B.testBit i)
    (hC : ∀ j < 2 * kap, s.word (cB + j) = false)
    (hR : ∀ k < kap - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 5) (.call "iqDoubleMod" args (.gen x)) env W
        s) s (kap - 1)
      (seg bB (n + 1) (doubleVal n kap K B).testBit
        (seg cb (kap - 1) (relOut tape s.pos) s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqDoubleMod" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 4) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hB hC hR
  have bLt := L.bLt
  have cLt := L.cLt
  have bC := L.bC
  have L3 : Lay3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) :=
    { aT := Or.inr (Nat.le_refl _)
      aV := by omega
      aR := by have := L.bR; omega
      tV := by omega
      tR := by have := L.bR; omega
      vR := by have := L.cR; omega }
  -- the values
  obtain ⟨B1, hB1⟩ : ∃ B1 : Nat, B1 = flipIf (B.testBit (n - 1)) n B := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : Nat, B2 = flipIf (B1.testBit n) (n - 1) B1 := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B3 : Nat, B3 = setRegN B2 0 n (shlVal n B2) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Nat, S = if B3.testBit n = true then K else 0 := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ B4 : Nat, B4 = setRegN B3 0 kap (S + B3) := ⟨_, rfl⟩
  have hval : doubleVal n kap K B = flipIf (B4.testBit 0) n B4 := by
    rw [hB4, hS, hB3, hB2, hB1]
    rfl
  rw [hval]
  -- the carries, which no part writes
  have hoffC : ∀ (sb : Nat) (w : Word) (A' T' V' : Nat) (Fc : Word → Word),
      Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) sb g w A' T' V' Fc →
        ∀ j < kap - 1, w (cB + j) = false := by
    intro sb w A' T' V' Fc inv j hj
    rw [inv.off _ (by omega) (by omega) (by omega) (by have := L.cR; omega)]
    exact hC j (by omega)
  -- the words between the parts
  have hV0 : ∀ i < kap, g (cB + kap + i) = (0 : Nat).testBit i := fun i hi ↦ by
    rw [Nat.zero_testBit, Nat.add_assoc]
    exact hC _ (by omega)
  have inv0 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) cb g g 0 B 0
      (fun R ↦ R) := Inv3.init (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hB hV0 hR
  obtain ⟨w1, hw1⟩ : ∃ w1 : Word, w1 = seg bB (n + 1) B1.testBit g := ⟨_, rfl⟩
  have inv1 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) cb g w1 0 B1 0
      (fun R ↦ R) := by
    rw [hw1]
    exact inv0.wrT L3 (RecT.id cb 0) (by omega) B1
  obtain ⟨w2, hw2⟩ : ∃ w2 : Word, w2 = seg bB (n + 1) B2.testBit w1 := ⟨_, rfl⟩
  have inv2 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) cb g w2 0 B2 0
      (fun R ↦ R) := by
    rw [hw2]
    exact inv1.wrT L3 (RecT.id cb 0) (by omega) B2
  obtain ⟨w3, hw3⟩ : ∃ w3 : Word, w3 = seg bB (n + 1) B3.testBit w2 := ⟨_, rfl⟩
  have inv3 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) cb g w3 0 B3 0
      (fun R ↦ R) := by
    rw [hw3]
    exact inv2.wrT L3 (RecT.id cb 0) (by omega) B3
  obtain ⟨w4, hw4⟩ : ∃ w4 : Word, w4 = seg (cB + kap) kap S.testBit w3 := ⟨_, rfl⟩
  have inv4 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) cb g w4 0 B3 S
      (fun R ↦ R) := by
    rw [hw4]
    exact inv3.wrV L3 (RecT.id cb 0) (by omega) S
  obtain ⟨w5, hw5⟩ : ∃ w5 : Word,
      w5 = seg bB (n + 1) B4.testBit (seg cb (kap - 1) (relOut tape pos) w4) := ⟨_, rfl⟩
  have inv5 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) (cb + (kap - 1)) g w5
      0 B4 S (fun R ↦ seg cb (kap - 1) (relOut tape pos) R) := by
    rw [hw5]
    exact inv4.wrT L3 (RecT.ofSeg (relOut tape pos) (Nat.le_refl _) (Nat.le_refl _)) (by omega)
      B4
  obtain ⟨w6, hw6⟩ : ∃ w6 : Word, w6 = seg (cB + kap) kap (0 : Nat).testBit w5 := ⟨_, rfl⟩
  have inv6 : Inv3 (bB + (n + 1)) 0 bB (n + 1) (cB + kap) kap cb (kap - 1) (cb + (kap - 1)) g w6
      0 B4 0 (fun R ↦ seg cb (kap - 1) (relOut tape pos) R) := by
    rw [hw6]
    exact inv5.wrV L3 (RecT.id _ 0) (by omega) 0
  have inv7 := inv6.wrT L3 (RecT.id _ 0) (by omega) (flipIf (B4.testBit 0) n B4)
  have hfin := inv7.final L3 (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hV0
  -- the conversions of the parts' words
  have conv1 : update g (bB + n) (xor (g (bB + n)) (g (bB + (n - 1)))) = w1 := by
    rw [hB (n - 1) (by omega), hw1, hB1]
    exact seg_flip_self (by omega) g B hB _
  have conv2 : update w1 (bB + (n - 1)) (xor (w1 (bB + (n - 1))) (w1 (bB + n))) = w2 := by
    rw [inv1.t n (by omega), hw2, hB2]
    exact seg_flip_self (by omega) w1 B1 inv1.t _
  have conv3 : shlS bB (n - 1) (n - 1) w2 = w3 := by
    rw [shlS_val w2 B2 (fun i hi ↦ inv2.t i (by omega)), Nat.sub_add_cancel (by omega), hw3,
      hB3]
    exact seg_window_self (t := 0) (by omega) w2 B2 (shlVal n B2) inv2.t
  have conv4 : wr (fun k ↦ cB + kap + k)
      (fun k ↦ xor (w3 (cB + kap + k)) (w3 (bB + n) && K.testBit k)) kap w3 = w4 := by
    rw [wr_seg, hw4]
    exact seg_congr fun k hk ↦ by
      show xor (w3 (cB + kap + k)) (w3 (bB + n) && K.testBit k) = S.testBit k
      rw [inv3.v k hk, inv3.t n (by omega), hS, Nat.zero_testBit, Bool.false_xor]
      by_cases hf : B3.testBit n = true
      · rw [ite_eq_left hf, hf, Bool.true_and]
      · rw [ite_eq_right hf, Nat.zero_testBit]
        simp [hf]
  have conv5 : seg bB kap (S + B3).testBit (seg cb (kap - 1) (relOut tape pos) w4) = w5 := by
    rw [hw5, hB4]
    exact seg_window_self (t := 0) (by omega) _ B3 (S + B3) (fun i hi ↦ by
      have := L.bR
      rw [seg_out (by omega)]
      exact inv4.t i hi)
  have conv6 : wr (fun k ↦ cB + kap + k)
      (fun k ↦ xor (w5 (cB + kap + k)) (w5 (bB + n) && K.testBit k)) kap w5 = w6 := by
    have hfl : B4.testBit n = B3.testBit n := by
      rw [hB4, testBit_setRegN, ite_eq_right (by omega)]
    rw [wr_seg, hw6]
    exact seg_congr fun k hk ↦ by
      show xor (w5 (cB + kap + k)) (w5 (bB + n) && K.testBit k) = (0 : Nat).testBit k
      rw [inv5.v k hk, inv5.t n (by omega), hfl, hS, Nat.zero_testBit]
      by_cases hf : B3.testBit n = true
      · rw [ite_eq_left hf, hf, Bool.true_and, Bool.xor_self]
      · rw [ite_eq_right hf, Nat.zero_testBit]
        simp [hf]
  have conv7 : update w6 (bB + n) (xor (w6 (bB + n)) (w6 bB)) =
      seg bB (n + 1) (flipIf (B4.testBit 0) n B4).testBit
        (seg cb (kap - 1) (relOut tape pos) g) := by
    rw [show w6 bB = B4.testBit 0 from inv6.t 0 (by omega)]
    exact (seg_flip_self (by omega) w6 B4 inv6.t _).trans hfin
  -- the run
  refine Rel.cast tape (r := kap - 1 + 0) ?_ (by omega) rfl
  rw [exec_seq]
  refine Rel.after_word tape ((cx_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ (bB + (n - 1))
    (bB + n) ?_ ?_ (by omega) (by omega) (by omega) ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv1)) ?_
  · simp [nexpr_eval]
    omega
  · simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((cx_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ (bB + n)
    (bB + (n - 1)) ?_ ?_ (by omega) (by omega) (by omega) ⟨c, w1, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, w1, none, pos⟩ G)) conv2)) ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
    omega
  rw [exec_seq]
  refine Rel.after_word tape ((shlLoop_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ _ _ _ _ bB
    (n - 1) ?_ ?_ ?_ ?_ ?_ (by omega) ⟨c, w2, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, w2, none, pos⟩ G)) conv3)) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.after_word tape ((cxConst_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _ (bB + n)
    (cB + kap) 1 kap K ?_ (fun u ↦ u) (funext fun u ↦ (idxVar_eval ae u _).symm) (bB + n) rfl
    (fun k ↦ cB + kap + k) (fun k _ ↦ by show cB + kap + 1 * k = cB + kap + k; rw [Nat.one_mul])
    (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show cB + kap + k < dim; omega)
    (by omega) (fun k hk ↦ by show bB + n ≠ cB + kap + k; omega) ⟨c, w3, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, w3, none, pos⟩ G)) conv4)) ?_
  · simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.bind tape (Rel.word tape (triAdd_run ae dim tape dp _ (fun u ↦ u) _ _ kap
    (cB + kap) bB cB cb ?_ ?_ hkap (by omega) (by omega) (by omega)
    (by have := L.rLt; omega) (by omega) (by omega) (by omega) (by have := L.cR; omega)
    (by have := L.bR; omega) (by have := L.cR; omega) S B3 ⟨c, w4, none, pos⟩ rfl inv4.v
    (fun i hi ↦ inv4.t i (by omega)) (fun j hj ↦ hoffC _ _ _ _ _ _ inv4 j hj)
    (fun k hk ↦ inv4.clr _ (Nat.le_add_right _ _) (by omega))) conv5) ?_
  · simp [nexpr_eval]
  · intro z
    simp [nexpr_eval, tri, idxVar]
  rw [exec_seq]
  refine Rel.after_word tape ((cxConst_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _ (bB + n)
    (cB + kap) 1 kap K ?_ (fun u ↦ u) (funext fun u ↦ (idxVar_eval ae u _).symm) (bB + n) rfl
    (fun k ↦ cB + kap + k) (fun k _ ↦ by show cB + kap + 1 * k = cB + kap + k; rw [Nat.one_mul])
    (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show cB + kap + k < dim; omega)
    (by omega) (fun k hk ↦ by show bB + n ≠ cB + kap + k; omega) ⟨_, w5, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, w5, none, _⟩ G)) conv6)) ?_
  · simp [nexpr_eval]
  refine Rel.of_word tape rfl ((cx_run ae dim tape (dp + 3) _ (fun u ↦ u) _ _ bB (bB + n) ?_ ?_
    (by omega) (by omega) (by omega) ⟨_, w6, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, w6, none, _⟩ G)) conv7))
  · simp [nexpr_eval]
  · simp [nexpr_eval]

#verify_clean doubleMod_run

end FormalRV.Audit.IonQ.Compilation.Run
