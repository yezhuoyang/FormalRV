import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Accum

/-!
# The squarer's triangle on words

`iqSquare(n, xB, pB, vB, cB, cb)` writes the square of the `n` wires from `xB` on the `2·n` wires
from `vB`, one bit of the argument a step.  A step subtracts from a window of the square the
argument's higher bits, each XORed by the step's bit, and that bit twice on two pad wires; the
fan of `CX` gates that makes this addend is undone after the subtraction.

* `SqLay`: the five registers (argument, pad, square, carries, records), on the device and
  pairwise disjoint; `SqLay.step`, `SqLay.start`: the slice layouts of a step's adder and of
  the first adder.
* `fanW`, `fan_run`: the fan of `CX` gates from one wire onto the higher bits and the pad;
  `fanW_fanW`: it undoes itself; `fanW_seg`: it passes a register written off its wires.
* `sqAdd`: the step's addend as a number (`sqAdd_lo`, `sqAdd_hi`: its bits).
* `xSub_run`: complement by a loop of `X`, the padded addition, complement: the addend is
  subtracted from the window.
* `squareStep_run`, `squareUnstep_run`: `iqSquareStep` subtracts the addend from the window of
  `n + 1 − si` wires from bit `2·si + 1`, `iqSquareUnstep` adds it; `n − si` releases each.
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

/-! ## The registers -/

/-- **The squarer's five registers**: the argument on `n` wires from `xB`, two pad wires from
`pB`, the square on `2·n` wires from `vB`, `cw` carries from `cB` and `rw` records from `cb`,
on the device and pairwise disjoint. -/
structure SqLay (n cw rw xB pB vB cB cb dim : Nat) : Prop where
  xLt : xB + n ≤ dim
  pLt : pB + 2 ≤ dim
  vLt : vB + 2 * n ≤ dim
  cLt : cB + cw ≤ dim
  rLt : cb + rw ≤ dim
  xP : xB + n ≤ pB ∨ pB + 2 ≤ xB
  xV : xB + n ≤ vB ∨ vB + 2 * n ≤ xB
  xC : xB + n ≤ cB ∨ cB + cw ≤ xB
  xR : xB + n ≤ cb ∨ cb + rw ≤ xB
  pV : pB + 2 ≤ vB ∨ vB + 2 * n ≤ pB
  pC : pB + 2 ≤ cB ∨ cB + cw ≤ pB
  pR : pB + 2 ≤ cb ∨ cb + rw ≤ pB
  vC : vB + 2 * n ≤ cB ∨ cB + cw ≤ vB
  vR : vB + 2 * n ≤ cb ∨ cb + rw ≤ vB
  cR : cB + cw ≤ cb ∨ cb + rw ≤ cB

/-- The adder of the step of bit `si`, with its records from `cb'`. -/
theorem SqLay.step {n cw rw xB pB vB cB cb dim : Nat} (L : SqLay n cw rw xB pB vB cB cb dim)
    {si cb' : Nat} (hsi : si + 2 ≤ n) (hcw : n - si ≤ cw) (h1 : cb ≤ cb')
    (h2 : cb' + (n - si) ≤ cb + rw) :
    SliceLay (n - 1 - si) (n - 1 - si + 2) (n - 1 - si + 2 - 1) 2 (n - 1 - si + 2 - 1)
      (xB + si + 1) (vB + 2 * si + 1) cB pB cb' dim :=
  { aLt := by have := L.xLt; omega
    tLt := by have := L.vLt; omega
    cLt := by have := L.cLt; omega
    zLt := L.pLt
    rLt := by have := L.rLt; omega
    sT := by have := L.xV; omega
    sC := by have := L.xC; omega
    sZ := by have := L.xP; omega
    sR := by have := L.xR; omega
    tC := by have := L.vC; omega
    tZ := by have := L.pV; omega
    tR := by have := L.vR; omega
    cZ := by have := L.pC; omega
    cR := by have := L.cR; omega
    zR := by have := L.pR; omega }

/-- The squarer's first adder, with its records from `cb'`. -/
theorem SqLay.start {n cw rw xB pB vB cB cb dim : Nat} (L : SqLay n cw rw xB pB vB cB cb dim)
    {cb' : Nat} (hn : 1 ≤ n) (hcw : n ≤ cw) (h1 : cb ≤ cb') (h2 : cb' + n ≤ cb + rw) :
    SliceLay n (n + 1) (n + 1 - 1) 1 (n + 1 - 1) xB vB cB pB cb' dim :=
  { aLt := L.xLt
    tLt := by have := L.vLt; omega
    cLt := by have := L.cLt; omega
    zLt := by have := L.pLt; omega
    rLt := by have := L.rLt; omega
    sT := by have := L.xV; omega
    sC := by have := L.xC; omega
    sZ := by have := L.xP; omega
    sR := by have := L.xR; omega
    tC := by have := L.vC; omega
    tZ := by have := L.pV; omega
    tR := by have := L.vR; omega
    cZ := by have := L.pC; omega
    cR := by have := L.cR; omega
    zR := by have := L.pR; omega }

/-! ## The fan -/

/-- The word after the fan of `CX` gates from the wire `c`: the `w` wires from `hB` and the two
pad wires from `pB` are XORed by it. -/
def fanW (c hB w pB : Nat) (g : Word) : Word :=
  seg pB 2 (fun j ↦ xor (g (pB + j)) (g c)) (seg hB w (fun j ↦ xor (g (hB + j)) (g c)) g)

/-- Two writes on adjacent wires are a segment of two wires. -/
theorem upd2_seg (b : Nat) (a : Nat → Bool) (f : Word) :
    update (update f b (a 0)) (b + 1) (a 1) = seg b 2 a f := by
  funext u
  simp only [seg, update]
  by_cases h0 : u = b
  · subst h0
    simp
  · by_cases h1 : u = b + 1
    · subst h1
      simp
    · rw [ite_eq_right h1, ite_eq_right h0, ite_eq_right (by omega)]

section Fan

variable {c hB w pB : Nat} {g : Word}

theorem fanW_ctl (hc : c < hB) (hcp : c < pB ∨ pB + 2 ≤ c) : fanW c hB w pB g c = g c := by
  unfold fanW
  rw [seg_out (by omega), seg_out (by omega)]

theorem fanW_hi (hhp : hB + w ≤ pB ∨ pB + 2 ≤ hB) {j : Nat} (hj : j < w) :
    fanW c hB w pB g (hB + j) = xor (g (hB + j)) (g c) := by
  unfold fanW
  rw [seg_out (by omega), seg_at hj]

theorem fanW_pad {j : Nat} (hj : j < 2) :
    fanW c hB w pB g (pB + j) = xor (g (pB + j)) (g c) := by
  unfold fanW
  rw [seg_at hj]

theorem fanW_off {u : Nat} (h1 : u < hB ∨ hB + w ≤ u) (h2 : u < pB ∨ pB + 2 ≤ u) :
    fanW c hB w pB g u = g u := by
  unfold fanW
  rw [seg_out h2, seg_out h1]

/-- The fan undoes itself. -/
theorem fanW_fanW (hc : c < hB) (hcp : c < pB ∨ pB + 2 ≤ c) (hhp : hB + w ≤ pB ∨ pB + 2 ≤ hB) :
    fanW c hB w pB (fanW c hB w pB g) = g := by
  funext u
  by_cases hp : pB ≤ u ∧ u < pB + 2
  · obtain ⟨j, rfl⟩ : ∃ j, u = pB + j := ⟨u - pB, by omega⟩
    rw [fanW_pad (by omega), fanW_pad (by omega), fanW_ctl hc hcp, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false]
  · by_cases hh : hB ≤ u ∧ u < hB + w
    · obtain ⟨j, rfl⟩ : ∃ j, u = hB + j := ⟨u - hB, by omega⟩
      rw [fanW_hi hhp (by omega), fanW_hi hhp (by omega), fanW_ctl hc hcp, Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]
    · rw [fanW_off (by omega) (by omega), fanW_off (by omega) (by omega)]

/-- The fan passes a register written off its wires. -/
theorem fanW_seg {b k : Nat} {a : Nat → Bool} (hc : c < b ∨ b + k ≤ c)
    (hh : hB + w ≤ b ∨ b + k ≤ hB) (hp : pB + 2 ≤ b ∨ b + k ≤ pB)
    (hhp : hB + w ≤ pB ∨ pB + 2 ≤ hB) :
    fanW c hB w pB (seg b k a g) = seg b k a (fanW c hB w pB g) := by
  funext u
  by_cases hpu : pB ≤ u ∧ u < pB + 2
  · obtain ⟨j, rfl⟩ : ∃ j, u = pB + j := ⟨u - pB, by omega⟩
    rw [fanW_pad (by omega), seg_out (u := pB + j) (by omega), seg_out (u := c) hc,
      seg_out (u := pB + j) (by omega), fanW_pad (by omega)]
  · by_cases hhu : hB ≤ u ∧ u < hB + w
    · obtain ⟨j, rfl⟩ : ∃ j, u = hB + j := ⟨u - hB, by omega⟩
      rw [fanW_hi hhp (by omega), seg_out (u := hB + j) (by omega), seg_out (u := c) hc,
        seg_out (u := hB + j) (by omega), fanW_hi hhp (by omega)]
    · rw [fanW_off (by omega) (by omega)]
      by_cases hb : b ≤ u ∧ u < b + k
      · rw [seg_in hb.1 hb.2, seg_in hb.1 hb.2]
      · rw [seg_out (by omega), seg_out (by omega), fanW_off (by omega) (by omega)]

end Fan

/-- **The fan on words**: a loop of `CX` gates from the wire `c` onto the `w` wires from `hB`,
then one onto each pad wire. -/
theorem fan_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String)
    (top a q a1 t1 a2 t2 : GExpr) (c hB w pB : Nat) (hn : top.eval env ae = w)
    (ha : ∀ k < w, W (a.eval ((v, 0 + k) :: env) ae) = c)
    (hq : ∀ k < w, W (q.eval ((v, 0 + k) :: env) ae) = hB + k)
    (ha1 : W (a1.eval env ae) = c) (ht1 : W (t1.eval env ae) = pB)
    (ha2 : W (a2.eval env ae) = c) (ht2 : W (t2.eval env ae) = pB + 1) (hc : c < hB)
    (hh : hB + w ≤ dim) (hp : pB + 2 ≤ dim) (hcp : c < pB ∨ pB + 2 ≤ c)
    (hhp : hB + w ≤ pB ∨ pB + 2 ≤ hB) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1)
        (.seq (.forRange v (.lit 0) top (.CX a q)) (.seq (.CX a1 t1) (.CX a2 t2))) env W s =
      .st (s.setWord (fanW c hB w pB s.word)) := by
  obtain ⟨cf, g, p, pos⟩ := s
  cases hs
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg hB w (fun j ↦ xor (g (hB + j)) (g c)) g := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = update g1 pB (xor (g pB) (g c)) := ⟨_, rfl⟩
  have r1p : g1 pB = g pB := by rw [hg1, seg_out (by omega)]
  have r1c : g1 c = g c := by rw [hg1, seg_out (by omega)]
  have r2p : g2 (pB + 1) = g (pB + 1) := by
    rw [hg2, update_neq _ _ _ _ (by omega), hg1, seg_out (by omega)]
  have r2c : g2 c = g c := by rw [hg2, update_neq _ _ _ _ (by omega), r1c]
  have e1 : exec iqGadgets ae dim true tape (d + 1) (.forRange v (.lit 0) top (.CX a q)) env W
      ⟨cf, g, none, pos⟩ = .st ⟨cf, g1, none, pos⟩ :=
    (cxLoop_run ae dim tape d env W v top a q w hn c ha (fun k ↦ hB + k) hq
      (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show hB + k < dim; omega)
      (by omega) (fun k hk ↦ by show hB + k ≠ c; omega) ⟨cf, g, none, pos⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (⟨cf, G, none, pos⟩ : WState))
        ((wr_seg hB _ g w).trans hg1.symm))
  have e2 : exec iqGadgets ae dim true tape (d + 1) (.CX a1 t1) env W ⟨cf, g1, none, pos⟩ =
      .st ⟨cf, g2, none, pos⟩ := by
    rw [exec_CX iqGadgets ae dim true tape d env W rfl a1 t1 (by rw [ha1]; omega)
      (by rw [ht1]; omega) (by rw [ha1, ht1]; omega), ha1, ht1]
    exact congrArg (fun G ↦ WRun.st (⟨cf, G, none, pos⟩ : WState))
      (show update g1 pB (xor (g1 pB) (g1 c)) = g2 by rw [r1p, r1c, hg2])
  have e3 : exec iqGadgets ae dim true tape (d + 1) (.CX a2 t2) env W ⟨cf, g2, none, pos⟩ =
      .st ⟨cf, fanW c hB w pB g, none, pos⟩ := by
    rw [exec_CX iqGadgets ae dim true tape d env W rfl a2 t2 (by rw [ha2]; omega)
      (by rw [ht2]; omega) (by rw [ha2, ht2]; omega), ha2, ht2]
    refine congrArg (fun G ↦ WRun.st (⟨cf, G, none, pos⟩ : WState)) ?_
    show update g2 (pB + 1) (xor (g2 (pB + 1)) (g2 c)) = fanW c hB w pB g
    rw [r2p, r2c, hg2, fanW, ← hg1]
    exact upd2_seg pB (fun j ↦ xor (g (pB + j)) (g c)) g1
  rw [exec_seq_st (h := e1), exec_seq_st (h := e2), e3]
  rfl

/-! ## The step's addend -/

/-- **The addend of the step of bit `si`**: the bits above `si`, each XORed by bit `si`, then
bit `si` twice. -/
def sqAdd (n si X : Nat) : Nat :=
  if X.testBit si then cmplN (n - 1 - si + 2) ((X >>> (si + 1)) % 2 ^ (n - 1 - si))
  else (X >>> (si + 1)) % 2 ^ (n - 1 - si)

theorem sqAdd_lo {n si X j : Nat} (hj : j < n - 1 - si) :
    (sqAdd n si X).testBit j = xor (X.testBit (si + 1 + j)) (X.testBit si) := by
  unfold sqAdd
  split_ifs with hb
  · rw [testBit_cmplN (by omega), Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb]
    simp [hj]
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [hj, hb]

theorem sqAdd_hi {n si X j : Nat} (hj : j < 2) :
    (sqAdd n si X).testBit (n - 1 - si + j) = X.testBit si := by
  unfold sqAdd
  split_ifs with hb
  · rw [testBit_cmplN (by omega), Nat.testBit_mod_two_pow, hb]
    simp
  · rw [Nat.testBit_mod_two_pow]
    simp [hb]

/-! ## Complement, add, complement -/

set_option maxHeartbeats 2000000 in
/-- **Complement by a loop of `X`, the padded addition, complement**: the addend `A`, on the
slice wires and the pad, is subtracted from the window.  A run of `w + rr − 1` releases. -/
theorem xSub_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v1 v3 : String)
    (top1 q1 top3 q3 : GExpr) (a2 : List GExpr) (x2 : GExpr) (w rr sA tW cB zB cb : Nat)
    (h1 : top1.eval env ae = w + rr)
    (hq1 : ∀ k < w + rr, W (q1.eval ((v1, 0 + k) :: env) ae) = tW + k)
    (h2 : a2.map (fun e ↦ e.eval env ae) = [w + rr, cb])
    (hx2 : ∀ z, W (x2.eval ((idxVar, z) :: env) ae) = triPad w sA tW cB zB z)
    (h3 : top3.eval env ae = w + rr)
    (hq3 : ∀ k < w + rr, W (q3.eval ((v3, 0 + k) :: env) ae) = tW + k) (hn : 2 ≤ w + rr)
    (lay : SliceLay w (w + rr) (w + rr - 1) rr (w + rr - 1) sA tW cB zB cb dim) (A Y : Nat)
    (s : WState) (hs : s.pend = none) (hX : ∀ i < w, s.word (sA + i) = A.testBit i)
    (hZ : ∀ j < rr, s.word (zB + j) = A.testBit (w + j))
    (hY : ∀ i < w + rr, s.word (tW + i) = Y.testBit i)
    (hC : ∀ j < w + rr - 1, s.word (cB + j) = false)
    (hR : ∀ k < w + rr - 1, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 4)
        (.seq (.forRange v1 (.lit 0) top1 (.X q1))
          (.seq (.call "gidneyAddNoCarry" a2 (.gen x2)) (.forRange v3 (.lit 0) top3 (.X q3))))
        env W s) s (w + rr - 1)
      (seg tW (w + rr) (cmplN (w + rr) (A + cmplN (w + rr) Y)).testBit
        (seg cb (w + rr - 1) (relOut tape s.pos) s.word)) := by
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hZ hY hC hR
  have tLt := lay.tLt
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg tW (w + rr) (cmplN (w + rr) Y).testBit g := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg tW (w + rr)
      (A + cmplN (w + rr) Y).testBit (seg cb (w + rr - 1) (relOut tape pos) g) := ⟨_, rfl⟩
  have conv1 : wr (fun k ↦ tW + k) (fun k ↦ !g (tW + k)) (w + rr) g = g1 := by
    rw [wr_seg, hg1]
    exact seg_congr fun k hk ↦ by rw [hY k hk, testBit_cmplN hk]
  have hX1 : ∀ i < w, g1 (sA + i) = A.testBit i := fun i hi ↦ by
    have := lay.sT
    rw [hg1, seg_out (by omega)]
    exact hX i hi
  have hZ1 : ∀ j < rr, g1 (zB + j) = A.testBit (w + j) := fun j hj ↦ by
    have := lay.tZ
    rw [hg1, seg_out (by omega)]
    exact hZ j hj
  have hY1 : ∀ i < w + rr, g1 (tW + i) = (cmplN (w + rr) Y).testBit i := fun i hi ↦ by
    rw [hg1, seg_at hi]
  have hC1 : ∀ j < w + rr - 1, g1 (cB + j) = false := fun j hj ↦ by
    have := lay.tC
    rw [hg1, seg_out (by omega)]
    exact hC j hj
  have hR1 : ∀ k < w + rr - 1, g1 (cb + k) = false := fun k hk ↦ by
    have := lay.tR
    rw [hg1, seg_out (by omega)]
    exact hR k hk
  have conv2 : seg tW (w + rr) (A + cmplN (w + rr) Y).testBit
      (seg cb (w + rr - 1) (relOut tape pos) g1) = g2 := by
    rw [hg1, hg2]
    exact seg_absorb lay.tR.symm
  have conv3 : wr (fun k ↦ tW + k) (fun k ↦ !g2 (tW + k)) (w + rr) g2 =
      seg tW (w + rr) (cmplN (w + rr) (A + cmplN (w + rr) Y)).testBit
        (seg cb (w + rr - 1) (relOut tape pos) g) := by
    rw [wr_seg]
    have e : seg tW (w + rr) (fun k ↦ !g2 (tW + k)) g2 =
        seg tW (w + rr) (cmplN (w + rr) (A + cmplN (w + rr) Y)).testBit g2 :=
      seg_congr fun k hk ↦ by rw [hg2, seg_at hk, testBit_cmplN hk]
    rw [e, hg2, seg_idem]
  rw [exec_seq]
  refine Rel.after_word tape ((xLoop_run ae dim tape (d + 3) env W v1 top1 q1 (w + rr) h1
    (fun k ↦ tW + k) hq1 (fun i j _ _ e ↦ Nat.add_left_cancel e)
    (fun k hk ↦ by show tW + k < dim; omega) ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv1)) ?_
  rw [exec_seq]
  exact Rel.then_word tape
    (Rel.word tape (padAddA_run ae dim tape d env W a2 x2 w rr sA tW cB zB cb h2 hx2 hn lay A
      (cmplN (w + rr) Y) ⟨c, g1, none, pos⟩ rfl hX1 hZ1 hY1 hC1 hR1) conv2)
    ((xLoop_run ae dim tape (d + 3) env W v3 top3 q3 (w + rr) h3 (fun k ↦ tW + k) hq3
      (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show tW + k < dim; omega)
      ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (w + rr - 1), g2, none, pos + 2 * (w + rr - 1)⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord
        ⟨c * (Real.sqrt 2 / 2 : ℂ) ^ (w + rr - 1), g2, none, pos + 2 * (w + rr - 1)⟩ G)) conv3))

/-! ## The steps -/

set_option maxHeartbeats 4000000 in
/-- **`iqSquareStep(n, si, xB, pB, vB, cB, cb)` on words**, called on the caller's wires.  With
the argument `X`, a clear pad, the window `Y` of `n + 1 − si` wires from bit `2·si + 1` of the
square, and clear carries and records, the step's addend is subtracted from the window; the
argument and the pad are left as they were, and the `n − si` records hold the outcomes. -/
theorem squareStep_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n si xB pB vB cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, si, xB, pB, vB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hsi : si + 2 ≤ n) (hcw : n - si ≤ cw)
    (L : SqLay n cw rw xB pB vB cB cb0 dim) (hcb1 : cb0 ≤ cb) (hcb2 : cb + (n - si) ≤ cb0 + rw)
    (X Y : Nat) (s : WState) (hs : s.pend = none)
    (hX : ∀ i < n, s.word (xB + i) = X.testBit i) (hP : ∀ j < 2, s.word (pB + j) = false)
    (hY : ∀ i < n + 1 - si, s.word (vB + 2 * si + 1 + i) = Y.testBit i)
    (hC : ∀ j < n - si, s.word (cB + j) = false) (hR : ∀ k < n - si, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 5) (.call "iqSquareStep" args (.gen x)) env W
        s) s (n - si)
      (seg (vB + 2 * si + 1) (n + 1 - si)
        (cmplN (n + 1 - si) (sqAdd n si X + cmplN (n + 1 - si) Y)).testBit
        (seg cb (n - si) (relOut tape s.pos) s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqSquareStep" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 4) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hP hY hC hR
  have xLt := L.xLt
  have pLt := L.pLt
  have xP := L.xP
  have lay := L.step hsi hcw hcb1 hcb2
  have em : n - 1 - si + 2 = n + 1 - si := by omega
  have er : n - 1 - si + 2 - 1 = n - si := by omega
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = fanW (xB + si) (xB + si + 1) (n - 1 - si) pB g :=
    ⟨_, rfl⟩
  have hX1 : ∀ i < n - 1 - si, g1 (xB + si + 1 + i) = (sqAdd n si X).testBit i := fun i hi ↦ by
    have h := hX (si + 1 + i) (by omega)
    rw [show xB + (si + 1 + i) = xB + si + 1 + i by omega] at h
    rw [hg1, fanW_hi (by omega) hi, sqAdd_lo hi, h, hX si (by omega)]
  have hZ1 : ∀ j < 2, g1 (pB + j) = (sqAdd n si X).testBit (n - 1 - si + j) := fun j hj ↦ by
    rw [hg1, fanW_pad hj, sqAdd_hi hj, hP j hj, hX si (by omega), Bool.false_xor]
  have hY1 : ∀ i < n - 1 - si + 2, g1 (vB + 2 * si + 1 + i) = Y.testBit i := fun i hi ↦ by
    have := L.xV
    have := L.pV
    rw [hg1, fanW_off (by omega) (by omega)]
    exact hY i (by omega)
  have hC1 : ∀ j < n - 1 - si + 2 - 1, g1 (cB + j) = false := fun j hj ↦ by
    have := L.xC
    have := L.pC
    rw [hg1, fanW_off (by omega) (by omega)]
    exact hC j (by omega)
  have hR1 : ∀ k < n - 1 - si + 2 - 1, g1 (cb + k) = false := fun k hk ↦ by
    have := L.xR
    have := L.pR
    rw [hg1, fanW_off (by omega) (by omega)]
    exact hR k (by omega)
  have hfin : fanW (xB + si) (xB + si + 1) (n - 1 - si) pB
      (seg (vB + 2 * si + 1) (n - 1 - si + 2)
        (cmplN (n - 1 - si + 2) (sqAdd n si X + cmplN (n - 1 - si + 2) Y)).testBit
        (seg cb (n - 1 - si + 2 - 1) (relOut tape pos) g1)) =
      seg (vB + 2 * si + 1) (n + 1 - si)
        (cmplN (n + 1 - si) (sqAdd n si X + cmplN (n + 1 - si) Y)).testBit
        (seg cb (n - si) (relOut tape pos) g) := by
    have := L.xV
    have := L.pV
    have := L.xR
    have := L.pR
    rw [fanW_seg (by omega) (by omega) (by omega) (by omega),
      fanW_seg (by omega) (by omega) (by omega) (by omega), hg1,
      fanW_fanW (by omega) (by omega) (by omega), er, em]
  rw [exec_seq3]
  refine Rel.after_word tape ((fan_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ _ _ _ _ _ _
    (xB + si) (xB + si + 1) (n - 1 - si) pB ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega)
    (by omega) (by omega) ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) hg1.symm)) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  rw [exec_seq3]
  refine Rel.cast tape (Rel.then_word tape (xSub_run ae dim tape d _ (fun u ↦ u) _ _ _ _ _ _ _ _
    (n - 1 - si) 2 (xB + si + 1) (vB + 2 * si + 1) cB pB cb ?_ ?_ ?_ ?_ ?_ ?_ (by omega) lay
    (sqAdd n si X) Y ⟨c, g1, none, pos⟩ rfl hX1 hZ1 hY1 hC1 hR1)
    (fan_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ _ _ _ _ _ _
      (xB + si) (xB + si + 1) (n - 1 - si) pB ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
      (by omega) (by omega) (by omega) ⟨_, _, none, _⟩ rfl)) er hfin
  · simp [nexpr_eval]
    omega
  · intro k hk
    simp [nexpr_eval]
  · simp [nexpr_eval]
    omega
  · intro z
    simp [nexpr_eval, triPad, idxVar]
  · simp [nexpr_eval]
    omega
  · intro k hk
    simp [nexpr_eval]
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]

set_option maxHeartbeats 4000000 in
/-- **`iqSquareUnstep(n, si, xB, pB, vB, cB, cb)` on words**, called on the caller's wires: the
step's addend is added into the window of `n + 1 − si` wires from bit `2·si + 1`. -/
theorem squareUnstep_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n si xB pB vB cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, si, xB, pB, vB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hsi : si + 2 ≤ n) (hcw : n - si ≤ cw)
    (L : SqLay n cw rw xB pB vB cB cb0 dim) (hcb1 : cb0 ≤ cb) (hcb2 : cb + (n - si) ≤ cb0 + rw)
    (X Y : Nat) (s : WState) (hs : s.pend = none)
    (hX : ∀ i < n, s.word (xB + i) = X.testBit i) (hP : ∀ j < 2, s.word (pB + j) = false)
    (hY : ∀ i < n + 1 - si, s.word (vB + 2 * si + 1 + i) = Y.testBit i)
    (hC : ∀ j < n - si, s.word (cB + j) = false) (hR : ∀ k < n - si, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 5) (.call "iqSquareUnstep" args (.gen x)) env
        W s) s (n - si)
      (seg (vB + 2 * si + 1) (n + 1 - si) (sqAdd n si X + Y).testBit
        (seg cb (n - si) (relOut tape s.pos) s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqSquareUnstep" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 4) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hP hY hC hR
  have xLt := L.xLt
  have pLt := L.pLt
  have xP := L.xP
  have lay := L.step hsi hcw hcb1 hcb2
  have em : n - 1 - si + 2 = n + 1 - si := by omega
  have er : n - 1 - si + 2 - 1 = n - si := by omega
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = fanW (xB + si) (xB + si + 1) (n - 1 - si) pB g :=
    ⟨_, rfl⟩
  have hX1 : ∀ i < n - 1 - si, g1 (xB + si + 1 + i) = (sqAdd n si X).testBit i := fun i hi ↦ by
    have h := hX (si + 1 + i) (by omega)
    rw [show xB + (si + 1 + i) = xB + si + 1 + i by omega] at h
    rw [hg1, fanW_hi (by omega) hi, sqAdd_lo hi, h, hX si (by omega)]
  have hZ1 : ∀ j < 2, g1 (pB + j) = (sqAdd n si X).testBit (n - 1 - si + j) := fun j hj ↦ by
    rw [hg1, fanW_pad hj, sqAdd_hi hj, hP j hj, hX si (by omega), Bool.false_xor]
  have hY1 : ∀ i < n - 1 - si + 2, g1 (vB + 2 * si + 1 + i) = Y.testBit i := fun i hi ↦ by
    have := L.xV
    have := L.pV
    rw [hg1, fanW_off (by omega) (by omega)]
    exact hY i (by omega)
  have hC1 : ∀ j < n - 1 - si + 2 - 1, g1 (cB + j) = false := fun j hj ↦ by
    have := L.xC
    have := L.pC
    rw [hg1, fanW_off (by omega) (by omega)]
    exact hC j (by omega)
  have hR1 : ∀ k < n - 1 - si + 2 - 1, g1 (cb + k) = false := fun k hk ↦ by
    have := L.xR
    have := L.pR
    rw [hg1, fanW_off (by omega) (by omega)]
    exact hR k (by omega)
  have hfin : fanW (xB + si) (xB + si + 1) (n - 1 - si) pB
      (seg (vB + 2 * si + 1) (n - 1 - si + 2) (sqAdd n si X + Y).testBit
        (seg cb (n - 1 - si + 2 - 1) (relOut tape pos) g1)) =
      seg (vB + 2 * si + 1) (n + 1 - si) (sqAdd n si X + Y).testBit
        (seg cb (n - si) (relOut tape pos) g) := by
    have := L.xV
    have := L.pV
    have := L.xR
    have := L.pR
    rw [fanW_seg (by omega) (by omega) (by omega) (by omega),
      fanW_seg (by omega) (by omega) (by omega) (by omega), hg1,
      fanW_fanW (by omega) (by omega) (by omega), er, em]
  rw [exec_seq3]
  refine Rel.after_word tape ((fan_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ _ _ _ _ _ _
    (xB + si) (xB + si + 1) (n - 1 - si) pB ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by omega)
    (by omega) (by omega) ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) hg1.symm)) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.cast tape (Rel.then_word tape (padAddA_run ae dim tape d _ (fun u ↦ u) _ _
    (n - 1 - si) 2 (xB + si + 1) (vB + 2 * si + 1) cB pB cb ?_ ?_ (by omega) lay
    (sqAdd n si X) Y ⟨c, g1, none, pos⟩ rfl hX1 hZ1 hY1 hC1 hR1)
    (fan_run ae dim tape (d + 3) _ (fun u ↦ u) _ _ _ _ _ _ _ _
      (xB + si) (xB + si + 1) (n - 1 - si) pB ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
      (by omega) (by omega) (by omega) ⟨_, _, none, _⟩ rfl)) er hfin
  · simp [nexpr_eval]
    omega
  · intro z
    simp [nexpr_eval, triPad, idxVar]
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  · simp [nexpr_eval]

/-! ## The values -/

/-- A window of a number with an addend subtracted: complemented, added, complemented. -/
def subWin (t m A V : Nat) : Nat := setRegN V t m (cmplN m (A + cmplN m (V >>> t)))

/-- A window of a number with an addend added. -/
def addWin (t m A V : Nat) : Nat := setRegN V t m (A + (V >>> t))

/-- An addition after a subtraction by complements: the window is as it was, modulo `2^m`. -/
theorem add_cmpl_cmpl (m A Y : Nat) : (A + cmplN m (A + cmplN m Y)) % 2 ^ m = Y % 2 ^ m := by
  have hP := Nat.two_pow_pos m
  have hY := Nat.mod_lt Y hP
  unfold cmplN
  rw [key_mod _ _ _ hP, Nat.mod_eq_of_lt (a := 2 ^ m - 1 - Y % 2 ^ m) (by omega)]
  omega

/-- **The addition into a window undoes the subtraction.** -/
theorem addWin_subWin (t m A V : Nat) : addWin t m A (subWin t m A V) = V := by
  apply Nat.eq_of_testBit_eq
  intro q
  unfold addWin
  rw [testBit_setRegN]
  by_cases hq : t ≤ q ∧ q < t + m
  · rw [ite_eq_left hq]
    have hS : (subWin t m A V >>> t) % 2 ^ m = cmplN m (A + cmplN m (V >>> t)) % 2 ^ m :=
      mod_eq_of_testBit fun j hj ↦ by
        rw [Nat.testBit_shiftRight, subWin, testBit_setRegN, ite_eq_left ⟨by omega, by omega⟩,
          Nat.add_sub_cancel_left]
    have h2 : (A + (subWin t m A V >>> t)) % 2 ^ m = (V >>> t) % 2 ^ m := by
      rw [Nat.add_mod, hS, ← Nat.add_mod, add_cmpl_cmpl]
    rw [testBit_of_mod_eq h2 (by omega), Nat.testBit_shiftRight]
    congr 1
    omega
  · rw [ite_eq_right hq, subWin, testBit_setRegN, ite_eq_right hq]

/-- A number with bit `t` flipped when `c` holds. -/
def flipIf (c : Bool) (t V : Nat) : Nat := if c then V ^^^ 2 ^ t else V

theorem testBit_flipIf (c : Bool) (t V q : Nat) :
    (flipIf c t V).testBit q = xor (V.testBit q) (decide (q = t) && c) := by
  unfold flipIf
  cases c
  · simp
  · rw [ite_eq_left rfl, Nat.testBit_xor, Nat.testBit_two_pow, Bool.and_true]
    congr 1
    exact decide_eq_decide.mpr eq_comm

theorem flipIf_flipIf (c : Bool) (t V : Nat) : flipIf c t (flipIf c t V) = V := by
  unfold flipIf
  cases c <;> simp

/-- A `CX` onto a wire of a number's register flips the number's bit. -/
theorem seg_flip {b m t : Nat} (ht : t < m) (V : Nat) (c : Bool) (R : Word) :
    update (seg b m V.testBit R) (b + t) (xor (V.testBit t) c) =
      seg b m (flipIf c t V).testBit R := by
  funext u
  by_cases hu : u = b + t
  · subst hu
    rw [update_eq, seg_at ht, testBit_flipIf]
    simp
  · rw [update_neq _ _ _ _ hu]
    by_cases hin : b ≤ u ∧ u < b + m
    · have hne : ¬ (u - b = t) := by omega
      rw [seg_in hin.1 hin.2, seg_in hin.1 hin.2, testBit_flipIf]
      simp [hne]
    · rw [seg_out (by omega), seg_out (by omega)]

/-- The sign extension before the step of bit `i`: bit `n + i + 1` XORed by bit `n + i`. -/
def sqExt (n i V : Nat) : Nat := flipIf (V.testBit (n + i)) (n + i + 1) V

theorem sqExt_sqExt (n i V : Nat) : sqExt n i (sqExt n i V) = V := by
  have h : (sqExt n i V).testBit (n + i) = V.testBit (n + i) := by
    rw [sqExt, testBit_flipIf]
    simp
  rw [sqExt, h]
  exact flipIf_flipIf _ _ _

/-- The square register after the steps of the bits below `i`. -/
def sqLoop (n X : Nat) : Nat → Nat → Nat
  | 0, V => V
  | i + 1, V =>
      subWin (2 * i + 1) (n + 1 - i) (sqAdd n i X) (sqExt n i (sqLoop n X i V))

/-- **The square register after `iqSquare`**: the argument subtracted from the low `n + 1`
bits, the steps, and the top bit XORed by the argument's top bit. -/
def sqVal (n X V : Nat) : Nat :=
  flipIf (X.testBit (n - 1)) (2 * n - 1) (sqLoop n X (n - 1) (subWin 0 (n + 1) (X % 2 ^ n) V))

/-- The square register after the first `k` steps of the inverse. -/
def sqInvLoop (n X : Nat) : Nat → Nat → Nat
  | 0, V => V
  | k + 1, V =>
      sqExt n (n - 2 - k) (addWin (2 * (n - 2 - k) + 1) (n + 1 - (n - 2 - k))
        (sqAdd n (n - 2 - k) X) (sqInvLoop n X k V))

/-- **The square register after `iqSquareInv`.** -/
def sqInvVal (n X V : Nat) : Nat :=
  addWin 0 (n + 1) (X % 2 ^ n) (sqInvLoop n X (n - 1) (flipIf (X.testBit (n - 1)) (2 * n - 1) V))

theorem sqInvLoop_sqLoop (n X V : Nat) :
    ∀ j, j ≤ n - 1 → sqInvLoop n X j (sqLoop n X (n - 1) V) = sqLoop n X (n - 1 - j) V
  | 0, _ => rfl
  | j + 1, h => by
      have e : n - 1 - j = (n - 2 - j) + 1 := by omega
      have e' : n - 1 - (j + 1) = n - 2 - j := by omega
      rw [sqInvLoop, sqInvLoop_sqLoop n X V j (by omega), e, sqLoop, addWin_subWin, sqExt_sqExt,
        e']

/-- **The inverse squarer undoes the squarer**, on every square register. -/
theorem sqInv_sq (n X V : Nat) : sqInvVal n X (sqVal n X V) = V := by
  unfold sqInvVal sqVal
  rw [flipIf_flipIf, sqInvLoop_sqLoop n X _ (n - 1) (Nat.le_refl _), Nat.sub_self]
  exact addWin_subWin _ _ _ _

/-! ## The records -/

/-- **The releases of the squarer**: the first adder's `n`, then `n − i` for the step of bit
`i`. -/
def sqRel (n : Nat) : Nat := n + relSum (fun i ↦ n - i) (n - 1)

/-- The records before the step of bit `k`, after the first adder's. -/
theorem relSum_sq (n : Nat) :
    ∀ k, k ≤ n + 1 → relSum (fun i ↦ n - i) k + k * (k - 1) / 2 = k * n
  | 0, _ => by simp [relSum]
  | k + 1, h => by
      have ih := relSum_sq n k (by omega)
      have ht := Nat.triangle_succ k
      show relSum (fun i ↦ n - i) k + (n - k) + (k + 1) * (k + 1 - 1) / 2 = (k + 1) * n
      rw [ht, Nat.add_mul, Nat.one_mul]
      omega

/-- The records before step `k` of the inverse. -/
theorem relSum_inv : ∀ k, relSum (fun j ↦ j + 2) k = k * (k + 3) / 2
  | 0 => by simp [relSum]
  | k + 1 => by
      show relSum (fun j ↦ j + 2) k + (k + 2) = (k + 1) * (k + 1 + 3) / 2
      rw [relSum_inv k, show (k + 1) * (k + 1 + 3) = k * (k + 3) + 2 * (k + 2) by ring,
        Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem relSum_inv_shift : ∀ k, relSum (fun j ↦ j + 2) (k + 1) = 2 + relSum (fun j ↦ j + 3) k
  | 0 => rfl
  | k + 1 => by
      show relSum (fun j ↦ j + 2) (k + 1) + (k + 1 + 2) = 2 + (relSum (fun j ↦ j + 3) k + (k + 3))
      rw [relSum_inv_shift k]
      omega

/-- **The squarer's releases in closed form.** -/
theorem sqRel_eq {n : Nat} (hn : 1 ≤ n) : sqRel n = n * (n + 3) / 2 - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ha := relSum_sq (m + 1) m (by omega)
  have ht : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
  have e : (m + 1) * (m + 1 + 3) = m * (m - 1) + 2 * (3 * m + 2) := by
    cases m with
    | zero => rfl
    | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
  have hmm : m * (m + 1) = m * (m - 1) + 2 * m := by
    cases m with
    | zero => rfl
    | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
  unfold sqRel
  rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), Nat.add_sub_cancel]
  omega

/-- The inverse squarer has the squarer's releases. -/
theorem sqRel_inv {n : Nat} (hn : 1 ≤ n) : relSum (fun j ↦ j + 2) (n - 1) + n = sqRel n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sqRel_eq (by omega), relSum_inv, Nat.add_sub_cancel,
    show (m + 1) * (m + 1 + 3) = m * (m + 3) + 2 * (m + 2) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  omega

/-! ## One bit of the squarer and of its inverse -/

/-- A `CX` whose wires are known. -/
theorem cx_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (a t : GExpr) (ca ct : Nat)
    (ha : W (a.eval env ae) = ca) (ht : W (t.eval env ae) = ct) (hca : ca < dim)
    (hct : ct < dim) (hne : ca ≠ ct) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.CX a t) env W s =
      .st (s.setWord (update s.word ct (xor (s.word ct) (s.word ca)))) := by
  rw [exec_CX iqGadgets ae dim true tape d env W hs a t (by rw [ha]; exact hca)
    (by rw [ht]; exact hct) (by rw [ha, ht]; exact hne), ha, ht]

set_option maxHeartbeats 4000000 in
/-- **The sign extension and the step of bit `k`**, from a word whose square register holds
`Vk` over `r` records of earlier steps: the register becomes the step's value and the step's
`n − k` records follow the earlier ones. -/
theorem squareBody_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (a t : GExpr)
    (args : List GExpr) (x : GExpr) (n k xB pB vB cB cb cw rw cb0 r : Nat)
    (ha : W (a.eval env ae) = vB + n + k) (ht : W (t.eval env ae) = vB + n + k + 1)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, k, xB, pB, vB, cB, cb + r])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hk : k + 2 ≤ n) (hcw : n ≤ cw)
    (L : SqLay n cw rw xB pB vB cB cb0 dim) (hcb1 : cb0 ≤ cb)
    (hcb2 : cb + r + (n - k) ≤ cb0 + rw) (X Vk p0 : Nat) (g : Word)
    (hX : ∀ i < n, g (xB + i) = X.testBit i) (hP : ∀ j < 2, g (pB + j) = false)
    (hC : ∀ j < n, g (cB + j) = false) (hR : ∀ j < n - k, g (cb + r + j) = false)
    (s : WState) (hs : s.pend = none)
    (hword : s.word = seg vB (2 * n) Vk.testBit (seg cb r (relOut tape p0) g))
    (hpos : s.pos = p0 + 2 * r) :
    Rel tape (exec iqGadgets ae dim true tape (d + 6)
        (.seq (.CX a t) (.call "iqSquareStep" args (.gen x))) env W s) s (n - k)
      (seg vB (2 * n) (subWin (2 * k + 1) (n + 1 - k) (sqAdd n k X) (sqExt n k Vk)).testBit
        (seg cb (r + (n - k)) (relOut tape p0) g)) := by
  obtain ⟨c, f, p, pos⟩ := s
  cases hs
  simp only at hword hpos
  subst hword hpos
  have vLt := L.vLt
  have vR := L.vR
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word,
      g1 = seg vB (2 * n) (sqExt n k Vk).testBit (seg cb r (relOut tape p0) g) := ⟨_, rfl⟩
  have conv1 : update (seg vB (2 * n) Vk.testBit (seg cb r (relOut tape p0) g)) (vB + n + k + 1)
      (xor (seg vB (2 * n) Vk.testBit (seg cb r (relOut tape p0) g) (vB + n + k + 1))
        (seg vB (2 * n) Vk.testBit (seg cb r (relOut tape p0) g) (vB + n + k))) = g1 := by
    rw [show vB + n + k + 1 = vB + (n + k + 1) by omega, show vB + n + k = vB + (n + k) by omega,
      seg_at (by omega), seg_at (by omega), hg1]
    exact seg_flip (by omega) Vk _ _
  have hX1 : ∀ i < n, g1 (xB + i) = X.testBit i := fun i hi ↦ by
    have := L.xV
    have := L.xR
    rw [hg1, seg_out (by omega), seg_out (by omega)]
    exact hX i hi
  have hP1 : ∀ j < 2, g1 (pB + j) = false := fun j hj ↦ by
    have := L.pV
    have := L.pR
    rw [hg1, seg_out (by omega), seg_out (by omega)]
    exact hP j hj
  have hY1 : ∀ i < n + 1 - k,
      g1 (vB + 2 * k + 1 + i) = (sqExt n k Vk >>> (2 * k + 1)).testBit i := fun i hi ↦ by
    rw [hg1, show vB + 2 * k + 1 + i = vB + (2 * k + 1 + i) by omega, seg_at (by omega),
      Nat.testBit_shiftRight]
  have hC1 : ∀ j < n - k, g1 (cB + j) = false := fun j hj ↦ by
    have := L.vC
    have := L.cR
    rw [hg1, seg_out (by omega), seg_out (by omega)]
    exact hC j (by omega)
  have hR1 : ∀ j < n - k, g1 (cb + r + j) = false := fun j hj ↦ by
    rw [hg1, seg_out (by omega), seg_out (by omega)]
    exact hR j hj
  have conv2 : seg (vB + 2 * k + 1) (n + 1 - k)
      (cmplN (n + 1 - k) (sqAdd n k X + cmplN (n + 1 - k) (sqExt n k Vk >>> (2 * k + 1)))).testBit
      (seg (cb + r) (n - k) (relOut tape (p0 + 2 * r)) g1) =
      seg vB (2 * n) (subWin (2 * k + 1) (n + 1 - k) (sqAdd n k X) (sqExt n k Vk)).testBit
        (seg cb (r + (n - k)) (relOut tape p0) g) := by
    rw [hg1, seg_comm (b := cb + r) (b' := vB) (by omega), seg_relOut_append,
      show vB + 2 * k + 1 = vB + (2 * k + 1) by omega]
    exact seg_window (by omega) _ _ _
  rw [exec_seq]
  refine Rel.after_word tape ((cx_run ae dim tape (d + 5) env W a t (vB + n + k) (vB + n + k + 1)
    ha ht (by omega) (by omega) (by omega)
    ⟨c, seg vB (2 * n) Vk.testBit (seg cb r (relOut tape p0) g), none, p0 + 2 * r⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord
      ⟨c, seg vB (2 * n) Vk.testBit (seg cb r (relOut tape p0) g), none, p0 + 2 * r⟩ G))
      conv1)) ?_
  exact Rel.word tape (squareStep_run ae dim tape (d + 1) env W args x n k xB pB vB cB (cb + r)
    cw rw cb0 hargs hW hk (by omega) L (by omega) (by omega) X (sqExt n k Vk >>> (2 * k + 1))
    ⟨c, g1, none, p0 + 2 * r⟩ rfl hX1 hP1 hY1 hC1 hR1) conv2

set_option maxHeartbeats 4000000 in
/-- **The inverse step of bit `i` and the sign extension undone**, from a word whose square
register holds `Vk` over `r` records of earlier steps. -/
theorem squareInvBody_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (a t : GExpr) (n i xB pB vB cB cb cw rw cb0 r : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, i, xB, pB, vB, cB, cb + r])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u)
    (ha : W (a.eval env ae) = vB + n + i) (ht : W (t.eval env ae) = vB + n + i + 1)
    (hi : i + 2 ≤ n) (hcw : n ≤ cw) (L : SqLay n cw rw xB pB vB cB cb0 dim) (hcb1 : cb0 ≤ cb)
    (hcb2 : cb + r + (n - i) ≤ cb0 + rw) (X Vk p0 : Nat) (g : Word)
    (hX : ∀ j < n, g (xB + j) = X.testBit j) (hP : ∀ j < 2, g (pB + j) = false)
    (hC : ∀ j < n, g (cB + j) = false) (hR : ∀ j < n - i, g (cb + r + j) = false)
    (s : WState) (hs : s.pend = none)
    (hword : s.word = seg vB (2 * n) Vk.testBit (seg cb r (relOut tape p0) g))
    (hpos : s.pos = p0 + 2 * r) :
    Rel tape (exec iqGadgets ae dim true tape (d + 6)
        (.seq (.call "iqSquareUnstep" args (.gen x)) (.CX a t)) env W s) s (n - i)
      (seg vB (2 * n)
        (sqExt n i (addWin (2 * i + 1) (n + 1 - i) (sqAdd n i X) Vk)).testBit
        (seg cb (r + (n - i)) (relOut tape p0) g)) := by
  obtain ⟨c, f, p, pos⟩ := s
  cases hs
  simp only at hword hpos
  subst hword hpos
  have vLt := L.vLt
  have vR := L.vR
  obtain ⟨g0, hg0⟩ : ∃ g0 : Word,
      g0 = seg vB (2 * n) Vk.testBit (seg cb r (relOut tape p0) g) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Nat, U = addWin (2 * i + 1) (n + 1 - i) (sqAdd n i X) Vk := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word,
      g2 = seg vB (2 * n) U.testBit (seg cb (r + (n - i)) (relOut tape p0) g) := ⟨_, rfl⟩
  have hX0 : ∀ j < n, g0 (xB + j) = X.testBit j := fun j hj ↦ by
    have := L.xV
    have := L.xR
    rw [hg0, seg_out (by omega), seg_out (by omega)]
    exact hX j hj
  have hP0 : ∀ j < 2, g0 (pB + j) = false := fun j hj ↦ by
    have := L.pV
    have := L.pR
    rw [hg0, seg_out (by omega), seg_out (by omega)]
    exact hP j hj
  have hY0 : ∀ j < n + 1 - i, g0 (vB + 2 * i + 1 + j) = (Vk >>> (2 * i + 1)).testBit j :=
    fun j hj ↦ by
      rw [hg0, show vB + 2 * i + 1 + j = vB + (2 * i + 1 + j) by omega, seg_at (by omega),
        Nat.testBit_shiftRight]
  have hC0 : ∀ j < n - i, g0 (cB + j) = false := fun j hj ↦ by
    have := L.vC
    have := L.cR
    rw [hg0, seg_out (by omega), seg_out (by omega)]
    exact hC j (by omega)
  have hR0 : ∀ j < n - i, g0 (cb + r + j) = false := fun j hj ↦ by
    rw [hg0, seg_out (by omega), seg_out (by omega)]
    exact hR j hj
  have conv2 : seg (vB + 2 * i + 1) (n + 1 - i) (sqAdd n i X + (Vk >>> (2 * i + 1))).testBit
      (seg (cb + r) (n - i) (relOut tape (p0 + 2 * r)) g0) = g2 := by
    rw [hg0, hg2, hU, seg_comm (b := cb + r) (b' := vB) (by omega), seg_relOut_append,
      show vB + 2 * i + 1 = vB + (2 * i + 1) by omega]
    exact seg_window (by omega) _ _ _
  have conv3 : update g2 (vB + n + i + 1) (xor (g2 (vB + n + i + 1)) (g2 (vB + n + i))) =
      seg vB (2 * n) (sqExt n i (addWin (2 * i + 1) (n + 1 - i) (sqAdd n i X) Vk)).testBit
        (seg cb (r + (n - i)) (relOut tape p0) g) := by
    rw [← hU, hg2, show vB + n + i + 1 = vB + (n + i + 1) by omega,
      show vB + n + i = vB + (n + i) by omega, seg_at (by omega), seg_at (by omega)]
    exact seg_flip (by omega) U _ _
  rw [exec_seq, ← hg0]
  exact Rel.then_word tape
    (Rel.word tape (squareUnstep_run ae dim tape (d + 1) env W args x n i xB pB vB cB (cb + r)
      cw rw cb0 hargs hW hi (by omega) L (by omega) (by omega) X (Vk >>> (2 * i + 1))
      ⟨c, g0, none, p0 + 2 * r⟩ rfl hX0 hP0 hY0 hC0 hR0) conv2)
    ((cx_run ae dim tape (d + 5) env W a t (vB + n + i) (vB + n + i + 1) ha ht (by omega)
      (by omega) (by omega) ⟨_, g2, none, _⟩ rfl).trans
      (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, g2, none, _⟩ G)) conv3))

/-! ## The squarer -/

set_option maxHeartbeats 8000000 in
/-- **`iqSquare(n, xB, pB, vB, cB, cb)` on words**, called on the caller's wires.  With the
argument `X` on `[xB, xB + n)`, a clear pad, the square register `V` on `[vB, vB + 2·n)`, and
clear carries and records, the register becomes `sqVal n X V`; the argument, the pad and the
carries are left as they were, and the `sqRel n` records hold the outcomes in order. -/
theorem square_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n xB pB vB cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, xB, pB, vB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hn : 1 ≤ n) (hcw : n ≤ cw)
    (L : SqLay n cw rw xB pB vB cB cb0 dim) (hcb1 : cb0 ≤ cb) (hcb2 : cb + sqRel n ≤ cb0 + rw)
    (X V : Nat) (s : WState) (hs : s.pend = none)
    (hX : ∀ i < n, s.word (xB + i) = X.testBit i) (hP : ∀ j < 2, s.word (pB + j) = false)
    (hV : ∀ i < 2 * n, s.word (vB + i) = V.testBit i)
    (hC : ∀ j < n, s.word (cB + j) = false) (hR : ∀ k < sqRel n, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 7) (.call "iqSquare" args (.gen x)) env W s)
      s (sqRel n)
      (seg vB (2 * n) (sqVal n X V).testBit (seg cb (sqRel n) (relOut tape s.pos) s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqSquare" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 6) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hP hV hC hR
  have vLt := L.vLt
  have xLt := L.xLt
  have xV := L.xV
  have xR := L.xR
  have vR := L.vR
  have hrel : sqRel n = n + relSum (fun i ↦ n - i) (n - 1) := rfl
  have lay := L.start (cb' := cb) hn hcw hcb1 (by omega)
  obtain ⟨V1, hV1⟩ : ∃ V1 : Nat, V1 = subWin 0 (n + 1) (X % 2 ^ n) V := ⟨_, rfl⟩
  obtain ⟨stg, hstg⟩ : ∃ stg : Nat → Word, stg = fun i ↦
      seg vB (2 * n) (sqLoop n X i V1).testBit
        (seg cb (n + relSum (fun i ↦ n - i) i) (relOut tape pos) g) := ⟨_, rfl⟩
  have hstg0 : stg 0 = seg vB (2 * n) V1.testBit (seg cb n (relOut tape pos) g) := by
    rw [hstg]
    rfl
  have conv0 : seg vB (n + 1) (cmplN (n + 1) (X % 2 ^ n + cmplN (n + 1) V)).testBit
      (seg cb (n + 1 - 1) (relOut tape pos) g) = stg 0 := by
    rw [hstg0, hV1, subWin, Nat.shiftRight_zero, Nat.add_sub_cancel]
    conv_lhs => rw [show g = seg vB (2 * n) V.testBit g from (seg_self hV).symm]
    rw [seg_comm (b := cb) (b' := vB) (by omega)]
    exact seg_window (b := vB) (t := 0) (by omega) V _ _
  have hXa : ∀ i < n, g (xB + i) = (X % 2 ^ n).testBit i := fun i hi ↦
    (hX i hi).trans ((slice_bits n X).1 i hi).symm
  have hZa : ∀ j < 1, g (pB + j) = (X % 2 ^ n).testBit (n + j) := fun j hj ↦
    (hP j (by omega)).trans ((slice_bits n X).2 j).symm
  have convF : update (stg (n - 1)) (vB + 2 * n - 1)
      (xor (stg (n - 1) (vB + 2 * n - 1)) (stg (n - 1) (xB + n - 1))) =
      seg vB (2 * n) (sqVal n X V).testBit (seg cb (sqRel n) (relOut tape pos) g) := by
    have hs1 : stg (n - 1) = seg vB (2 * n) (sqLoop n X (n - 1) V1).testBit
        (seg cb (sqRel n) (relOut tape pos) g) := by rw [hstg, hrel]
    rw [hs1, show vB + 2 * n - 1 = vB + (2 * n - 1) by omega, seg_at (by omega),
      show xB + n - 1 = xB + (n - 1) by omega, seg_out (u := xB + (n - 1)) (by omega),
      seg_out (u := xB + (n - 1)) (by omega), hX (n - 1) (by omega), sqVal, ← hV1]
    exact seg_flip (by omega) _ _ _
  rw [exec_seq3]
  refine Rel.cast tape (r := n + 1 - 1 + relSum (fun i ↦ n - i) (n - 1)) ?_ (by omega) rfl
  refine Rel.bind tape (Rel.word tape (xSub_run ae dim tape (d + 2) _ (fun u ↦ u) _ _ _ _ _ _ _
    _ n 1 xB vB cB pB cb ?_ ?_ ?_ ?_ ?_ ?_ (by omega) lay (X % 2 ^ n) V ⟨c, g, none, pos⟩ rfl
    hXa hZa (fun i hi ↦ hV i (by omega)) (fun j hj ↦ hC j (by omega))
    (fun k hk ↦ hR k (by omega))) conv0) ?_
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  · simp [nexpr_eval]
  · intro z
    simp [nexpr_eval, triPad, idxVar]
  · simp [nexpr_eval]
  · intro k hk
    simp [nexpr_eval]
  rw [exec_seq]
  refine Rel.then_word tape (Rel.forRange tape iqGadgets ae dim true (d + 5) _ (fun u ↦ u) _ _ _
    _ (n - 1) 0 rfl ?_ (fun i ↦ n - i) stg (pos + 2 * n) (fun k hk s' hs' hw' hp' ↦ ?_) _ rfl
    rfl ?_) ?_
  · simp [nexpr_eval]
  · have hk2 : k + 2 ≤ n := by omega
    have hmono := relSum_mono (fun i ↦ n - i) (show k + 1 ≤ n - 1 by omega)
    have hsucc : relSum (fun i ↦ n - i) (k + 1) = relSum (fun i ↦ n - i) k + (n - k) := rfl
    have hslot := relSum_sq n k (by omega)
    have hstgk : stg (k + 1) = seg vB (2 * n)
        (subWin (2 * k + 1) (n + 1 - k) (sqAdd n k X) (sqExt n k (sqLoop n X k V1))).testBit
        (seg cb (n + relSum (fun i ↦ n - i) k + (n - k)) (relOut tape pos) g) := by
      rw [hstg]
      show seg vB (2 * n) (sqLoop n X (k + 1) V1).testBit
        (seg cb (n + relSum (fun i ↦ n - i) (k + 1)) (relOut tape pos) g) = _
      rw [hsucc, ← Nat.add_assoc]
      rfl
    refine Rel.cast tape (squareBody_run ae dim tape d _ (fun u ↦ u) _ _ _ _ n k xB pB vB cB cb
      cw rw cb0 (n + relSum (fun i ↦ n - i) k) ?_ ?_ ?_ ?_ hk2 hcw L hcb1 (by omega) X
      (sqLoop n X k V1) pos g hX hP hC (fun j hj ↦ ?_) s' hs' (by rw [hw', hstg])
      (by rw [hp', chainPos_eq]; omega)) rfl hstgk.symm
    · simp [nexpr_eval]
    · simp [nexpr_eval]
    · simp [nexpr_eval]
      omega
    · exact fun u ↦ idxVar_eval ae u _
    · rw [Nat.add_assoc]
      exact hR _ (by omega)
  · show pos + 2 * (n + 1 - 1) = pos + 2 * n
    omega
  · exact (cx_run ae dim tape (d + 5) _ (fun u ↦ u) _ _ (xB + n - 1) (vB + 2 * n - 1) (by
      simp [nexpr_eval]) (by simp [nexpr_eval]) (by omega) (by omega) (by omega) ⟨_, _, none, _⟩
      rfl).trans (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, _, none, _⟩ G)) convF)

set_option maxHeartbeats 8000000 in
/-- **`iqSquareInv(n, xB, pB, vB, cB, cb)` on words**, called on the caller's wires, `n ≥ 2`:
the squarer's steps in reverse, each adding its addend back.  The square register `V` becomes
`sqInvVal n X V`, and the `sqRel n` records hold the outcomes in order. -/
theorem squareInv_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n xB pB vB cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, xB, pB, vB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hn : 2 ≤ n) (hcw : n ≤ cw)
    (L : SqLay n cw rw xB pB vB cB cb0 dim) (hcb1 : cb0 ≤ cb) (hcb2 : cb + sqRel n ≤ cb0 + rw)
    (X V : Nat) (s : WState) (hs : s.pend = none)
    (hX : ∀ i < n, s.word (xB + i) = X.testBit i) (hP : ∀ j < 2, s.word (pB + j) = false)
    (hV : ∀ i < 2 * n, s.word (vB + i) = V.testBit i)
    (hC : ∀ j < n, s.word (cB + j) = false) (hR : ∀ k < sqRel n, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 7) (.call "iqSquareInv" args (.gen x)) env W
        s) s (sqRel n)
      (seg vB (2 * n) (sqInvVal n X V).testBit
        (seg cb (sqRel n) (relOut tape s.pos) s.word)) := by
  obtain ⟨g0, hg0⟩ : ∃ g0, GadgetEnv.find iqGadgets "iqSquareInv" = some g0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 6) env W s hg0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hg0
  simp at hg0
  subst hg0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hX hP hV hC hR
  have vLt := L.vLt
  have xLt := L.xLt
  have xV := L.xV
  have xR := L.xR
  have vR := L.vR
  have hinvtot := sqRel_inv (n := n) (by omega)
  have hshN := relSum_inv_shift (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega] at hshN
  obtain ⟨V0, hV0⟩ : ∃ V0 : Nat, V0 = flipIf (X.testBit (n - 1)) (2 * n - 1) V := ⟨_, rfl⟩
  obtain ⟨stg, hstg⟩ : ∃ stg : Nat → Word, stg = fun j ↦
      seg vB (2 * n) (sqInvLoop n X j V0).testBit
        (seg cb (relSum (fun k ↦ k + 2) j) (relOut tape pos) g) := ⟨_, rfl⟩
  have hstg0 : stg 0 = seg vB (2 * n) V0.testBit (seg cb 0 (relOut tape pos) g) := by
    rw [hstg]
    rfl
  have conv0 : update g (vB + 2 * n - 1) (xor (g (vB + 2 * n - 1)) (g (xB + n - 1))) =
      stg 0 := by
    have hv : g (vB + 2 * n - 1) = V.testBit (2 * n - 1) := by
      rw [show vB + 2 * n - 1 = vB + (2 * n - 1) by omega]
      exact hV _ (by omega)
    have hx : g (xB + n - 1) = X.testBit (n - 1) := by
      rw [show xB + n - 1 = xB + (n - 1) by omega]
      exact hX _ (by omega)
    rw [hstg0, seg_zero, hv, hx, hV0, show vB + 2 * n - 1 = vB + (2 * n - 1) by omega]
    conv_lhs => rw [show g = seg vB (2 * n) V.testBit g from (seg_self hV).symm]
    exact seg_flip (by omega) V _ _
  have e2 : n - (n - 2) = 2 := by omega
  have hstg1 : stg 1 = seg vB (2 * n)
      (sqExt n (n - 2) (addWin (2 * (n - 2) + 1) (n + 1 - (n - 2)) (sqAdd n (n - 2) X)
        V0)).testBit (seg cb (0 + (n - (n - 2))) (relOut tape pos) g) := by
    rw [hstg, e2]
    rfl
  have hstgN : stg (n - 2 + 1) = seg vB (2 * n) (sqInvLoop n X (n - 1) V0).testBit
      (seg cb (relSum (fun k ↦ k + 2) (n - 1)) (relOut tape pos) g) := by
    rw [show n - 2 + 1 = n - 1 by omega, hstg]
  have hXa : ∀ i < n, g (xB + i) = (X % 2 ^ n).testBit i := fun i hi ↦
    (hX i hi).trans ((slice_bits n X).1 i hi).symm
  have hZa : ∀ j < 1, g (pB + j) = (X % 2 ^ n).testBit (n + j) := fun j hj ↦
    (hP j (by omega)).trans ((slice_bits n X).2 j).symm
  have hX3 : ∀ i < n, stg (n - 2 + 1) (xB + i) = (X % 2 ^ n).testBit i := fun i hi ↦ by
    rw [hstgN, seg_out (by omega), seg_out (by omega)]
    exact hXa i hi
  have hZ3 : ∀ j < 1, stg (n - 2 + 1) (pB + j) = (X % 2 ^ n).testBit (n + j) := fun j hj ↦ by
    have := L.pV
    have := L.pR
    rw [hstgN, seg_out (by omega), seg_out (by omega)]
    exact hZa j hj
  have hY3 : ∀ i < n + 1, stg (n - 2 + 1) (vB + i) = (sqInvLoop n X (n - 1) V0).testBit i :=
    fun i hi ↦ by rw [hstgN, seg_at (by omega)]
  have hC3 : ∀ j < n + 1 - 1, stg (n - 2 + 1) (cB + j) = false := fun j hj ↦ by
    have := L.vC
    have := L.cR
    rw [hstgN, seg_out (by omega), seg_out (by omega)]
    exact hC j (by omega)
  have hR3 : ∀ k < n + 1 - 1,
      stg (n - 2 + 1) (cb + relSum (fun k ↦ k + 2) (n - 1) + k) = false := fun k hk ↦ by
    rw [hstgN, seg_out (by omega), seg_out (by omega), Nat.add_assoc]
    exact hR _ (by omega)
  have convF : seg vB (n + 1) (X % 2 ^ n + sqInvLoop n X (n - 1) V0).testBit
      (seg (cb + relSum (fun k ↦ k + 2) (n - 1)) (n + 1 - 1)
        (relOut tape (pos + 2 * 2 + 2 * relSum (fun k ↦ k + 3) (n - 2))) (stg (n - 2 + 1))) =
      seg vB (2 * n) (sqInvVal n X V).testBit (seg cb (sqRel n) (relOut tape pos) g) := by
    rw [hstgN, show pos + 2 * 2 + 2 * relSum (fun k ↦ k + 3) (n - 2) =
        pos + 2 * relSum (fun k ↦ k + 2) (n - 1) by omega, Nat.add_sub_cancel,
      seg_comm (b := cb + relSum (fun k ↦ k + 2) (n - 1)) (b' := vB) (by omega),
      seg_relOut_append, hinvtot, sqInvVal, ← hV0, addWin, Nat.shiftRight_zero]
    exact seg_window (b := vB) (t := 0) (by omega) _ _ _
  rw [exec_seq]
  refine Rel.after_word tape ((cx_run ae dim tape (d + 5) _ (fun u ↦ u) _ _ (xB + n - 1)
    (vB + 2 * n - 1) ?_ ?_ (by omega) (by omega) (by omega) ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv0)) ?_
  · simp [nexpr_eval]
  · simp [nexpr_eval]
  rw [exec_seq2]
  refine Rel.cast tape (r := 2 + (relSum (fun k ↦ k + 3) (n - 2) + (n + 1 - 1))) ?_ (by omega)
    rfl
  refine Rel.bind tape (Rel.cast tape (squareInvBody_run ae dim tape d _ (fun u ↦ u) _ _ _ _ n
    (n - 2) xB pB vB cB cb cw rw cb0 0 ?_ ?_ ?_ ?_ (by omega) hcw L hcb1 (by omega) X V0 pos g
    hX hP hC (fun j hj ↦ ?_) ⟨c, stg 0, none, pos⟩ rfl hstg0 rfl) e2 hstg1.symm) ?_
  · simp [nexpr_eval]
  · exact fun u ↦ idxVar_eval ae u _
  · simp [nexpr_eval]
    omega
  · simp [nexpr_eval]
    omega
  · exact hR _ (by omega)
  rw [exec_seq]
  refine Rel.bind tape (Rel.forRange tape iqGadgets ae dim true (d + 5) _ (fun u ↦ u) _ _ _ _
    (n - 2) 1 rfl ?_ (fun k ↦ k + 3) (fun k ↦ stg (k + 1)) (pos + 2 * 2)
    (fun k hk s' hs' hw' hp' ↦ ?_) _ rfl rfl rfl) ?_
  · simp [nexpr_eval]
    omega
  · have hi : n - 3 - k + 2 ≤ n := by omega
    have hcnt : n - (n - 3 - k) = k + 3 := by omega
    have ei : n - 2 - (k + 1) = n - 3 - k := by omega
    have hsh0 := relSum_inv_shift k
    have hsucc : relSum (fun j ↦ j + 2) (k + 2) =
        relSum (fun j ↦ j + 2) (k + 1) + (k + 1 + 2) := rfl
    have hmono := relSum_mono (fun j ↦ j + 2) (show k + 2 ≤ n - 1 by omega)
    have hslot := relSum_inv (k + 1)
    have hstgk : stg (k + 1 + 1) = seg vB (2 * n)
        (sqExt n (n - 3 - k) (addWin (2 * (n - 3 - k) + 1) (n + 1 - (n - 3 - k))
          (sqAdd n (n - 3 - k) X) (sqInvLoop n X (k + 1) V0))).testBit
        (seg cb (relSum (fun j ↦ j + 2) (k + 1) + (n - (n - 3 - k))) (relOut tape pos) g) := by
      rw [hstg, hcnt, ← ei]
      rfl
    refine Rel.cast tape (squareInvBody_run ae dim tape d _ (fun u ↦ u) _ _ _ _ n (n - 3 - k) xB
      pB vB cB cb cw rw cb0 (relSum (fun j ↦ j + 2) (k + 1)) ?_ ?_ ?_ ?_ hi hcw L hcb1 (by omega)
      X (sqInvLoop n X (k + 1) V0) pos g hX hP hC (fun j hj ↦ ?_) s' hs' (by rw [hw', hstg])
      (by rw [hp', chainPos_eq]; omega)) hcnt hstgk.symm
    · simp [nexpr_eval]
      exact ⟨by omega, by rw [hslot, Nat.add_comm 1 k]⟩
    · exact fun u ↦ idxVar_eval ae u _
    · simp [nexpr_eval]
      omega
    · simp [nexpr_eval]
      omega
    · rw [Nat.add_assoc]
      exact hR _ (by omega)
  refine Rel.word tape (padAddA_run ae dim tape (d + 2) _ (fun u ↦ u) _ _ n 1 xB vB cB pB
    (cb + relSum (fun k ↦ k + 2) (n - 1)) ?_ ?_ (by omega)
    (L.start (by omega) hcw (by omega) (by omega)) (X % 2 ^ n) (sqInvLoop n X (n - 1) V0)
    ⟨_, _, none, _⟩ rfl hX3 hZ3 hY3 hC3 hR3) convF
  · simp [nexpr_eval]
    rw [relSum_inv, show n - 1 + 3 = n + 2 by omega]
  · intro z
    simp [nexpr_eval, triPad, idxVar]

#verify_clean fan_run
#verify_clean xSub_run
#verify_clean squareStep_run
#verify_clean squareUnstep_run
#verify_clean squareBody_run
#verify_clean squareInvBody_run
#verify_clean square_run
#verify_clean squareInv_run
#verify_clean sqInv_sq
#verify_clean sqRel_eq
#verify_clean sqRel_inv

end FormalRV.Audit.IonQ.Compilation.Run
