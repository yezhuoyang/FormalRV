import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ZeroPSwap

/-!
# The addition of the modular division, and what its steps share, on words

The in-place division and multiplication replay the recorded binary GCD on two registers modulo
`2^n − K`: the operand `A` on `n` wires and the accumulator `B` on `n + 1` wires, under the two
flag wires of a recorded step (`DLay`).

* `gcdDivAdd_shaped`: `iqGcdDivAdd`, the accumulator plus the operand or, between two
  complements under the first flag, minus it (the wrap addition of `ModAdd`), then halved
  (`HalveMod`): the value `divAddVal`, the description `divAddDesc`.
* `cswapLow_after`: `iqCswap` on the operand and the accumulator's `n` low wires after a shaped
  run (`cswapA`, `cswapB`).
* `cxxLow_run`: the loop of `CX` from the first flag and `X` on the accumulator's low wires, a
  complement unless the flag is set.
* `fixLow`: the accumulator after the swap of zero and the modulus, when a step asks for it.

The steps are in `GcdDivStep` and `GcdMulStep`.  A run has no sign under the hypothesis that its
wrap addition leaves none (`wrapOk`).  The values are closed forms of the registers' numbers;
that they are a step of the division of residues is not proved here.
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

/-- An expression of the program evaluated: by `simp`, with `omega` for what is left. -/
local macro "ev" : tactic =>
  `(tactic| first | (simp [nexpr_eval]; done) | (simp [nexpr_eval]; omega))

/-! ## The registers and the values -/

/-- **The registers of a step of the modular division**: the operand on `n` wires from `aB`,
the accumulator on `n + 1` wires from `bB`, `n` carry wires from `cB`, the flag wire `zA` and
`rw` records, on the device and pairwise apart. -/
structure DLay (n rw aB bB cB zA cb dim : Nat) : Prop where
  aLt : aB + n ≤ dim
  bLt : bB + (n + 1) ≤ dim
  cLt : cB + n ≤ dim
  zLt : zA < dim
  rLt : cb + rw ≤ dim
  ab : Disj aB n bB (n + 1)
  ac : Disj aB n cB n
  ar : Disj aB n cb rw
  bc : Disj bB (n + 1) cB n
  br : Disj bB (n + 1) cb rw
  cr : Disj cB n cb rw
  za : zA < aB ∨ aB + n ≤ zA
  zb : zA < bB ∨ bB + (n + 1) ≤ zA
  zc : zA < cB ∨ cB + n ≤ zA
  zr : zA < cb ∨ cb + rw ≤ zA

/-- A register with its `n` low bits complemented when the flag is set. -/
def xorLow (c : Bool) (n V : Nat) : Nat := setRegN V 0 n (xorAll c n V)

/-- A register with the operand added into its `n` low bits by the wrap addition. -/
def addLow (n kap K A V : Nat) : Nat := setRegN V 0 n (wrapVal n kap 0 K A V)

/-- **The accumulator of `n + 1` wires after `iqGcdDivAdd`.** -/
def divAddVal (n kap K : Nat) (z : Bool) (A B : Nat) : Nat :=
  halveVal n kap K (xorLow z n (addLow n kap K A (xorLow z n B)))

/-- The description of `iqGcdDivAdd`: the wrap addition, then the halving's releases. -/
def divAddDesc (n kap del : Nat) : Nat → Nat → Desc :=
  Desc.then (wrapDesc tape n kap del) (relDesc tape (kap - 1))

theorem divAddDesc_fits (n kap del : Nat) : Desc.Fits (divAddDesc tape n kap del) :=
  (wrapDesc_fits tape n kap del).then (relDesc_fits tape (kap - 1))

/-- A loop of `CX` from a flag onto the `n` low wires of a register that holds a number. -/
theorem cxLow_conv {b n : Nat} (g : Word) (V : Nat) (c : Bool)
    (hV : ∀ i < n + 1, g (b + i) = V.testBit i) :
    wr (fun k ↦ b + k) (fun k ↦ xor (g (b + k)) c) n g =
      seg b (n + 1) (xorLow c n V).testBit g := by
  have h := seg_window_self (b := b) (n := n + 1) (t := 0) (k := n) (by omega) g V
    (xorAll c n V) hV
  rw [Nat.add_zero] at h
  rw [wr_seg]
  exact (seg_congr fun i hi ↦ by rw [hV i (by omega), testBit_xorAll c hi]).trans h

/-! ## The addition and the halving -/

set_option maxHeartbeats 4000000 in
/-- **`iqGcdDivAdd(n, kap, del, K, aB, bB, cB, zA, cb)` on words**, called on the caller's
wires.  From the operand `A`, the accumulator `B` on `n + 1` wires, and the carries and the
records clear, the accumulator becomes `divAddVal n kap K z A B`, `z` the flag wire; the
records hold the outcomes of the wrap addition and of the halving.  A run with the description
`divAddDesc` and no sign when the wrap addition leaves none. -/
theorem gcdDivAdd_shaped (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n kap del K aB bB cB zA cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, kap, del, K, aB, bB, cB, zA, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (L : DLay n rw aB bB cB zA cb0 dim) (hcb1 : cb0 ≤ cb)
    (hcb2 : cb + (n + 2 * kap + del - 2) ≤ cb0 + rw) (A B : Nat) (s : WState)
    (hs : s.pend = none) (hA : ∀ i < n, s.word (aB + i) = A.testBit i)
    (hB : ∀ i < n + 1, s.word (bB + i) = B.testBit i) (hC : ∀ j < n, s.word (cB + j) = false)
    (hR : ∀ k < n + 2 * kap + del - 2, s.word (cb + k) = false)
    (hok : wrapOk n kap del 0 K A (xorLow (s.word zA) n B)) :
    Shaped (exec iqGadgets ae dim true tape (dp + 8) (.call "iqGcdDivAdd" args (.gen x)) env W
        s) s (divAddDesc tape n kap del s.pos cb)
      (seg bB (n + 1) (divAddVal n kap K (s.word zA) A B).testBit
        ((divAddDesc tape n kap del s.pos cb).F s.word)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqGcdDivAdd" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 7) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hA hB hC hR hok
  -- the layout's facts are named where they are used: `omega` splits every disjunction it sees
  have lbLt := L.bLt
  have lcLt := L.cLt
  have lrLt := L.rLt
  have lay1 : ModLay n (n + kap + del - 1) aB bB cB cb dim :=
    { aLt := L.aLt
      bLt := by omega
      cLt := L.cLt
      rLt := by omega
      ab := by have := L.ab; omega
      ac := L.ac
      ar := by have := L.ar; omega
      bc := by have := L.bc; omega
      br := by have := L.br; omega
      cr := by have := L.cr; omega }
  have layH : HLay n kap rw bB cB cb0 dim :=
    { bLt := L.bLt
      cLt := by omega
      rLt := L.rLt
      bC := by have := L.bc; omega
      bR := L.br
      cR := by have := L.cr; omega }
  -- the values
  obtain ⟨z, hzv⟩ : ∃ z : Bool, z = g zA := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : Nat, B1 = xorLow z n B := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2 : Nat, B2 = addLow n kap K A B1 := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B3 : Nat, B3 = xorLow z n B2 := ⟨_, rfl⟩
  have hok1 : wrapOk n kap del 0 K A B1 := by
    rw [hB1, hzv]
    exact hok
  -- the words
  obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg bB (n + 1) B1.testBit g := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R1 : Word,
      R1 = seg cb (n + kap + del - 1) (wrapRec n kap (fun j ↦ tape (pos + j))) g := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : Word, g2 = seg bB (n + 1) B2.testBit R1 := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3 : Word, g3 = seg bB (n + 1) B3.testBit R1 := ⟨_, rfl⟩
  have conv1 : wr (fun k ↦ bB + k) (fun k ↦ xor (g (bB + k)) (g zA)) n g = g1 := by
    rw [hg1, hB1, hzv]
    exact cxLow_conv g B (g zA) hB
  have r1a : ∀ i < n, g1 (aB + i) = A.testBit i := fun i hi ↦ by
    have := L.ab
    seg_read [hg1]
    exact hA i hi
  have r1b : ∀ i < n + 1, g1 (bB + i) = B1.testBit i := fun i hi ↦ by seg_read [hg1]
  have r1c : ∀ j < n, g1 (cB + j) = false := fun j hj ↦ by
    have := L.bc
    seg_read [hg1]
    exact hC j hj
  have r1r : ∀ k < n + kap + del - 1, g1 (cb + k) = false := fun k hk ↦ by
    have := L.br
    seg_read [hg1]
    exact hR k (by omega)
  have conv2 : seg cb (n + kap + del - 1) (wrapRec n kap (fun j ↦ tape (pos + j)))
      (seg bB n (wrapVal n kap 0 K A B1).testBit g1) = g2 := by
    have h := seg_window_self (b := bB) (n := n + 1) (t := 0) (k := n) (by omega) g1 B1
      (wrapVal n kap 0 K A B1) r1b
    rw [Nat.add_zero] at h
    rw [h, hg1, seg_idem, seg_comm (by have := L.br; omega), hg2, hR1, hB2]
    rfl
  have r2b : ∀ i < n + 1, g2 (bB + i) = B2.testBit i := fun i hi ↦ by seg_read [hg2]
  have r2z : g2 zA = z := by
    have := L.zb
    have := L.zr
    seg_read [hg2, hR1]
    exact hzv.symm
  have conv3 : wr (fun k ↦ bB + k) (fun k ↦ xor (g2 (bB + k)) (g2 zA)) n g2 = g3 := by
    rw [r2z, cxLow_conv g2 B2 z r2b, hg2, seg_idem, hg3, hB3]
  have r3b : ∀ i < n + 1, g3 (bB + i) = B3.testBit i := fun i hi ↦ by seg_read [hg3]
  have r3c : ∀ j < 2 * kap, g3 (cB + j) = false := fun j hj ↦ by
    have := L.bc
    have := L.cr
    seg_read [hg3, hR1]
    exact hC j (by omega)
  have r3r : ∀ k < kap - 1, g3 (cb + (n + kap + del - 1) + k) = false := fun k hk ↦ by
    have := L.br
    seg_read [hg3, hR1]
    rw [Nat.add_assoc]
    exact hR _ (by omega)
  have conv4 : seg bB (n + 1) (halveVal n kap K B3).testBit
      (seg (cb + (n + kap + del - 1)) (kap - 1)
        (relOut tape (pos + (2 * (n + kap + del) - 1))) g3) =
      seg bB (n + 1) (halveVal n kap K B3).testBit
        (seg (cb + (n + kap + del - 1)) (kap - 1)
          (relOut tape (pos + (2 * (n + kap + del) - 1))) R1) := by
    rw [hg3, seg_comm (b := cb + (n + kap + del - 1)) (n := kap - 1) (b' := bB) (n' := n + 1)
      (by have := L.br; omega), seg_idem]
  -- the run
  refine Shaped.word (f := seg bB (n + 1) (halveVal n kap K B3).testBit
    (seg (cb + (n + kap + del - 1)) (kap - 1)
      (relOut tape (pos + (2 * (n + kap + del) - 1))) R1)) ?_ (by
        rw [hR1, hB3, hB2, hB1, hzv]
        rfl)
  show Shaped _ _ (Desc.then (wrapDesc tape n kap del) (relDesc tape (kap - 1)) pos cb) _
  rw [exec_seq]
  refine Shaped.after_word ((cxLoop_run ae dim tape (dp + 6) _ (fun u ↦ u) _ _ _ _ n ?_ zA ?_
    (fun k ↦ bB + k) ?_ (fun i j _ _ e ↦ Nat.add_left_cancel e)
    (fun k hk ↦ by show bB + k < dim; omega) L.zLt
    (fun k hk ↦ by have := L.zb; show bB + k ≠ zA; omega)
    ⟨c, g, none, pos⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨c, g, none, pos⟩ G)) conv1)) ?_
  · ev
  · intro k hk
    ev
  · intro k hk
    ev
  rw [exec_seq]
  refine Shaped.bind (A := wrapDesc tape n kap del) (B := relDesc tape (kap - 1)) (cb := cb)
    ((Shaped.of_is (modAddAt_run ae dim tape dp _ (fun u ↦ u) _ _ n kap del K cb aB bB cB ?_ ?_
      hkap hk hdel hdw lay1 A B1 ⟨c, g1, none, pos⟩ rfl r1a (fun i hi ↦ r1b i (by omega)) r1c
      r1r) (wrapDesc tape n kap del pos cb) Iff.rfl (by rw [sgn_wrapOk hok1, mul_one]; rfl)
      rfl).word conv2) ?_
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.after_word ((cxLoop_run ae dim tape (dp + 6) _ (fun u ↦ u) _ _ _ _ n ?_ zA ?_
    (fun k ↦ bB + k) ?_ (fun i j _ _ e ↦ Nat.add_left_cancel e)
    (fun k hk ↦ by show bB + k < dim; omega) L.zLt
    (fun k hk ↦ by have := L.zb; show bB + k ≠ zA; omega)
    ⟨_, g2, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, g2, none, _⟩ G)) conv3)) ?_
  · ev
  · intro k hk
    ev
  · intro k hk
    ev
  refine (Rel.shaped tape (halveMod_run ae dim tape (dp + 2) _ (fun u ↦ u) _ _ n kap K bB cB
    (cb + (n + kap + del - 1)) rw cb0 ?_ ?_ hkap (by omega) layH (by omega) (by omega) B3
    ⟨_, g3, none, _⟩ rfl r3b r3c r3r)).word conv4
  · ev
  · exact fun u ↦ idxVar_eval ae u _

/-! ## The swap under the second flag, and the complement under the first -/

/-- The operand after the swap under a flag. -/
def cswapA (c : Bool) (A B : Nat) : Nat := if c = true then B else A

/-- The accumulator of `n + 1` wires after the swap of its `n` low bits under a flag. -/
def cswapB (n : Nat) (c : Bool) (A B : Nat) : Nat := setRegN B 0 n (if c = true then A else B)

/-- The swap of an operand of `n` wires and the `n` low wires of an accumulator, as values. -/
theorem cswapW_low (c : Bool) {aB bB n : Nat} (g : Word) (A B : Nat)
    (hA : ∀ i < n, g (aB + i) = A.testBit i) (hB : ∀ i < n + 1, g (bB + i) = B.testBit i)
    (dab : Disj aB n bB (n + 1)) :
    cswapW c aB bB n g =
      seg bB (n + 1) (cswapB n c A B).testBit (seg aB n (cswapA c A B).testBit g) := by
  rw [cswapW_val c g A B hA (fun i hi ↦ hB i (by omega))]
  have h := seg_window_self (b := bB) (n := n + 1) (t := 0) (k := n) (by omega)
    (seg aB n (if c = true then B else A).testBit g) B (if c = true then A else B)
    (fun i hi ↦ by
      rw [seg_out (by omega)]
      exact hB i hi)
  rw [Nat.add_zero] at h
  exact h

/-- The swap after a run that wrote the accumulator over a change of records. -/
theorem cswap_conv {aB bB n cb rw zM : Nat} {F : Word → Word} (hF : RecT cb rw F) (g : Word)
    (A B : Nat) (dab : Disj aB n bB (n + 1)) (dar : Disj aB n cb rw)
    (hma : zM < aB ∨ aB + n ≤ zM) (hmb : zM < bB ∨ bB + (n + 1) ≤ zM)
    (hmr : zM < cb ∨ cb + rw ≤ zM) (hA : ∀ i < n, g (aB + i) = A.testBit i) :
    cswapW (seg bB (n + 1) B.testBit (F g) zM) aB bB n (seg bB (n + 1) B.testBit (F g)) =
      seg bB (n + 1) (cswapB n (g zM) A B).testBit
        (seg aB n (cswapA (g zM) A B).testBit (F g)) := by
  have hz : seg bB (n + 1) B.testBit (F g) zM = g zM := by
    rw [seg_out (by omega), hF.off g zM (by omega)]
  rw [hz, cswapW_low (g zM) _ A B (fun i hi ↦ by
      rw [seg_out (by omega), hF.off g _ (by omega)]
      exact hA i hi) (fun i hi ↦ seg_at hi) dab,
    seg_comm (b := aB) (n := n) (b' := bB) (n' := n + 1) (by omega), seg_idem]

/-- **`iqCswap` after a shaped run** that wrote the accumulator over its change of records:
the operand and the accumulator's `n` low wires are swapped under the flag wire `zM`. -/
theorem cswapLow_after (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n zM aB bB cb0 rw : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [n, zM, aB, bB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (aLt : aB + n ≤ dim)
    (bLt : bB + (n + 1) ≤ dim) (hm : zM < dim) (dab : Disj aB n bB (n + 1))
    (dar : Disj aB n cb0 rw) (hma : zM < aB ∨ aB + n ≤ zM)
    (hmb : zM < bB ∨ bB + (n + 1) ≤ zM) (hmr : zM < cb0 ∨ cb0 + rw ≤ zM) {run : WRun}
    {s : WState} {D : Desc} (hF : RecT cb0 rw D.F) (A B : Nat)
    (hA : ∀ i < n, s.word (aB + i) = A.testBit i)
    (h : Shaped run s D (seg bB (n + 1) B.testBit (D.F s.word))) :
    Shaped (run.bind (exec iqGadgets ae dim true tape (d + 2) (.call "iqCswap" args (.gen x))
        env W)) s D
      (seg bB (n + 1) (cswapB n (s.word zM) A B).testBit
        (seg aB n (cswapA (s.word zM) A B).testBit (D.F s.word))) :=
  Shaped.then_word h ((cswap_run ae dim tape d env W args x n zM aB bB hargs hW aLt (by omega) hm
    (by omega) hma (by omega) ⟨_, _, none, _⟩ rfl).trans
    (congrArg (fun G ↦ WRun.st (WState.setWord ⟨_, _, none, _⟩ G))
      (cswap_conv hF s.word A B dab dar hma hmb hmr hA)))

/-- A loop of `CX` from a flag and `X` on the `n` low wires of a register that holds a number:
the complement unless the flag is set. -/
theorem cxxLow_conv {b n : Nat} (g : Word) (V : Nat) (c : Bool)
    (hV : ∀ i < n + 1, g (b + i) = V.testBit i) :
    wr (fun k ↦ b + k) (fun k ↦ !xor (g (b + k)) c) n g =
      seg b (n + 1) (xorLow (!c) n V).testBit g := by
  have h := seg_window_self (b := b) (n := n + 1) (t := 0) (k := n) (by omega) g V
    (xorAll (!c) n V) hV
  rw [Nat.add_zero] at h
  rw [wr_seg]
  exact (seg_congr fun i hi ↦ by
    rw [hV i (by omega), testBit_xorAll (!c) hi]
    cases V.testBit i <;> cases c <;> rfl).trans h

/-- The loop `for 0 ≤ i < n: CX(zA, bB + i); X(bB + i)` on an accumulator that holds a number. -/
theorem cxxLow_run (d : Nat) (env : VarEnv) (v : String) (top a q q' : GExpr) (n zA bB : Nat)
    (hn : top.eval env ae = n) (ha : ∀ k < n, a.eval ((v, 0 + k) :: env) ae = zA)
    (hq : ∀ k < n, q.eval ((v, 0 + k) :: env) ae = bB + k)
    (hq' : ∀ k < n, q'.eval ((v, 0 + k) :: env) ae = bB + k) (bLt : bB + (n + 1) ≤ dim)
    (zLt : zA < dim) (zb : zA < bB ∨ bB + (n + 1) ≤ zA) (V : Nat) (s : WState)
    (hs : s.pend = none) (hV : ∀ i < n + 1, s.word (bB + i) = V.testBit i) :
    exec iqGadgets ae dim true tape (d + 1)
        (.forRange v (.lit 0) top (.seq (.CX a q) (.X q'))) env (fun u ↦ u) s =
      .st (s.setWord (seg bB (n + 1) (xorLow (!s.word zA) n V).testBit s.word)) :=
  (cxxLoop_run ae dim tape d env (fun u ↦ u) v top a q q' n hn zA ha (fun k ↦ bB + k) hq hq'
    (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show bB + k < dim; omega) zLt
    (fun k hk ↦ by show bB + k ≠ zA; omega) s hs).trans
    (congrArg (fun G ↦ WRun.st (s.setWord G)) (cxxLow_conv s.word V (s.word zA) hV))

/-! ## The swap of zero and the modulus -/

/-- The accumulator with zero and the modulus swapped in its `n` low bits (`zswapVal`) when the
step asks for it. -/
def fixLow (n tau fix K : Nat) (z : Bool) (V : Nat) : Nat :=
  if fix = 0 then V else setRegN V 0 n (zswapVal n tau K z V)

#verify_clean cxLow_conv
#verify_clean gcdDivAdd_shaped
#verify_clean cswapLow_after
#verify_clean cxxLow_run

end FormalRV.Audit.IonQ.Compilation.Run
