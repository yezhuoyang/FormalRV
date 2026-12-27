import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdDivAdd

/-!
# The step of the modular division, on words

`gcdDivStep_shaped`: `iqGcdDivStep`, the swap of zero and the modulus (`ZeroPSwap`) when the
step asks for it, `iqGcdDivAdd`, and the operand and the accumulator's low wires swapped under
the second flag.  A run with the description `divStepDesc` and no sign, under the hypothesis
that its wrap addition leaves none (`wrapOk`) and, for the swap of zero and the modulus, that
the top bits of `2^n − K` equal its low bit.  The values are closed forms of the registers'
numbers; that they are a step of the division of residues is not proved here.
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

/-! ## The step of the division -/

/-- The description of `iqGcdDivStep`: the releases of the swap of zero and the modulus when
the step asks for it, then `iqGcdDivAdd`. -/
def divStepDesc (n kap del tau fix : Nat) : Nat → Nat → Desc :=
  if fix = 0 then divAddDesc tape n kap del
  else Desc.then (relDesc tape tau) (divAddDesc tape n kap del)

theorem divStepDesc_fits (n kap del tau fix : Nat) :
    Desc.Fits (divStepDesc tape n kap del tau fix) := by
  unfold divStepDesc
  split_ifs
  · exact divAddDesc_fits tape n kap del
  · exact (relDesc_fits tape tau).then (divAddDesc_fits tape n kap del)

set_option maxHeartbeats 4000000 in
/-- **`iqGcdDivStep(n, kap, del, tau, fix, K, aB, bB, cB, zA, zM, cb)` on words**, called on the
caller's wires.  With `z` and `m` the flag wires `zA` and `zM`: the accumulator `B` has zero and
the modulus swapped under `z` when `fix ≠ 0` (`fixLow`), becomes `divAddVal`, and its `n` low
wires and the operand are swapped under `m`.  A run with the description `divStepDesc` and no
sign when the wrap addition leaves none; the swap of zero and the modulus asks that the top
`tau` bits of `2^n − K` equal its low bit. -/
theorem gcdDivStep_shaped (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n kap del tau fix K aB bB cB zA zM cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, tau, fix, K, aB, bB, cB, zA, zM, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n)
    (L : DLay n rw aB bB cB zA cb0 dim) (hcb1 : cb0 ≤ cb)
    (hcb2 : cb + (n + 2 * kap + del + tau - 2) ≤ cb0 + rw) (hm : zM < dim)
    (hma : zM < aB ∨ aB + n ≤ zM) (hmb : zM < bB ∨ bB + (n + 1) ≤ zM)
    (hmr : zM < cb0 ∨ cb0 + rw ≤ zM)
    (hP : fix ≠ 0 →
      ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0)
    (A B : Nat) (s : WState) (hs : s.pend = none) (hA : ∀ i < n, s.word (aB + i) = A.testBit i)
    (hB : ∀ i < n + 1, s.word (bB + i) = B.testBit i) (hC : ∀ j < n, s.word (cB + j) = false)
    (hR : ∀ k < n + 2 * kap + del + tau - 2, s.word (cb + k) = false)
    (hok : wrapOk n kap del 0 K A
      (xorLow (s.word zA) n (fixLow n tau fix K (s.word zA) B))) :
    Shaped (exec iqGadgets ae dim true tape (dp + 9) (.call "iqGcdDivStep" args (.gen x)) env W
        s) s (divStepDesc tape n kap del tau fix s.pos cb)
      (seg bB (n + 1) (cswapB n (s.word zM) A
          (divAddVal n kap K (s.word zA) A (fixLow n tau fix K (s.word zA) B))).testBit
        (seg aB n (cswapA (s.word zM) A
            (divAddVal n kap K (s.word zA) A (fixLow n tau fix K (s.word zA) B))).testBit
          ((divStepDesc tape n kap del tau fix s.pos cb).F s.word))) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqGcdDivStep" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 8) env W s hd0 (by decide) args x (Or.inl rfl),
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
  obtain ⟨z, hzv⟩ : ∃ z : Bool, z = g zA := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0 : Nat, B0 = fixLow n tau fix K z B := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : Nat, B1 = divAddVal n kap K z A B0 := ⟨_, rfl⟩
  have hok0 : wrapOk n kap del 0 K A (xorLow z n B0) := by
    rw [hB0, hzv]
    exact hok
  refine Shaped.word (f := seg bB (n + 1) (cswapB n (g zM) A B1).testBit
    (seg aB n (cswapA (g zM) A B1).testBit
      ((divStepDesc tape n kap del tau fix pos cb).F g))) ?_ (by
        rw [hB1, hB0, hzv])
  show Shaped _ _ (divStepDesc tape n kap del tau fix pos cb) _
  rw [exec_seq, exec_ite]
  by_cases hfix : fix = 0
  · have hB0' : B0 = B := hB0.trans (ite_eq_left hfix)
    rw [ite_eq_right (by simp [GPred.eval, nexpr_eval, hfix]),
      show divStepDesc tape n kap del tau fix = divAddDesc tape n kap del from ite_eq_left hfix]
    refine cswapLow_after ae dim tape (dp + 6) _ _ _ _ n zM aB bB cb0 rw ?_ ?_ L.aLt L.bLt hm
      L.ab L.ar hma hmb hmr (s := ⟨c, g, none, pos⟩) (D := divAddDesc tape n kap del pos cb)
      ((divAddDesc_fits tape n kap del pos cb).mono hcb1 (by
        show cb + ((n + kap + del - 1) + (kap - 1)) ≤ cb0 + rw
        omega)) A B1 hA
      ((gcdDivAdd_shaped ae dim tape dp _ (fun u ↦ u) _ _ n kap del K aB bB cB zA cb rw cb0 ?_
        ?_ hkap hk hdel hdw L hcb1 (by omega) A B ⟨c, g, none, pos⟩ rfl hA hB hC
        (fun k hk ↦ hR k (by omega)) (by
          show wrapOk n kap del 0 K A (xorLow (g zA) n B)
          rw [← hzv, ← hB0']
          exact hok0)).word (by rw [hB1, hB0', hzv]))
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    · ev
    · exact fun u ↦ idxVar_eval ae u _
  · have hB0' : B0 = setRegN B 0 n (zswapVal n tau K z B) := hB0.trans (ite_eq_right hfix)
    rw [ite_eq_left (by simp [GPred.eval, nexpr_eval, hfix]),
      show divStepDesc tape n kap del tau fix =
        Desc.then (relDesc tape tau) (divAddDesc tape n kap del) from ite_eq_right hfix, exec_seq]
    obtain ⟨Rz, hRz⟩ : ∃ Rz : Word, Rz = seg cb tau (relOut tape pos) g := ⟨_, rfl⟩
    obtain ⟨g1, hg1⟩ : ∃ g1 : Word, g1 = seg bB (n + 1) B0.testBit Rz := ⟨_, rfl⟩
    have conv1 : seg cb tau (relOut tape pos)
        (seg bB n (zswapVal n tau K (g zA) B).testBit g) = g1 := by
      have h := seg_window_self (b := bB) (n := n + 1) (t := 0) (k := n) (by omega) g B
        (zswapVal n tau K (g zA) B) hB
      rw [Nat.add_zero] at h
      rw [h, seg_comm (b := cb) (n := tau) (b' := bB) (n' := n + 1) (by have := L.br; omega), hg1,
        hRz, hB0', hzv]
    have r1a : ∀ i < n, g1 (aB + i) = A.testBit i := fun i hi ↦ by
      have := L.ab
      have := L.ar
      seg_read [hg1, hRz]
      exact hA i hi
    have r1b : ∀ i < n + 1, g1 (bB + i) = B0.testBit i := fun i hi ↦ by seg_read [hg1]
    have r1c : ∀ j < n, g1 (cB + j) = false := fun j hj ↦ by
      have := L.bc
      have := L.cr
      seg_read [hg1, hRz]
      exact hC j hj
    have r1r : ∀ k < n + 2 * kap + del - 2, g1 (cb + tau + k) = false := fun k hk ↦ by
      have := L.br
      seg_read [hg1, hRz]
      rw [Nat.add_assoc]
      exact hR _ (by omega)
    have r1z : g1 zA = z := by
      have := L.zb
      have := L.zr
      seg_read [hg1, hRz]
      exact hzv.symm
    have hFD : RecT (cb + tau) ((n + kap + del - 1) + (kap - 1))
        (divAddDesc tape n kap del (pos + 2 * tau) (cb + tau)).F :=
      divAddDesc_fits tape n kap del _ _
    have convD : seg bB (n + 1) (divAddVal n kap K (g1 zA) A B0).testBit
        ((divAddDesc tape n kap del (pos + 2 * tau) (cb + tau)).F g1) =
        seg bB (n + 1) B1.testBit
          ((divAddDesc tape n kap del (pos + 2 * tau) (cb + tau)).F
            (seg cb tau (relOut tape pos) g)) := by
      rw [r1z, ← hB1, hg1, hFD.comm _ _ (by have := L.br; omega), seg_idem, hRz]
    refine cswapLow_after ae dim tape (dp + 6) _ _ _ _ n zM aB bB cb0 rw ?_ ?_ L.aLt L.bLt hm
      L.ab L.ar hma hmb hmr (s := ⟨c, g, none, pos⟩)
      (D := Desc.then (relDesc tape tau) (divAddDesc tape n kap del) pos cb)
      ((((relDesc_fits tape tau).then (divAddDesc_fits tape n kap del)) pos cb).mono hcb1 (by
        show cb + (tau + ((n + kap + del - 1) + (kap - 1))) ≤ cb0 + rw
        omega)) A B1 hA
      (Shaped.bind (A := relDesc tape tau) (B := divAddDesc tape n kap del) (cb := cb)
        ((Rel.shaped tape (zeroPSwap_run ae dim tape (dp + 5) _ (fun u ↦ u) _ _ n tau K zA bB cB
          cb ?_ ?_ htau htn L.zLt (by omega) (by omega) (by omega) (by have := L.zb; omega)
          (by have := L.zc; omega) (by have := L.zr; omega) (by have := L.bc; omega)
          (by have := L.br; omega) (by have := L.cr; omega) (hP hfix) B ⟨c, g, none, pos⟩ rfl
          (fun i hi ↦ hB i (by omega)) (fun j hj ↦ hC j (by omega))
          (fun k hk ↦ hR k (by omega)))).word conv1)
        ((gcdDivAdd_shaped ae dim tape dp _ (fun u ↦ u) _ _ n kap del K aB bB cB zA (cb + tau)
          rw cb0 ?_ ?_ hkap hk hdel hdw L (by omega) (by omega) A B0 ⟨_, g1, none, _⟩ rfl r1a
          r1b r1c r1r (by
            show wrapOk n kap del 0 K A (xorLow (g1 zA) n B0)
            rw [r1z]
            exact hok0)).word convD))
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    · ev
    · exact fun u ↦ idxVar_eval ae u _

#verify_clean gcdDivStep_shaped

end FormalRV.Audit.IonQ.Compilation.Run
