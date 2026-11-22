import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdGroup

/-!
# The recorded binary GCD and its inverse, on words

`iqGcdRecord(n, pad, tr, M, nG, K, uB, wB, zB, cB, cb)` prepares the two registers (the constant
`2^n − K` XORed into `u`, `w` doubled, `u` added into `w` with `n + 1` records), runs the `nG`
groups of three steps, each in its own three slots of records, and flips the lowest wire of each
register.  `iqGcdUnrecord` flips the two wires, runs the inverse groups, last group first, and
undoes the preparation: `w` complemented, `u` added into it with `n + 1` records, `w` complemented
and halved, the constant XORed into `u`.

Each is described as a change of the word, with no hypothesis on what the registers hold.  The
record asks that the six flag wires are clear before each group; nothing in the listing clears
them, so it stays a hypothesis on the word.

* `xorCW`, `notW`, `flipW`, `addW`: a constant XORed into a register, a register complemented, a
  wire flipped, one register added into another; each is a change off the records, and so are
  `shlS`, `shrW`, `gcdGroupW` and `gcdUngroupW`.
* `xorConst_word`, `notLoop_word`, `triAdd_word`: the leaves as changes of the word.
* `gcdPreW`: the preparation.  `gcdRecordW`, `gcdRecordDesc`, `gcdRecord_shaped`: the record.
* `gcdUnrecordW`, `gcdUnrecordDesc`, `gcdUnrecord_shaped`: its inverse.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder
open FormalRV.Arithmetic (decodeReg decodeReg_testBit decodeReg_ext)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

local macro "ev" : tactic =>
  `(tactic| first | (simp [nexpr_eval]; done) | (simp [nexpr_eval]; omega))

/-! ## The changes of the word -/

/-- The constant `C` XORed into the register on `[b, b + n)`. -/
def xorCW (b n C : Nat) (g : Word) : Word := seg b n (fun k ↦ xor (g (b + k)) (C.testBit k)) g

/-- The register on `[b, b + n)` complemented. -/
def notW (b n : Nat) (g : Word) : Word := seg b n (fun k ↦ !g (b + k)) g

/-- The wire `q` flipped. -/
def flipW (q : Nat) (g : Word) : Word := update g q (!g q)

/-- The register on `[aB, aB + N)` added into the one on `[bB, bB + N)`, modulo `2^N`. -/
def addW (aB bB N : Nat) (g : Word) : Word :=
  seg bB N (regVal aB N g + regVal bB N g).testBit g

theorem xorCW_offRec {b n C cb tot : Nat} (h : b + n ≤ cb ∨ cb + tot ≤ b) :
    OffRec cb tot (xorCW b n C) :=
  offRec_seg (a := fun R k ↦ xor (R (b + k)) (C.testBit k)) h fun R R' hR k hk ↦ by
    show xor (R (b + k)) (C.testBit k) = xor (R' (b + k)) (C.testBit k)
    rw [hR (b + k) (by omega)]

theorem notW_offRec {b n cb tot : Nat} (h : b + n ≤ cb ∨ cb + tot ≤ b) :
    OffRec cb tot (notW b n) :=
  offRec_seg (a := fun R k ↦ !R (b + k)) h fun R R' hR k hk ↦ by
    show (!R (b + k)) = !R' (b + k)
    rw [hR (b + k) (by omega)]

theorem flipW_offRec {q cb tot : Nat} (h : q < cb ∨ cb + tot ≤ q) : OffRec cb tot (flipW q) := by
  refine ⟨fun R u h1 h2 ↦ update_neq _ _ _ _ (by omega), fun R R' hR u hu ↦ ?_⟩
  show (if u = q then !R q else R u) = if u = q then !R' q else R' u
  rw [hR q h, hR u hu]

theorem addW_offRec {aB bB N cb tot : Nat} (ha : aB + N ≤ cb ∨ cb + tot ≤ aB)
    (hb : bB + N ≤ cb ∨ cb + tot ≤ bB) : OffRec cb tot (addW aB bB N) :=
  offRec_seg (a := fun R ↦ (regVal aB N R + regVal bB N R).testBit) hb fun R R' hR k _ ↦ by
    have e1 : regVal aB N R = regVal aB N R' := regVal_congr fun i hi ↦ hR _ (by omega)
    have e2 : regVal bB N R = regVal bB N R' := regVal_congr fun i hi ↦ hR _ (by omega)
    show (regVal aB N R + regVal bB N R).testBit k = (regVal aB N R' + regVal bB N R').testBit k
    rw [e1, e2]

theorem shrW_offRec {b m cb tot : Nat} (h : b + (m + 1) ≤ cb ∨ cb + tot ≤ b) :
    OffRec cb tot (shrW b m) :=
  offRec_seg (a := fun R i ↦ if i < m then xor (R b) (R (b + i + 1)) else R b) h
    fun R R' hR k hk ↦ by
      show (if k < m then xor (R b) (R (b + k + 1)) else R b) =
        if k < m then xor (R' b) (R' (b + k + 1)) else R' b
      rw [hR b (by omega)]
      split_ifs with hkm
      · rw [hR (b + k + 1) (by omega)]
      · rfl

theorem shlS_offRec {b m cb tot : Nat} (h : b + (m + 1) ≤ cb ∨ cb + tot ≤ b) :
    OffRec cb tot (shlS b m m) := by
  refine ⟨fun R u h1 h2 ↦ ?_, fun R R' hR u hu ↦ ?_⟩
  · unfold shlS
    split_ifs with h3 h4
    · omega
    · omega
    · rfl
  · have e1 : R (b + m) = R' (b + m) := hR _ (by omega)
    unfold shlS
    split_ifs with h3 h4
    · rw [e1, hR (u - 1) (by omega)]
    · exact e1
    · exact hR u hu

theorem gcdGroupW_offRec {n pad tr M j uB wB zB cb tot : Nat} (hM : n + 2 ≤ M)
    (hjM : (5 * j + 4) / 2 < M) (hu : Disj uB M cb tot) (hw : Disj wB M cb tot)
    (hz : Disj zB 6 cb tot) : OffRec cb tot (gcdGroupW n pad tr M j uB wB zB) := by
  have hS0 : OffRec cb tot (gcdStepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB) :=
    gcdStepW_offRec (by have := gcdD_le n pad (3 * j); omega)
      (by have := gcdD_le n pad (3 * j); omega) (by omega)
  have hS1 : OffRec cb tot
      (gcdStepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2)) :=
    gcdStepW_offRec (by have := gcdD_le n pad (3 * j + 1); omega)
      (by have := gcdD_le n pad (3 * j + 1); omega) (by omega)
  have hS2 : OffRec cb tot
      (gcdStepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4)) :=
    gcdStepW_offRec (by have := gcdD_le n pad (3 * j + 2); omega)
      (by have := gcdD_le n pad (3 * j + 2); omega) (by omega)
  exact (storeW_offRec hjM hu hw hz).comp ((c6W_offRec hz).comp (hS2.comp (hS1.comp hS0)))

theorem gcdUngroupW_offRec {n pad tr M j uB wB zB cb tot : Nat} (hM : n + 2 ≤ M)
    (hjM : (5 * j + 4) / 2 < M) (hu : Disj uB M cb tot) (hw : Disj wB M cb tot)
    (hz : Disj zB 6 cb tot) : OffRec cb tot (gcdUngroupW n pad tr M j uB wB zB) := by
  have hU0 : OffRec cb tot (gcdUnstepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB) :=
    gcdUnstepW_offRec (by have := gcdD_le n pad (3 * j); omega)
      (by have := gcdD_le n pad (3 * j); omega) (by omega)
  have hU1 : OffRec cb tot
      (gcdUnstepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2)) :=
    gcdUnstepW_offRec (by have := gcdD_le n pad (3 * j + 1); omega)
      (by have := gcdD_le n pad (3 * j + 1); omega) (by omega)
  have hU2 : OffRec cb tot
      (gcdUnstepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4)) :=
    gcdUnstepW_offRec (by have := gcdD_le n pad (3 * j + 2); omega)
      (by have := gcdD_le n pad (3 * j + 2); omega) (by omega)
  exact hU0.comp (hU1.comp (hU2.comp ((d6W_offRec hz).comp (fetchW_offRec hjM hu hw hz))))

/-! ## The leaves as changes of the word -/

/-- **`iqXorConst` on a register**: `xorConst_run` on consecutive wires. -/
theorem xorConst_word (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (b n C : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [b, 1, n, C])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hlt : b + n ≤ dim) (s : WState)
    (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 2) (.call "iqXorConst" args (.gen x)) env W s =
      .st (s.setWord (xorCW b n C s.word)) :=
  (xorConst_run ae dim tape d env W args x b 1 n C hargs _ rfl (fun k ↦ b + k)
    (fun k _ ↦ by
      show W (x.eval ((idxVar, b + 1 * k) :: env) ae) = b + k
      rw [hW, Nat.one_mul])
    (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show b + k < dim; omega) s
    hs).trans (congrArg (fun f ↦ WRun.st (s.setWord f)) (wr_seg b _ _ n))

/-- **A loop of `X` on a register**: `xLoop_run` on consecutive wires. -/
theorem notLoop_word (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String) (top q : GExpr)
    (b n : Nat) (hn : top.eval env ae = n)
    (hq : ∀ k < n, W (q.eval ((v, 0 + k) :: env) ae) = b + k) (hlt : b + n ≤ dim) (s : WState)
    (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.forRange v (.lit 0) top (.X q)) env W s =
      .st (s.setWord (notW b n s.word)) :=
  (xLoop_run ae dim tape d env W v top q n hn (fun k ↦ b + k) hq
    (fun i j _ _ e ↦ Nat.add_left_cancel e) (fun k hk ↦ by show b + k < dim; omega) s hs).trans
    (congrArg (fun f ↦ WRun.st (s.setWord f)) (wr_seg b _ _ n))

/-- **The adder on two registers of `N = m + 1` wires as a change of the word**: `triAdd_run`
with the two values read from the word. -/
theorem triAdd_word (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (N m aB bB cB cb : Nat) (hN : N = m + 1)
    (hargs : args.map (fun e ↦ e.eval env ae) = [N, cb])
    (hx : ∀ z, W (x.eval ((idxVar, z) :: env) ae) = tri aB bB cB z) (hm : 1 ≤ m)
    (hA : aB + N ≤ dim) (hB : bB + N ≤ dim) (hC : cB + m ≤ dim) (hR : cb + m ≤ dim)
    (dAB : Disj aB N bB N) (dAC : Disj aB N cB m) (dBC : Disj bB N cB m)
    (dAR : Disj aB N cb m) (dBR : Disj bB N cb m) (dCR : Disj cB m cb m) (s : WState)
    (hs : s.pend = none) (hCc : ∀ j < m, s.word (cB + j) = false)
    (hRc : ∀ k < m, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (d + 4) (.call "gidneyAddNoCarry" args (.gen x))
      env W s) s m (addW aB bB N (seg cb m (relOut tape s.pos) s.word)) := by
  subst hN
  have h := triAdd_run ae dim tape d env W args x (m + 1) aB bB cB cb hargs hx (by omega) hA hB
    hC hR dAB dAC dBC dAR dBR dCR (regVal aB (m + 1) s.word) (regVal bB (m + 1) s.word) s hs
    (fun i hi ↦ (regVal_testBit aB s.word hi).symm)
    (fun i hi ↦ (regVal_testBit bB s.word hi).symm) hCc hRc
  rw [Nat.add_sub_cancel] at h
  have e1 : regVal aB (m + 1) (seg cb m (relOut tape s.pos) s.word) = regVal aB (m + 1) s.word :=
    regVal_congr fun i hi ↦ seg_out (by omega)
  have e2 : regVal bB (m + 1) (seg cb m (relOut tape s.pos) s.word) = regVal bB (m + 1) s.word :=
    regVal_congr fun i hi ↦ seg_out (by omega)
  refine Rel.word tape h ?_
  unfold addW
  rw [e1, e2]

/-! ## The record -/

/-- **The preparation of the record**: the constant `2^n − K` XORed into `u`, `w` doubled, `u`
added into `w`. -/
def gcdPreW (n K uB wB : Nat) (g : Word) : Word :=
  addW uB wB (n + 2) (shlS wB n n (xorCW uB n (2 ^ n - K) g))

theorem gcdPreW_offRec {n K uB wB cb tot : Nat} (hu : Disj uB (n + 2) cb tot)
    (hw : Disj wB (n + 2) cb tot) : OffRec cb tot (gcdPreW n K uB wB) := by
  have h1 : OffRec cb tot (xorCW uB n (2 ^ n - K)) := xorCW_offRec (by omega)
  have h2 : OffRec cb tot (shlS wB n n) := shlS_offRec (by omega)
  exact (addW_offRec hu hw).comp (h2.comp h1)

/-- The groups of the record, by index. -/
abbrev gcdGroupsW (n pad tr M uB wB zB : Nat) : Nat → Word → Word :=
  fun j ↦ gcdGroupW n pad tr M j uB wB zB

/-- **The word a record leaves**: the preparation, the `nG` groups, the two flips. -/
def gcdRecordW (n pad tr M nG K uB wB zB : Nat) (g : Word) : Word :=
  flipW wB (flipW uB (iterW (gcdGroupsW n pad tr M uB wB zB) nG (gcdPreW n K uB wB g)))

/-- **The record's description**: the `n + 1` releases of the adder, then the `nG` groups. -/
def gcdRecordDesc (n pad tr nG : Nat) : Nat → Nat → Desc :=
  Desc.then (relDesc tape (n + 1)) (Desc.iter (gcdGroupDesc tape n pad tr) nG)

set_option maxHeartbeats 4000000 in
/-- **`iqGcdRecord(n, pad, tr, M, nG, K, uB, wB, zB, cB, cb)` on words**, called on the caller's
wires.  From the carries and the records clear, and the six flags clear before each group
(`hZ`), the word is `gcdRecordW` of the word with the records written; a run of releases with no
sign. -/
theorem gcdRecord_shaped (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n pad tr M nG K uB wB zB cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, pad, tr, M, nG, K, uB, wB, zB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hj : ∀ j < nG, 1000 * (3 * j + 2) / 1413 ≤ n + pad) (hM : n + 2 ≤ M)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (hcw1 : n + 1 ≤ cw) (hcw2 : tr ≤ cw)
    (L : GGLay M cw rw uB wB zB cB cb0 dim) (hcb1 : cb0 ≤ cb)
    (hcb2 : cb + (n + 1 + nG * (3 * (n + 2 + tr))) ≤ cb0 + rw) (s : WState)
    (hs : s.pend = none)
    (hZ : ∀ j < nG, ∀ i < 6,
      iterW (gcdGroupsW n pad tr M uB wB zB) j (gcdPreW n K uB wB s.word) (zB + i) = false)
    (hC : ∀ i < cw, s.word (cB + i) = false)
    (hR : ∀ k < n + 1 + nG * (3 * (n + 2 + tr)), s.word (cb + k) = false) :
    Shaped (exec iqGadgets ae dim true tape (dp + 8) (.call "iqGcdRecord" args (.gen x)) env W s)
      s (gcdRecordDesc tape n pad tr nG s.pos cb)
      (gcdRecordW n pad tr M nG K uB wB zB ((gcdRecordDesc tape n pad tr nG s.pos cb).F s.word))
    := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqGcdRecord" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 7) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hZ hC hR
  -- the changes of the word are off the records and off the carries
  have hXo : OffRec cb0 rw (xorCW uB n (2 ^ n - K)) := xorCW_offRec (by have := L.uR; omega)
  have hSo : OffRec cb0 rw (shlS wB n n) := shlS_offRec (by have := L.wR; omega)
  have hAo : OffRec cb0 rw (addW uB wB (n + 2)) :=
    addW_offRec (by have := L.uR; omega) (by have := L.wR; omega)
  have hXc : OffRec cB cw (xorCW uB n (2 ^ n - K)) := xorCW_offRec (by have := L.uC; omega)
  have hSc : OffRec cB cw (shlS wB n n) := shlS_offRec (by have := L.wC; omega)
  have hAc : OffRec cB cw (addW uB wB (n + 2)) :=
    addW_offRec (by have := L.uC; omega) (by have := L.wC; omega)
  have hGo : ∀ k < nG, OffRec cb0 rw (gcdGroupsW n pad tr M uB wB zB k) :=
    fun k hk ↦ gcdGroupW_offRec hM (hjM k hk) L.uR L.wR L.zR
  have hGc : ∀ k < nG, OffRec cB cw (gcdGroupsW n pad tr M uB wB zB k) :=
    fun k hk ↦ gcdGroupW_offRec hM (hjM k hk) L.uC L.wC L.zC
  have hIo : ∀ k ≤ nG, OffRec cb0 rw (iterW (gcdGroupsW n pad tr M uB wB zB) k) :=
    fun k hk ↦ iterW_offRec k fun i hi ↦ hGo i (by omega)
  have hIc : ∀ k ≤ nG, OffRec cB cw (iterW (gcdGroupsW n pad tr M uB wB zB) k) :=
    fun k hk ↦ iterW_offRec k fun i hi ↦ hGc i (by omega)
  -- the records each part writes
  have hGf : ∀ k < nG, Desc.Fits (gcdGroupDesc tape n pad tr k) :=
    fun k hk ↦ gcdGroupDesc_fits tape htr htn (hj k hk)
  have hGk : ∀ j p c, (gcdGroupDesc tape n pad tr j p c).k = 3 * (n + 2 + tr) :=
    gcdGroupDesc_k tape n pad tr
  have hFA : RecT cb0 rw (relDesc tape (n + 1) pos cb).F :=
    ((relDesc_fits tape (n + 1)) pos cb).mono hcb1 (by
      show cb + (n + 1) ≤ cb0 + rw
      omega)
  have hFk : ∀ k ≤ nG, ∀ p, RecT (cb + (n + 1)) (k * (3 * (n + 2 + tr)))
      (Desc.iter (gcdGroupDesc tape n pad tr) k p (cb + (n + 1))).F := fun k hk p ↦ by
    have h := (Desc.iter_fits (G := gcdGroupDesc tape n pad tr) k fun i hi ↦ hGf i (by omega)) p
      (cb + (n + 1))
    rw [Desc.iter_k hGk] at h
    exact h
  have hFk0 : ∀ k ≤ nG, ∀ p, RecT cb0 rw
      (Desc.iter (gcdGroupDesc tape n pad tr) k p (cb + (n + 1))).F := fun k hk p ↦
    (hFk k hk p).mono (by omega) (by
      have := Nat.mul_le_mul_right (3 * (n + 2 + tr)) hk
      omega)
  have hFD : RecT cb0 rw (gcdRecordDesc tape n pad tr nG pos cb).F :=
    (((relDesc_fits tape (n + 1)).then
      (Desc.iter_fits (G := gcdGroupDesc tape n pad tr) nG hGf)) pos cb).mono hcb1 (by
        show cb + (n + 1 + (Desc.iter (gcdGroupDesc tape n pad tr) nG _ _).k) ≤ cb0 + rw
        rw [Desc.iter_k hGk]
        exact hcb2)
  -- what the groups read, from the word the adder leaves
  have hcar : ∀ k ≤ nG, ∀ p (R : Word) i, i < cw →
      iterW (gcdGroupsW n pad tr M uB wB zB) k
        ((Desc.iter (gcdGroupDesc tape n pad tr) k p (cb + (n + 1))).F R) (cB + i) =
        R (cB + i) := fun k hk p R i hi ↦
    ((hIc k hk).keep _ _ (by omega) (by omega)).trans
      ((hFk0 k hk p).off _ _ (by have := L.cR; omega))
  have hrec : ∀ k ≤ nG, ∀ p (R : Word) u, cb + (n + 1) + k * (3 * (n + 2 + tr)) ≤ u →
      u < cb0 + rw →
      iterW (gcdGroupsW n pad tr M uB wB zB) k
        ((Desc.iter (gcdGroupDesc tape n pad tr) k p (cb + (n + 1))).F R) u = R u :=
    fun k hk p R u h1 h2 ↦
      ((hIo k hk).keep _ _ (by omega) h2).trans ((hFk k hk p).off _ _ (Or.inr h1))
  have hw3C : ∀ i < cw, addW uB wB (n + 2) ((relDesc tape (n + 1) pos cb).F
      (shlS wB n n (xorCW uB n (2 ^ n - K) g))) (cB + i) = false := fun i hi ↦
    (hAc.keep _ _ (by omega) (by omega)).trans
      ((hFA.off _ _ (by have := L.cR; omega)).trans
        ((hSc.keep _ _ (by omega) (by omega)).trans
          ((hXc.keep _ _ (by omega) (by omega)).trans (hC i hi))))
  have hw3R : ∀ u, cb + (n + 1) ≤ u → u < cb + (n + 1 + nG * (3 * (n + 2 + tr))) →
      addW uB wB (n + 2) ((relDesc tape (n + 1) pos cb).F
        (shlS wB n n (xorCW uB n (2 ^ n - K) g))) u = false := fun u h1 h2 ↦ by
    obtain ⟨q, rfl⟩ : ∃ q, u = cb + q := ⟨u - cb, by omega⟩
    exact (hAo.keep _ _ (by omega) (by omega)).trans
      ((((relDesc_fits tape (n + 1)) pos cb).off _ _ (Or.inr h1)).trans
        ((hSo.keep _ _ (by omega) (by omega)).trans
          ((hXo.keep _ _ (by omega) (by omega)).trans (hR q (by omega)))))
  show Shaped _ _ (gcdRecordDesc tape n pad tr nG pos cb)
    (gcdRecordW n pad tr M nG K uB wB zB ((gcdRecordDesc tape n pad tr nG pos cb).F g))
  rw [exec_seq]
  refine Shaped.afterOff (c0 := cb0) (tot := rw) (Y := xorCW uB n (2 ^ n - K))
    (X := fun R ↦ flipW wB (flipW uB (iterW (gcdGroupsW n pad tr M uB wB zB) nG
      (addW uB wB (n + 2) (shlS wB n n R)))))
    (xorConst_word ae dim tape (dp + 5) _ (fun u ↦ u) _ _ uB n _ ?_ ?_
      (by have := L.uLt; omega) _ rfl) ?_ hXo hFD
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.afterOff (c0 := cb0) (tot := rw) (Y := shlS wB n n)
    (X := fun R ↦ flipW wB (flipW uB (iterW (gcdGroupsW n pad tr M uB wB zB) nG
      (addW uB wB (n + 2) R))))
    (shlLoop_run ae dim tape (dp + 6) _ (fun u ↦ u) _ _ _ _ _ _ wB n ?_ ?_ ?_ ?_ ?_
      (by have := L.wLt; omega) _ rfl) ?_ hSo hFD
  · simp [nexpr_eval]
  · intro k hk; simp [nexpr_eval]
  · intro k hk; simp [nexpr_eval]
  · intro k hk; simp [nexpr_eval]
  · intro k hk; simp [nexpr_eval]
  rw [exec_seq]
  refine Shaped.bindOff (A := relDesc tape (n + 1))
    (B := Desc.iter (gcdGroupDesc tape n pad tr) nG) (cb := cb) (c0 := cb0) (tot := rw)
    (X1 := addW uB wB (n + 2))
    (X2 := fun R ↦ flipW wB (flipW uB (iterW (gcdGroupsW n pad tr M uB wB zB) nG R)))
    (Rel.shaped tape (triAdd_word ae dim tape (dp + 3) _ (fun u ↦ u) _ _ (n + 2) (n + 1) uB wB cB
      cb rfl ?_ ?_ (by omega) (by have := L.uLt; omega) (by have := L.wLt; omega)
      (by have := L.cLt; omega) (by have := L.rLt; omega) (by have := L.uW; omega)
      (by have := L.uC; omega) (by have := L.wC; omega) (by have := L.uR; omega)
      (by have := L.wR; omega) (by have := L.cR; omega)
      ⟨c, shlS wB n n (xorCW uB n (2 ^ n - K) g), none, pos⟩ rfl
      (fun j hj ↦ (hSc.keep _ _ (by omega) (by omega)).trans
        ((hXc.keep _ _ (by omega) (by omega)).trans (hC j (by omega))))
      (fun k hk ↦ (hSo.keep _ _ (by omega) (by omega)).trans
        ((hXo.keep _ _ (by omega) (by omega)).trans (hR k (by omega))))))
    ?_ hAo (hFk0 nG (Nat.le_refl _) _)
  · ev
  · intro z; simp [nexpr_eval, tri, idxVar]
  rw [exec_seq]
  refine Shaped.then_word
    (Shaped.forRange tape iqGadgets ae dim true (dp + 6) _ (fun u ↦ u) _ _ _ _ nG 0 ?_ ?_
      (gcdGroupDesc tape n pad tr) (gcdGroupsW n pad tr M uB wB zB) (3 * (n + 2 + tr)) hGk
      (c0 := cb0) (tot := rw) (cb := cb + (n + 1)) ⟨_, _, none, _⟩ rfl hGo
      (fun k hk p ↦ ((hGf k hk) p _).mono (by omega) (by
        rw [gcdGroupDesc_k]
        have := slot_le hk (3 * (n + 2 + tr))
        omega))
      (fun k hk t ht hword hpos ↦ ?_)) ?_
  · ev
  · ev
  · refine gcdGroup_shaped ae dim tape dp _ (fun u ↦ u) _ _ n pad tr M k uB wB zB cB
      (cb + (n + 1) + k * (3 * (n + 2 + tr))) cw rw cb0 ?_ ?_ htr htn (hj k hk) hM (hjM k hk)
      hcw1 hcw2 L (by omega) (by
        have := slot_le hk (3 * (n + 2 + tr))
        omega) t ht ?_ ?_ ?_
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    · intro i hi
      rw [hword]
      exact ((hIo k (Nat.le_of_lt hk)).read (hFk0 k (Nat.le_of_lt hk) _) _
        (by have := L.zR; omega)).trans
        ((((hIo k (Nat.le_of_lt hk)).comp hAo).read hFA _ (by have := L.zR; omega)).trans
          (hZ k hk i hi))
    · intro i hi
      rw [hword]
      exact (hcar k (Nat.le_of_lt hk) _ _ i hi).trans (hw3C i hi)
    · intro r hr
      have := slot_le hk (3 * (n + 2 + tr))
      rw [hword]
      exact (hrec k (Nat.le_of_lt hk) _ _ _ (by omega) (by omega)).trans
        (hw3R _ (by omega) (by omega))
  · refine (exec_seq_st iqGadgets ae dim true tape (dp + 6) _ _ _ _ _ (s₁ := _)
      (x_run ae dim tape (dp + 6) _ (fun u ↦ u) _ uB ?_ (by have := L.uLt; omega) _ rfl)).trans ?_
    · ev
    refine x_run ae dim tape (dp + 6) _ (fun u ↦ u) _ wB ?_ (by have := L.wLt; omega) _ rfl
    ev

/-! ## The inverse of the record -/

/-- The descriptions of the inverse groups after the first, by the order they run in. -/
abbrev gcdUngroupsDesc (n pad tr nG : Nat) : Nat → Nat → Nat → Desc :=
  fun k ↦ gcdUngroupDesc tape n pad tr (nG - 2 - k)

/-- The inverse groups after the first, by the order they run in. -/
abbrev gcdUngroupsW (n pad tr M nG uB wB zB : Nat) : Nat → Word → Word :=
  fun k ↦ gcdUngroupW n pad tr M (nG - 2 - k) uB wB zB

/-- **The word the inverse of a record leaves**: the two flips, the `nG` inverse groups from the
last, then the preparation undone. -/
def gcdUnrecordW (n pad tr M nG K uB wB zB : Nat) (g : Word) : Word :=
  xorCW uB n (2 ^ n - K) (shrW wB n (notW wB (n + 2) (addW uB wB (n + 2) (notW wB (n + 2)
    (iterW (gcdUngroupsW n pad tr M nG uB wB zB) (nG - 1)
      (gcdUngroupW n pad tr M (nG - 1) uB wB zB (flipW wB (flipW uB g))))))))

/-- **The description of the inverse of a record**: the `nG` inverse groups, then the `n + 1`
releases of the adder. -/
def gcdUnrecordDesc (n pad tr nG : Nat) : Nat → Nat → Desc :=
  Desc.then (gcdUngroupDesc tape n pad tr (nG - 1))
    (Desc.then (Desc.iter (gcdUngroupsDesc tape n pad tr nG) (nG - 1)) (relDesc tape (n + 1)))

set_option maxHeartbeats 4000000 in
/-- **`iqGcdUnrecord(n, pad, tr, M, nG, K, uB, wB, zB, cB, cb)` on words**, called on the
caller's wires.  From the carries and the records clear, the word is `gcdUnrecordW` of the word
with the records written; a run of releases with no sign. -/
theorem gcdUnrecord_shaped (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n pad tr M nG K uB wB zB cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, pad, tr, M, nG, K, uB, wB, zB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hnG : 1 ≤ nG) (hj : ∀ j < nG, 1000 * (3 * j + 2) / 1413 ≤ n + pad) (hM : n + 2 ≤ M)
    (hjM : ∀ j < nG, (5 * j + 4) / 2 < M) (hcw1 : n + 1 ≤ cw) (hcw2 : tr ≤ cw)
    (L : GGLay M cw rw uB wB zB cB cb0 dim) (hcb1 : cb0 ≤ cb)
    (hcb2 : cb + (nG * (3 * (n + 2 + tr)) + (n + 1)) ≤ cb0 + rw) (s : WState)
    (hs : s.pend = none) (hC : ∀ i < cw, s.word (cB + i) = false)
    (hR : ∀ k < nG * (3 * (n + 2 + tr)) + (n + 1), s.word (cb + k) = false) :
    Shaped (exec iqGadgets ae dim true tape (dp + 8) (.call "iqGcdUnrecord" args (.gen x)) env W
        s) s (gcdUnrecordDesc tape n pad tr nG s.pos cb)
      (gcdUnrecordW n pad tr M nG K uB wB zB
        ((gcdUnrecordDesc tape n pad tr nG s.pos cb).F s.word)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqGcdUnrecord" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 7) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hC hR
  -- the slots of the records
  have hw1 : 3 * (n + 2 + tr) ≤ nG * (3 * (n + 2 + tr)) := Nat.le_mul_of_pos_left _ hnG
  have hw2 : nG * (3 * (n + 2 + tr)) =
      3 * (n + 2 + tr) + (nG - 1) * (3 * (n + 2 + tr)) := by
    obtain ⟨m, rfl⟩ : ∃ m, nG = m + 1 := ⟨nG - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.add_comm]
  have hw3 : 3 * nG * (n + 2 + tr) = nG * (3 * (n + 2 + tr)) := by
    rw [Nat.mul_comm 3 nG, Nat.mul_assoc]
  have hk1 : (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k = 3 * (n + 2 + tr) :=
    gcdUngroupDesc_k tape n pad tr (nG - 1) pos cb
  have hUk : ∀ j p c, (gcdUngroupsDesc tape n pad tr nG j p c).k = 3 * (n + 2 + tr) :=
    fun j p c ↦ gcdUngroupDesc_k tape n pad tr (nG - 2 - j) p c
  have hk2 : ∀ p c, (Desc.iter (gcdUngroupsDesc tape n pad tr nG) (nG - 1) p c).k =
      (nG - 1) * (3 * (n + 2 + tr)) := Desc.iter_k hUk (nG - 1)
  -- the changes of the word are off the records and off the carries
  have hFuo : OffRec cb0 rw (flipW uB) := flipW_offRec (by have := L.uR; omega)
  have hFwo : OffRec cb0 rw (flipW wB) := flipW_offRec (by have := L.wR; omega)
  have hFuc : OffRec cB cw (flipW uB) := flipW_offRec (by have := L.uC; omega)
  have hFwc : OffRec cB cw (flipW wB) := flipW_offRec (by have := L.wC; omega)
  have hNo : OffRec cb0 rw (notW wB (n + 2)) := notW_offRec (by have := L.wR; omega)
  have hNc : OffRec cB cw (notW wB (n + 2)) := notW_offRec (by have := L.wC; omega)
  have hU1o : OffRec cb0 rw (gcdUngroupW n pad tr M (nG - 1) uB wB zB) :=
    gcdUngroupW_offRec hM (hjM (nG - 1) (by omega)) L.uR L.wR L.zR
  have hU1c : OffRec cB cw (gcdUngroupW n pad tr M (nG - 1) uB wB zB) :=
    gcdUngroupW_offRec hM (hjM (nG - 1) (by omega)) L.uC L.wC L.zC
  have hUo : ∀ k < nG - 1, OffRec cb0 rw (gcdUngroupsW n pad tr M nG uB wB zB k) :=
    fun k hk ↦ gcdUngroupW_offRec hM (hjM (nG - 2 - k) (by omega)) L.uR L.wR L.zR
  have hUc : ∀ k < nG - 1, OffRec cB cw (gcdUngroupsW n pad tr M nG uB wB zB k) :=
    fun k hk ↦ gcdUngroupW_offRec hM (hjM (nG - 2 - k) (by omega)) L.uC L.wC L.zC
  have hIo : ∀ k ≤ nG - 1, OffRec cb0 rw (iterW (gcdUngroupsW n pad tr M nG uB wB zB) k) :=
    fun k hk ↦ iterW_offRec k fun i hi ↦ hUo i (by omega)
  have hIc : ∀ k ≤ nG - 1, OffRec cB cw (iterW (gcdUngroupsW n pad tr M nG uB wB zB) k) :=
    fun k hk ↦ iterW_offRec k fun i hi ↦ hUc i (by omega)
  -- the records each part writes
  have hU1f : Desc.Fits (gcdUngroupDesc tape n pad tr (nG - 1)) :=
    gcdUngroupDesc_fits tape htr htn (hj (nG - 1) (by omega))
  have hUf : ∀ k < nG - 1, Desc.Fits (gcdUngroupsDesc tape n pad tr nG k) :=
    fun k hk ↦ gcdUngroupDesc_fits tape htr htn (hj (nG - 2 - k) (by omega))
  have hF1 : RecT cb (3 * (n + 2 + tr)) (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).F := by
    have h := hU1f pos cb
    rw [hk1] at h
    exact h
  have hF10 : RecT cb0 rw (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).F :=
    hF1.mono hcb1 (by omega)
  have hFk : ∀ k ≤ nG - 1, ∀ p,
      RecT (cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k) (k * (3 * (n + 2 + tr)))
        (Desc.iter (gcdUngroupsDesc tape n pad tr nG) k p
          (cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k)).F := fun k hk p ↦ by
    have h := (Desc.iter_fits (G := gcdUngroupsDesc tape n pad tr nG) k
      fun i hi ↦ hUf i (by omega)) p (cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k)
    rw [Desc.iter_k hUk] at h
    exact h
  have hFk0 : ∀ k ≤ nG - 1, ∀ p, RecT cb0 rw
      (Desc.iter (gcdUngroupsDesc tape n pad tr nG) k p
        (cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k)).F := fun k hk p ↦
    (hFk k hk p).mono (by omega) (by
      have := Nat.mul_le_mul_right (3 * (n + 2 + tr)) hk
      omega)
  have hFD : RecT cb0 rw (gcdUnrecordDesc tape n pad tr nG pos cb).F :=
    ((hU1f.then ((Desc.iter_fits (G := gcdUngroupsDesc tape n pad tr nG) (nG - 1) hUf).then
      (relDesc_fits tape (n + 1)))) pos cb).mono hcb1 (by
        show cb + ((gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k +
          ((Desc.iter (gcdUngroupsDesc tape n pad tr nG) (nG - 1) _ _).k + (n + 1))) ≤ cb0 + rw
        rw [hk1, hk2]
        omega)
  -- what the inverse groups read, from the word the first of them leaves
  have hcar : ∀ k ≤ nG - 1, ∀ p (R : Word) i, i < cw →
      iterW (gcdUngroupsW n pad tr M nG uB wB zB) k
        ((Desc.iter (gcdUngroupsDesc tape n pad tr nG) k p
          (cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k)).F R) (cB + i) = R (cB + i) :=
    fun k hk p R i hi ↦ ((hIc k hk).keep _ _ (by omega) (by omega)).trans
      ((hFk0 k hk p).off _ _ (by have := L.cR; omega))
  have hrec : ∀ k ≤ nG - 1, ∀ p (R : Word) u,
      cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k + k * (3 * (n + 2 + tr)) ≤ u →
      u < cb0 + rw →
      iterW (gcdUngroupsW n pad tr M nG uB wB zB) k
        ((Desc.iter (gcdUngroupsDesc tape n pad tr nG) k p
          (cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k)).F R) u = R u :=
    fun k hk p R u h1 h2 ↦
      ((hIo k hk).keep _ _ (by omega) h2).trans ((hFk k hk p).off _ _ (Or.inr h1))
  have hw1C : ∀ i < cw, gcdUngroupW n pad tr M (nG - 1) uB wB zB
      ((gcdUngroupDesc tape n pad tr (nG - 1) pos cb).F (flipW wB (flipW uB g))) (cB + i) =
      false := fun i hi ↦
    (hU1c.keep _ _ (by omega) (by omega)).trans
      ((hF10.off _ _ (by have := L.cR; omega)).trans
        ((hFwc.keep _ _ (by omega) (by omega)).trans
          ((hFuc.keep _ _ (by omega) (by omega)).trans (hC i hi))))
  have hw1R : ∀ u, cb + 3 * (n + 2 + tr) ≤ u →
      u < cb + (nG * (3 * (n + 2 + tr)) + (n + 1)) →
      gcdUngroupW n pad tr M (nG - 1) uB wB zB
        ((gcdUngroupDesc tape n pad tr (nG - 1) pos cb).F (flipW wB (flipW uB g))) u = false :=
    fun u h1 h2 ↦ by
      obtain ⟨q, rfl⟩ : ∃ q, u = cb + q := ⟨u - cb, by omega⟩
      exact (hU1o.keep _ _ (by omega) (by omega)).trans
        ((hF1.off _ _ (Or.inr h1)).trans
          ((hFwo.keep _ _ (by omega) (by omega)).trans
            ((hFuo.keep _ _ (by omega) (by omega)).trans (hR q (by omega)))))
  show Shaped _ _ (gcdUnrecordDesc tape n pad tr nG pos cb)
    (gcdUnrecordW n pad tr M nG K uB wB zB ((gcdUnrecordDesc tape n pad tr nG pos cb).F g))
  rw [exec_seq]
  refine Shaped.afterOff (c0 := cb0) (tot := rw) (Y := flipW uB)
    (X := fun R ↦ xorCW uB n (2 ^ n - K) (shrW wB n (notW wB (n + 2) (addW uB wB (n + 2)
      (notW wB (n + 2) (iterW (gcdUngroupsW n pad tr M nG uB wB zB) (nG - 1)
        (gcdUngroupW n pad tr M (nG - 1) uB wB zB (flipW wB R))))))))
    (x_run ae dim tape (dp + 6) _ (fun u ↦ u) _ uB ?_ (by have := L.uLt; omega) _ rfl) ?_
    hFuo hFD
  · ev
  rw [exec_seq]
  refine Shaped.afterOff (c0 := cb0) (tot := rw) (Y := flipW wB)
    (X := fun R ↦ xorCW uB n (2 ^ n - K) (shrW wB n (notW wB (n + 2) (addW uB wB (n + 2)
      (notW wB (n + 2) (iterW (gcdUngroupsW n pad tr M nG uB wB zB) (nG - 1)
        (gcdUngroupW n pad tr M (nG - 1) uB wB zB R)))))))
    (x_run ae dim tape (dp + 6) _ (fun u ↦ u) _ wB ?_ (by have := L.wLt; omega) _ rfl) ?_
    hFwo hFD
  · ev
  rw [exec_seq]
  refine Shaped.bindOff (A := gcdUngroupDesc tape n pad tr (nG - 1))
    (B := Desc.then (Desc.iter (gcdUngroupsDesc tape n pad tr nG) (nG - 1))
      (relDesc tape (n + 1))) (cb := cb) (c0 := cb0) (tot := rw)
    (X1 := gcdUngroupW n pad tr M (nG - 1) uB wB zB)
    (X2 := fun R ↦ xorCW uB n (2 ^ n - K) (shrW wB n (notW wB (n + 2) (addW uB wB (n + 2)
      (notW wB (n + 2) (iterW (gcdUngroupsW n pad tr M nG uB wB zB) (nG - 1) R))))))
    (gcdUngroup_shaped ae dim tape dp _ (fun u ↦ u) _ _ n pad tr M (nG - 1) uB wB zB cB cb cw rw
      cb0 ?_ ?_ htr htn (hj (nG - 1) (by omega)) hM (hjM (nG - 1) (by omega)) hcw1 hcw2 L hcb1
      (by omega) ⟨c, flipW wB (flipW uB g), none, pos⟩ rfl
      (fun i hi ↦ (hFwc.keep _ _ (by omega) (by omega)).trans
        ((hFuc.keep _ _ (by omega) (by omega)).trans (hC i hi)))
      (fun k hk ↦ (hFwo.keep _ _ (by omega) (by omega)).trans
        ((hFuo.keep _ _ (by omega) (by omega)).trans (hR k (by omega)))))
    ?_ hU1o
    ((((Desc.iter_fits (G := gcdUngroupsDesc tape n pad tr nG) (nG - 1) hUf).then
      (relDesc_fits tape (n + 1))) _ _).mono (by omega) (by
        show cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k +
          ((Desc.iter (gcdUngroupsDesc tape n pad tr nG) (nG - 1) _ _).k + (n + 1)) ≤ cb0 + rw
        rw [hk1, hk2]
        omega))
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.bindOff (A := Desc.iter (gcdUngroupsDesc tape n pad tr nG) (nG - 1))
    (B := relDesc tape (n + 1)) (c0 := cb0) (tot := rw)
    (X1 := iterW (gcdUngroupsW n pad tr M nG uB wB zB) (nG - 1))
    (X2 := fun R ↦ xorCW uB n (2 ^ n - K) (shrW wB n (notW wB (n + 2) (addW uB wB (n + 2)
      (notW wB (n + 2) R)))))
    (Shaped.forRange tape iqGadgets ae dim true (dp + 6) _ (fun u ↦ u) _ _ _ _ (nG - 1) 1 ?_ ?_
      (gcdUngroupsDesc tape n pad tr nG) (gcdUngroupsW n pad tr M nG uB wB zB)
      (3 * (n + 2 + tr)) hUk (c0 := cb0) (tot := rw)
      (cb := cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k) ⟨_, _, none, _⟩ rfl hUo
      (fun k hk p ↦ ((hUf k hk) p _).mono (by omega) (by
        rw [hUk]
        have := slot_le hk (3 * (n + 2 + tr))
        omega))
      (fun k hk t ht hword hpos ↦ ?_))
    ?_ (hIo (nG - 1) (Nat.le_refl _))
    (((relDesc_fits tape (n + 1)) _ _).mono (by omega) (by
        show cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k +
          (Desc.iter (gcdUngroupsDesc tape n pad tr nG) (nG - 1) _ _).k + (n + 1) ≤ cb0 + rw
        rw [hk1, hk2]
        omega))
  · ev
  · ev
  · have hsl := slot_le hk (3 * (n + 2 + tr))
    refine gcdUngroup_shaped ae dim tape dp _ (fun u ↦ u) _ _ n pad tr M (nG - 2 - k) uB wB zB cB
      (cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k + k * (3 * (n + 2 + tr))) cw rw cb0
      ?_ ?_ htr htn (hj (nG - 2 - k) (by omega)) hM (hjM (nG - 2 - k) (by omega)) hcw1 hcw2 L
      (by omega) (by omega) t ht ?_ ?_
    · have e : (1 + k) * (3 * (n + 2 + tr)) = 3 * (n + 2 + tr) + k * (3 * (n + 2 + tr)) := by
        rw [Nat.add_mul, Nat.one_mul]
      simp [nexpr_eval]
      omega
    · exact fun u ↦ idxVar_eval ae u _
    · intro i hi
      rw [hword]
      exact (hcar k (Nat.le_of_lt hk) _ _ i hi).trans (hw1C i hi)
    · intro r hr
      rw [hword]
      exact (hrec k (Nat.le_of_lt hk) _ _ _ (by omega) (by omega)).trans
        (hw1R _ (by omega) (by omega))
  rw [exec_seq]
  refine Shaped.afterOff (c0 := cb0) (tot := rw) (Y := notW wB (n + 2))
    (X := fun R ↦ xorCW uB n (2 ^ n - K) (shrW wB n (notW wB (n + 2) (addW uB wB (n + 2) R))))
    (notLoop_word ae dim tape (dp + 6) _ (fun u ↦ u) _ _ _ wB (n + 2) ?_ ?_
      (by have := L.wLt; omega) _ rfl) ?_ hNo
    (((relDesc_fits tape (n + 1)) _ _).mono (by omega) (by
        show cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k +
          (Desc.iter (gcdUngroupsDesc tape n pad tr nG) (nG - 1) _ _).k + (n + 1) ≤ cb0 + rw
        rw [hk1, hk2]
        omega))
  · ev
  · intro k hk; simp [nexpr_eval]
  rw [exec_seq]
  have hk3 := hk2 (pos + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).n)
    (cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k)
  refine Shaped.then_word
    (Rel.shaped tape (triAdd_word ae dim tape (dp + 3) _ (fun u ↦ u) _ _ (n + 2) (n + 1) uB wB cB
      (cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k +
        (Desc.iter (gcdUngroupsDesc tape n pad tr nG) (nG - 1)
          (pos + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).n)
          (cb + (gcdUngroupDesc tape n pad tr (nG - 1) pos cb).k)).k)
      rfl ?_ ?_ (by omega) (by have := L.uLt; omega) (by have := L.wLt; omega)
      (by have := L.cLt; omega) (by rw [hk1, hk2]; have := L.rLt; omega)
      (by have := L.uW; omega) (by have := L.uC; omega) (by have := L.wC; omega)
      (by rw [hk1, hk2]; have := L.uR; omega) (by rw [hk1, hk2]; have := L.wR; omega)
      (by rw [hk1, hk2]; have := L.cR; omega) _ rfl
      (fun j hj ↦ (hNc.keep _ _ (by omega) (by omega)).trans
        ((hcar (nG - 1) (Nat.le_refl _) _ _ j (by omega)).trans (hw1C j (by omega))))
      (fun k hk ↦ (hNo.keep _ _ (by rw [hk1, hk2]; omega) (by rw [hk1, hk2]; omega)).trans
        ((hrec (nG - 1) (Nat.le_refl _) _ _ _ (by rw [hk2]; omega)
          (by rw [hk1, hk2]; omega)).trans
          (hw1R _ (by rw [hk1, hk2]; omega) (by rw [hk1, hk2]; omega)))))) ?_
  · simp [nexpr_eval]
    omega
  · intro z; simp [nexpr_eval, tri, idxVar]
  refine (exec_seq_st iqGadgets ae dim true tape (dp + 6) _ _ _ _ _ (s₁ := _)
    (notLoop_word ae dim tape (dp + 6) _ (fun u ↦ u) _ _ _ wB (n + 2) ?_ ?_
      (by have := L.wLt; omega) _ rfl)).trans ?_
  · ev
  · intro k hk; simp [nexpr_eval]
  refine (exec_seq_st iqGadgets ae dim true tape (dp + 6) _ _ _ _ _ (s₁ := _)
    (shrLoop_run ae dim tape (dp + 6) _ (fun u ↦ u) _ _ _ _ _ _ wB n ?_ ?_ ?_ ?_ ?_
      (by have := L.wLt; omega) _ rfl)).trans ?_
  · simp [nexpr_eval]
  · intro k hk; simp [nexpr_eval]
  · intro k hk; simp [nexpr_eval]
  · intro k hk; simp [nexpr_eval]
  · intro k hk; simp [nexpr_eval]
  refine xorConst_word ae dim tape (dp + 5) _ (fun u ↦ u) _ _ uB n _ ?_ ?_
    (by have := L.uLt; omega) _ rfl
  · ev
  · exact fun u ↦ idxVar_eval ae u _

#verify_clean gcdRecord_shaped
#verify_clean gcdUnrecord_shaped

end FormalRV.Audit.IonQ.Compilation.Run
