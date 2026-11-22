import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdStep
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdFlags

/-!
# A group of three steps of the binary GCD, on words

`iqGcdGroup(n, pad, tr, M, j, uB, wB, zB, cB, cb)` runs three steps of the recorded binary GCD,
each on its own two flag wires from `zB` and its own slot of `n + 2 + tr` records, then compresses
the six flags and stores five of them in the top wires of the two registers.  `iqGcdUngroup`
fetches and decompresses them and runs the three inverse steps, last step first.

A step is described here as a change of the word, with no hypothesis on what the registers hold:
the values it computes are read from the word.

* `regVal`: the number a register holds in a word.  `gcdWr`: two flags and the two registers
  written over a word.  `gcdStepW`, `gcdUnstepW`: the word a step and an inverse step leave, as
  functions of the word (`gcdStep_word`, `gcdUnstep_word`); each is a change off the records.
* `gcdD`, `gcdT`: the registers' width and the comparison's width at the step of index `i`.
  `gcdStepDesc`: a step in its slot of records; `gcdGroupDesc`, `gcdUngroupDesc`: three of them.
* `GGLay`: the registers of a group, the six flags, the carries and the records.
* `gcdGroupW`, `gcdGroup_shaped`: the group; `gcdUngroupW`, `gcdUngroup_shaped`: its inverse.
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

/-! ## A step as a change of the word -/

/-- The number the register on `[b, b + D)` holds in a word. -/
def regVal (b D : Nat) (g : Word) : Nat := decodeReg (fun i ↦ b + i) D g

theorem regVal_testBit (b : Nat) {D i : Nat} (g : Word) (hi : i < D) :
    (regVal b D g).testBit i = g (b + i) :=
  decodeReg_testBit _ D g i hi

theorem regVal_congr {b D : Nat} {g g' : Word} (h : ∀ i < D, g (b + i) = g' (b + i)) :
    regVal b D g = regVal b D g' :=
  decodeReg_ext _ D g g' h

/-- Two flags and the two registers written over a word. -/
def gcdWr (D uB wB zA Z Wn Un : Nat) (g : Word) : Word :=
  seg zA 2 Z.testBit (seg wB D Wn.testBit (seg uB D Un.testBit g))

theorem gcdWr_off (D uB wB zA Z Wn Un : Nat) (g : Word) {u : Nat} (hz : u < zA ∨ zA + 2 ≤ u)
    (hw : u < wB ∨ wB + D ≤ u) (hu : u < uB ∨ uB + D ≤ u) :
    gcdWr D uB wB zA Z Wn Un g u = g u := by
  unfold gcdWr
  rw [seg_out hz, seg_out hw, seg_out hu]

theorem gcdWr_congr (D uB wB zA Z Wn Un : Nat) {g g' : Word} {u : Nat} (h : g u = g' u) :
    gcdWr D uB wB zA Z Wn Un g u = gcdWr D uB wB zA Z Wn Un g' u := by
  unfold gcdWr seg
  split_ifs <;> first | rfl | exact h

/-- **The word a step leaves**: the flags and the registers of `gcdStep_run`, the two values
read from the word. -/
def gcdStepW (D tr uB wB zA : Nat) (g : Word) : Word :=
  gcdWr D uB wB zA
    (bit2 (gsA (regVal uB D g) (regVal wB D g)) (gsM D tr (regVal uB D g) (regVal wB D g)))
    (if gsM D tr (regVal uB D g) (regVal wB D g) = true then regVal uB D g
      else gsW D (regVal uB D g) (regVal wB D g))
    (if gsM D tr (regVal uB D g) (regVal wB D g) = true then
      gsW D (regVal uB D g) (regVal wB D g) else regVal uB D g) g

/-- **The word an inverse step leaves**: the flags and the registers of `gcdUnstep_run`, the two
values and the two flags read from the word. -/
def gcdUnstepW (D tr uB wB zA : Nat) (g : Word) : Word :=
  gcdWr D uB wB zA
    (bit2 (guA D (g zA) (g (zA + 1)) (regVal uB D g) (regVal wB D g))
      (guM D tr (g zA) (g (zA + 1)) (regVal uB D g) (regVal wB D g)))
    (guW D (g zA) (g (zA + 1)) (regVal uB D g) (regVal wB D g))
    (guU (g (zA + 1)) (regVal uB D g) (regVal wB D g)) g

theorem gcdStepW_offRec {D tr uB wB zA cb tot : Nat} (hu : Disj uB D cb tot)
    (hw : Disj wB D cb tot) (hz : Disj zA 2 cb tot) : OffRec cb tot (gcdStepW D tr uB wB zA) := by
  refine ⟨fun R u h1 h2 ↦ gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega),
    fun R R' h u hu' ↦ ?_⟩
  have e1 : regVal uB D R = regVal uB D R' := regVal_congr fun i hi ↦ h _ (by omega)
  have e2 : regVal wB D R = regVal wB D R' := regVal_congr fun i hi ↦ h _ (by omega)
  unfold gcdStepW
  rw [e1, e2]
  exact gcdWr_congr _ _ _ _ _ _ _ (h u hu')

theorem gcdUnstepW_offRec {D tr uB wB zA cb tot : Nat} (hu : Disj uB D cb tot)
    (hw : Disj wB D cb tot) (hz : Disj zA 2 cb tot) :
    OffRec cb tot (gcdUnstepW D tr uB wB zA) := by
  refine ⟨fun R u h1 h2 ↦ gcdWr_off _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega),
    fun R R' h u hu' ↦ ?_⟩
  have e1 : regVal uB D R = regVal uB D R' := regVal_congr fun i hi ↦ h _ (by omega)
  have e2 : regVal wB D R = regVal wB D R' := regVal_congr fun i hi ↦ h _ (by omega)
  have e3 : R zA = R' zA := h _ (by omega)
  have e4 : R (zA + 1) = R' (zA + 1) := h _ (by omega)
  unfold gcdUnstepW
  rw [e1, e2, e3, e4]
  exact gcdWr_congr _ _ _ _ _ _ _ (h u hu')

/-- **`iqGcdStep` as a change of the word**: `gcdStep_run` with the two values read from the
word. -/
theorem gcdStep_word (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (D tr uB wB zA zM cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [D, tr, uB, wB, zA, zM, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hzM : zM = zA + 1) (hD : 2 ≤ D)
    (htr : 2 ≤ tr) (htD : tr ≤ D) (hcw1 : D - 1 ≤ cw) (hcw2 : tr ≤ cw)
    (L : GLay D cw rw uB wB zA cB cb0 dim) (hcb1 : cb0 ≤ cb)
    (hcb2 : cb + (D - 1 + tr) ≤ cb0 + rw) (s : WState) (hs : s.pend = none)
    (hZ : ∀ j < 2, s.word (zA + j) = false) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hR : ∀ k < D - 1 + tr, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 6) (.call "iqGcdStep" args (.gen x)) env W s)
      s (D - 1 + tr)
      (gcdStepW D tr uB wB zA (seg cb (D - 1 + tr) (relOut tape s.pos) s.word)) := by
  have e1 : regVal uB D (seg cb (D - 1 + tr) (relOut tape s.pos) s.word) = regVal uB D s.word :=
    regVal_congr fun i hi ↦ seg_out (by have := L.uR; omega)
  have e2 : regVal wB D (seg cb (D - 1 + tr) (relOut tape s.pos) s.word) = regVal wB D s.word :=
    regVal_congr fun i hi ↦ seg_out (by have := L.wR; omega)
  refine Rel.word tape (gcdStep_run ae dim tape dp env W args x D tr uB wB zA zM cB cb cw rw cb0
    hargs hW hzM hD htr htD hcw1 hcw2 L hcb1 hcb2 (regVal uB D s.word) (regVal wB D s.word) s hs
    (fun i hi ↦ (regVal_testBit uB s.word hi).symm)
    (fun i hi ↦ (regVal_testBit wB s.word hi).symm) hZ hC hR) ?_
  unfold gcdStepW
  rw [e1, e2]
  rfl

/-- **`iqGcdUnstep` as a change of the word**: `gcdUnstep_run` with the two values and the two
flags read from the word. -/
theorem gcdUnstep_word (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (D tr uB wB zA zM cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [D, tr, uB, wB, zA, zM, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hzM : zM = zA + 1) (hD : 2 ≤ D)
    (htr : 2 ≤ tr) (htD : tr ≤ D) (hcw1 : D - 1 ≤ cw) (hcw2 : tr ≤ cw)
    (L : GLay D cw rw uB wB zA cB cb0 dim) (hcb1 : cb0 ≤ cb)
    (hcb2 : cb + (D - 1 + tr) ≤ cb0 + rw) (s : WState) (hs : s.pend = none)
    (hC : ∀ j < cw, s.word (cB + j) = false) (hR : ∀ k < D - 1 + tr, s.word (cb + k) = false) :
    Rel tape (exec iqGadgets ae dim true tape (dp + 6) (.call "iqGcdUnstep" args (.gen x)) env W
        s) s (D - 1 + tr)
      (gcdUnstepW D tr uB wB zA (seg cb (D - 1 + tr) (relOut tape s.pos) s.word)) := by
  have e1 : regVal uB D (seg cb (D - 1 + tr) (relOut tape s.pos) s.word) = regVal uB D s.word :=
    regVal_congr fun i hi ↦ seg_out (by have := L.uR; omega)
  have e2 : regVal wB D (seg cb (D - 1 + tr) (relOut tape s.pos) s.word) = regVal wB D s.word :=
    regVal_congr fun i hi ↦ seg_out (by have := L.wR; omega)
  have e3 : seg cb (D - 1 + tr) (relOut tape s.pos) s.word zA = s.word zA :=
    seg_out (by have := L.zR; omega)
  have e4 : seg cb (D - 1 + tr) (relOut tape s.pos) s.word (zA + 1) = s.word (zA + 1) :=
    seg_out (by have := L.zR; omega)
  have hc : tr + (D - 1) = D - 1 + tr := Nat.add_comm _ _
  refine Rel.cast tape (gcdUnstep_run ae dim tape dp env W args x D tr uB wB zA zM cB cb cw rw
    cb0 hargs hW hzM hD htr htD hcw1 hcw2 L hcb1 (by omega) (regVal uB D s.word)
    (regVal wB D s.word) (s.word zA) (s.word (zA + 1)) s hs
    (fun i hi ↦ (regVal_testBit uB s.word hi).symm)
    (fun i hi ↦ (regVal_testBit wB s.word hi).symm) rfl rfl hC
    (fun k hk ↦ hR k (by omega))) hc ?_
  unfold gcdUnstepW
  rw [e1, e2, e3, e4, hc]
  rfl

/-! ## The steps of a group -/

/-- The registers' width at the step of index `i`. -/
def gcdD (n pad i : Nat) : Nat := min (n + 2) (n + pad + 2 - 1000 * i / 1413)

/-- The comparison's width at the step of index `i`. -/
def gcdT (n pad tr i : Nat) : Nat := min tr (n + pad + 2 - 1000 * i / 1413)

theorem gcdDT_bounds {n pad tr i : Nat} (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hi : 1000 * i / 1413 ≤ n + pad) :
    2 ≤ gcdD n pad i ∧ gcdD n pad i ≤ n + 2 ∧ 2 ≤ gcdT n pad tr i ∧ gcdT n pad tr i ≤ tr ∧
      gcdT n pad tr i ≤ gcdD n pad i := by
  unfold gcdD gcdT
  omega

/-- A step in its slot of `n + 2 + tr` records. -/
def gcdStepDesc (n pad tr i : Nat) : Nat → Nat → Desc :=
  slotDesc tape (gcdD n pad i - 1 + gcdT n pad tr i) (n + 2 + tr)

theorem gcdStepDesc_fits {n pad tr i : Nat} (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hi : 1000 * i / 1413 ≤ n + pad) : Desc.Fits (gcdStepDesc tape n pad tr i) :=
  slotDesc_fits tape (by have := gcdDT_bounds htr htn hi; omega)

/-- **The registers of a group**: `u` and `w` on `M` wires, six flags, the carries and the
records, in range and pairwise apart. -/
structure GGLay (M cw rw uB wB zB cB cb dim : Nat) : Prop where
  uLt : uB + M ≤ dim
  wLt : wB + M ≤ dim
  zLt : zB + 6 ≤ dim
  cLt : cB + cw ≤ dim
  rLt : cb + rw ≤ dim
  uW : Disj uB M wB M
  uZ : Disj uB M zB 6
  uC : Disj uB M cB cw
  uR : Disj uB M cb rw
  wZ : Disj wB M zB 6
  wC : Disj wB M cB cw
  wR : Disj wB M cb rw
  zC : Disj zB 6 cB cw
  zR : Disj zB 6 cb rw
  cR : Disj cB cw cb rw

section Lay

variable {dim}
variable {M cw rw uB wB zB cB cb0 : Nat}

/-- The registers of one step of a group. -/
theorem GGLay.step (L : GGLay M cw rw uB wB zB cB cb0 dim) {D zA : Nat} (hD : D ≤ M)
    (hz1 : zB ≤ zA) (hz2 : zA + 2 ≤ zB + 6) : GLay D cw rw uB wB zA cB cb0 dim :=
  { uLt := by have := L.uLt; omega
    wLt := by have := L.wLt; omega
    zLt := by have := L.zLt; omega
    cLt := L.cLt
    rLt := L.rLt
    uW := by have := L.uW; omega
    uZ := by have := L.uZ; omega
    uC := by have := L.uC; omega
    uR := by have := L.uR; omega
    wZ := by have := L.wZ; omega
    wC := by have := L.wC; omega
    wR := by have := L.wR; omega
    zC := by have := L.zC; omega
    zR := by have := L.zR; omega
    cR := L.cR }

/-- **A read through a step**: the other flags, the carries and the records off the step's slot
hold what they held. -/
theorem GGLay.read (L : GGLay M cw rw uB wB zB cB cb0 dim) {D zA sb w : Nat} {F : Word → Word}
    (hD : D ≤ M) (hz1 : zB ≤ zA) (hz2 : zA + 2 ≤ zB + 6) (hF : RecT sb w F) (hsb : cb0 ≤ sb)
    (hsw : sb + w ≤ cb0 + rw) (Z Wn Un : Nat) (g : Word) {u : Nat}
    (hu : (zB ≤ u ∧ u < zB + 6 ∧ (u < zA ∨ zA + 2 ≤ u)) ∨ (cB ≤ u ∧ u < cB + cw) ∨
      (cb0 ≤ u ∧ u < cb0 + rw ∧ (u < sb ∨ sb + w ≤ u))) :
    gcdWr D uB wB zA Z Wn Un (F g) u = g u := by
  rcases hu with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · rw [gcdWr_off _ _ _ _ _ _ _ _ h3 (by have := L.wZ; omega) (by have := L.uZ; omega),
      hF.off _ _ (by have := L.zR; omega)]
  · rw [gcdWr_off _ _ _ _ _ _ _ _ (by have := L.zC; omega) (by have := L.wC; omega)
      (by have := L.uC; omega), hF.off _ _ (by have := L.cR; omega)]
  · rw [gcdWr_off _ _ _ _ _ _ _ _ (by have := L.zR; omega) (by have := L.wR; omega)
      (by have := L.uR; omega), hF.off _ _ h3]

theorem GGLay.readStep (L : GGLay M cw rw uB wB zB cB cb0 dim) {D zA sb w : Nat}
    {F : Word → Word} (hD : D ≤ M) (hz1 : zB ≤ zA) (hz2 : zA + 2 ≤ zB + 6) (hF : RecT sb w F)
    (hsb : cb0 ≤ sb) (hsw : sb + w ≤ cb0 + rw) (tr : Nat) (g : Word) {u : Nat}
    (hu : (zB ≤ u ∧ u < zB + 6 ∧ (u < zA ∨ zA + 2 ≤ u)) ∨ (cB ≤ u ∧ u < cB + cw) ∨
      (cb0 ≤ u ∧ u < cb0 + rw ∧ (u < sb ∨ sb + w ≤ u))) :
    gcdStepW D tr uB wB zA (F g) u = g u :=
  L.read hD hz1 hz2 hF hsb hsw _ _ _ g hu

theorem GGLay.readUnstep (L : GGLay M cw rw uB wB zB cB cb0 dim) {D zA sb w : Nat}
    {F : Word → Word} (hD : D ≤ M) (hz1 : zB ≤ zA) (hz2 : zA + 2 ≤ zB + 6) (hF : RecT sb w F)
    (hsb : cb0 ≤ sb) (hsw : sb + w ≤ cb0 + rw) (tr : Nat) (g : Word) {u : Nat}
    (hu : (zB ≤ u ∧ u < zB + 6 ∧ (u < zA ∨ zA + 2 ≤ u)) ∨ (cB ≤ u ∧ u < cB + cw) ∨
      (cb0 ≤ u ∧ u < cb0 + rw ∧ (u < sb ∨ sb + w ≤ u))) :
    gcdUnstepW D tr uB wB zA (F g) u = g u :=
  L.read hD hz1 hz2 hF hsb hsw _ _ _ g hu

end Lay

/-- **A step of a group**, in its slot of records: `iqGcdStep` at the widths of index `i`, on the
flags `zA` and `zA + 1`. -/
theorem gcdStep_slot (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n pad tr M i uB wB zB zA cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [gcdD n pad i, gcdT n pad tr i, uB, wB, zA, zA + 1, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hi : 1000 * i / 1413 ≤ n + pad) (hM : n + 2 ≤ M) (hcw1 : n + 1 ≤ cw) (hcw2 : tr ≤ cw)
    (L : GGLay M cw rw uB wB zB cB cb0 dim) (hz1 : zB ≤ zA) (hz2 : zA + 2 ≤ zB + 6)
    (hcb1 : cb0 ≤ cb) (hcb2 : cb + (n + 2 + tr) ≤ cb0 + rw) (s : WState) (hs : s.pend = none)
    (hZ : ∀ j < 2, s.word (zA + j) = false) (hC : ∀ j < cw, s.word (cB + j) = false)
    (hR : ∀ k < n + 2 + tr, s.word (cb + k) = false) :
    Shaped (exec iqGadgets ae dim true tape (dp + 6) (.call "iqGcdStep" args (.gen x)) env W s)
      s (gcdStepDesc tape n pad tr i s.pos cb)
      (gcdStepW (gcdD n pad i) (gcdT n pad tr i) uB wB zA
        ((gcdStepDesc tape n pad tr i s.pos cb).F s.word)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gcdDT_bounds htr htn hi
  exact Rel.slot tape (n + 2 + tr) (gcdStep_word ae dim tape dp env W args x _ _ uB wB zA
    (zA + 1) cB cb cw rw cb0 hargs hW rfl h1 h3 h5 (by omega) (by omega)
    (L.step (by omega) hz1 hz2) hcb1 (by omega) s hs hZ hC (fun k hk ↦ hR k (by omega)))

/-- **An inverse step of a group**, in its slot of records. -/
theorem gcdUnstep_slot (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n pad tr M i uB wB zB zA cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [gcdD n pad i, gcdT n pad tr i, uB, wB, zA, zA + 1, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hi : 1000 * i / 1413 ≤ n + pad) (hM : n + 2 ≤ M) (hcw1 : n + 1 ≤ cw) (hcw2 : tr ≤ cw)
    (L : GGLay M cw rw uB wB zB cB cb0 dim) (hz1 : zB ≤ zA) (hz2 : zA + 2 ≤ zB + 6)
    (hcb1 : cb0 ≤ cb) (hcb2 : cb + (n + 2 + tr) ≤ cb0 + rw) (s : WState) (hs : s.pend = none)
    (hC : ∀ j < cw, s.word (cB + j) = false)
    (hR : ∀ k < n + 2 + tr, s.word (cb + k) = false) :
    Shaped (exec iqGadgets ae dim true tape (dp + 6) (.call "iqGcdUnstep" args (.gen x)) env W
        s) s (gcdStepDesc tape n pad tr i s.pos cb)
      (gcdUnstepW (gcdD n pad i) (gcdT n pad tr i) uB wB zA
        ((gcdStepDesc tape n pad tr i s.pos cb).F s.word)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gcdDT_bounds htr htn hi
  exact Rel.slot tape (n + 2 + tr) (gcdUnstep_word ae dim tape dp env W args x _ _ uB wB zA
    (zA + 1) cB cb cw rw cb0 hargs hW rfl h1 h3 h5 (by omega) (by omega)
    (L.step (by omega) hz1 hz2) hcb1 (by omega) s hs hC (fun k hk ↦ hR k (by omega)))

/-! ## The group -/

theorem gcdD_le (n pad i : Nat) : gcdD n pad i ≤ n + 2 := Nat.min_le_left _ _

/-- The interpreter's `min`. -/
theorem ifLt_min (a b : Nat) : (if a < b then a else b) = min a b := by
  split_ifs <;> omega

local macro "evg" : tactic =>
  `(tactic| first
      | (simp [nexpr_eval, gcdD, gcdT, ifLt_min]; done)
      | (simp [nexpr_eval, gcdD, gcdT, ifLt_min]; omega))

/-- The three steps of the group `j`, first step first. -/
def gcdGroupDesc (n pad tr j : Nat) : Nat → Nat → Desc :=
  Desc.then (gcdStepDesc tape n pad tr (3 * j))
    (Desc.then (gcdStepDesc tape n pad tr (3 * j + 1)) (gcdStepDesc tape n pad tr (3 * j + 2)))

/-- The three inverse steps of the group `j`, last step first. -/
def gcdUngroupDesc (n pad tr j : Nat) : Nat → Nat → Desc :=
  Desc.then (gcdStepDesc tape n pad tr (3 * j + 2))
    (Desc.then (gcdStepDesc tape n pad tr (3 * j + 1)) (gcdStepDesc tape n pad tr (3 * j)))

theorem gcdGroupDesc_fits {n pad tr j : Nat} (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hj : 1000 * (3 * j + 2) / 1413 ≤ n + pad) : Desc.Fits (gcdGroupDesc tape n pad tr j) :=
  (gcdStepDesc_fits tape htr htn (by omega)).then
    ((gcdStepDesc_fits tape htr htn (by omega)).then (gcdStepDesc_fits tape htr htn hj))

theorem gcdUngroupDesc_fits {n pad tr j : Nat} (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hj : 1000 * (3 * j + 2) / 1413 ≤ n + pad) : Desc.Fits (gcdUngroupDesc tape n pad tr j) :=
  (gcdStepDesc_fits tape htr htn hj).then
    ((gcdStepDesc_fits tape htr htn (by omega)).then (gcdStepDesc_fits tape htr htn (by omega)))

/-- A group uses three slots of records. -/
theorem gcdGroupDesc_k (n pad tr j p cb : Nat) :
    (gcdGroupDesc tape n pad tr j p cb).k = 3 * (n + 2 + tr) := by
  show n + 2 + tr + (n + 2 + tr + (n + 2 + tr)) = _
  omega

theorem gcdUngroupDesc_k (n pad tr j p cb : Nat) :
    (gcdUngroupDesc tape n pad tr j p cb).k = 3 * (n + 2 + tr) := by
  show n + 2 + tr + (n + 2 + tr + (n + 2 + tr)) = _
  omega

section Lay

variable {dim}
variable {M cw rw uB wB zB cB cb0 : Nat}

/-- The flags' register wires of a group: in range, off the flag wires, and one per flag. -/
theorem GGLay.flags (L : GGLay M cw rw uB wB zB cB cb0 dim) {j : Nat}
    (hjM : (5 * j + 4) / 2 < M) :
    (∀ k < 5, flagWire M j uB wB k < dim) ∧
      (∀ i < 5, ∀ k < 5, zB + i ≠ flagWire M j uB wB k) ∧
      ∀ i < 5, ∀ k < 5, flagWire M j uB wB i = flagWire M j uB wB k → i = k := by
  refine ⟨fun k hk ↦ ?_, fun i hi k hk ↦ ?_, fun i hi k hk e ↦
    flagWire_inj L.uW (by omega) (by omega) e⟩
  · have := flagWire_mem (M := M) (j := j) (uB := uB) (wB := wB) (i := k) (by omega)
    have := L.uLt
    have := L.wLt
    omega
  · have := flagWire_mem (M := M) (j := j) (uB := uB) (wB := wB) (i := k) (by omega)
    have := L.uZ
    have := L.wZ
    omega

/-- **A read through the fetch and the decompression**: the carries and the records hold what
they held. -/
theorem GGLay.readFetch (L : GGLay M cw rw uB wB zB cB cb0 dim) {j : Nat}
    (hjM : (5 * j + 4) / 2 < M) (g : Word) {u : Nat}
    (hu : (cB ≤ u ∧ u < cB + cw) ∨ (cb0 ≤ u ∧ u < cb0 + rw)) :
    d6W zB (fetchW M j uB wB zB g) u = g u := by
  have hz : u < zB ∨ zB + 6 ≤ u := by
    have := L.zC
    have := L.zR
    omega
  unfold d6W fetchW
  rw [seg_out hz]
  refine pairS_off _ _ g 5 (fun i hi ↦ ⟨?_, ?_⟩)
  · have hm := flagWire_mem (M := M) (j := j) (uB := uB) (wB := wB) (i := i) (by omega)
    rcases hu with h | h
    · have := L.uC
      have := L.wC
      omega
    · have := L.uR
      have := L.wR
      omega
  · show u ≠ zB + i
    omega

end Lay

/-- **The word a group leaves**: three steps on the flags from `zB`, the six flags compressed,
five of them stored in the registers. -/
def gcdGroupW (n pad tr M j uB wB zB : Nat) (g : Word) : Word :=
  storeW M j uB wB zB (c6W zB
    (gcdStepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4)
      (gcdStepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2)
        (gcdStepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB g))))

/-- **The word an inverse group leaves**: the flags fetched and decompressed, then the three
inverse steps, last step first. -/
def gcdUngroupW (n pad tr M j uB wB zB : Nat) (g : Word) : Word :=
  gcdUnstepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB
    (gcdUnstepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2)
      (gcdUnstepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4)
        (d6W zB (fetchW M j uB wB zB g))))

set_option maxHeartbeats 4000000 in
/-- **`iqGcdGroup(n, pad, tr, M, j, uB, wB, zB, cB, cb)` on words**, called on the caller's
wires.  From the six flags, the carries and the group's three slots of records clear, the word
is `gcdGroupW` of the word with the records written; a run of releases with no sign. -/
theorem gcdGroup_shaped (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n pad tr M j uB wB zB cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, pad, tr, M, j, uB, wB, zB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hj : 1000 * (3 * j + 2) / 1413 ≤ n + pad) (hM : n + 2 ≤ M) (hjM : (5 * j + 4) / 2 < M)
    (hcw1 : n + 1 ≤ cw) (hcw2 : tr ≤ cw) (L : GGLay M cw rw uB wB zB cB cb0 dim)
    (hcb1 : cb0 ≤ cb) (hcb2 : cb + 3 * (n + 2 + tr) ≤ cb0 + rw) (s : WState)
    (hs : s.pend = none) (hZ : ∀ i < 6, s.word (zB + i) = false)
    (hC : ∀ i < cw, s.word (cB + i) = false)
    (hR : ∀ k < 3 * (n + 2 + tr), s.word (cb + k) = false) :
    Shaped (exec iqGadgets ae dim true tape (dp + 7) (.call "iqGcdGroup" args (.gen x)) env W s)
      s (gcdGroupDesc tape n pad tr j s.pos cb)
      (gcdGroupW n pad tr M j uB wB zB ((gcdGroupDesc tape n pad tr j s.pos cb).F s.word)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqGcdGroup" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 6) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hZ hC hR
  have hi0 : 1000 * (3 * j) / 1413 ≤ n + pad := by omega
  have hi1 : 1000 * (3 * j + 1) / 1413 ≤ n + pad := by omega
  have hD0 : gcdD n pad (3 * j) ≤ M := (gcdD_le n pad _).trans hM
  have hD1 : gcdD n pad (3 * j + 1) ≤ M := (gcdD_le n pad _).trans hM
  have hD2 : gcdD n pad (3 * j + 2) ≤ M := (gcdD_le n pad _).trans hM
  have hS0 : OffRec cb0 rw (gcdStepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB) :=
    gcdStepW_offRec (by have := L.uR; omega) (by have := L.wR; omega) (by have := L.zR; omega)
  have hS1 : OffRec cb0 rw
      (gcdStepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2)) :=
    gcdStepW_offRec (by have := L.uR; omega) (by have := L.wR; omega) (by have := L.zR; omega)
  have hF0 : RecT cb (n + 2 + tr) (gcdStepDesc tape n pad tr (3 * j) pos cb).F :=
    gcdStepDesc_fits tape htr htn hi0 pos cb
  have hF1 : RecT (cb + (n + 2 + tr)) (n + 2 + tr)
      (gcdStepDesc tape n pad tr (3 * j + 1)
        (pos + (gcdStepDesc tape n pad tr (3 * j) pos cb).n) (cb + (n + 2 + tr))).F :=
    gcdStepDesc_fits tape htr htn hi1 _ _
  show Shaped _ _ (gcdGroupDesc tape n pad tr j pos cb)
    (gcdGroupW n pad tr M j uB wB zB ((gcdGroupDesc tape n pad tr j pos cb).F g))
  rw [exec_seq, exec_forRange]
  refine Shaped.then_word
    (f := gcdStepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4)
      (gcdStepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2)
        (gcdStepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB
          ((gcdGroupDesc tape n pad tr j pos cb).F g)))) ?_ ?_
  · show Shaped (runList [0, 1, 2] _ _) _ _ _
    rw [runList_cons]
    refine Shaped.bindOff (A := gcdStepDesc tape n pad tr (3 * j))
      (B := Desc.then (gcdStepDesc tape n pad tr (3 * j + 1))
        (gcdStepDesc tape n pad tr (3 * j + 2))) (cb := cb) (c0 := cb0) (tot := rw)
      (X1 := gcdStepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB)
      (X2 := fun R ↦ gcdStepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4)
        (gcdStepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2) R))
      (gcdStep_slot ae dim tape dp _ (fun u ↦ u) _ _ n pad tr M (3 * j) uB wB zB zB cB cb cw rw
        cb0 ?_ ?_ htr htn hi0 hM hcw1 hcw2 L (Nat.le_refl _) (by omega) hcb1 (by omega)
        ⟨c, g, none, pos⟩ rfl (fun i hi ↦ hZ i (by omega)) hC (fun k hk ↦ hR k (by omega)))
      ?_ hS0
      ((((gcdStepDesc_fits tape htr htn hi1).then (gcdStepDesc_fits tape htr htn hj)) _ _).mono
        (by show cb0 ≤ cb + (n + 2 + tr); omega) (by
          show cb + (n + 2 + tr) + (n + 2 + tr + (n + 2 + tr)) ≤ cb0 + rw
          omega))
    · evg
    · exact fun u ↦ idxVar_eval ae u _
    rw [runList_cons]
    refine Shaped.bindOff (A := gcdStepDesc tape n pad tr (3 * j + 1))
      (B := gcdStepDesc tape n pad tr (3 * j + 2)) (cb := cb + (n + 2 + tr)) (c0 := cb0)
      (tot := rw)
      (X1 := gcdStepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2))
      (X2 := gcdStepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4))
      (gcdStep_slot ae dim tape dp _ (fun u ↦ u) _ _ n pad tr M (3 * j + 1) uB wB zB (zB + 2) cB
        (cb + (n + 2 + tr)) cw rw cb0 ?_ ?_ htr htn hi1 hM hcw1 hcw2 L (by omega) (by omega)
        (by omega) (by omega) ⟨_, _, none, _⟩ rfl
        (fun i hi ↦ (L.readStep hD0 (Nat.le_refl _) (by omega) hF0 hcb1 (by omega) _ g
          (Or.inl ⟨by omega, by omega, by omega⟩)).trans (by
            rw [Nat.add_assoc]
            exact hZ _ (by omega)))
        (fun i hi ↦ (L.readStep hD0 (Nat.le_refl _) (by omega) hF0 hcb1 (by omega) _ g
          (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans (hC i hi))
        (fun k hk ↦ (L.readStep hD0 (Nat.le_refl _) (by omega) hF0 hcb1 (by omega) _ g
          (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))).trans (by
            rw [Nat.add_assoc]
            exact hR _ (by omega))))
      ?_ hS1
      ((gcdStepDesc_fits tape htr htn hj _ _).mono
        (by show cb0 ≤ cb + (n + 2 + tr) + (n + 2 + tr); omega) (by
          show cb + (n + 2 + tr) + (n + 2 + tr) + (n + 2 + tr) ≤ cb0 + rw
          omega))
    · evg
    · exact fun u ↦ idxVar_eval ae u _
    rw [runList_singleton]
    refine gcdStep_slot ae dim tape dp _ (fun u ↦ u) _ _ n pad tr M (3 * j + 2) uB wB zB (zB + 4)
      cB (cb + (n + 2 + tr) + (n + 2 + tr)) cw rw cb0 ?_ ?_ htr htn hj hM hcw1 hcw2 L (by omega)
      (by omega) (by omega) (by omega) ⟨_, _, none, _⟩ rfl
      (fun i hi ↦ (L.readStep hD1 (by omega) (by omega) hF1 (by omega) (by omega) _ _
        (Or.inl ⟨by omega, by omega, by omega⟩)).trans
        ((L.readStep hD0 (Nat.le_refl _) (by omega) hF0 hcb1 (by omega) _ g
          (Or.inl ⟨by omega, by omega, by omega⟩)).trans (by
            rw [Nat.add_assoc]
            exact hZ _ (by omega))))
      (fun i hi ↦ (L.readStep hD1 (by omega) (by omega) hF1 (by omega) (by omega) _ _
        (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans
        ((L.readStep hD0 (Nat.le_refl _) (by omega) hF0 hcb1 (by omega) _ g
          (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans (hC i hi)))
      (fun k hk ↦ (L.readStep hD1 (by omega) (by omega) hF1 (by omega) (by omega) _ _
        (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))).trans
        ((L.readStep hD0 (Nat.le_refl _) (by omega) hF0 hcb1 (by omega) _ g
          (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))).trans (by
            rw [Nat.add_assoc, Nat.add_assoc]
            exact hR _ (by omega))))
    · evg
    · exact fun u ↦ idxVar_eval ae u _
  · obtain ⟨hf1, hf2, hf3⟩ := L.flags hjM
    refine (exec_seq_st iqGadgets ae dim true tape (dp + 5) _ _ _ _ _ (s₁ := _)
      (compress6_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ zB ?_ ?_ L.zLt _ rfl)).trans ?_
    · ev
    · exact fun u ↦ idxVar_eval ae u _
    refine gcdStore_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ M j uB wB zB ?_ ?_
      (by have := L.zLt; omega) hf1 hf2 hf3 _ rfl
    · ev
    · exact fun u ↦ idxVar_eval ae u _

set_option maxHeartbeats 4000000 in
/-- **`iqGcdUngroup(n, pad, tr, M, j, uB, wB, zB, cB, cb)` on words**, called on the caller's
wires.  From the carries and the three slots of records clear, the word is `gcdUngroupW` of the
word with the records written; a run of releases with no sign. -/
theorem gcdUngroup_shaped (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n pad tr M j uB wB zB cB cb cw rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [n, pad, tr, M, j, uB, wB, zB, cB, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (htr : 2 ≤ tr) (htn : tr ≤ n + 2)
    (hj : 1000 * (3 * j + 2) / 1413 ≤ n + pad) (hM : n + 2 ≤ M) (hjM : (5 * j + 4) / 2 < M)
    (hcw1 : n + 1 ≤ cw) (hcw2 : tr ≤ cw) (L : GGLay M cw rw uB wB zB cB cb0 dim)
    (hcb1 : cb0 ≤ cb) (hcb2 : cb + 3 * (n + 2 + tr) ≤ cb0 + rw) (s : WState)
    (hs : s.pend = none) (hC : ∀ i < cw, s.word (cB + i) = false)
    (hR : ∀ k < 3 * (n + 2 + tr), s.word (cb + k) = false) :
    Shaped (exec iqGadgets ae dim true tape (dp + 7) (.call "iqGcdUngroup" args (.gen x)) env W
        s) s (gcdUngroupDesc tape n pad tr j s.pos cb)
      (gcdUngroupW n pad tr M j uB wB zB
        ((gcdUngroupDesc tape n pad tr j s.pos cb).F s.word)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqGcdUngroup" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (dp + 6) env W s hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  obtain ⟨c, g, p, pos⟩ := s
  cases hs
  simp only at hC hR
  have hi0 : 1000 * (3 * j) / 1413 ≤ n + pad := by omega
  have hi1 : 1000 * (3 * j + 1) / 1413 ≤ n + pad := by omega
  have hD1 : gcdD n pad (3 * j + 1) ≤ M := (gcdD_le n pad _).trans hM
  have hD2 : gcdD n pad (3 * j + 2) ≤ M := (gcdD_le n pad _).trans hM
  have hU2 : OffRec cb0 rw
      (gcdUnstepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4)) :=
    gcdUnstepW_offRec (by have := L.uR; omega) (by have := L.wR; omega) (by have := L.zR; omega)
  have hU1 : OffRec cb0 rw
      (gcdUnstepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2)) :=
    gcdUnstepW_offRec (by have := L.uR; omega) (by have := L.wR; omega) (by have := L.zR; omega)
  have hF2 : RecT cb (n + 2 + tr) (gcdStepDesc tape n pad tr (3 * j + 2) pos cb).F :=
    gcdStepDesc_fits tape htr htn hj pos cb
  have hF1 : RecT (cb + (n + 2 + tr)) (n + 2 + tr)
      (gcdStepDesc tape n pad tr (3 * j + 1)
        (pos + (gcdStepDesc tape n pad tr (3 * j + 2) pos cb).n) (cb + (n + 2 + tr))).F :=
    gcdStepDesc_fits tape htr htn hi1 _ _
  have hFD : RecT cb0 rw (gcdUngroupDesc tape n pad tr j pos cb).F :=
    (gcdUngroupDesc_fits tape htr htn hj pos cb).mono hcb1 (by
      rw [gcdUngroupDesc_k]
      exact hcb2)
  obtain ⟨hf1, hf2, hf3⟩ := L.flags hjM
  show Shaped _ _ (gcdUngroupDesc tape n pad tr j pos cb)
    (gcdUngroupW n pad tr M j uB wB zB ((gcdUngroupDesc tape n pad tr j pos cb).F g))
  rw [exec_seq]
  refine Shaped.afterOff (c0 := cb0) (tot := rw) (Y := fetchW M j uB wB zB)
    (X := fun R ↦ gcdUnstepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB
      (gcdUnstepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2)
        (gcdUnstepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4)
          (d6W zB R))))
    (gcdFetch_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ M j uB wB zB ?_ ?_
      (by have := L.zLt; omega) hf1 hf2 hf3 _ rfl) ?_ (fetchW_offRec hjM L.uR L.wR L.zR) hFD
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_seq]
  refine Shaped.afterOff (c0 := cb0) (tot := rw) (Y := d6W zB)
    (X := fun R ↦ gcdUnstepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB
      (gcdUnstepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2)
        (gcdUnstepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4) R)))
    (decompress6_run ae dim tape (dp + 4) _ (fun u ↦ u) _ _ zB ?_ ?_ L.zLt _ rfl) ?_
    (d6W_offRec L.zR) hFD
  · ev
  · exact fun u ↦ idxVar_eval ae u _
  rw [exec_forRange]
  show Shaped (runList [0, 1, 2] _ _) _ _ _
  rw [runList_cons]
  refine Shaped.bindOff (A := gcdStepDesc tape n pad tr (3 * j + 2))
    (B := Desc.then (gcdStepDesc tape n pad tr (3 * j + 1))
      (gcdStepDesc tape n pad tr (3 * j))) (cb := cb) (c0 := cb0) (tot := rw)
    (X1 := gcdUnstepW (gcdD n pad (3 * j + 2)) (gcdT n pad tr (3 * j + 2)) uB wB (zB + 4))
    (X2 := fun R ↦ gcdUnstepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB
      (gcdUnstepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2) R))
    (gcdUnstep_slot ae dim tape dp _ (fun u ↦ u) _ _ n pad tr M (3 * j + 2) uB wB zB (zB + 4) cB
      cb cw rw cb0 ?_ ?_ htr htn hj hM hcw1 hcw2 L (by omega) (by omega) hcb1 (by omega)
      ⟨c, d6W zB (fetchW M j uB wB zB g), none, pos⟩ rfl
      (fun i hi ↦ (L.readFetch hjM g (Or.inl ⟨by omega, by omega⟩)).trans (hC i hi))
      (fun k hk ↦ (L.readFetch hjM g (Or.inr ⟨by omega, by omega⟩)).trans (hR k (by omega))))
    ?_ hU2
    ((((gcdStepDesc_fits tape htr htn hi1).then (gcdStepDesc_fits tape htr htn hi0)) _ _).mono
      (by show cb0 ≤ cb + (n + 2 + tr); omega) (by
        show cb + (n + 2 + tr) + (n + 2 + tr + (n + 2 + tr)) ≤ cb0 + rw
        omega))
  · evg
  · exact fun u ↦ idxVar_eval ae u _
  rw [runList_cons]
  refine Shaped.bindOff (A := gcdStepDesc tape n pad tr (3 * j + 1))
    (B := gcdStepDesc tape n pad tr (3 * j)) (cb := cb + (n + 2 + tr)) (c0 := cb0) (tot := rw)
    (X1 := gcdUnstepW (gcdD n pad (3 * j + 1)) (gcdT n pad tr (3 * j + 1)) uB wB (zB + 2))
    (X2 := gcdUnstepW (gcdD n pad (3 * j)) (gcdT n pad tr (3 * j)) uB wB zB)
    (gcdUnstep_slot ae dim tape dp _ (fun u ↦ u) _ _ n pad tr M (3 * j + 1) uB wB zB (zB + 2) cB
      (cb + (n + 2 + tr)) cw rw cb0 ?_ ?_ htr htn hi1 hM hcw1 hcw2 L (by omega) (by omega)
      (by omega) (by omega) ⟨_, _, none, _⟩ rfl
      (fun i hi ↦ (L.readUnstep hD2 (by omega) (by omega) hF2 hcb1 (by omega) _ _
        (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans
        ((L.readFetch hjM g (Or.inl ⟨by omega, by omega⟩)).trans (hC i hi)))
      (fun k hk ↦ (L.readUnstep hD2 (by omega) (by omega) hF2 hcb1 (by omega) _ _
        (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))).trans
        ((L.readFetch hjM g (Or.inr ⟨by omega, by omega⟩)).trans (by
          rw [Nat.add_assoc]
          exact hR _ (by omega)))))
    ?_ hU1
    ((gcdStepDesc_fits tape htr htn hi0 _ _).mono
      (by show cb0 ≤ cb + (n + 2 + tr) + (n + 2 + tr); omega) (by
        show cb + (n + 2 + tr) + (n + 2 + tr) + (n + 2 + tr) ≤ cb0 + rw
        omega))
  · evg
  · exact fun u ↦ idxVar_eval ae u _
  rw [runList_singleton]
  refine gcdUnstep_slot ae dim tape dp _ (fun u ↦ u) _ _ n pad tr M (3 * j) uB wB zB zB cB
    (cb + (n + 2 + tr) + (n + 2 + tr)) cw rw cb0 ?_ ?_ htr htn hi0 hM hcw1 hcw2 L
    (Nat.le_refl _) (by omega) (by omega) (by omega) ⟨_, _, none, _⟩ rfl
    (fun i hi ↦ (L.readUnstep hD1 (by omega) (by omega) hF1 (by omega) (by omega) _ _
      (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans
      ((L.readUnstep hD2 (by omega) (by omega) hF2 hcb1 (by omega) _ _
        (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans
        ((L.readFetch hjM g (Or.inl ⟨by omega, by omega⟩)).trans (hC i hi))))
    (fun k hk ↦ (L.readUnstep hD1 (by omega) (by omega) hF1 (by omega) (by omega) _ _
      (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))).trans
      ((L.readUnstep hD2 (by omega) (by omega) hF2 hcb1 (by omega) _ _
        (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))).trans
        ((L.readFetch hjM g (Or.inr ⟨by omega, by omega⟩)).trans (by
          rw [Nat.add_assoc, Nat.add_assoc]
          exact hR _ (by omega)))))
  · evg
  · exact fun u ↦ idxVar_eval ae u _

#verify_clean gcdStep_slot
#verify_clean gcdUnstep_slot
#verify_clean gcdGroup_shaped
#verify_clean gcdUngroup_shaped

end FormalRV.Audit.IonQ.Compilation.Run
