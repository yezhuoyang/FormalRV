import FormalRV.Audit.IonQ.Semantic.Compilation.Run.Parts
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdGroup
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdDivStep
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdMulStep

/-!
# The steps of the division and of the multiplication as parts

The modular division `iqGcdDiv` and the multiplication `iqGcdMul` replay the recorded GCD: each
of their steps works on the same operand and accumulator and on the next slot of records.  Here
the steps and the leaves between them are stated as parts (`Run/Parts`), so the two gadgets
compose from them.

* `abStepW`: a step's change of the word, the two registers written from their numbers and from
  the two flags; `divStepW`, `mulStepW`.  `divStepOk`, `mulStepOk`: the words on which the
  step's wrap addition leaves no sign.
* `divPart`, `mulPart`, `gcdDivStep_runs`, `gcdMulStep_runs`: `iqGcdDivStep` and `iqGcdMulStep`
  as parts, each in a slot of `n + 2·kap + del + tau − 2` records.
* `cswapMW`, `cswap_step`: the swap of the two registers under a flag; `cxRegW`,
  `cxRegLoop_run`, `cxReg_step`: the loop of `CX` from the accumulator onto the operand.
* `GDLay`: the registers of the two gadgets; `GDLay.step`.  `GGLay.fetch_step`,
  `GGLay.store_step`, `GGLay.decompress_step`, `GGLay.compress_step`: the leaves on the six
  flags as programs that only change the word.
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
open GEWordContract (setRegN testBit_setRegN)

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

/-- An expression of the program evaluated: by `simp`, with `omega` for what is left. -/
local macro "ev" : tactic =>
  `(tactic| first | (simp [nexpr_eval]; done) | (simp [nexpr_eval]; omega))

/-! ## A step's change of the word -/

/-- **A step's change of the word**: the operand on `[aB, aB + n)` and the accumulator on
`[bB, bB + n + 1)` written from the two flags `zA`, `zM` and the numbers the two registers
hold. -/
def abStepW (n aB bB zA zM : Nat) (fa fb : Bool → Bool → Nat → Nat → Nat) (g : Word) : Word :=
  seg bB (n + 1) (fb (g zA) (g zM) (regVal aB n g) (regVal bB (n + 1) g)).testBit
    (seg aB n (fa (g zA) (g zM) (regVal aB n g) (regVal bB (n + 1) g)).testBit g)

theorem abStepW_off {n aB bB zA zM : Nat} {fa fb : Bool → Bool → Nat → Nat → Nat} (g : Word)
    {u : Nat} (hA : u < aB ∨ aB + n ≤ u) (hB : u < bB ∨ bB + (n + 1) ≤ u) :
    abStepW n aB bB zA zM fa fb g u = g u := by
  unfold abStepW
  rw [seg_out hB, seg_out hA]

theorem abStepW_offRec {n aB bB zA zM cb tot : Nat} {fa fb : Bool → Bool → Nat → Nat → Nat}
    (hA : Disj aB n cb tot) (hB : Disj bB (n + 1) cb tot) (hz : zA < cb ∨ cb + tot ≤ zA)
    (hm : zM < cb ∨ cb + tot ≤ zM) : OffRec cb tot (abStepW n aB bB zA zM fa fb) := by
  refine ⟨fun R u h1 h2 ↦ abStepW_off R (by omega) (by omega), fun R R' h u hu ↦ ?_⟩
  have e1 : regVal aB n R = regVal aB n R' := regVal_congr fun i hi ↦ h _ (by omega)
  have e2 : regVal bB (n + 1) R = regVal bB (n + 1) R' := regVal_congr fun i hi ↦ h _ (by omega)
  unfold abStepW
  rw [e1, e2, h zA hz, h zM hm]
  unfold seg
  split_ifs
  · rfl
  · rfl
  · exact h u hu

/-! ## The step of the division as a part -/

/-- The change of the word by `iqGcdDivStep`. -/
def divStepW (n kap tau fix K aB bB zA zM : Nat) : Word → Word :=
  abStepW n aB bB zA zM
    (fun z m A B ↦ cswapA m A (divAddVal n kap K z A (fixLow n tau fix K z B)))
    (fun z m A B ↦ cswapB n m A (divAddVal n kap K z A (fixLow n tau fix K z B)))

/-- The words on which the wrap addition of `iqGcdDivStep` leaves no sign. -/
def divStepOk (n kap del tau fix K aB bB zA : Nat) (g : Word) : Prop :=
  wrapOk n kap del 0 K (regVal aB n g)
    (xorLow (g zA) n (fixLow n tau fix K (g zA) (regVal bB (n + 1) g)))

theorem divStepDesc_k {kap : Nat} (hkap : 1 ≤ kap) (n del tau fix p cb : Nat) :
    (divStepDesc tape n kap del tau fix p cb).k ≤ n + 2 * kap + del + tau - 2 := by
  unfold divStepDesc
  split_ifs
  · show (n + kap + del - 1) + (kap - 1) ≤ _
    omega
  · show tau + ((n + kap + del - 1) + (kap - 1)) ≤ _
    omega

/-- **`iqGcdDivStep` as a part**, in a slot of `n + 2·kap + del + tau − 2` records. -/
def divPart (n kap del tau fix K aB bB zA zM : Nat) : Part :=
  ⟨Desc.inSlot (divStepDesc tape n kap del tau fix) (n + 2 * kap + del + tau - 2),
    divStepW n kap tau fix K aB bB zA zM, divStepOk n kap del tau fix K aB bB zA,
    n + 2 * kap + del + tau - 2⟩

/-- **`iqGcdDivStep` is the part `divPart`** from its record wire. -/
theorem gcdDivStep_runs (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n kap del tau fix K aB bB cB zA zM cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, tau, fix, K, aB, bB, cB, zA, zM, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n)
    (L : DLay n rw aB bB cB zA cb0 dim) (hm : zM < dim) (hma : zM < aB ∨ aB + n ≤ zM)
    (hmb : zM < bB ∨ bB + (n + 1) ≤ zM) (hmr : zM < cb0 ∨ cb0 + rw ≤ zM)
    (hP : fix ≠ 0 →
      ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0) :
    Runs cB n cb0 rw cb
      (exec iqGadgets ae dim true tape (dp + 9) (.call "iqGcdDivStep" args (.gen x)) env W)
      (divPart tape n kap del tau fix K aB bB zA zM) :=
  { wid := fun _ _ ↦ rfl
    fits := (divStepDesc_fits tape n kap del tau fix).inSlot
      (divStepDesc_k tape (by omega) n del tau fix)
    offR := (abStepW_offRec L.ar L.br L.zr hmr :
      OffRec cb0 rw (divStepW n kap tau fix K aB bB zA zM))
    keepC := fun R u h1 h2 ↦
      (abStepW_off R (by have := L.ac; omega) (by have := L.bc; omega) :
        divStepW n kap tau fix K aB bB zA zM R u = R u)
    run := fun t T hi ht hT hhi hok ↦ by
      have hhi' : cb + (n + 2 * kap + del + tau - 2) ≤ hi := hhi
      have hok' : divStepOk n kap del tau fix K aB bB zA T := hok
      have hF : RecT cb (n + 2 * kap + del + tau - 2)
          (divStepDesc tape n kap del tau fix t.pos cb).F :=
        ((divStepDesc_fits tape n kap del tau fix).inSlot
          (divStepDesc_k tape (by omega) n del tau fix)) t.pos cb
      have hle := hT.le
      have hhl := hT.hi_le
      have e1 : regVal aB n ((divStepDesc tape n kap del tau fix t.pos cb).F t.word) =
          regVal aB n t.word :=
        regVal_congr fun i hi' ↦ hF.off _ _ (by have := L.ar; omega)
      have e2 : regVal bB (n + 1) ((divStepDesc tape n kap del tau fix t.pos cb).F t.word) =
          regVal bB (n + 1) t.word :=
        regVal_congr fun i hi' ↦ hF.off _ _ (by have := L.br; omega)
      have e3 : (divStepDesc tape n kap del tau fix t.pos cb).F t.word zA = t.word zA :=
        hF.off _ _ (by have := L.zr; omega)
      have e4 : (divStepDesc tape n kap del tau fix t.pos cb).F t.word zM = t.word zM :=
        hF.off _ _ (by omega)
      have a1 : regVal aB n t.word = regVal aB n T :=
        regVal_congr fun i hi' ↦ hT.eq _ (by have := L.ar; omega)
      have a2 : regVal bB (n + 1) t.word = regVal bB (n + 1) T :=
        regVal_congr fun i hi' ↦ hT.eq _ (by have := L.br; omega)
      have a3 : t.word zA = T zA := hT.eq _ L.zr
      have h := gcdDivStep_shaped ae dim tape dp env W args x n kap del tau fix K aB bB cB zA
        zM cb rw cb0 hargs hW hkap hk hdel hdw htau htn L hle (by omega) hm hma hmb hmr hP
        (regVal aB n t.word) (regVal bB (n + 1) t.word) t ht
        (fun i hi' ↦ (regVal_testBit _ t.word hi').symm)
        (fun i hi' ↦ (regVal_testBit _ t.word hi').symm) hT.car
        (fun k hk' ↦ hT.clr _ (by omega) (by omega)) (by rw [a1, a2, a3]; exact hok')
      refine Shaped.word (D := Desc.inSlot (divStepDesc tape n kap del tau fix)
        (n + 2 * kap + del + tau - 2) t.pos cb) h ?_
      show _ = divStepW n kap tau fix K aB bB zA zM
        ((divStepDesc tape n kap del tau fix t.pos cb).F t.word)
      unfold divStepW abStepW
      rw [e1, e2, e3, e4] }

/-! ## The step of the multiplication as a part -/

/-- The change of the word by `iqGcdMulStep`. -/
def mulStepW (n kap tau fix K aB bB zA zM : Nat) : Word → Word :=
  abStepW n aB bB zA zM (fun _ m A B ↦ cswapA m A B)
    (fun z m A B ↦ mulStepVal n kap tau fix K z (cswapA m A B) (cswapB n m A B))

/-- The words on which the wrap addition of `iqGcdMulStep` leaves no sign. -/
def mulStepOk (n kap del K aB bB zA zM : Nat) (g : Word) : Prop :=
  wrapOk n kap del 0 K (cswapA (g zM) (regVal aB n g) (regVal bB (n + 1) g))
    (xorLow (!g zA) n
      (doubleVal n kap K (cswapB n (g zM) (regVal aB n g) (regVal bB (n + 1) g))))

theorem mulStepDesc_k {kap : Nat} (hkap : 1 ≤ kap) (n del tau fix p cb : Nat) :
    (mulStepDesc tape n kap del tau fix p cb).k ≤ n + 2 * kap + del + tau - 2 := by
  have h := mulTailDesc_k tape n kap del tau fix (p + 2 * (kap - 1)) (cb + (kap - 1))
  show (kap - 1) + (mulTailDesc tape n kap del tau fix (p + 2 * (kap - 1)) (cb + (kap - 1))).k
    ≤ _
  omega

/-- **`iqGcdMulStep` as a part**, in a slot of `n + 2·kap + del + tau − 2` records. -/
def mulPart (n kap del tau fix K aB bB zA zM : Nat) : Part :=
  ⟨Desc.inSlot (mulStepDesc tape n kap del tau fix) (n + 2 * kap + del + tau - 2),
    mulStepW n kap tau fix K aB bB zA zM, mulStepOk n kap del K aB bB zA zM,
    n + 2 * kap + del + tau - 2⟩

/-- **`iqGcdMulStep` is the part `mulPart`** from its record wire. -/
theorem gcdMulStep_runs (dp : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr)
    (x : GExpr) (n kap del tau fix K aB bB cB zA zM cb rw cb0 : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) =
      [n, kap, del, tau, fix, K, aB, bB, cB, zA, zM, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hkap : 2 ≤ kap) (hk : 2 * kap + 1 ≤ n)
    (hdel : 2 ≤ del) (hdw : del ≤ n) (htau : 2 ≤ tau) (htn : tau + 1 ≤ n)
    (L : DLay n rw aB bB cB zA cb0 dim) (hm : zM < dim) (hma : zM < aB ∨ aB + n ≤ zM)
    (hmb : zM < bB ∨ bB + (n + 1) ≤ zM) (hmr : zM < cb0 ∨ cb0 + rw ≤ zM)
    (hP : fix ≠ 0 →
      ∀ j, n - tau ≤ j → j < n → (2 ^ n - K).testBit j = (2 ^ n - K).testBit 0) :
    Runs cB n cb0 rw cb
      (exec iqGadgets ae dim true tape (dp + 8) (.call "iqGcdMulStep" args (.gen x)) env W)
      (mulPart tape n kap del tau fix K aB bB zA zM) :=
  { wid := fun _ _ ↦ rfl
    fits := (mulStepDesc_fits tape n kap del tau fix).inSlot
      (mulStepDesc_k tape (by omega) n del tau fix)
    offR := (abStepW_offRec L.ar L.br L.zr hmr :
      OffRec cb0 rw (mulStepW n kap tau fix K aB bB zA zM))
    keepC := fun R u h1 h2 ↦
      (abStepW_off R (by have := L.ac; omega) (by have := L.bc; omega) :
        mulStepW n kap tau fix K aB bB zA zM R u = R u)
    run := fun t T hi ht hT hhi hok ↦ by
      have hhi' : cb + (n + 2 * kap + del + tau - 2) ≤ hi := hhi
      have hok' : mulStepOk n kap del K aB bB zA zM T := hok
      have hF : RecT cb (n + 2 * kap + del + tau - 2)
          (mulStepDesc tape n kap del tau fix t.pos cb).F :=
        ((mulStepDesc_fits tape n kap del tau fix).inSlot
          (mulStepDesc_k tape (by omega) n del tau fix)) t.pos cb
      have hle := hT.le
      have hhl := hT.hi_le
      have e1 : regVal aB n ((mulStepDesc tape n kap del tau fix t.pos cb).F t.word) =
          regVal aB n t.word :=
        regVal_congr fun i hi' ↦ hF.off _ _ (by have := L.ar; omega)
      have e2 : regVal bB (n + 1) ((mulStepDesc tape n kap del tau fix t.pos cb).F t.word) =
          regVal bB (n + 1) t.word :=
        regVal_congr fun i hi' ↦ hF.off _ _ (by have := L.br; omega)
      have e3 : (mulStepDesc tape n kap del tau fix t.pos cb).F t.word zA = t.word zA :=
        hF.off _ _ (by have := L.zr; omega)
      have e4 : (mulStepDesc tape n kap del tau fix t.pos cb).F t.word zM = t.word zM :=
        hF.off _ _ (by omega)
      have a1 : regVal aB n t.word = regVal aB n T :=
        regVal_congr fun i hi' ↦ hT.eq _ (by have := L.ar; omega)
      have a2 : regVal bB (n + 1) t.word = regVal bB (n + 1) T :=
        regVal_congr fun i hi' ↦ hT.eq _ (by have := L.br; omega)
      have a3 : t.word zA = T zA := hT.eq _ L.zr
      have a4 : t.word zM = T zM := hT.eq _ hmr
      have h := gcdMulStep_shaped ae dim tape dp env W args x n kap del tau fix K aB bB cB zA
        zM cb rw cb0 hargs hW hkap hk hdel hdw htau htn L hle (by omega) hm hma hmb hP
        (regVal aB n t.word) (regVal bB (n + 1) t.word) t ht
        (fun i hi' ↦ (regVal_testBit _ t.word hi').symm)
        (fun i hi' ↦ (regVal_testBit _ t.word hi').symm) hT.car
        (fun k hk' ↦ hT.clr _ (by omega) (by omega)) (by rw [a1, a2, a3, a4]; exact hok')
      refine Shaped.word (D := Desc.inSlot (mulStepDesc tape n kap del tau fix)
        (n + 2 * kap + del + tau - 2) t.pos cb) h ?_
      show _ = mulStepW n kap tau fix K aB bB zA zM
        ((mulStepDesc tape n kap del tau fix t.pos cb).F t.word)
      unfold mulStepW abStepW
      rw [e1, e2, e3, e4] }

/-! ## The swap under a flag, and the loop of `CX` between the two registers -/

/-- The word with the `n` wires of two registers swapped when the wire `zM` holds. -/
def cswapMW (n zM aB bB : Nat) (g : Word) : Word := cswapW (g zM) aB bB n g

theorem cswapMW_offRec {n zM aB bB cb tot : Nat} (hA : Disj aB n cb tot)
    (hB : Disj bB n cb tot) (hz : zM < cb ∨ cb + tot ≤ zM) :
    OffRec cb tot (cswapMW n zM aB bB) := by
  refine ⟨fun R u h1 h2 ↦ cswapW_off _ R (Nat.le_refl n) (by omega) (by omega),
    fun R R' h u hu ↦ ?_⟩
  unfold cswapMW
  rw [h zM hz]
  cases R' zM
  · rw [cswapW_false, cswapW_false]
    exact h u hu
  · rw [cswapW_true, cswapW_true]
    unfold seg
    split_ifs
    · exact h _ (by omega)
    · exact h _ (by omega)
    · exact h u hu

/-- **`iqCswap(n, zM, aB, bB)` only changes the word.** -/
theorem cswap_step (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (n zM aB bB : Nat) (hargs : args.map (fun e ↦ e.eval env ae) = [n, zM, aB, bB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hA : aB + n ≤ dim) (hB : bB + n ≤ dim)
    (hc : zM < dim) (dAB : Disj aB n bB n) (hcA : zM < aB ∨ aB + n ≤ zM)
    (hcB : zM < bB ∨ bB + n ≤ zM) :
    WordStep (exec iqGadgets ae dim true tape (d + 2) (.call "iqCswap" args (.gen x)) env W)
      (cswapMW n zM aB bB) :=
  fun t ht ↦ cswap_run ae dim tape d env W args x n zM aB bB hargs hW hA hB hc dAB hcA hcB t ht

/-- The word with the register on `[aB, aB + n)` XORed by the one on `[bB, bB + n)`. -/
def cxRegW (bB aB n : Nat) (g : Word) : Word :=
  seg aB n (fun k ↦ xor (g (aB + k)) (g (bB + k))) g

theorem cxRegW_offRec {bB aB n cb tot : Nat} (hA : Disj aB n cb tot) (hB : Disj bB n cb tot) :
    OffRec cb tot (cxRegW bB aB n) :=
  offRec_seg (a := fun R k ↦ xor (R (aB + k)) (R (bB + k))) hA fun R R' h k hk ↦ by
    show xor (R (aB + k)) (R (bB + k)) = xor (R' (aB + k)) (R' (bB + k))
    rw [h _ (by omega), h _ (by omega)]

/-- **A loop of `CX` gates between two registers**, `CX a q` for the loop variable below `n`:
wire `aB + k` is XORed by wire `bB + k`. -/
theorem cxRegLoop_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String) (top a q : GExpr)
    (n bB aB : Nat) (hn : top.eval env ae = n)
    (ha : ∀ k < n, W (a.eval ((v, 0 + k) :: env) ae) = bB + k)
    (hq : ∀ k < n, W (q.eval ((v, 0 + k) :: env) ae) = aB + k) (hA : aB + n ≤ dim)
    (hB : bB + n ≤ dim) (dAB : Disj aB n bB n) (s : WState) (hs : s.pend = none) :
    exec iqGadgets ae dim true tape (d + 1) (.forRange v (.lit 0) top (.CX a q)) env W s =
      .st (s.setWord (cxRegW bB aB n s.word)) := by
  obtain ⟨b, hb⟩ : ∃ b : Nat → Bool, b = fun k ↦ xor (s.word (aB + k)) (s.word (bB + k)) :=
    ⟨_, rfl⟩
  rw [exec_forRange, hn, show (GExpr.lit 0).eval env ae = 0 from rfl, Nat.sub_zero]
  refine (runList_word (s := s) (g := fun k ↦ wr (fun i ↦ aB + i) b k s.word) n
    (fun k hk s' hs' hw' ↦ ?_) hs rfl).trans ?_
  · beta_reduce at hw' ⊢
    have hGt : wr (fun i ↦ aB + i) b k s.word (aB + k) = s.word (aB + k) :=
      wr_off k (fun i hi ↦ by show aB + k ≠ aB + i; omega)
    have hGc : wr (fun i ↦ aB + i) b k s.word (bB + k) = s.word (bB + k) :=
      wr_off k (fun i hi ↦ by show bB + k ≠ aB + i; omega)
    have hbk : b k = xor (s.word (aB + k)) (s.word (bB + k)) := by rw [hb]
    rw [exec_CX iqGadgets ae dim true tape d _ W hs' _ _ (by rw [ha k hk]; omega)
      (by rw [hq k hk]; omega) (by rw [ha k hk, hq k hk]; omega), hq k hk, ha k hk, hw', hGt,
      hGc]
    exact congrArg (fun g ↦ WRun.st (s'.setWord g)) (wr_step k hbk.symm)
  · show WRun.st (s.setWord (wr (fun i ↦ aB + i) b n s.word)) = _
    rw [wr_seg, hb]
    rfl

/-- **The loop `for i < n: CX(bB + i, aB + i)` only changes the word.** -/
theorem cxReg_step (d : Nat) (env : VarEnv) (W : Nat → Nat) (v : String) (top a q : GExpr)
    (n bB aB : Nat) (hn : top.eval env ae = n)
    (ha : ∀ k < n, W (a.eval ((v, 0 + k) :: env) ae) = bB + k)
    (hq : ∀ k < n, W (q.eval ((v, 0 + k) :: env) ae) = aB + k) (hA : aB + n ≤ dim)
    (hB : bB + n ≤ dim) (dAB : Disj aB n bB n) :
    WordStep (exec iqGadgets ae dim true tape (d + 1) (.forRange v (.lit 0) top (.CX a q)) env
      W) (cxRegW bB aB n) :=
  fun t ht ↦ cxRegLoop_run ae dim tape d env W v top a q n bB aB hn ha hq hA hB dAB t ht

/-! ## The registers of the division and of the multiplication -/

/-- **The registers of `iqGcdDiv` and `iqGcdMul`**: the registers of the recorded GCD (the two
registers of `M` wires that hold its flags, the six flag wires from `zB`, `n` carry wires from
`cB`, `rw` records), the operand on `n` wires from `aB` and the accumulator on `n + 1` wires
from `bB`, on the device and apart. -/
structure GDLay (n M rw uB wB zB aB bB cB cb dim : Nat) : Prop where
  gg : GGLay M n rw uB wB zB cB cb dim
  aLt : aB + n ≤ dim
  bLt : bB + (n + 1) ≤ dim
  ab : Disj aB n bB (n + 1)
  ac : Disj aB n cB n
  ar : Disj aB n cb rw
  bc : Disj bB (n + 1) cB n
  br : Disj bB (n + 1) cb rw
  za : Disj zB 6 aB n
  zb : Disj zB 6 bB (n + 1)

section Lay

variable {dim}
variable {n M cw rw uB wB zB aB bB cB cb0 : Nat}

/-- The registers of one step, its first flag the wire `zA` among the six. -/
theorem GDLay.step (L : GDLay n M rw uB wB zB aB bB cB cb0 dim) {zA : Nat} (h1 : zB ≤ zA)
    (h2 : zA < zB + 6) : DLay n rw aB bB cB zA cb0 dim :=
  { aLt := L.aLt
    bLt := L.bLt
    cLt := L.gg.cLt
    zLt := by have := L.gg.zLt; omega
    rLt := L.gg.rLt
    ab := L.ab
    ac := L.ac
    ar := L.ar
    bc := L.bc
    br := L.br
    cr := L.gg.cR
    za := by have := L.za; omega
    zb := by have := L.zb; omega
    zc := by have := L.gg.zC; omega
    zr := by have := L.gg.zR; omega }

end Lay

section Flags

variable {dim}
variable {M cw rw uB wB zB cB cb0 : Nat}

/-- **`iqGcdFetch(M, j, uB, wB, zB)` only changes the word.** -/
theorem GGLay.fetch_step (L : GGLay M cw rw uB wB zB cB cb0 dim) (d : Nat) (env : VarEnv)
    (W : Nat → Nat) (args : List GExpr) (x : GExpr) (j : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [M, j, uB, wB, zB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hjM : (5 * j + 4) / 2 < M) :
    WordStep (exec iqGadgets ae dim true tape (d + 2) (.call "iqGcdFetch" args (.gen x)) env W)
      (fetchW M j uB wB zB) := fun t ht ↦ by
  obtain ⟨hf1, hf2, hf3⟩ := L.flags hjM
  exact gcdFetch_run ae dim tape d env W args x M j uB wB zB hargs hW
    (by have := L.zLt; omega) hf1 hf2 hf3 t ht

/-- **`iqGcdStore(M, j, uB, wB, zB)` only changes the word.** -/
theorem GGLay.store_step (L : GGLay M cw rw uB wB zB cB cb0 dim) (d : Nat) (env : VarEnv)
    (W : Nat → Nat) (args : List GExpr) (x : GExpr) (j : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [M, j, uB, wB, zB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (hjM : (5 * j + 4) / 2 < M) :
    WordStep (exec iqGadgets ae dim true tape (d + 2) (.call "iqGcdStore" args (.gen x)) env W)
      (storeW M j uB wB zB) := fun t ht ↦ by
  obtain ⟨hf1, hf2, hf3⟩ := L.flags hjM
  exact gcdStore_run ae dim tape d env W args x M j uB wB zB hargs hW
    (by have := L.zLt; omega) hf1 hf2 hf3 t ht

/-- **`iqDecompress6(zB)` only changes the word.** -/
theorem GGLay.decompress_step (L : GGLay M cw rw uB wB zB cB cb0 dim) (d : Nat) (env : VarEnv)
    (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (hargs : args.map (fun e ↦ e.eval env ae) = [zB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) :
    WordStep (exec iqGadgets ae dim true tape (d + 2) (.call "iqDecompress6" args (.gen x)) env
      W) (d6W zB) :=
  fun t ht ↦ decompress6_run ae dim tape d env W args x zB hargs hW L.zLt t ht

/-- **`iqCompress6(zB)` only changes the word.** -/
theorem GGLay.compress_step (L : GGLay M cw rw uB wB zB cB cb0 dim) (d : Nat) (env : VarEnv)
    (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (hargs : args.map (fun e ↦ e.eval env ae) = [zB])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) :
    WordStep (exec iqGadgets ae dim true tape (d + 2) (.call "iqCompress6" args (.gen x)) env
      W) (c6W zB) :=
  fun t ht ↦ compress6_run ae dim tape d env W args x zB hargs hW L.zLt t ht

end Flags

#verify_clean gcdDivStep_runs
#verify_clean gcdMulStep_runs
#verify_clean cswapMW_offRec
#verify_clean cxRegLoop_run
#verify_clean GGLay.fetch_step
#verify_clean GGLay.store_step

end FormalRV.Audit.IonQ.Compilation.Run
