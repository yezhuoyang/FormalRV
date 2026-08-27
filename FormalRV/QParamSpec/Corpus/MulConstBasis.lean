/-
  FormalRV.QParamSpec.Corpus.MulConstBasis — ★★★★★★ **MULTIPLY-BY-A-CONSTANT, IN PLACE, SHARED.**

  ⚠⚠ `mulInPlaceConst` and `mulFromLowConst` are declared by BOTH `80_CainXu2026.prog` and
  `60_GE2021.prog`, and their ENTIRE dependency closure — 13 gadgets: `mulAccConst`,
  `mulAccConstLow`, `ctrlAddConst`, `cPrepMasked`, `accYSwapG`, `cxCascade`, `relocAdder`,
  `relocMajChain`, `relocUmaChainRev`, `cuccaroMAJ`, `cuccaroUMA` and the two roots — is
  IDENTICAL in the two files (measured; the one textual difference is a line break in
  `accYSwapG`'s header).  So this is ONE proof serving FOUR rows.

  ★ THE ALGORITHM.  `acc += cst*x`; `swap(reg, acc)`; `acc += (2^bits - cstInv)*reg`.  After the
  swap `reg = cst*x` and `acc = x`, so the third stage computes
  `x - cstInv*cst*x ≡ x - x = 0 (mod 2^bits)` — the accumulator is returned CLEAN and the register
  holds `cst*x`.  `cst*cstInv % 2^bits = 1` is the block's own `requires`, and it is the ONLY place
  that hypothesis is used.

  ⚠ NOTHING HERE MENTIONS A GADGET TABLE.  The lowerings are `rfl` about a particular table and
  live in each paper's lane; everything below is about `BasisFn`s and `Com`s.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.CascadeBasis
import FormalRV.QParamSpec.Corpus.ConstPrepBasis
import FormalRV.QParamSpec.Corpus.RelocAdderBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusMulConst

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusRelocAdder
open FormalRV.QParamSpec.CorpusCascade
open FormalRV.Framework.BaseCom

/-! ## §1 THE MASKED FLIP, AS A BASIS MAP ON AN ARBITRARY STATE

⚠⚠ **`ConstPrepBasis`'s `ctrlFlip_fold_eq` IS NOT USABLE HERE AND THAT IS NOT AN OVERSIGHT.**  It
is stated at the `cPrepMasked` ROW's own encoding — `writeBits … (update (fun _ => false) ctl d)`,
a state that is `false` everywhere except one control and one band.  Inside `mulAccConst` the state
also carries the source register, the accumulator and the carry, so the row's encoding is the wrong
shape.  What is needed is the POINTWISE action on an ARBITRARY `f`, which is what this section is:
one value per band wire, and a frame off the band. -/

/-- one trip of `cPrepMasked`: flip band wire `a + k` by the control, when the mask's bit `k` is
set.  ⚠ Stride ONE — `cPrepMasked`'s band is contiguous. -/
def cmCell (a ctl cst k : Nat) (g : BasisFn) : BasisFn :=
  if Nat.testBit cst k then update g (a + k) (xor (g (a + k)) (g ctl)) else g

/-- `m` trips of it. -/
def cmFold (a ctl cst : Nat) (m : Nat) (f : BasisFn) : BasisFn :=
  (List.range m).foldl (fun g k => cmCell a ctl cst k g) f

theorem cmFold_zero (a ctl cst : Nat) (f : BasisFn) : cmFold a ctl cst 0 f = f := rfl

theorem cmFold_succ (a ctl cst m : Nat) (f : BasisFn) :
    cmFold a ctl cst (m + 1) f = cmCell a ctl cst m (cmFold a ctl cst m f) := by
  simp only [cmFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- ★ **THE FRAME.**  A wire the band does not name is untouched — this is what keeps the CONTROL
readable on every trip, and what keeps the accumulator and the source register intact. -/
theorem cmFold_off (a ctl cst : Nat) (f : BasisFn) :
    ∀ m (w : Nat), (∀ i, i < m → w ≠ a + i) → cmFold a ctl cst m f w = f w := by
  intro m
  induction m with
  | zero => intro w _; rfl
  | succ k ih =>
      intro w hw
      rw [cmFold_succ, cmCell]
      by_cases hb : Nat.testBit cst k
      · rw [if_pos hb, update_neq _ _ _ _ (hw k (by omega))]
        exact ih w (fun i hi => hw i (by omega))
      · rw [if_neg hb]
        exact ih w (fun i hi => hw i (by omega))

/-- ★★★★★ **THE VALUE ON THE BAND.**  Wire `a + j` ends xored with `cst`'s bit `j` AND the
control — for every `j` the fold has reached.

⚠ `hctl` IS LOAD-BEARING: without it the `k`-th trip could read a wire an earlier trip flipped,
and the control would not be the same bit on every trip. -/
theorem cmFold_at (a ctl cst : Nat) (hctl : ∀ i, ctl ≠ a + i) (f : BasisFn) :
    ∀ m (j : Nat), j < m →
      cmFold a ctl cst m f (a + j) = xor (f (a + j)) (Nat.testBit cst j && f ctl) := by
  have hc : ∀ m, cmFold a ctl cst m f ctl = f ctl :=
    fun m => cmFold_off a ctl cst f m ctl (fun i _ => hctl i)
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ k ih =>
      intro j hj
      rw [cmFold_succ]
      simp only [cmCell]
      by_cases hjk : j = k
      · subst hjk
        have hoff := cmFold_off a ctl cst f j (a + j) (fun i _ => by omega)
        by_cases hb : Nat.testBit cst j
        · rw [if_pos hb, update_eq, hc, hoff, hb, Bool.true_and]
        · have hbf : Nat.testBit cst j = false := by simpa using hb
          rw [if_neg hb, hoff, hbf, Bool.false_and, Bool.xor_false]
      · have hjk' : j < k := by omega
        by_cases hb : Nat.testBit cst k
        · rw [if_pos hb, update_neq _ _ _ _ (by omega)]
          exact ih j hjk'
        · rw [if_neg hb]
          exact ih j hjk'

/-! ### §1a THE `Com` SIDE — the fold the lowering produces IS `cmFold` -/

/-- the `Com` `cPrepMasked_lower_gen` hands back, named. -/
noncomputable def cmCom (dim a ctl cst : Nat) (m : Nat) : BaseCom dim :=
  (List.range m).foldl
    (fun acc k => Com.useq acc
      (if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctl (a + k)) else Com.cskip))
    Com.cskip

/-- ★★★★★ **THE PREP IS A BASIS MAP.** -/
theorem cmCom_basis (dim a ctl cst m : Nat) (hctl : ctl < dim)
    (hb : ∀ i, i < m → a + i < dim) (hne : ∀ i, ctl ≠ a + i) (f : BasisFn) :
    c_eval (cmCom dim a ctl cst m) (pureOf dim f) = pureOf dim (cmFold a ctl cst m f) :=
  c_eval_loop_basis
    (fun k => if Nat.testBit cst k then Com.embedU (BaseUCom.CNOT ctl (a + k)) else Com.cskip)
    (fun k g => cmCell a ctl cst k g) (List.range m)
    (fun k hk g => by
      have hk' : k < m := List.mem_range.mp hk
      simp only [cmCell]
      by_cases hbit : Nat.testBit cst k
      · rw [if_pos hbit, if_pos hbit]
        exact c_eval_cx_pure dim ctl (a + k) hctl (hb k hk') (hne k) g
      · rw [if_neg hbit, if_neg hbit]
        rfl)
    f

/-! ## §2 `ctrlAddConst` — PREP, ADD, UNPREP

    gadget ctrlAddConst[q: addBase + bits + 1](bits, cst, ctrlIdx, accBase, addBase):
      cPrepMasked(ctrlIdx, addBase, cst, bits) @ id()
      relocAdder(bits, accBase, addBase) @ id()
      cPrepMasked(ctrlIdx, addBase, cst, bits) @ id()

★★★★★★ **THE SECOND PREP IS WHY THE ADDEND BAND COMES BACK CLEAN.**  `relocAdder` RESTORES its
addend (`relocated_addendRestored`), so after the add the band still holds `f ctl · cst`; xoring
the same mask a second time returns it to zero.  Nothing about the adder is re-proved here — the
three facts used are `relocated_sumCorrect`, `relocated_addendRestored` and
`relocated_ancRestored`, each taking an ARBITRARY `f`.

⚠ THE CONTROL MUST LIE BELOW THE WHOLE BLOCK (`ctl < accBase`).  It is read on every prep trip and
must survive the adder; `relocated_frame` gives that for `w < accBase`, and `ctl ≠ addBase + i`
(which the prep needs) follows from the same bound.  In `mulAccConst` the control is
`srcBase + i`, and `regBase + bits ≤ accBase` is the block's own `requires`. -/

/-- the adder's `Gate`, at this block's two bases — exactly what `relocAdder` lowers to. -/
def cacGate (bits accBase addBase : Nat) : Gate :=
  Gate.seq (ascGate (relocMajGt bits accBase addBase) bits)
    (ascGate (relocUmaGt bits accBase addBase) bits)

/-- the `Com` `ctrlAddConst` lowers to.

⚠⚠ **RIGHT-NESTED.**  Three statements in a gadget body elaborate to `seq s1 (seq s2 s3)`, NOT
`seq (seq s1 s2) s3` — measured off the parsed body, not assumed.  The ACTION is the same either
way (composition is associative) but the `Com` TERM is not, and `c_eval_useq_basis` matches on the
term. -/
noncomputable def cacCom (dim bits cst ctl accBase addBase : Nat) : BaseCom dim :=
  Com.useq (cmCom dim addBase ctl cst bits)
    (Com.useq (gateCom dim (cacGate bits accBase addBase))
      (cmCom dim addBase ctl cst bits))

/-- its action. -/
noncomputable def cacAct (bits cst ctl accBase addBase : Nat) (f : BasisFn) : BasisFn :=
  cmFold addBase ctl cst bits
    (FormalRV.BQAlgo.Gate.applyNat (cacGate bits accBase addBase)
      (cmFold addBase ctl cst bits f))

theorem cacCom_basis (dim bits cst ctl accBase addBase : Nat)
    (hctl : ctl < dim) (hband : ∀ i, i < bits → addBase + i < dim)
    (hne : ∀ i, ctl ≠ addBase + i)
    (hwt : FormalRV.BQAlgo.Gate.WellTyped dim (cacGate bits accBase addBase)) (f : BasisFn) :
    c_eval (cacCom dim bits cst ctl accBase addBase) (pureOf dim f)
      = pureOf dim (cacAct bits cst ctl accBase addBase f) := by
  simp only [cacCom, cacAct]
  -- ⚠ BOTH acts given EXPLICITLY.  `c_eval_useq_basis` splits the goal's action as `a2 (a1 f)`,
  --   and recovering that split from a three-stage composite is higher-order unification: left to
  --   Lean it does not fire, and the error names the composite rather than the split.
  refine c_eval_useq_basis _ _
    (fun g => cmFold addBase ctl cst bits g)
    (fun g => cmFold addBase ctl cst bits
      (FormalRV.BQAlgo.Gate.applyNat (cacGate bits accBase addBase) g)) ?_ ?_ f
  · exact fun g => cmCom_basis dim addBase ctl cst bits hctl hband hne g
  · intro g
    exact c_eval_useq_basis _ _
      (fun h => FormalRV.BQAlgo.Gate.applyNat (cacGate bits accBase addBase) h)
      (fun h => cmFold addBase ctl cst bits h)
      (fun h => c_eval_gateCom _ hwt h)
      (fun h => cmCom_basis dim addBase ctl cst bits hctl hband hne h) g

/-- ★★★★★★ **WHAT ONE CONTROLLED CONSTANT ADD DOES**, in the four facts the fold above it needs:
the accumulator gains `f ctl · cst`, the addend band and the carry come back CLEAN, and everything
outside the block is untouched. -/
theorem cacAct_spec (bits cst ctl accBase addBase v : Nat)
    (hv : accBase + bits ≤ addBase) (hctl : ctl < accBase) (hcst : cst < 2 ^ bits)
    (f : BasisFn)
    (hclean : ∀ j, j < bits → f (addBase + j) = false)
    (hcar : f (addBase + bits) = false)
    (hacc : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits f = v) :
    FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits
        (cacAct bits cst ctl accBase addBase f)
      = (v + (if f ctl then cst else 0)) % 2 ^ bits
  ∧ (∀ j, j < bits → cacAct bits cst ctl accBase addBase f (addBase + j) = false)
  ∧ cacAct bits cst ctl accBase addBase f (addBase + bits) = false
  ∧ (∀ w, w < accBase ∨ addBase + bits < w →
      cacAct bits cst ctl accBase addBase f w = f w) := by
  have hne : ∀ i, ctl ≠ addBase + i := fun i => by omega
  set g1 : BasisFn := cmFold addBase ctl cst bits f with hg1
  -- ★ AFTER THE FIRST PREP
  have hg1off : ∀ w, (∀ i, i < bits → w ≠ addBase + i) → g1 w = f w :=
    fun w hw => cmFold_off addBase ctl cst f bits w hw
  have hg1ctl : g1 ctl = f ctl := hg1off ctl (fun i _ => hne i)
  have hg1band : ∀ j, j < bits → g1 (addBase + j) = (Nat.testBit cst j && f ctl) := by
    intro j hj
    rw [hg1, cmFold_at addBase ctl cst hne f bits j hj, hclean j hj, Bool.false_xor]
  have hg1car : g1 (addBase + bits) = false := by
    rw [hg1off _ (fun i _ => by omega)]; exact hcar
  have hg1acc : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits g1 = v := by
    rw [FormalRV.BQAlgo.decodeReg_ext _ bits g1 f (fun i hi => hg1off _ (fun k _ => by omega))]
    exact hacc
  have hmask : ∀ j, j < bits →
      g1 (addBase + j) = Nat.testBit (if f ctl then cst else 0) j := by
    intro j hj
    rw [hg1band j hj]
    cases hd : f ctl <;> simp
  have hmlt : (if f ctl then cst else 0) < 2 ^ bits := by
    cases f ctl <;> simp [hcst]
  have hg1add : FormalRV.BQAlgo.decodeReg (fun i => addBase + i) bits g1
      = (if f ctl then cst else 0) := by
    rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ bits _ _ hmask]
    exact Nat.mod_eq_of_lt hmlt
  -- ★ AFTER THE ADD — three quoted theorems, each at an ARBITRARY `f`
  set g2 : BasisFn := FormalRV.BQAlgo.Gate.applyNat (cacGate bits accBase addBase) g1 with hg2
  have hbridge : g2 = FormalRV.BQAlgo.Gate.applyNat
      (FormalRV.BQAlgo.relocatedAdderCircuit accBase addBase bits) g1 := by
    rw [hg2, cacGate]; funext w; rw [relocAdder_applyNat accBase addBase bits hv]
  have hg2acc : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits g2
      = (v + (if f ctl then cst else 0)) % 2 ^ bits := by
    rw [hbridge, FormalRV.BQAlgo.relocated_sumCorrect bits accBase addBase g1 hv hg1car,
      hg1acc, hg1add]
  have hg2add : ∀ j, j < bits → g2 (addBase + j) = g1 (addBase + j) := by
    intro j hj
    rw [hbridge]
    exact FormalRV.BQAlgo.relocated_addendRestored bits accBase addBase g1 hv j hj
  have hg2car : g2 (addBase + bits) = false := by
    rw [hbridge]
    exact FormalRV.BQAlgo.relocated_ancRestored bits accBase addBase g1 hv hg1car
  have hg2off : ∀ w, w < accBase ∨ addBase + bits < w → g2 w = g1 w := by
    intro w hw
    rw [hbridge]
    exact FormalRV.BQAlgo.relocated_frame bits accBase addBase g1 w hv
      (by unfold FormalRV.BQAlgo.inBlock; omega)
  have hg2ctl : g2 ctl = f ctl := by rw [hg2off ctl (Or.inl hctl), hg1ctl]
  -- ★ AFTER THE SECOND PREP
  show FormalRV.BQAlgo.decodeReg _ bits (cmFold addBase ctl cst bits g2) = _
     ∧ (∀ j, j < bits → cmFold addBase ctl cst bits g2 (addBase + j) = false)
     ∧ cmFold addBase ctl cst bits g2 (addBase + bits) = false
     ∧ ∀ w, w < accBase ∨ addBase + bits < w → cmFold addBase ctl cst bits g2 w = f w
  have hg3off : ∀ w, (∀ i, i < bits → w ≠ addBase + i) →
      cmFold addBase ctl cst bits g2 w = g2 w :=
    fun w hw => cmFold_off addBase ctl cst g2 bits w hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [FormalRV.BQAlgo.decodeReg_ext _ bits _ g2 (fun i hi => hg3off _ (fun k _ => by omega))]
    exact hg2acc
  · intro j hj
    rw [cmFold_at addBase ctl cst hne g2 bits j hj, hg2ctl, hg2add j hj, hg1band j hj]
    cases hd : f ctl <;> simp
  · rw [hg3off _ (fun i _ => by omega)]; exact hg2car
  · intro w hw
    rw [hg3off w (fun i _ => by omega), hg2off w hw]
    exact hg1off w (fun i _ => by omega)


/-! ## §3 `mulAccConst` — `acc += cst * src`, ONE CONTROLLED ADD PER SOURCE BIT

    gadget mulAccConst[q: addBase + bits + 1](bits, cst, srcBase, accBase, addBase):
      for 0 ≤ i < bits:
        ctrlAddConst(bits, (cst*2^i)%2^bits, srcBase + i, accBase, addBase) @ id()

★★ **THE TRIP COUNT IS A PARAMETER HERE, AND THAT IS ONE PROOF SERVING TWO GADGETS.**
`mulAccConstLow` is the same body with `for 0 ≤ i < low`; the `.prog` comment beside it says the
two families are deliberately kept apart, and at the CIRCUIT level they are — but the invariant is
the same fold, so it is stated at an arbitrary `T` and instantiated at `bits` and at `low`. -/

/-- the running accumulator value, exactly as the circuit computes it: one `% 2^bits` per trip,
because each `relocAdder` truncates.

⚠ `v` IS THE STARTING ACCUMULATOR AND IT IS NOT ALWAYS ZERO.  `mulInPlaceConst`'s THIRD stage runs
this fold on an accumulator already holding `x` (the swap put it there), so a `v = 0` version would
not compose — the one place the whole development would have had to be redone. -/
def macSum (bits cst x v : Nat) : Nat → Nat
  | 0     => v
  | T + 1 => (macSum bits cst x v T + (if Nat.testBit x T then (cst * 2 ^ T) % 2 ^ bits else 0))
               % 2 ^ bits

/-- ★ **PEELING A TOP BIT OFF A TRUNCATION** — derived from `decodeReg`'s own two lemmas rather
than hunted for in `Nat`: `decodeReg` at the identity index IS `M % 2^n` when the state is `M`'s
bits, and `decodeReg_succ_eq` peels the top cell. -/
theorem mod_two_pow_succ (M n : Nat) :
    M % 2 ^ (n + 1) = M % 2 ^ n + (if Nat.testBit M n then 2 ^ n else 0) := by
  have h1 := FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit (fun i => i) (n + 1) M
    (fun w => Nat.testBit M w) (fun _ _ => rfl)
  have h2 := FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit (fun i => i) n M
    (fun w => Nat.testBit M w) (fun _ _ => rfl)
  have h3 := FormalRV.BQAlgo.BabbushQROM.decodeReg_succ_eq (fun i => i) n
    (fun w => Nat.testBit M w)
  rw [← h1, ← h2, h3]

/-- ★★★★★★ **THE RUNNING SUM IS THE TRUNCATED PRODUCT OF THE LOW `T` BITS.**  This is the whole
arithmetic content of `mulAccConst`, and it holds at EVERY `T` — which is what lets `mulFromLowConst`
loop over `low < bits` and still be right about `cst * x` when `x < 2^low`. -/
theorem macSum_eq (bits cst x v : Nat) (hv : v < 2 ^ bits) :
    ∀ T, macSum bits cst x v T = (v + cst * (x % 2 ^ T)) % 2 ^ bits := by
  have hkey : ∀ A B : Nat, (A % 2 ^ bits + B % 2 ^ bits) % 2 ^ bits = (A + B) % 2 ^ bits :=
    fun A B => (Nat.add_mod A B (2 ^ bits)).symm
  intro T
  induction T with
  | zero => simp [macSum, Nat.mod_one, Nat.mod_eq_of_lt hv]
  | succ k ih =>
      rw [macSum, ih, mod_two_pow_succ x k, Nat.mul_add, ← Nat.add_assoc]
      cases hbit : Nat.testBit x k
      · simp only [Bool.false_eq_true, if_false, Nat.add_zero, Nat.mul_zero]
        exact Nat.mod_mod_of_dvd _ dvd_rfl
      · simp only [if_true]
        exact hkey _ _

/-- the `Com` the loop lowers to. -/
noncomputable def macCom (dim bits cst srcBase accBase addBase T : Nat) : BaseCom dim :=
  (List.range T).foldl
    (fun acc i => Com.useq acc
      (cacCom dim bits ((cst * 2 ^ i) % 2 ^ bits) (srcBase + i) accBase addBase))
    Com.cskip

/-- its action. -/
noncomputable def macAct (bits cst srcBase accBase addBase T : Nat) (f : BasisFn) : BasisFn :=
  (List.range T).foldl
    (fun g i => cacAct bits ((cst * 2 ^ i) % 2 ^ bits) (srcBase + i) accBase addBase g) f

/-- ★ one more trip.  ⚠ `macAct` folds over `List.range`, which does NOT peel definitionally —
`List.range_succ` is a real step, and every consumer needs it. -/
theorem macAct_succ (bits cst srcBase accBase addBase k : Nat) (f : BasisFn) :
    macAct bits cst srcBase accBase addBase (k + 1) f
      = cacAct bits ((cst * 2 ^ k) % 2 ^ bits) (srcBase + k) accBase addBase
          (macAct bits cst srcBase accBase addBase k f) := by
  simp only [macAct, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem macCom_basis (dim bits cst srcBase accBase addBase T : Nat)
    (hsrc : ∀ i, i < T → srcBase + i < dim)
    (hband : ∀ i, i < bits → addBase + i < dim)
    (hne : ∀ i, i < T → ∀ j, srcBase + i ≠ addBase + j)
    (hwt : FormalRV.BQAlgo.Gate.WellTyped dim (cacGate bits accBase addBase)) (f : BasisFn) :
    c_eval (macCom dim bits cst srcBase accBase addBase T) (pureOf dim f)
      = pureOf dim (macAct bits cst srcBase accBase addBase T f) :=
  c_eval_loop_basis
    (fun i => cacCom dim bits ((cst * 2 ^ i) % 2 ^ bits) (srcBase + i) accBase addBase)
    (fun i g => cacAct bits ((cst * 2 ^ i) % 2 ^ bits) (srcBase + i) accBase addBase g)
    (List.range T)
    (fun i hi g => cacCom_basis dim bits _ (srcBase + i) accBase addBase
      (hsrc i (List.mem_range.mp hi)) hband (fun j => hne i (List.mem_range.mp hi) j) hwt g)
    f

/-- ★★★★★★ **THE MULTIPLY-ACCUMULATE INVARIANT.**  After `T` trips the accumulator holds the
truncated product of `cst` with the source's low `T` bits, the addend band and the carry are CLEAN,
and everything outside the block — the SOURCE REGISTER above all — is untouched.

⚠ THE FOURTH CONJUNCT IS NOT DECORATION.  It is what keeps `f (srcBase + i)` readable on trip `i`
after `i` earlier trips have written the accumulator, and it is the reason `srcBase + bits ≤ accBase`
appears in the block's `requires`. -/
theorem macAct_spec (bits cst srcBase accBase addBase x : Nat)
    (hv : accBase + bits ≤ addBase) (hsrc : srcBase + bits ≤ accBase)
    (f : BasisFn)
    (hclean : ∀ j, j < bits → f (addBase + j) = false)
    (hcar : f (addBase + bits) = false)
    (v : Nat) (hacc0 : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits f = v)
    (hsrcbits : ∀ i, i < bits → f (srcBase + i) = Nat.testBit x i) :
    ∀ T, T ≤ bits →
      FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits
          (macAct bits cst srcBase accBase addBase T f) = macSum bits cst x v T
    ∧ (∀ j, j < bits → macAct bits cst srcBase accBase addBase T f (addBase + j) = false)
    ∧ macAct bits cst srcBase accBase addBase T f (addBase + bits) = false
    ∧ (∀ w, w < accBase ∨ addBase + bits < w →
        macAct bits cst srcBase accBase addBase T f w = f w) := by
  intro T
  induction T with
  | zero =>
      intro _
      exact ⟨hacc0, hclean, hcar, fun _ _ => rfl⟩
  | succ k ih =>
      intro hk
      obtain ⟨iha, ihb, ihc, ihd⟩ := ih (by omega)
      have hkb : k < bits := by omega
      have hstep := macAct_succ bits cst srcBase accBase addBase k f
      have hctlv : macAct bits cst srcBase accBase addBase k f (srcBase + k)
          = Nat.testBit x k := by
        rw [ihd _ (Or.inl (by omega))]; exact hsrcbits k hkb
      obtain ⟨ca, cb, cc, cd⟩ := cacAct_spec bits ((cst * 2 ^ k) % 2 ^ bits) (srcBase + k)
        accBase addBase (macSum bits cst x v k) hv (by omega)
        (Nat.mod_lt _ (Nat.two_pow_pos bits)) _ ihb ihc iha
      rw [hctlv] at ca
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstep, ca, macSum]
      · rw [hstep]; exact cb
      · rw [hstep]; exact cc
      · intro w hw
        rw [hstep, cd w hw]
        exact ihd w hw


/-! ## §4 `accYSwapG` AT STRIDE ONE — THREE CASCADES ARE A SWAP

    gadget cxCascade[…](n, cStride, cBase, tStride, tBase):
      for 0 ≤ i < n:  CX(cBase + cStride*i, tBase + tStride*i)

    gadget accYSwapG[…](bits, aBase, aStride, yBase, yStride):
      cxCascade(bits, aStride, aBase, yStride, yBase) @ id()
      cxCascade(bits, yStride, yBase, aStride, aBase) @ id()
      cxCascade(bits, aStride, aBase, yStride, yBase) @ id()

★ `mulInPlaceConst` calls it as `accYSwapG(bits, regBase, 1, accBase, 1)`, so only STRIDE ONE is
developed here — the general-stride cascade is a different row (`70_Gidney2025.prog`'s `cxCascade`)
and belongs with it. -/

/-- one cascade at stride one: `tB + i ^= cB + i`, for `m` wires.

⚠ **THIS IS `Corpus.CascadeBasis`'s CASCADE AT `cS = tS = 1`, AND IT SAYS SO IN THE DEFINITION.**
`70_Gidney2025.prog`'s `cxCascade` needs the general-stride version; `accYSwapG` (both papers)
needs only this one.  Defining it as the INSTANCE rather than re-running the induction is what
stops the two from drifting — and the CROSS-INDEX separation the general lemma demands is exactly
what `70_Gidney2025.prog`'s `requires` was missing. -/
def cascFold (cB tB : Nat) (m : Nat) (f : BasisFn) : BasisFn := cascActS cB 1 tB 1 m f

theorem cascFold_succ (cB tB m : Nat) (f : BasisFn) :
    cascFold cB tB (m + 1) f
      = update (cascFold cB tB m f) (tB + m)
          (xor (cascFold cB tB m f (tB + m)) (cascFold cB tB m f (cB + m))) := by
  simp only [cascFold, cascActS_succ, Nat.one_mul]

theorem cascFold_off (cB tB : Nat) (f : BasisFn) :
    ∀ m (w : Nat), (∀ i, i < m → w ≠ tB + i) → cascFold cB tB m f w = f w := by
  intro m w hw
  exact cascActS_off cB 1 tB 1 f m w (fun i hi => by simpa [Nat.one_mul] using hw i hi)

theorem cascFold_at (cB tB : Nat) (f : BasisFn) :
    ∀ m (j : Nat), j < m → (∀ i k, i < m → k < m → cB + i ≠ tB + k) →
      cascFold cB tB m f (tB + j) = xor (f (tB + j)) (f (cB + j)) := by
  intro m j hj hd
  have h := cascActS_at cB 1 tB 1 f m j hj
    (fun i k hi hk => by simpa [Nat.one_mul] using hd i k hi hk)
    (fun i k hi hk hne => by simp only [Nat.one_mul]; omega)
  simpa [Nat.one_mul] using h

/-- ★ the fold form, which `c_eval_loop_basis` produces. -/
theorem cascFold_foldl (cB tB : Nat) (f : BasisFn) :
    ∀ m, cascFold cB tB m f
      = (List.range m).foldl
          (fun g i => update g (tB + i) (xor (g (tB + i)) (g (cB + i)))) f := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih,
        cascFold_succ]

/-- the three cascades, in the order the gadget body writes them. -/
def swapAct (aB yB m : Nat) (f : BasisFn) : BasisFn :=
  cascFold aB yB m (cascFold yB aB m (cascFold aB yB m f))

/-- ★★★★★★ **THREE CASCADES SWAP THE TWO BANDS**, wire by wire — the ordinary XOR swap, and the
reason `mulInPlaceConst` needs no extra register. -/
theorem swapAct_bands (aB yB m : Nat)
    (hdisj : ∀ i k, i < m → k < m → aB + i ≠ yB + k) (f : BasisFn) :
    (∀ j, j < m → swapAct aB yB m f (aB + j) = f (yB + j))
  ∧ (∀ j, j < m → swapAct aB yB m f (yB + j) = f (aB + j)) := by
  have hdisj' : ∀ i k, i < m → k < m → yB + i ≠ aB + k :=
    fun i k hi hk h => hdisj k i hk hi h.symm
  set s1 : BasisFn := cascFold aB yB m f with hs1
  set s2 : BasisFn := cascFold yB aB m s1 with hs2
  have h1a : ∀ j, j < m → s1 (aB + j) = f (aB + j) :=
    fun j hj => cascFold_off aB yB f m (aB + j) (fun i hi => hdisj j i hj hi)
  have h1y : ∀ j, j < m → s1 (yB + j) = xor (f (yB + j)) (f (aB + j)) :=
    fun j hj => cascFold_at aB yB f m j hj hdisj
  have h2y : ∀ j, j < m → s2 (yB + j) = s1 (yB + j) :=
    fun j hj => cascFold_off yB aB s1 m (yB + j) (fun i hi => hdisj' j i hj hi)
  have h2a : ∀ j, j < m → s2 (aB + j) = xor (s1 (aB + j)) (s1 (yB + j)) :=
    fun j hj => cascFold_at yB aB s1 m j hj hdisj'
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [swapAct, ← hs1, ← hs2,
      cascFold_off aB yB s2 m (aB + j) (fun i hi => hdisj j i hj hi),
      h2a j hj, h1a j hj, h1y j hj]
    cases f (aB + j) <;> cases f (yB + j) <;> rfl
  · rw [swapAct, ← hs1, ← hs2, cascFold_at aB yB s2 m j hj hdisj, h2y j hj, h1y j hj,
      h2a j hj, h1a j hj, h1y j hj]
    cases f (aB + j) <;> cases f (yB + j) <;> rfl

theorem swapAct_off (aB yB m : Nat) (f : BasisFn) (w : Nat)
    (ha : ∀ i, i < m → w ≠ aB + i) (hy : ∀ i, i < m → w ≠ yB + i) :
    swapAct aB yB m f w = f w := by
  rw [swapAct, cascFold_off aB yB _ m w hy, cascFold_off yB aB _ m w ha,
    cascFold_off aB yB f m w hy]

/-- the `Com` a stride-one cascade lowers to. -/
noncomputable def cascCom (dim cB tB m : Nat) : BaseCom dim :=
  (List.range m).foldl
    (fun acc i => Com.useq acc (Com.embedU (BaseUCom.CNOT (cB + i) (tB + i)))) Com.cskip

theorem cascCom_basis (dim cB tB m : Nat)
    (hc : ∀ i, i < m → cB + i < dim) (ht : ∀ i, i < m → tB + i < dim)
    (hdisj : ∀ i k, i < m → k < m → cB + i ≠ tB + k) (f : BasisFn) :
    c_eval (cascCom dim cB tB m) (pureOf dim f) = pureOf dim (cascFold cB tB m f) := by
  rw [cascFold_foldl]
  exact c_eval_loop_basis (fun i => Com.embedU (BaseUCom.CNOT (cB + i) (tB + i)))
    (fun i g => update g (tB + i) (xor (g (tB + i)) (g (cB + i)))) (List.range m)
    (fun i hi g => c_eval_cx_pure dim (cB + i) (tB + i) (hc i (List.mem_range.mp hi))
      (ht i (List.mem_range.mp hi))
      (hdisj i i (List.mem_range.mp hi) (List.mem_range.mp hi)) g) f

/-- the `Com` `accYSwapG` lowers to.  ⚠ RIGHT-nested, like every three-statement body. -/
noncomputable def swapCom (dim aB yB m : Nat) : BaseCom dim :=
  Com.useq (cascCom dim aB yB m) (Com.useq (cascCom dim yB aB m) (cascCom dim aB yB m))

theorem swapCom_basis (dim aB yB m : Nat)
    (ha : ∀ i, i < m → aB + i < dim) (hy : ∀ i, i < m → yB + i < dim)
    (hdisj : ∀ i k, i < m → k < m → aB + i ≠ yB + k) (f : BasisFn) :
    c_eval (swapCom dim aB yB m) (pureOf dim f) = pureOf dim (swapAct aB yB m f) := by
  have hdisj' : ∀ i k, i < m → k < m → yB + i ≠ aB + k :=
    fun i k hi hk h => hdisj k i hk hi h.symm
  simp only [swapCom, swapAct]
  refine c_eval_useq_basis _ _
    (fun g => cascFold aB yB m g)
    (fun g => cascFold aB yB m (cascFold yB aB m g)) ?_ ?_ f
  · exact fun g => cascCom_basis dim aB yB m ha hy hdisj g
  · intro g
    exact c_eval_useq_basis _ _ (fun h => cascFold yB aB m h) (fun h => cascFold aB yB m h)
      (fun h => cascCom_basis dim yB aB m hy ha hdisj' h)
      (fun h => cascCom_basis dim aB yB m ha hy hdisj h) g


/-! ## §5 `mulInPlaceConst` / `mulFromLowConst` — THE THREE STAGES

    gadget mulInPlaceConst[…](bits, cst, cstInv, regBase, accBase, addBase):
      mulAccConst(bits, cst, regBase, accBase, addBase) @ id()
      accYSwapG(bits, regBase, 1, accBase, 1) @ id()
      mulAccConst(bits, (2^bits - cstInv)%2^bits, regBase, accBase, addBase) @ id()

★ `mulFromLowConst` is the SAME body with `mulAccConstLow(bits, low, …)` in the first stage, so the
first stage's trip count is a parameter `T` below and the two gadgets differ by `T = bits` vs
`T = low`.  Nothing else about them differs. -/

/-- ★★★★★★ **THE INVERSE CANCELS** — the one place `cst*cstInv % 2^bits = 1` is used, and the
reason the accumulator comes back CLEAN rather than holding junk.

★ After the swap the accumulator holds `x` and the register holds `y = cst·x mod 2^bits`; the third
stage adds `(2^bits − cstInv)·y`, and `x + (2^bits − cstInv)·y ≡ x − cstInv·cst·x ≡ x − x = 0`. -/
theorem inverse_cancels (bits cst cstInv x : Nat)
    (hinv : cst * cstInv % 2 ^ bits = 1) (hci : cstInv < 2 ^ bits) :
    (x + (2 ^ bits - cstInv) * ((cst * x) % 2 ^ bits)) % 2 ^ bits = 0 := by
  have hn : 0 < 2 ^ bits := Nat.two_pow_pos bits
  set n : Nat := 2 ^ bits with hnd
  -- ⚠ the mask is applied to `(cst*x) % n`, and `Nat.mul_mod` is what removes that inner `%`.
  have hred : (2 ^ bits - cstInv) * ((cst * x) % n) % n = (2 ^ bits - cstInv) * (cst * x) % n := by
    conv_lhs => rw [Nat.mul_mod]
    conv_rhs => rw [Nat.mul_mod]
    rw [Nat.mod_mod_of_dvd _ dvd_rfl]
  set A : Nat := (n - cstInv) * (cst * x) with hA
  set B : Nat := cstInv * (cst * x) with hB
  have hsum : A + B = n * (cst * x) := by rw [hA, hB, ← Nat.add_mul]; congr 1; omega
  -- ★ `cstInv · cst · x ≡ x`, straight from the block's own `requires`
  have hBx : B % n = x % n := by
    rw [hB, show cstInv * (cst * x) = (cst * cstInv) * x from by ring,
      Nat.mul_mod (cst * cstInv) x n, hinv, Nat.one_mul, Nat.mod_mod_of_dvd _ dvd_rfl]
  have h1 : ((x + A) + B) % n = x % n := by
    rw [show (x + A) + B = x + n * (cst * x) from by omega, Nat.add_mul_mod_self_left]
  have h2 : ((x + A) + B) % n = ((x + A) % n + x % n) % n := by rw [Nat.add_mod, hBx]
  rw [h2] at h1
  have hlt : (x + A) % n < n := Nat.mod_lt _ hn
  have hxlt : x % n < n := Nat.mod_lt _ hn
  have hgoal : (x + A) % n = 0 := by
    rcases Nat.lt_or_ge ((x + A) % n + x % n) n with hc | hc
    · rw [Nat.mod_eq_of_lt hc] at h1; omega
    · rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)] at h1; omega
  rw [Nat.add_mod, hred, ← Nat.add_mod]
  exact hgoal

/-- the `Com` the three-stage body lowers to. -/
noncomputable def mipCom (dim bits cst cstInv regBase accBase addBase T : Nat) : BaseCom dim :=
  Com.useq (macCom dim bits cst regBase accBase addBase T)
    (Com.useq (swapCom dim regBase accBase bits)
      (macCom dim bits ((2 ^ bits - cstInv) % 2 ^ bits) regBase accBase addBase bits))

/-- its action. -/
noncomputable def mipAct (bits cst cstInv regBase accBase addBase T : Nat) (f : BasisFn) :
    BasisFn :=
  macAct bits ((2 ^ bits - cstInv) % 2 ^ bits) regBase accBase addBase bits
    (swapAct regBase accBase bits (macAct bits cst regBase accBase addBase T f))

theorem mipCom_basis (dim bits cst cstInv regBase accBase addBase T : Nat)
    (hreg : ∀ i, i < bits → regBase + i < dim)
    (hacc : ∀ i, i < bits → accBase + i < dim)
    (hband : ∀ i, i < bits → addBase + i < dim)
    (hT : T ≤ bits)
    (hne : ∀ i, i < bits → ∀ j, regBase + i ≠ addBase + j)
    (hra : ∀ i k, i < bits → k < bits → regBase + i ≠ accBase + k)
    (hwt : FormalRV.BQAlgo.Gate.WellTyped dim (cacGate bits accBase addBase)) (f : BasisFn) :
    c_eval (mipCom dim bits cst cstInv regBase accBase addBase T) (pureOf dim f)
      = pureOf dim (mipAct bits cst cstInv regBase accBase addBase T f) := by
  simp only [mipCom, mipAct]
  refine c_eval_useq_basis _ _
    (fun g => macAct bits cst regBase accBase addBase T g)
    (fun g => macAct bits ((2 ^ bits - cstInv) % 2 ^ bits) regBase accBase addBase bits
      (swapAct regBase accBase bits g)) ?_ ?_ f
  · exact fun g => macCom_basis dim bits cst regBase accBase addBase T
      (fun i hi => hreg i (by omega)) hband (fun i hi j => hne i (by omega) j) hwt g
  · intro g
    exact c_eval_useq_basis _ _ (fun h => swapAct regBase accBase bits h)
      (fun h => macAct bits ((2 ^ bits - cstInv) % 2 ^ bits) regBase accBase addBase bits h)
      (fun h => swapCom_basis dim regBase accBase bits hreg hacc hra h)
      (fun h => macCom_basis dim bits _ regBase accBase addBase bits hreg hband hne hwt h) g

/-- ★★★★★★ **`mulInPlaceConst` / `mulFromLowConst` MEET THEIR `ensures`.**  The register ends
holding `cst·x mod 2^bits`; the accumulator, the addend band and the carry are ALL returned clean;
everything outside the block is untouched.

⚠ `hxT : x < 2^T` IS WHAT SEPARATES THE TWO GADGETS.  `mulInPlaceConst` binds `∀ x < 2^bits` and
runs `T = bits` trips; `mulFromLowConst` binds `∀ x < 2^low` and runs `T = low` — fewer trips, and
correct for exactly the inputs its own binder admits.  One theorem, because the invariant never
cared how many bits of `x` could be non-zero, only that the trips cover them. -/
theorem mipAct_spec (bits cst cstInv regBase accBase addBase x T : Nat)
    (hv : accBase + bits ≤ addBase) (hsrc : regBase + bits ≤ accBase)
    -- ⚠ `cst < 2^bits` is in the block's `requires` and is NOT needed: every mask this fold
    --   applies is `(cst * 2^i) % 2^bits`, already reduced.  Left out rather than carried unused.
    (hinv : cst * cstInv % 2 ^ bits = 1) (hci : cstInv < 2 ^ bits)
    (hT : T ≤ bits) (hxT : x < 2 ^ T)
    (f : BasisFn)
    (hregb : ∀ i, i < bits → f (regBase + i) = Nat.testBit x i)
    (haccb : ∀ i, i < bits → f (accBase + i) = false)
    (hclean : ∀ j, j < bits → f (addBase + j) = false)
    (hcar : f (addBase + bits) = false) :
    (∀ i, i < bits → mipAct bits cst cstInv regBase accBase addBase T f (regBase + i)
        = Nat.testBit ((cst * x) % 2 ^ bits) i)
  ∧ (∀ i, i < bits → mipAct bits cst cstInv regBase accBase addBase T f (accBase + i) = false)
  ∧ (∀ j, j < bits → mipAct bits cst cstInv regBase accBase addBase T f (addBase + j) = false)
  ∧ mipAct bits cst cstInv regBase accBase addBase T f (addBase + bits) = false
  ∧ (∀ w, w < regBase ∨ addBase + bits < w →
      mipAct bits cst cstInv regBase accBase addBase T f w = f w) := by
  have hn : 0 < 2 ^ bits := Nat.two_pow_pos bits
  have hxb : x < 2 ^ bits := lt_of_lt_of_le hxT (Nat.pow_le_pow_right (by omega) hT)
  have hacc0 : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits f = 0 := by
    rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ bits 0 _
      (fun i hi => by rw [haccb i hi, Nat.zero_testBit])]
    simp
  -- ★ STAGE 1 — the accumulator gains `cst·x`
  set s1 : BasisFn := macAct bits cst regBase accBase addBase T f with hs1
  obtain ⟨a1, b1, c1, d1⟩ := macAct_spec bits cst regBase accBase addBase x hv hsrc f
    hclean hcar 0 hacc0 hregb T hT
  rw [macSum_eq bits cst x 0 hn T, Nat.zero_add, Nat.mod_eq_of_lt hxT] at a1
  have h1reg : ∀ i, i < bits → s1 (regBase + i) = Nat.testBit x i :=
    fun i hi => (d1 _ (Or.inl (by omega))).trans (hregb i hi)
  have h1acc : ∀ i, i < bits → s1 (accBase + i) = Nat.testBit ((cst * x) % 2 ^ bits) i := by
    intro i hi
    rw [← a1, FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit (fun i => accBase + i) bits s1 i hi]
  -- ★ STAGE 2 — the swap
  set s2 : BasisFn := swapAct regBase accBase bits s1 with hs2
  have hdisj : ∀ i k, i < bits → k < bits → regBase + i ≠ accBase + k :=
    fun i k hi hk => by omega
  obtain ⟨w2r, w2a⟩ := swapAct_bands regBase accBase bits hdisj s1
  have h2reg : ∀ i, i < bits → s2 (regBase + i) = Nat.testBit ((cst * x) % 2 ^ bits) i :=
    fun i hi => (w2r i hi).trans (h1acc i hi)
  have h2acc : ∀ i, i < bits → s2 (accBase + i) = Nat.testBit x i :=
    fun i hi => (w2a i hi).trans (h1reg i hi)
  have h2off : ∀ w, w < regBase ∨ accBase + bits ≤ w → s2 w = s1 w :=
    fun w hw => swapAct_off regBase accBase bits s1 w
      (fun i hi => by omega) (fun i hi => by omega)
  have h2clean : ∀ j, j < bits → s2 (addBase + j) = false :=
    fun j hj => (h2off _ (Or.inr (by omega))).trans (b1 j hj)
  have h2car : s2 (addBase + bits) = false := (h2off _ (Or.inr (by omega))).trans c1
  have h2accv : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits s2 = x := by
    rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ bits x _ h2acc]
    exact Nat.mod_eq_of_lt hxb
  -- ★ STAGE 3 — the inverse cancels
  have hy : (cst * x) % 2 ^ bits < 2 ^ bits := Nat.mod_lt _ hn
  obtain ⟨a3, b3, c3, d3⟩ := macAct_spec bits ((2 ^ bits - cstInv) % 2 ^ bits) regBase accBase
    addBase ((cst * x) % 2 ^ bits) hv hsrc s2 h2clean h2car x h2accv h2reg bits (le_refl bits)
  have hci0 : 0 < cstInv := by
    rcases Nat.eq_zero_or_pos cstInv with h | h
    · rw [h, Nat.mul_zero, Nat.zero_mod] at hinv; omega
    · exact h
  have hmask : (2 ^ bits - cstInv) % 2 ^ bits = 2 ^ bits - cstInv :=
    Nat.mod_eq_of_lt (by omega)
  -- ⚠ `hmask` is discharged INSIDE this `have`, not rewritten into `a3`: `a3`'s left-hand side
  --   names the gadget's own constant `(2^bits - cstInv) % 2^bits`, and rewriting it there would
  --   change the circuit the statement is about.
  have hzero : (x + ((2 ^ bits - cstInv) % 2 ^ bits) * ((cst * x) % 2 ^ bits)) % 2 ^ bits = 0 := by
    rw [hmask]; exact inverse_cancels bits cst cstInv x hinv hci
  rw [macSum_eq bits _ _ x hxb bits, Nat.mod_eq_of_lt hy, hzero] at a3
  refine ⟨?_, ?_, b3, c3, ?_⟩
  · intro i hi
    rw [mipAct, ← hs1, ← hs2, d3 _ (Or.inl (by omega))]
    exact h2reg i hi
  · intro i hi
    have hbit := FormalRV.BQAlgo.BabbushQROM.decodeReg_testBit (fun i => accBase + i) bits
      (macAct bits ((2 ^ bits - cstInv) % 2 ^ bits) regBase accBase addBase bits s2) i hi
    rw [mipAct, ← hs1, ← hs2, ← hbit, a3, Nat.zero_testBit]
  · intro w hw
    rw [mipAct, ← hs1, ← hs2, d3 w (by omega), h2off w (by omega)]
    exact d1 w (by omega)


/-! ## §6 ASSEMBLING THE LOWERINGS

★★ **WHAT IS AND IS NOT SHAREABLE.**  A lowering has exactly one genv-specific step: the `rfl`
that unfolds `Circ.call "g" …` into `g`'s body.  Everything AFTER that step — `toBaseCom` over a
`Circ.seq` tree, or over an `unrollAsc` — is pure assembly, and that is what this section is.  A
lane writes one `rfl` per gadget and then quotes these.

⚠ THE CELL LOWERINGS BELOW MENTION `genv` ONLY AS A PARAMETER THEY NEVER LOOK AT: a `CX` leaf has
no call in it, so its `toBaseCom` is the same at every table. -/

/-- the cascade cell — a bare `CX` at stride one. -/
theorem cascCell_lower (genv : GadgetEnv) (dim cB tB i F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt genv [] (F + 1) (("i", 0 + i) :: env)
      (Circ.CX (GExpr.add (GExpr.lit cB) (GExpr.mul (GExpr.lit 1) (GExpr.var "i")))
        (GExpr.add (GExpr.lit tB) (GExpr.mul (GExpr.lit 1) (GExpr.var "i"))))).toBaseCom
        [] dim venv 0
      = some (Com.embedU (BaseUCom.CNOT (cB + i) (tB + i))) := by
  show some (Com.embedU (BaseUCom.CNOT (0 + (cB + 1 * (0 + i))) (0 + (tB + 1 * (0 + i))))) = _
  simp only [Nat.zero_add, Nat.one_mul]

/-- ★ an `unrollAsc` of cascade cells IS `cascCom`. -/
theorem toBaseCom_cascCom (genv : GadgetEnv) (dim cB tB m F : Nat)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollAsc
        (fun i => FormalRV.QParam.elabAt genv [] (F + 1) (("i", 0 + i) :: env)
          (Circ.CX (GExpr.add (GExpr.lit cB) (GExpr.mul (GExpr.lit 1) (GExpr.var "i")))
            (GExpr.add (GExpr.lit tB) (GExpr.mul (GExpr.lit 1) (GExpr.var "i")))))
        m).toBaseCom [] dim venv 0
      = some (cascCom dim cB tB m) :=
  toBaseCom_unrollAsc [] dim venv 0 _ _
    (fun i => cascCell_lower genv dim cB tB i F env venv) m

/-- ★ three cascades in a RIGHT-nested `seq` ARE `swapCom`. -/
theorem toBaseCom_swapCom (dim aB yB m : Nat) (venv : List (String × Nat))
    (C1 C2 C3 : Circ)
    (h1 : C1.toBaseCom [] dim venv 0 = some (cascCom dim aB yB m))
    (h2 : C2.toBaseCom [] dim venv 0 = some (cascCom dim yB aB m))
    (h3 : C3.toBaseCom [] dim venv 0 = some (cascCom dim aB yB m)) :
    (Circ.seq C1 (Circ.seq C2 C3)).toBaseCom [] dim venv 0 = some (swapCom dim aB yB m) :=
  toBaseCom_seq [] venv 0 _ _ _ _ h1 (toBaseCom_seq [] venv 0 _ _ _ _ h2 h3)

/-- ★ prep, add, unprep IS `cacCom`. -/
theorem toBaseCom_cacCom (dim bits cst ctl accBase addBase : Nat) (venv : List (String × Nat))
    (P A P' : Circ)
    (hP : P.toBaseCom [] dim venv 0 = some (cmCom dim addBase ctl cst bits))
    (hA : A.toBaseCom [] dim venv 0 = some (gateCom dim (cacGate bits accBase addBase)))
    (hP' : P'.toBaseCom [] dim venv 0 = some (cmCom dim addBase ctl cst bits)) :
    (Circ.seq P (Circ.seq A P')).toBaseCom [] dim venv 0
      = some (cacCom dim bits cst ctl accBase addBase) :=
  toBaseCom_seq [] venv 0 _ _ _ _ hP (toBaseCom_seq [] venv 0 _ _ _ _ hA hP')

/-- ★ an `unrollAsc` of controlled constant adds IS `macCom`. -/
theorem toBaseCom_macCom (dim bits cst srcBase accBase addBase T : Nat)
    (venv : List (String × Nat)) (cell : Nat → Circ)
    (hcell : ∀ i, (cell i).toBaseCom [] dim venv 0
      = some (cacCom dim bits ((cst * 2 ^ i) % 2 ^ bits) (srcBase + i) accBase addBase)) :
    (FormalRV.QParam.unrollAsc cell T).toBaseCom [] dim venv 0
      = some (macCom dim bits cst srcBase accBase addBase T) :=
  toBaseCom_unrollAsc [] dim venv 0 cell _ hcell T

/-- ★ the three stages IS `mipCom`. -/
theorem toBaseCom_mipCom (dim bits cst cstInv regBase accBase addBase T : Nat)
    (venv : List (String × Nat)) (S1 SW S3 : Circ)
    (h1 : S1.toBaseCom [] dim venv 0 = some (macCom dim bits cst regBase accBase addBase T))
    (hw : SW.toBaseCom [] dim venv 0 = some (swapCom dim regBase accBase bits))
    (h3 : S3.toBaseCom [] dim venv 0
      = some (macCom dim bits ((2 ^ bits - cstInv) % 2 ^ bits) regBase accBase addBase bits)) :
    (Circ.seq S1 (Circ.seq SW S3)).toBaseCom [] dim venv 0
      = some (mipCom dim bits cst cstInv regBase accBase addBase T) :=
  toBaseCom_seq [] venv 0 _ _ _ _ h1 (toBaseCom_seq [] venv 0 _ _ _ _ hw h3)


/-! ## §7 THE ROW, ONCE, FOR ALL FOUR OF THEM

★★★★★★ **`mulInPlaceConst` AND `mulFromLowConst` HAVE THE SAME `assumes` AND THE SAME `ensures`,
IN BOTH PAPERS.**  Measured, not assumed: the four blocks' writers are the same constructors over
the same band expressions, and they differ ONLY in the binder's bound (`2^bits` vs `2^low`).  So
the row is proved here over an arbitrary block and instantiated four times, which is the
`prove-parametrically-never-instantiate` rule applied at the only place it can be.

⚠ THE BAND EXPRESSIONS ARE MATCHED BY NAME (`regBase`, `accBase`, `addBase`, `bits`, `cst`).  That
is safe precisely because the four blocks are the same TEXT; if either paper re-spelled a band, the
`hA`/`hE` `rfl` in its lane would break rather than this driver silently proving the wrong thing. -/

def mcRegBand : Band := .range .q (.var "regBase") ((SExpr.var "regBase").add (.var "bits"))
def mcAccBand : Band := .range .q (.var "accBase") ((SExpr.var "accBase").add (.var "bits"))
def mcAddBand : Band :=
  .range .q (.var "addBase") (((SExpr.var "addBase").add (.var "bits")).add (.lit 1))
def mcSumE : SExpr := ((SExpr.var "cst").mul (.var "x")).mod ((SExpr.lit 2).pow (.var "bits"))

/-- the `assumes` assignment, named. -/
noncomputable def mcEnc (bits regBase accBase addBase x : Nat) : BasisFn :=
  (strideWires addBase 1 (bits + 1)).foldl (fun g w => setAt g w false)
    ((strideWires accBase 1 bits).foldl (fun g w => setAt g w false)
      (writeBits (strideWires regBase 1 bits) x (fun _ => false)))

theorem mcEnc_reg (bits regBase accBase addBase x i : Nat)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase) (hi : i < bits) :
    mcEnc bits regBase accBase addBase x (regBase + i) = Nat.testBit x i := by
  simp only [mcEnc]
  rw [foldl_setAtBit_notMem false _ _ _ (by
      simp only [strideWires, List.mem_map, List.mem_range]
      rintro ⟨k, hk, he⟩; omega),
    foldl_setAtBit_notMem false _ _ _ (by
      simp only [strideWires, List.mem_map, List.mem_range]
      rintro ⟨k, hk, he⟩; omega),
    show regBase + i = regBase + 1 * i from by omega]
  exact writeBits_stride_at regBase 1 x (by omega) bits _ i hi

theorem mcEnc_acc (bits regBase accBase addBase x i : Nat)
    (hv : accBase + bits ≤ addBase) (hi : i < bits) :
    mcEnc bits regBase accBase addBase x (accBase + i) = false := by
  simp only [mcEnc]
  rw [foldl_setAtBit_notMem false _ _ _ (by
      simp only [strideWires, List.mem_map, List.mem_range]
      rintro ⟨k, hk, he⟩; omega)]
  exact foldl_setAtBit_mem false _ _ _ (by
    simp only [strideWires, List.mem_map, List.mem_range]
    exact ⟨i, hi, by omega⟩)

theorem mcEnc_add (bits regBase accBase addBase x j : Nat) (hj : j ≤ bits) :
    mcEnc bits regBase accBase addBase x (addBase + j) = false := by
  simp only [mcEnc]
  exact foldl_setAtBit_mem false _ _ _ (by
    simp only [strideWires, List.mem_map, List.mem_range]
    exact ⟨j, by omega, by omega⟩)

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **THE MULTIPLY-BY-A-CONSTANT ROW.**  Register ends holding `cst·x mod 2^bits`;
accumulator, addend band and carry all returned CLEAN.

⚠ `T` IS THE FIRST STAGE'S TRIP COUNT AND `bnd` IS THE BINDER'S BOUND, AND THEY MUST AGREE
(`hbndv`).  `mulInPlaceConst` has `T = bits` with `∀ x < 2^bits`; `mulFromLowConst` has `T = low`
with `∀ x < 2^low`.  Passing one block's `T` with the other's `bnd` would be a row about a circuit
that is not the one the block declares — which is why both come in as parameters tied by one
hypothesis rather than being read off separately. -/
theorem specTriple_of_mulConst
    (b : SpecBlock) (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat)
    (bits cst cstInv regBase accBase addBase T : Nat) (bnd : SExpr)
    (hbind : b.binders = [("x", some bnd)])
    (hA : b.assumes = some { ket := .w (.tensor
      (.tensor (.ketE (.var "x") mcRegBand) (.ketConst false mcAccBand))
      (.ketConst false mcAddBand)) })
    (hE : b.ensures = some { ket := .w (.tensor
      (.tensor (.ketE mcSumE mcRegBand) (.ketConst false mcAccBand))
      (.ketConst false mcAddBand)) })
    -- the three bands' endpoints, pinned UNDER the binder
    (hRLo : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "regBase") = (regBase : ℂ))
    (hRHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
        ((SExpr.var "regBase").add (.var "bits")) = ((regBase + bits : Nat) : ℂ))
    (hALo : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "accBase") = (accBase : ℂ))
    (hAHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
        ((SExpr.var "accBase").add (.var "bits")) = ((accBase + bits : Nat) : ℂ))
    (hDLo : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z) (SExpr.var "addBase") = (addBase : ℂ))
    (hDHi : ∀ z : ℂ, SExpr.evalF de F (c.withVar "x" z)
        (((SExpr.var "addBase").add (.var "bits")).add (.lit 1))
          = ((addBase + bits + 1 : Nat) : ℂ))
    -- the binder's bound, the binder's value, and the `ensures` value
    (hbndv : toN (SExpr.evalF de F c bnd) = 2 ^ T)
    (hxv : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "x" ((j : Nat) : ℂ))
        (SExpr.var "x")) = j)
    (hSumv : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "x" ((j : Nat) : ℂ)) mcSumE)
        = (cst * j) % 2 ^ bits)
    -- the `requires`, VERBATIM
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hinv : cst * cstInv % 2 ^ bits = 1) (hci : cstInv < 2 ^ bits)
    (hT : T ≤ bits) (hdim : addBase + bits + 1 ≤ dim) :
    specTriple b de F c dim (mipCom dim bits cst cstInv regBase accBase addBase T) := by
  have hwt := relocAdder_wellTyped dim bits accBase addBase hv hdim
  refine specTriple_of_basis_relabel b de F c dim _ _ _
    (fun c' => mipAct bits cst cstInv regBase accBase addBase T
      (mcEnc bits regBase accBase addBase (toN (SExpr.evalF de F c' (.var "x")))))
    hA hE rfl rfl ?_
  rw [hbind]
  intro j hj
  rw [hbndv] at hj
  set cx : Ctx := c.withVar "x" ((j : Nat) : ℂ) with hcx
  have hRw : Band.wires de F cx mcRegBand = strideWires regBase 1 bits := by
    rw [mcRegBand, wires_range_q de F cx _ _ regBase (regBase + bits) (hRLo _) (hRHi _)]
    congr 1; omega
  have hAw : Band.wires de F cx mcAccBand = strideWires accBase 1 bits := by
    rw [mcAccBand, wires_range_q de F cx _ _ accBase (accBase + bits) (hALo _) (hAHi _)]
    congr 1; omega
  have hDw : Band.wires de F cx mcAddBand = strideWires addBase 1 (bits + 1) := by
    rw [mcAddBand,
      wires_range_q de F cx _ _ addBase (addBase + bits + 1) (hDLo _) (hDHi _)]
    congr 1; omega
  have hxj : toN (SExpr.evalF de F cx (SExpr.var "x")) = j := by rw [hcx]; exact hxv j
  obtain ⟨mr, ma, md, mc, _⟩ := mipAct_spec bits cst cstInv regBase accBase addBase j T
    hv hsrc hinv hci hT hj _
    (fun i hi => mcEnc_reg bits regBase accBase addBase j i hsrc hv hi)
    (fun i hi => mcEnc_acc bits regBase accBase addBase j i hv hi)
    (fun i hi => mcEnc_add bits regBase accBase addBase j i (by omega))
    (mcEnc_add bits regBase accBase addBase j bits (le_refl bits))
  refine ⟨?_, ?_⟩
  · -- (A) THE THREE `ensures` BANDS
    intro q hq
    simp only [writerCells, hRw, hAw, hDw, List.mem_append] at hq
    dsimp only
    rw [hxj]
    rcases hq with (hq | hq) | hq
    · simp only [List.mem_map] at hq
      obtain ⟨w, hw, rfl⟩ := hq
      obtain ⟨hlt, hwe⟩ := stride_zipIdx_mem regBase 1 bits w hw
      refine ⟨by rw [hwe]; omega, ?_⟩
      simp only [hwe, hcx, hSumv j]
      rw [show regBase + 1 * w.2 = regBase + w.2 from by omega]
      exact mr w.2 hlt
    · simp only [List.mem_map] at hq
      obtain ⟨w, hw, rfl⟩ := hq
      obtain ⟨hlt, hwe⟩ := stride_zipIdx_mem accBase 1 bits w hw
      refine ⟨by rw [hwe]; omega, ?_⟩
      rw [hwe, show accBase + 1 * w.2 = accBase + w.2 from by omega]
      exact ma w.2 hlt
    · simp only [List.mem_map] at hq
      obtain ⟨w, hw, rfl⟩ := hq
      obtain ⟨hlt, hwe⟩ := stride_zipIdx_mem addBase 1 (bits + 1) w hw
      refine ⟨by rw [hwe]; omega, ?_⟩
      rw [hwe, show addBase + 1 * w.2 = addBase + w.2 from by omega]
      rcases Nat.lt_or_ge w.2 bits with hb | hb
      · exact md w.2 hb
      · rw [show w.2 = bits from by omega]; exact mc
  · -- (B) THE CIRCUIT IS THAT BASIS MAP
    have henc : basisOf de F cx
        (.tensor (.tensor (.ketE (.var "x") mcRegBand) (.ketConst false mcAccBand))
          (.ketConst false mcAddBand)) (fun _ => false)
        = mcEnc bits regBase accBase addBase j := by
      simp only [basisOf, hRw, hAw, hDw, hxj, mcEnc]
    dsimp only
    rw [henc, hxj]
    exact mipCom_basis dim bits cst cstInv regBase accBase addBase T
      (fun i hi => by omega) (fun i hi => by omega) (fun i hi => by omega) hT
      (fun i hi k => by omega) (fun i k hi hk => by omega) hwt _


/-! ## §8 THE SAME CIRCUIT AS A `Gate` — and why a row over a SUPERPOSITION needs it

⚠⚠ **THE DENSITY BRIDGE LOSES THE PHASE, SO IT CANNOT SERVE A Σ ROW.**  Everything above is stated
through `c_eval C (pureOf dim f) = pureOf dim (act f)`.  That says `M (v vᴴ) Mᴴ = w wᴴ`, which
gives `M v = c · w` for SOME unit `c` — not `M v = w`.  A row whose `assumes` is a single basis
state never notices; a row whose `assumes` is `Σ_j α_j |v_j⟩` notices immediately, because the
per-term phases have to agree for the sum to come out right.

★ THE FIX IS NOT A SECOND RAIL.  `Arithmetic.Correctness.uc_eval_toUCom_acts_on_basis` already
proves `uc_eval (Gate.toUCom dim g) * f_to_vec dim f = f_to_vec dim (Gate.applyNat g f)` for every
well-typed `Gate` — at the VECTOR level, phase included.  So the circuit is given a `Gate` form
here and the two columns share it: `gateCom` recovers the `Com` (§2's `c_eval_gateCom`), and
`Gate.applyNat` recovers the act.  No arithmetic is re-proved — `mipAct_spec` is untouched. -/

theorem gateCom_ite (dim : Nat) (bt : Bool) (g h : Gate) :
    gateCom dim (if bt then g else h) = if bt then gateCom dim g else gateCom dim h := by
  cases bt <;> rfl

/-- the masked-flip cell, as a `Gate`. -/
def cmGate (a ctl cst : Nat) (k : Nat) : Gate :=
  if Nat.testBit cst k then Gate.CX ctl (a + k) else Gate.I

theorem cmCom_eq_gateCom (dim a ctl cst : Nat) :
    ∀ m, cmCom dim a ctl cst m = gateCom dim (ascGate (cmGate a ctl cst) m) := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      show (List.range (k + 1)).foldl _ Com.cskip = _
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show Com.useq (cmCom dim a ctl cst k) _ = _
      rw [ih]
      show _ = Com.useq (gateCom dim (ascGate (cmGate a ctl cst) k))
        (gateCom dim (cmGate a ctl cst k))
      rw [cmGate, gateCom_ite]
      cases Nat.testBit cst k <;> rfl

theorem cmFold_eq_applyNat (a ctl cst : Nat) (f : BasisFn) :
    ∀ m, cmFold a ctl cst m f
      = FormalRV.BQAlgo.Gate.applyNat (ascGate (cmGate a ctl cst) m) f := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [cmFold_succ, ih, applyNat_ascGate_succ, cmCell, cmGate]
      cases Nat.testBit cst k <;> rfl

/-- the cascade cell, as a `Gate` — again `CascadeBasis`'s at stride one. -/
def cascGate (cB tB : Nat) (i : Nat) : Gate := cascGateS cB 1 tB 1 i

theorem cascCom_eq_gateCom (dim cB tB : Nat) :
    ∀ m, cascCom dim cB tB m = gateCom dim (ascGate (cascGate cB tB) m) := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      show (List.range (k + 1)).foldl _ Com.cskip = _
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show Com.useq (cascCom dim cB tB k) _ = _
      rw [ih]
      show _ = Com.useq (gateCom dim (ascGate (cascGate cB tB) k)) (gateCom dim (cascGate cB tB k))
      simp only [cascGate, cascGateS, Nat.one_mul]
      rfl

theorem cascFold_eq_applyNat (cB tB : Nat) (f : BasisFn) :
    ∀ m, cascFold cB tB m f
      = FormalRV.BQAlgo.Gate.applyNat (ascGate (cascGate cB tB) m) f := fun _ => rfl

/-! ### §8a THE COMPOSITES -/

def cacGateAll (bits cst ctl accBase addBase : Nat) : Gate :=
  Gate.seq (ascGate (cmGate addBase ctl cst) bits)
    (Gate.seq (cacGate bits accBase addBase) (ascGate (cmGate addBase ctl cst) bits))

def swapGate (aB yB m : Nat) : Gate :=
  Gate.seq (ascGate (cascGate aB yB) m)
    (Gate.seq (ascGate (cascGate yB aB) m) (ascGate (cascGate aB yB) m))

def macGate (bits cst srcBase accBase addBase T : Nat) : Gate :=
  ascGate (fun i => cacGateAll bits ((cst * 2 ^ i) % 2 ^ bits) (srcBase + i) accBase addBase) T

def mipGate (bits cst cstInv regBase accBase addBase T : Nat) : Gate :=
  Gate.seq (macGate bits cst regBase accBase addBase T)
    (Gate.seq (swapGate regBase accBase bits)
      (macGate bits ((2 ^ bits - cstInv) % 2 ^ bits) regBase accBase addBase bits))

theorem cacCom_eq_gateCom (dim bits cst ctl accBase addBase : Nat) :
    cacCom dim bits cst ctl accBase addBase
      = gateCom dim (cacGateAll bits cst ctl accBase addBase) := by
  simp only [cacCom, cacGateAll, gateCom, cmCom_eq_gateCom]

theorem cacAct_eq_applyNat (bits cst ctl accBase addBase : Nat) (f : BasisFn) :
    cacAct bits cst ctl accBase addBase f
      = FormalRV.BQAlgo.Gate.applyNat (cacGateAll bits cst ctl accBase addBase) f := by
  simp only [cacAct, cacGateAll, FormalRV.BQAlgo.Gate.applyNat, cmFold_eq_applyNat]

theorem swapCom_eq_gateCom (dim aB yB m : Nat) :
    swapCom dim aB yB m = gateCom dim (swapGate aB yB m) := by
  simp only [swapCom, swapGate, gateCom, cascCom_eq_gateCom]

theorem swapAct_eq_applyNat (aB yB m : Nat) (f : BasisFn) :
    swapAct aB yB m f = FormalRV.BQAlgo.Gate.applyNat (swapGate aB yB m) f := by
  simp only [swapAct, swapGate, FormalRV.BQAlgo.Gate.applyNat, cascFold_eq_applyNat]

theorem macCom_eq_gateCom (dim bits cst srcBase accBase addBase : Nat) :
    ∀ T, macCom dim bits cst srcBase accBase addBase T
      = gateCom dim (macGate bits cst srcBase accBase addBase T) := by
  intro T
  induction T with
  | zero => rfl
  | succ k ih =>
      show (List.range (k + 1)).foldl _ Com.cskip = _
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show Com.useq (macCom dim bits cst srcBase accBase addBase k) _ = _
      rw [ih, cacCom_eq_gateCom]
      rfl

theorem macAct_eq_applyNat (bits cst srcBase accBase addBase : Nat) (f : BasisFn) :
    ∀ T, macAct bits cst srcBase accBase addBase T f
      = FormalRV.BQAlgo.Gate.applyNat (macGate bits cst srcBase accBase addBase T) f := by
  intro T
  induction T with
  | zero => rfl
  | succ k ih =>
      show (List.range (k + 1)).foldl _ f = _
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show cacAct bits _ _ accBase addBase (macAct bits cst srcBase accBase addBase k f) = _
      rw [ih, cacAct_eq_applyNat]
      simp only [macGate]
      rw [applyNat_ascGate_succ]

theorem mipCom_eq_gateCom (dim bits cst cstInv regBase accBase addBase T : Nat) :
    mipCom dim bits cst cstInv regBase accBase addBase T
      = gateCom dim (mipGate bits cst cstInv regBase accBase addBase T) := by
  simp only [mipCom, mipGate, gateCom, macCom_eq_gateCom, swapCom_eq_gateCom]

theorem mipAct_eq_applyNat (bits cst cstInv regBase accBase addBase T : Nat) (f : BasisFn) :
    mipAct bits cst cstInv regBase accBase addBase T f
      = FormalRV.BQAlgo.Gate.applyNat (mipGate bits cst cstInv regBase accBase addBase T) f := by
  simp only [mipAct, mipGate, FormalRV.BQAlgo.Gate.applyNat, macAct_eq_applyNat,
    swapAct_eq_applyNat]


/-! ## §9 `addConstInto` — THE SAME SANDWICH, UNCONDITIONAL

    gadget addConstInto[q: addBase + bits + 1](bits, cst, accBase, addBase):
      cPrepConst(addBase, cst, bits) @ id()
      relocAdder(bits, accBase, addBase) @ id()
      cPrepConst(addBase, cst, bits) @ id()

★ `ctrlAddConst` with the control removed: the mask is written unconditionally, added, and xored
away again.  ⚠ `cosetPrepFromZero` calls it as `addConstInto(bits, kOff, regBase, addBase)` — with
`regBase` in the ACCUMULATOR slot, so it adds the constant into the register itself and uses
`addBase` only as scratch.  Nothing here assumes the accumulator is the block's `accBase`. -/

/-- the constant-flip cell, as a `Gate`. -/
def ccGate (a cst : Nat) (k : Nat) : Gate :=
  if Nat.testBit cst k then Gate.X (a + k) else Gate.I

/-- the whole unconditional prep, as an act. -/
def ccAct (a cst m : Nat) (f : BasisFn) : BasisFn :=
  FormalRV.BQAlgo.Gate.applyNat (ascGate (ccGate a cst) m) f

theorem ccAct_off (a cst : Nat) (f : BasisFn) :
    ∀ m (w : Nat), (∀ i, i < m → w ≠ a + i) → ccAct a cst m f w = f w := by
  intro m
  induction m with
  | zero => intro w _; rfl
  | succ k ih =>
      intro w hw
      simp only [ccAct, applyNat_ascGate_succ, ccGate]
      by_cases hb : Nat.testBit cst k
      · rw [if_pos hb]
        show update _ (a + k) _ w = _
        rw [update_neq _ _ _ _ (hw k (by omega))]
        exact ih w (fun i hi => hw i (by omega))
      · rw [if_neg hb]
        exact ih w (fun i hi => hw i (by omega))

theorem ccAct_at (a cst : Nat) (f : BasisFn) :
    ∀ m (j : Nat), j < m →
      ccAct a cst m f (a + j) = xor (f (a + j)) (Nat.testBit cst j) := by
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ k ih =>
      intro j hj
      simp only [ccAct, applyNat_ascGate_succ, ccGate]
      by_cases hjk : j = k
      · subst hjk
        by_cases hb : Nat.testBit cst j
        · rw [if_pos hb]
          show update _ (a + j) _ (a + j) = _
          rw [update_eq]
          have hoff : ccAct a cst j f (a + j) = f (a + j) :=
            ccAct_off a cst f j (a + j) (fun i _ => by omega)
          simp only [ccAct] at hoff
          rw [hoff, hb]
          cases f (a + j) <;> rfl
        · have hbf : Nat.testBit cst j = false := by simpa using hb
          rw [if_neg hb]
          have hoff : ccAct a cst j f (a + j) = f (a + j) :=
            ccAct_off a cst f j (a + j) (fun i _ => by omega)
          simp only [ccAct] at hoff
          show FormalRV.BQAlgo.Gate.applyNat (ascGate (ccGate a cst) j) f (a + j) = _
          rw [hoff, hbf, Bool.xor_false]
      · by_cases hb : Nat.testBit cst k
        · rw [if_pos hb]
          show update _ (a + k) _ (a + j) = _
          rw [update_neq _ _ _ _ (by omega)]
          exact ih j (by omega)
        · rw [if_neg hb]
          exact ih j (by omega)

/-- the whole `addConstInto`, as a `Gate`. -/
def acGateAll (bits cst accBase addBase : Nat) : Gate :=
  Gate.seq (ascGate (ccGate addBase cst) bits)
    (Gate.seq (cacGate bits accBase addBase) (ascGate (ccGate addBase cst) bits))

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **WHAT ONE UNCONDITIONAL CONSTANT ADD DOES.**  The accumulator gains `cst`, the addend
band and the carry come back CLEAN, and everything outside the block is untouched. -/
theorem acGateAll_spec (bits cst accBase addBase v : Nat)
    (hv : accBase + bits ≤ addBase) (hcst : cst < 2 ^ bits)
    (f : BasisFn)
    (hclean : ∀ j, j < bits → f (addBase + j) = false)
    (hcar : f (addBase + bits) = false)
    (hacc : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits f = v) :
    FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits
        (FormalRV.BQAlgo.Gate.applyNat (acGateAll bits cst accBase addBase) f)
      = (v + cst) % 2 ^ bits
  ∧ (∀ j, j < bits →
      FormalRV.BQAlgo.Gate.applyNat (acGateAll bits cst accBase addBase) f (addBase + j) = false)
  ∧ FormalRV.BQAlgo.Gate.applyNat (acGateAll bits cst accBase addBase) f (addBase + bits) = false
  ∧ (∀ w, w < accBase ∨ addBase + bits < w →
      FormalRV.BQAlgo.Gate.applyNat (acGateAll bits cst accBase addBase) f w = f w) := by
  set g1 : BasisFn := ccAct addBase cst bits f with hg1
  have hg1off : ∀ w, (∀ i, i < bits → w ≠ addBase + i) → g1 w = f w :=
    fun w hw => ccAct_off addBase cst f bits w hw
  have hg1band : ∀ j, j < bits → g1 (addBase + j) = Nat.testBit cst j := by
    intro j hj
    rw [hg1, ccAct_at addBase cst f bits j hj, hclean j hj, Bool.false_xor]
  have hg1car : g1 (addBase + bits) = false := by
    rw [hg1off _ (fun i _ => by omega)]; exact hcar
  have hg1acc : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits g1 = v := by
    rw [FormalRV.BQAlgo.decodeReg_ext _ bits g1 f (fun i hi => hg1off _ (fun k _ => by omega))]
    exact hacc
  have hg1add : FormalRV.BQAlgo.decodeReg (fun i => addBase + i) bits g1 = cst := by
    rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit _ bits _ _ hg1band]
    exact Nat.mod_eq_of_lt hcst
  set g2 : BasisFn := FormalRV.BQAlgo.Gate.applyNat (cacGate bits accBase addBase) g1 with hg2
  have hbridge : g2 = FormalRV.BQAlgo.Gate.applyNat
      (FormalRV.BQAlgo.relocatedAdderCircuit accBase addBase bits) g1 := by
    rw [hg2, cacGate]; funext w; rw [relocAdder_applyNat accBase addBase bits hv]
  have hg2acc : FormalRV.BQAlgo.decodeReg (fun i => accBase + i) bits g2 = (v + cst) % 2 ^ bits := by
    rw [hbridge, FormalRV.BQAlgo.relocated_sumCorrect bits accBase addBase g1 hv hg1car,
      hg1acc, hg1add]
  have hg2add : ∀ j, j < bits → g2 (addBase + j) = g1 (addBase + j) := by
    intro j hj
    rw [hbridge]
    exact FormalRV.BQAlgo.relocated_addendRestored bits accBase addBase g1 hv j hj
  have hg2car : g2 (addBase + bits) = false := by
    rw [hbridge]
    exact FormalRV.BQAlgo.relocated_ancRestored bits accBase addBase g1 hv hg1car
  have hg2off : ∀ w, w < accBase ∨ addBase + bits < w → g2 w = g1 w := by
    intro w hw
    rw [hbridge]
    exact FormalRV.BQAlgo.relocated_frame bits accBase addBase g1 w hv
      (by unfold FormalRV.BQAlgo.inBlock; omega)
  show FormalRV.BQAlgo.decodeReg _ bits (ccAct addBase cst bits g2) = _
     ∧ (∀ j, j < bits → ccAct addBase cst bits g2 (addBase + j) = false)
     ∧ ccAct addBase cst bits g2 (addBase + bits) = false
     ∧ ∀ w, w < accBase ∨ addBase + bits < w → ccAct addBase cst bits g2 w = f w
  have hg3off : ∀ w, (∀ i, i < bits → w ≠ addBase + i) → ccAct addBase cst bits g2 w = g2 w :=
    fun w hw => ccAct_off addBase cst g2 bits w hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [FormalRV.BQAlgo.decodeReg_ext _ bits _ g2 (fun i hi => hg3off _ (fun k _ => by omega))]
    exact hg2acc
  · intro j hj
    rw [ccAct_at addBase cst g2 bits j hj, hg2add j hj, hg1band j hj]
    cases Nat.testBit cst j <;> rfl
  · rw [hg3off _ (fun i _ => by omega)]; exact hg2car
  · intro w hw
    rw [hg3off w (fun i _ => by omega), hg2off w hw]
    exact hg1off w (fun i _ => by omega)


/-! ## §10 WELL-TYPEDNESS OF THE `Gate`s

★ `uc_eval_toUCom_acts_on_basis` needs it, and so does `c_eval_gateCom_conj`.  Every hypothesis
below is one conjunct of the block's own `requires`; nothing is assumed that the artifact does not
state.  ⚠ `0 < dim` is `Gate.WellTyped`'s entire content at `Gate.I`, which is the `else` branch of
every masked cell — a mask with no bits set is still a well-typed circuit, and this is what says so. -/

theorem cmGate_wellTyped (dim a ctl cst k : Nat) (h0 : 0 < dim) (hctl : ctl < dim)
    (hk : a + k < dim) (hne : ctl ≠ a + k) :
    FormalRV.BQAlgo.Gate.WellTyped dim (cmGate a ctl cst k) := by
  rw [cmGate]
  by_cases hb : Nat.testBit cst k
  · rw [if_pos hb]; exact ⟨hctl, hk, hne⟩
  · rw [if_neg hb]; exact h0

theorem ccGate_wellTyped (dim a cst k : Nat) (h0 : 0 < dim) (hk : a + k < dim) :
    FormalRV.BQAlgo.Gate.WellTyped dim (ccGate a cst k) := by
  rw [ccGate]
  by_cases hb : Nat.testBit cst k
  · rw [if_pos hb]; exact hk
  · rw [if_neg hb]; exact h0

theorem cascGate_wellTyped (dim cB tB i : Nat) (hc : cB + i < dim) (ht : tB + i < dim)
    (hne : cB + i ≠ tB + i) :
    FormalRV.BQAlgo.Gate.WellTyped dim (cascGate cB tB i) := by
  simp only [cascGate]
  refine cascGateS_wellTyped dim cB 1 tB 1 i ?_ ?_ ?_
  · simpa only [Nat.one_mul] using hc
  · simpa only [Nat.one_mul] using ht
  · simpa only [Nat.one_mul] using hne

theorem cacGateAll_wellTyped (dim bits cst ctl accBase addBase : Nat) (h0 : 0 < dim)
    (hctl : ctl < accBase) (hv : accBase + bits ≤ addBase) (hdim : addBase + bits + 1 ≤ dim) :
    FormalRV.BQAlgo.Gate.WellTyped dim (cacGateAll bits cst ctl accBase addBase) := by
  have hprep : FormalRV.BQAlgo.Gate.WellTyped dim (ascGate (cmGate addBase ctl cst) bits) :=
    ascGate_wellTyped _ h0 bits (fun k hk =>
      cmGate_wellTyped dim addBase ctl cst k h0 (by omega) (by omega) (by omega))
  exact ⟨hprep, relocAdder_wellTyped dim bits accBase addBase hv hdim, hprep⟩

theorem acGateAll_wellTyped (dim bits cst accBase addBase : Nat) (h0 : 0 < dim)
    (hv : accBase + bits ≤ addBase) (hdim : addBase + bits + 1 ≤ dim) :
    FormalRV.BQAlgo.Gate.WellTyped dim (acGateAll bits cst accBase addBase) := by
  have hprep : FormalRV.BQAlgo.Gate.WellTyped dim (ascGate (ccGate addBase cst) bits) :=
    ascGate_wellTyped _ h0 bits (fun k hk => ccGate_wellTyped dim addBase cst k h0 (by omega))
  exact ⟨hprep, relocAdder_wellTyped dim bits accBase addBase hv hdim, hprep⟩

theorem swapGate_wellTyped (dim aB yB m : Nat) (h0 : 0 < dim)
    (ha : ∀ i, i < m → aB + i < dim) (hy : ∀ i, i < m → yB + i < dim)
    (hne : ∀ i, i < m → aB + i ≠ yB + i) :
    FormalRV.BQAlgo.Gate.WellTyped dim (swapGate aB yB m) := by
  have h1 : FormalRV.BQAlgo.Gate.WellTyped dim (ascGate (cascGate aB yB) m) :=
    ascGate_wellTyped _ h0 m (fun i hi => cascGate_wellTyped dim aB yB i (ha i hi) (hy i hi)
      (hne i hi))
  have h2 : FormalRV.BQAlgo.Gate.WellTyped dim (ascGate (cascGate yB aB) m) :=
    ascGate_wellTyped _ h0 m (fun i hi => cascGate_wellTyped dim yB aB i (hy i hi) (ha i hi)
      (fun h => hne i hi h.symm))
  exact ⟨h1, h2, h1⟩

theorem macGate_wellTyped (dim bits cst srcBase accBase addBase T : Nat) (h0 : 0 < dim)
    (hT : T ≤ bits) (hsrc : srcBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hdim : addBase + bits + 1 ≤ dim) :
    FormalRV.BQAlgo.Gate.WellTyped dim (macGate bits cst srcBase accBase addBase T) :=
  ascGate_wellTyped _ h0 T (fun i hi =>
    cacGateAll_wellTyped dim bits _ (srcBase + i) accBase addBase h0 (by omega) hv hdim)

theorem mipGate_wellTyped (dim bits cst cstInv regBase accBase addBase T : Nat) (h0 : 0 < dim)
    (hT : T ≤ bits) (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hdim : addBase + bits + 1 ≤ dim) :
    FormalRV.BQAlgo.Gate.WellTyped dim (mipGate bits cst cstInv regBase accBase addBase T) :=
  ⟨macGate_wellTyped dim bits cst regBase accBase addBase T h0 hT hsrc hv hdim,
   swapGate_wellTyped dim regBase accBase bits h0 (fun i hi => by omega) (fun i hi => by omega)
     (fun i hi => by omega),
   macGate_wellTyped dim bits _ regBase accBase addBase bits h0 (le_refl bits) hsrc hv hdim⟩


/-- ⚠⚠ **THE GAP FRAME, AND IT IS EASY TO MISS.**  `acGateAll_spec`'s frame is
`w < accBase ∨ addBase + bits < w` — it says nothing about `[accBase + bits, addBase)`, which lies
INSIDE the adder's coarse bounding interval.  `cosetPrepFromZero` calls `addConstInto` with
`regBase` in the accumulator slot, so the block's REAL accumulator band sits exactly in that gap
and would be unconstrained without this.  Same trap as `RunwayAddBasis`'s cross-piece frame. -/
theorem acGateAll_gap (bits cst accBase addBase : Nat) (hv : accBase + bits ≤ addBase)
    (f : BasisFn) (w : Nat) (h1 : accBase + bits ≤ w) (h2 : w < addBase) :
    FormalRV.BQAlgo.Gate.applyNat (acGateAll bits cst accBase addBase) f w = f w := by
  show ccAct addBase cst bits
      (FormalRV.BQAlgo.Gate.applyNat (cacGate bits accBase addBase)
        (ccAct addBase cst bits f)) w = f w
  rw [ccAct_off addBase cst _ bits w (fun i _ => by omega), cacGate]
  rw [relocAdder_applyNat accBase addBase bits hv]
  rw [FormalRV.BQAlgo.relocated_gap_frame bits accBase addBase _ w hv h1 h2]
  exact ccAct_off addBase cst f bits w (fun i _ => by omega)


/-! ## §11 THE FULL FRAME — every wire the multiplier does NOT touch

⚠⚠ **`mipAct_spec`'s FRAME IS `w < regBase ∨ addBase + bits < w`, AND THAT IS NOT EVERY UNTOUCHED
WIRE.**  It says nothing about the two GAPS — `[regBase+bits, accBase)` and `[accBase+bits,
addBase)` — both of which lie inside the adder's coarse bounding interval.

★ A basis ROW never needed them: `specTriple`'s `none` arm FORGETS the wires the `ensures` does not
name.  A Σ row does: `specTriple_of_conjugation` asks for an exact VECTOR equality, so every wire
of every term has to be pinned.  That is the whole reason this section exists, and it is the same
gap that `relocated_gap_frame` closes one level down. -/

/-- outside the block, gaps INCLUDED. -/
def mcOutside (regBase accBase addBase bits w : Nat) : Prop :=
  w < regBase ∨ (regBase + bits ≤ w ∧ w < accBase) ∨ (accBase + bits ≤ w ∧ w < addBase)
    ∨ addBase + bits < w

theorem cacAct_off_gen (bits cst ctl accBase addBase : Nat) (hv : accBase + bits ≤ addBase)
    (hctl : ctl < accBase) (f : BasisFn) (w : Nat)
    (hw : w < accBase ∨ (accBase + bits ≤ w ∧ w < addBase) ∨ addBase + bits < w) :
    cacAct bits cst ctl accBase addBase f w = f w := by
  have hne : ∀ i, i < bits → w ≠ addBase + i := by
    intro i hi
    rcases hw with h | ⟨h1, h2⟩ | h <;> omega
  show cmFold addBase ctl cst bits
      (FormalRV.BQAlgo.Gate.applyNat (cacGate bits accBase addBase)
        (cmFold addBase ctl cst bits f)) w = f w
  rw [cmFold_off addBase ctl cst _ bits w hne, cacGate,
    relocAdder_applyNat accBase addBase bits hv]
  rcases hw with h | ⟨h1, h2⟩ | h
  · rw [FormalRV.BQAlgo.relocated_frame bits accBase addBase _ w hv
      (by unfold FormalRV.BQAlgo.inBlock; omega)]
    exact cmFold_off addBase ctl cst f bits w hne
  · rw [FormalRV.BQAlgo.relocated_gap_frame bits accBase addBase _ w hv h1 h2]
    exact cmFold_off addBase ctl cst f bits w hne
  · rw [FormalRV.BQAlgo.relocated_frame bits accBase addBase _ w hv
      (by unfold FormalRV.BQAlgo.inBlock; omega)]
    exact cmFold_off addBase ctl cst f bits w hne

theorem macAct_off_gen (bits cst srcBase accBase addBase : Nat)
    (hsrc : srcBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase) (f : BasisFn) (w : Nat)
    (hw : w < accBase ∨ (accBase + bits ≤ w ∧ w < addBase) ∨ addBase + bits < w) :
    ∀ T, T ≤ bits → macAct bits cst srcBase accBase addBase T f w = f w := by
  intro T
  induction T with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      rw [macAct_succ, cacAct_off_gen bits _ (srcBase + k) accBase addBase hv (by omega) _ w hw]
      exact ih (by omega)

theorem mipAct_off_gen (bits cst cstInv regBase accBase addBase T : Nat)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase) (hT : T ≤ bits)
    (f : BasisFn) (w : Nat) (hw : mcOutside regBase accBase addBase bits w) :
    mipAct bits cst cstInv regBase accBase addBase T f w = f w := by
  have hw' : w < accBase ∨ (accBase + bits ≤ w ∧ w < addBase) ∨ addBase + bits < w := by
    rcases hw with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h)
  have hswap : ∀ g : BasisFn, swapAct regBase accBase bits g w = g w := by
    intro g
    refine swapAct_off regBase accBase bits g w (fun i hi => ?_) (fun i hi => ?_) <;>
      (rcases hw with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega)
  show macAct bits _ regBase accBase addBase bits
      (swapAct regBase accBase bits (macAct bits cst regBase accBase addBase T f)) w = f w
  rw [macAct_off_gen bits _ regBase accBase addBase hsrc hv _ w hw' bits (le_refl bits), hswap,
    macAct_off_gen bits cst regBase accBase addBase hsrc hv f w hw' T hT]

theorem acGateAll_off_gen (bits cst accBase addBase : Nat) (hv : accBase + bits ≤ addBase)
    (f : BasisFn) (w : Nat)
    (hw : w < accBase ∨ (accBase + bits ≤ w ∧ w < addBase) ∨ addBase + bits < w) :
    FormalRV.BQAlgo.Gate.applyNat (acGateAll bits cst accBase addBase) f w = f w := by
  have hne : ∀ i, i < bits → w ≠ addBase + i := by
    intro i hi
    rcases hw with h | ⟨h1, h2⟩ | h <;> omega
  show ccAct addBase cst bits
      (FormalRV.BQAlgo.Gate.applyNat (cacGate bits accBase addBase) (ccAct addBase cst bits f))
      w = f w
  rw [ccAct_off addBase cst _ bits w hne, cacGate, relocAdder_applyNat accBase addBase bits hv]
  rcases hw with h | ⟨h1, h2⟩ | h
  · rw [FormalRV.BQAlgo.relocated_frame bits accBase addBase _ w hv
      (by unfold FormalRV.BQAlgo.inBlock; omega)]
    exact ccAct_off addBase cst f bits w hne
  · rw [FormalRV.BQAlgo.relocated_gap_frame bits accBase addBase _ w hv h1 h2]
    exact ccAct_off addBase cst f bits w hne
  · rw [FormalRV.BQAlgo.relocated_frame bits accBase addBase _ w hv
      (by unfold FormalRV.BQAlgo.inBlock; omega)]
    exact ccAct_off addBase cst f bits w hne


/-- ★ the `assumes` assignment is `false` on every wire the three bands do NOT name — and
`mcOutside` is exactly that complement.  A Σ row needs it; a basis row never did. -/
theorem mcEnc_off (bits regBase accBase addBase x w : Nat)
    (hsrc : regBase + bits ≤ accBase) (hv : accBase + bits ≤ addBase)
    (hw : mcOutside regBase accBase addBase bits w) :
    mcEnc bits regBase accBase addBase x w = false := by
  have hA : w ∉ strideWires addBase 1 (bits + 1) := by
    simp only [strideWires, List.mem_map, List.mem_range]
    rintro ⟨k, hk, he⟩
    rcases hw with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega
  have hB : w ∉ strideWires accBase 1 bits := by
    simp only [strideWires, List.mem_map, List.mem_range]
    rintro ⟨k, hk, he⟩
    rcases hw with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega
  simp only [mcEnc]
  rw [foldl_setAtBit_notMem false _ _ _ hA, foldl_setAtBit_notMem false _ _ _ hB,
    writeBits_stride_off regBase 1 x bits _ w (fun i hi he => by
      rcases hw with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega)]


/-! ## §12 THE UNCONDITIONAL PREP AS A `Com`, AND `addConstInto`'s LOWERING TARGET

★ `cPrepConst_lower_gen` hands back a `Com` fold; `acGateAll` is a `Gate`.  These two bridges are
what let a lane's `rfl` chain end at the `Gate` the row is stated over. -/

/-- the `Com` `cPrepConst_lower_gen` produces. -/
noncomputable def ccCom (dim a cst : Nat) (m : Nat) : BaseCom dim :=
  (List.range m).foldl
    (fun acc k => Com.useq acc
      (if Nat.testBit cst k then Com.embedU (BaseUCom.X (a + k)) else Com.cskip))
    Com.cskip

theorem ccCom_eq_gateCom (dim a cst : Nat) :
    ∀ m, ccCom dim a cst m = gateCom dim (ascGate (ccGate a cst) m) := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      show (List.range (k + 1)).foldl _ Com.cskip = _
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      show Com.useq (ccCom dim a cst k) _ = _
      rw [ih]
      show _ = Com.useq (gateCom dim (ascGate (ccGate a cst) k)) (gateCom dim (ccGate a cst k))
      rw [ccGate, gateCom_ite]
      cases Nat.testBit cst k <;> rfl

/-- the `Com` `addConstInto` lowers to. -/
noncomputable def acCom (dim bits cst accBase addBase : Nat) : BaseCom dim :=
  Com.useq (ccCom dim addBase cst bits)
    (Com.useq (gateCom dim (cacGate bits accBase addBase)) (ccCom dim addBase cst bits))

theorem acCom_eq_gateCom (dim bits cst accBase addBase : Nat) :
    acCom dim bits cst accBase addBase = gateCom dim (acGateAll bits cst accBase addBase) := by
  simp only [acCom, acGateAll, gateCom, ccCom_eq_gateCom]


end FormalRV.QParamSpec.CorpusMulConst
