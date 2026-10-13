import FormalRV.Descent.Passes.P2bContract.Symbolic
import FormalRV.Examples.Shor.SourceContract

/-!
# Textbook Shor: the wires of the source as written, at every parameter point

Control elimination is sound against the source with its `ctrl` nodes when the source's
executions stay off the wires the pass adds (`ctrlElim_sound`).  At the witness point that is a
kernel evaluation (`Examples/Shor/SourceContract.lean`).  Here it is proved for symbolic
parameters, by the rules of `P2bContract/Symbolic.lean`:

* every gadget of the modular multiplication, placed with its block of wires inside `[A, B)`,
  passes the source check with every wire in `[A, B)` and every gate well typed (`src_modMulMCP`
  and the 20 lemmas under it);
* the Hadamard layer, the inverse Fourier transform and the readout name only wires below `U` or
  records from `V` on (`src_nparH`, `src_qftInv`, `src_measurePhase`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Vanilla.Compilation.ControlElimination

open FormalRV.Shor.Program.GateLang FormalRV.QParam
open FormalRV.Descent.Passes FormalRV.Descent.Passes.P2bContract
open FormalRV.Examples.Shor.Compilation (sourceGadgets)

/-- The value a name has in an environment. -/
scoped notation "val" => FormalRV.Symbolic.ScalarEnv.get

/-- The wires `[A, B)`. -/
def Reg (A B : Nat) (w : Nat) : Prop := A ≤ w ∧ w < B

/-- The wires below `U` and the records from `V` on. -/
def RegP (U V : Nat) (w : Nat) : Prop := w < U ∨ V ≤ w

/-- A gadget placed at `o` with its block `[lo, lo + len)` inside `[A, B)`. -/
def Blk (A B o lo len : Nat) : Prop := A ≤ o ∧ o + lo + len ≤ B

/-- A flag wire of such a gadget: below `B` and outside the block. -/
def Flg (B o lo len f : Nat) : Prop := o + f < B ∧ (f < lo ∨ lo + len ≤ f)

/-- Three different wires of a gadget placed at `o`, inside `[A, B)`. -/
def Cell (A B o a b c : Nat) : Prop :=
  A ≤ o ∧ o + a < B ∧ o + b < B ∧ o + c < B ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

variable (ae : ArrEnv) (dim : Nat)

/-- ★ **A source gadget's check, at every parameter point meeting `pre`**: its body passes the
source check at every fuel from `n` on, with every wire in `R` (and well typed when `wt`). -/
def GadgetS (wt : Bool) (R : Nat → Prop) (pre : VarEnv → Nat → Prop) (g : String) (n : Nat) :
    Prop :=
  ∀ d, GadgetEnv.find sourceGadgets g = some d → ∀ env off, pre env off →
    SrcEv sourceGadgets ae dim wt R n env off d.body

/-! ## Proof tactics -/

set_option hygiene false in
/-- Find the gadget and read its precondition. -/
scoped macro "src_intro" : tactic => `(tactic| (
  intro d hd env off hpre
  simp only [sourceGadgets, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp only [FormalRV.Symbolic.ScalarEnv.get_varEnv, Reg, RegP, Blk, Flg, Cell] at hpre))

set_option hygiene false in
/-- One rule of the source check. -/
scoped macro "sstep" : tactic => `(tactic| first
  | exact SrcEv.skip
  | refine SrcEv.seq ?_ ?_
  | (refine SrcEv.forRange (fun k hk ↦ ?_); simp [nexpr_eval] at hk)
  | (refine SrcEv.forRangeH (fun k hk ↦ ?_); simp [nexpr_eval] at hk)
  | (refine SrcEv.forRangeDown (fun k hk ↦ ?_); simp [nexpr_eval] at hk)
  | refine SrcEv.ite (fun hp ↦ ?_) (fun hp ↦ ?_)
  | refine SrcEv.embed ?_
  | refine SrcEv.X ?_ ?_
  | refine SrcEv.H ?_ ?_
  | refine SrcEv.CX ?_ ?_ ?_ ?_ ?_
  | refine SrcEv.CCX ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  | refine SrcEv.measure ?_ ?_ ?_ ?_
  | refine SrcEv.cif ?_ ?_
  | refine SrcEv.ctrlRz ?_ ?_)

/-- An arithmetic side condition: evaluate the wire expressions, then `omega`. -/
scoped macro "sleaf" : tactic => `(tactic| first
  | omega
  | (simp [Reg, RegP, nexpr_eval] <;> (repeat' apply And.intro) <;> omega))

set_option hygiene false in
/-- A call by the callee's lemma; its precondition is left, evaluated at the call's arguments. -/
scoped macro "scall " t:term : tactic => `(tactic| (
  refine SrcEv.call rfl ($t _ rfl _ _ ?_) (by decide)
  simp only [FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip, List.zipWith,
    List.cons_append, List.nil_append, List.find?, nexpr_eval, Reg, RegP, Blk, Flg, Cell]
  simp [nexpr_eval] <;> (repeat' apply And.intro) <;> omega))

variable (A B : Nat) (hB : B ≤ dim)

/-! ## The cells -/

include hB in
theorem src_MAJ : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Cell A B o (val e "a") (val e "b") (val e "cw")) "MAJ" 10 := by
  src_intro
  repeat' sstep
  all_goals sleaf

include hB in
theorem src_UMA : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Cell A B o (val e "a") (val e "b") (val e "cw")) "UMA" 10 := by
  src_intro
  repeat' sstep
  all_goals sleaf

include hB in
theorem src_MAJinv : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Cell A B o (val e "a") (val e "b") (val e "cw")) "MAJinv" 10 := by
  src_intro
  repeat' sstep
  all_goals sleaf

include hB in
theorem src_qubitSwap : GadgetS ae dim true (Reg A B)
    (fun e o ↦ A ≤ o ∧ o + val e "a" < B ∧ o + val e "b" < B ∧ val e "a" ≠ val e "b")
    "qubitSwap" 10 := by
  src_intro
  repeat' sstep
  all_goals sleaf

include hB in
theorem src_prepConst : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "bits" + 1)) "prepConst" 10 := by
  src_intro
  repeat' sstep
  all_goals sleaf

include hB in
theorem src_prepMasked : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "bits" + 1) ∧
      Flg B o (val e "base") (2 * val e "bits" + 1) (val e "flag")) "prepMasked" 10 := by
  src_intro
  repeat' sstep
  all_goals sleaf

/-! ## The chains and the adder -/

include hB in
theorem src_majChain : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "n" + 1)) "majChain" 20 := by
  src_intro
  repeat' sstep
  all_goals scall (src_MAJ ae dim A B hB)

include hB in
theorem src_umaChainRev : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "n" + 1)) "umaChainRev" 20 := by
  src_intro
  repeat' sstep
  all_goals scall (src_UMA ae dim A B hB)

include hB in
theorem src_majChainInv : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "n" + 1)) "majChainInv" 20 := by
  src_intro
  repeat' sstep
  all_goals scall (src_MAJinv ae dim A B hB)

include hB in
theorem src_adder : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "n" + 1)) "adder" 30 := by
  src_intro
  repeat' sstep
  · scall (src_majChain ae dim A B hB)
  · scall (src_umaChainRev ae dim A B hB)

include hB in
theorem src_revRegSwap : GadgetS ae dim true (Reg A B)
    (fun e o ↦ A ≤ o ∧ o + val e "oA" + val e "n" ≤ B ∧ o + val e "oB" + val e "n" ≤ B ∧
      (val e "oA" + val e "n" ≤ val e "oB" ∨ val e "oB" + val e "n" ≤ val e "oA"))
    "revRegSwap" 20 := by
  src_intro
  repeat' sstep
  all_goals scall (src_qubitSwap ae dim A B hB)

include hB in
theorem src_swapAccMult : GadgetS ae dim true (Reg A B)
    (fun e o ↦ A ≤ o ∧ o + 3 * val e "bits" + 3 ≤ B) "swapAccMult" 20 := by
  src_intro
  repeat' sstep
  all_goals scall (src_qubitSwap ae dim A B hB)

include hB in
theorem src_encodeAdapter : GadgetS ae dim true (Reg A B)
    (fun e o ↦ A ≤ o ∧ o + 4 * val e "bits" + 3 ≤ B) "encodeAdapter" 30 := by
  src_intro
  repeat' sstep
  all_goals scall (src_revRegSwap ae dim A B hB)

/-! ## The modular addition -/

include hB in
theorem src_condAdd : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "bits" + 1) ∧
      Flg B o (val e "base") (2 * val e "bits" + 1) (val e "flag")) "condAdd" 40 := by
  src_intro
  repeat' sstep
  · scall (src_prepMasked ae dim A B hB)
  · scall (src_adder ae dim A B hB)
  · scall (src_prepMasked ae dim A B hB)

include hB in
theorem src_condSub : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "bits" + 1) ∧
      Flg B o (val e "base") (2 * val e "bits" + 1) (val e "flag")) "condSub" 50 := by
  src_intro
  repeat' sstep
  all_goals scall (src_condAdd ae dim A B hB)

include hB in
theorem src_compareConst : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "bits" + 1) ∧
      Flg B o (val e "base") (2 * val e "bits" + 1) (val e "flag")) "compareConst" 30 := by
  src_intro
  repeat' sstep
  all_goals first
    | scall (src_prepConst ae dim A B hB)
    | scall (src_majChain ae dim A B hB)
    | scall (src_majChainInv ae dim A B hB)
    | sleaf

include hB in
theorem src_ctrlCompare : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "bits" + 1) ∧
      Flg B o (val e "base") (2 * val e "bits" + 1) (val e "ctrl") ∧
      Flg B o (val e "base") (2 * val e "bits" + 1) (val e "flag")) "ctrlCompare" 30 := by
  src_intro
  repeat' sstep
  all_goals first
    | scall (src_prepMasked ae dim A B hB)
    | scall (src_majChain ae dim A B hB)
    | scall (src_majChainInv ae dim A B hB)
    | sleaf

include hB in
theorem src_cAddModN : GadgetS ae dim true (Reg A B)
    (fun e o ↦ Blk A B o (val e "base") (2 * val e "bits" + 1) ∧
      Flg B o (val e "base") (2 * val e "bits" + 1) (val e "ctrl") ∧
      Flg B o (val e "base") (2 * val e "bits" + 1) (val e "flag") ∧
      val e "ctrl" ≠ val e "flag") "cAddModN" 60 := by
  src_intro
  repeat' sstep
  all_goals first
    | scall (src_condAdd ae dim A B hB)
    | scall (src_compareConst ae dim A B hB)
    | scall (src_condSub ae dim A B hB)
    | scall (src_ctrlCompare ae dim A B hB)
    | sleaf

/-! ## The modular multiplication -/

include hB in
theorem src_modMulConst : GadgetS ae dim true (Reg A B)
    (fun e o ↦ A ≤ o ∧ o + 3 * val e "bits" + 3 ≤ B) "modMulConst" 70 := by
  src_intro
  repeat' sstep
  all_goals scall (src_cAddModN ae dim A B hB)

include hB in
theorem src_modMulInPlace : GadgetS ae dim true (Reg A B)
    (fun e o ↦ A ≤ o ∧ o + 3 * val e "bits" + 3 ≤ B) "modMulInPlace" 80 := by
  src_intro
  repeat' sstep
  all_goals first
    | scall (src_modMulConst ae dim A B hB)
    | scall (src_swapAccMult ae dim A B hB)

include hB in
/-- ★★ **The modular multiplication stays inside its `4·bits + 3` wires**, at every parameter
point, and every gate of it is well typed. -/
theorem src_modMulMCP : GadgetS ae dim true (Reg A B)
    (fun e o ↦ A ≤ o ∧ o + 4 * val e "bits" + 3 ≤ B) "modMulMCP" 90 := by
  src_intro
  repeat' sstep
  all_goals first
    | scall (src_encodeAdapter ae dim A B hB)
    | scall (src_modMulInPlace ae dim A B hB)

/-! ## The gadgets the program calls without a control -/

variable (U V : Nat) (hU : U ≤ dim)

include hU in
theorem src_nparH : GadgetS ae dim false (RegP U V)
    (fun e o ↦ o + val e "base" + val e "n" ≤ U) "nparH" 10 := by
  src_intro
  repeat' sstep
  all_goals sleaf

include hU in
theorem src_swapW : GadgetS ae dim false (RegP U V)
    (fun e o ↦ o + val e "a" < U ∧ o + val e "b" < U ∧ val e "a" ≠ val e "b") "swapW" 10 := by
  src_intro
  repeat' sstep
  all_goals sleaf

include hU in
theorem src_qftInv : GadgetS ae dim false (RegP U V)
    (fun e o ↦ o + val e "base" + val e "n" ≤ U) "qftInv" 20 := by
  src_intro
  repeat' sstep
  all_goals first
    | scall (src_swapW ae dim U V hU)
    | sleaf

include hU in
theorem src_measurePhase : GadgetS ae dim false (RegP U V)
    (fun e o ↦ o + val e "base" + val e "n" ≤ U ∧ V ≤ val e "cb" ∧ val e "cb" + val e "n" ≤ dim)
    "measurePhase" 10 := by
  src_intro
  repeat' sstep
  all_goals sleaf

end FormalRV.Audit.Vanilla.Compilation.ControlElimination
