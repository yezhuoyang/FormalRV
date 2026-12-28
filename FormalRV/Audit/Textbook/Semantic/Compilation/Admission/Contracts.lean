import FormalRV.Descent.Passes.Admit.AdmitContractIntro
import FormalRV.Audit.Textbook.Semantic.Compilation.Admission.Library

/-!
# Textbook Shor: admission contracts of the control-eliminated unit

One `Contract` per gadget the control-eliminated program reaches: the three uncontrolled gadgets of
the Fourier transform and the readout, the Hadamard layer, and the 21 controlled twins.  `Q` is
the quantum width (every gate and every measured qubit lies below it) and `D` the data width
(every record lies in `[Q, D)`).

The modular multiplication is called at a shift (`@ shift(m)`, and `@ shift(bits)` inside it), so,
unlike the three paper programs, no precondition fixes the placement offset: each reads its wires
at the offset `o` the gadget is placed at.

A controlled twin has two formals more than its source gadget: the control `__cw` and the scratch
wire `__anc` through which a doubly-controlled Toffoli is made.  Its precondition is its source
gadget's block of wires, below `Q`, and those two wires outside the block (`Block`).

The 21 source gadgets the program reaches only through their twins get `False`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Vanilla.Compilation.Admission

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.Descent.Passes

/-- The value a name has in an environment. -/
scoped notation "val" => FormalRV.Symbolic.ScalarEnv.get

variable (Q D : Nat)

/-! ## Preconditions -/

/-- The wire `x` of a gadget placed at `o` is below `Q` and outside the block `[lo, lo + len)`. -/
def Out (o lo len x : Nat) : Prop := o + x < Q ∧ (x < lo ∨ lo + len ≤ x)

/-- A controlled block: the wires `[lo, lo + len)` of a gadget placed at `o` lie below `Q`, and
the control `cw` and the scratch `anc` are two different wires below `Q` outside them. -/
def Block (o lo len cw anc : Nat) : Prop :=
  o + lo + len ≤ Q ∧ Out Q o lo len cw ∧ Out Q o lo len anc ∧ cw ≠ anc

/-- A flag of a controlled block: a third wire below `Q` outside it. -/
def Flag (o lo len f cw anc : Nat) : Prop := Out Q o lo len f ∧ f ≠ cw ∧ f ≠ anc

/-- A controlled adder cell: three cell wires, the control and the scratch, five different wires
below `Q`. -/
def preCell (o a b c cw anc : Nat) : Prop :=
  o + a < Q ∧ o + b < Q ∧ o + c < Q ∧ o + cw < Q ∧ o + anc < Q ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    cw ≠ a ∧ cw ≠ b ∧ cw ≠ c ∧ anc ≠ a ∧ anc ≠ b ∧ anc ≠ c ∧ cw ≠ anc

/-- A swap of two wires. -/
def preSwap (o a b : Nat) : Prop := o + a < Q ∧ o + b < Q ∧ a ≠ b

/-- A controlled swap: the two wires and the control. -/
def preSwapC (o a b cw : Nat) : Prop := preSwap Q o a b ∧ o + cw < Q ∧ cw ≠ a ∧ cw ≠ b

/-- A controlled swap of two registers `[a, a + n)` and `[b, b + n)`. -/
def preRegSwap (o n a b cw : Nat) : Prop :=
  o + a + n ≤ Q ∧ o + b + n ≤ Q ∧ (a + n ≤ b ∨ b + n ≤ a) ∧ o + cw < Q ∧
    (cw < a ∨ a + n ≤ cw) ∧ (cw < b ∨ b + n ≤ cw)

/-- The frame of one controlled modular multiplication, placed at `o`: the input register
`[0, bits)`, then the in-place multiplier's frame `[bits, 4·bits + 5)`, whose last two wires are
the multiplier's own control and scratch; the control `cw` lies above. -/
def preMCP (o bits cw : Nat) : Prop := 4 * bits + 5 ≤ cw ∧ o + cw < Q

/-! ## The contract table -/

/-- **The contracts of the control-eliminated unit.** -/
def K : String → Contract
  | "nparH" | "qftInv" =>
      ⟨fun e o ↦ o + val e "base" + val e "n" ≤ Q, fun _ ↦ 1⟩
  | "swapW" => ⟨fun e o ↦ preSwap Q o (val e "a") (val e "b"), fun _ ↦ 0⟩
  | "measurePhase" =>
      ⟨fun e o ↦ o + val e "base" + val e "n" ≤ Q ∧ Q ≤ val e "cb" ∧ val e "cb" + val e "n" ≤ D,
        fun _ ↦ 0⟩
  | "!ctl!MAJ" | "!ctl!UMA" | "!ctl!MAJinv" =>
      ⟨fun e o ↦ preCell Q o (val e "a") (val e "b") (val e "cw") (val e "__cw") (val e "__anc"),
        fun _ ↦ 0⟩
  | "!ctl!qubitSwap" =>
      ⟨fun e o ↦ preSwapC Q o (val e "a") (val e "b") (val e "__cw"), fun _ ↦ 0⟩
  | "!ctl!prepConst" =>
      ⟨fun e o ↦ Block Q o (val e "base") (2 * val e "bits" + 1) (val e "__cw") (val e "__anc"),
        fun _ ↦ 0⟩
  | "!ctl!prepMasked" =>
      ⟨fun e o ↦ Block Q o (val e "base") (2 * val e "bits" + 1) (val e "__cw") (val e "__anc") ∧
        Flag Q o (val e "base") (2 * val e "bits" + 1) (val e "flag") (val e "__cw")
          (val e "__anc"), fun _ ↦ 0⟩
  | "!ctl!majChain" | "!ctl!umaChainRev" | "!ctl!majChainInv" =>
      ⟨fun e o ↦ Block Q o (val e "base") (2 * val e "n" + 1) (val e "__cw") (val e "__anc"),
        fun _ ↦ 1⟩
  | "!ctl!revRegSwap" =>
      ⟨fun e o ↦ preRegSwap Q o (val e "n") (val e "oA") (val e "oB") (val e "__cw"), fun _ ↦ 1⟩
  | "!ctl!swapAccMult" =>
      ⟨fun e o ↦ Block Q o 1 (3 * val e "bits" + 2) (val e "__cw") (val e "__anc"), fun _ ↦ 1⟩
  | "!ctl!adder" =>
      ⟨fun e o ↦ Block Q o (val e "base") (2 * val e "n" + 1) (val e "__cw") (val e "__anc"),
        fun _ ↦ 2⟩
  | "!ctl!encodeAdapter" =>
      ⟨fun e o ↦ 4 * val e "bits" + 3 ≤ val e "__cw" ∧ o + val e "__cw" < Q, fun _ ↦ 2⟩
  | "!ctl!compareConst" =>
      ⟨fun e o ↦ Block Q o (val e "base") (2 * val e "bits" + 1) (val e "__cw") (val e "__anc") ∧
        Flag Q o (val e "base") (2 * val e "bits" + 1) (val e "flag") (val e "__cw")
          (val e "__anc"), fun _ ↦ 2⟩
  | "!ctl!ctrlCompare" =>
      ⟨fun e o ↦ Block Q o (val e "base") (2 * val e "bits" + 1) (val e "__cw") (val e "__anc") ∧
        Flag Q o (val e "base") (2 * val e "bits" + 1) (val e "ctrl") (val e "__cw")
          (val e "__anc") ∧
        Flag Q o (val e "base") (2 * val e "bits" + 1) (val e "flag") (val e "__cw")
          (val e "__anc"), fun _ ↦ 2⟩
  | "!ctl!condAdd" =>
      ⟨fun e o ↦ Block Q o (val e "base") (2 * val e "bits" + 1) (val e "__cw") (val e "__anc") ∧
        Flag Q o (val e "base") (2 * val e "bits" + 1) (val e "flag") (val e "__cw")
          (val e "__anc"), fun _ ↦ 3⟩
  | "!ctl!condSub" =>
      ⟨fun e o ↦ Block Q o (val e "base") (2 * val e "bits" + 1) (val e "__cw") (val e "__anc") ∧
        Flag Q o (val e "base") (2 * val e "bits" + 1) (val e "flag") (val e "__cw")
          (val e "__anc"), fun _ ↦ 4⟩
  | "!ctl!cAddModN" =>
      ⟨fun e o ↦ Block Q o (val e "base") (2 * val e "bits" + 1) (val e "__cw") (val e "__anc") ∧
        Flag Q o (val e "base") (2 * val e "bits" + 1) (val e "ctrl") (val e "__cw")
          (val e "__anc") ∧
        Flag Q o (val e "base") (2 * val e "bits" + 1) (val e "flag") (val e "__cw")
          (val e "__anc") ∧ val e "ctrl" ≠ val e "flag", fun _ ↦ 5⟩
  | "!ctl!modMulConst" =>
      ⟨fun e o ↦ Block Q o 1 (3 * val e "bits" + 2) (val e "__cw") (val e "__anc"), fun _ ↦ 6⟩
  | "!ctl!modMulInPlace" =>
      ⟨fun e o ↦ Block Q o 1 (3 * val e "bits" + 2) (val e "__cw") (val e "__anc"), fun _ ↦ 7⟩
  | "!ctl!modMulMCP" => ⟨fun e o ↦ preMCP Q o (val e "bits") (val e "__cw"), fun _ ↦ 8⟩
  | _ => ⟨fun _ _ ↦ False, fun _ ↦ 0⟩

variable (ae : ArrEnv)

/-- **A gadget of the control-eliminated unit meets its contract.** -/
abbrev GadgetOK (g : String) : Prop := GadgetKP vaLib (SynthOK D ae) D ae (K Q D) g

/-! ## Proof tactics -/

set_option hygiene false in
/-- Unfold a gadget: find it, compute its IR, and read its precondition. -/
scoped macro "gadget_intro" : tactic => `(tactic| (
  intro d hd R hR env off hpre
  simp only [vaLib, GadgetEnv.find, List.find?] at hd
  simp at hd
  subst hd
  simp [dict, fuse, MapExpr.idM, idxVar] at hR
  subst hR
  simp only [K, FormalRV.Symbolic.ScalarEnv.get_varEnv, Out, Block, Flag, preCell, preSwap,
      preSwapC, preRegSwap, preMCP] at hpre ⊢))

set_option hygiene false in
/-- The value of a name in the gadget's environment `env`, as `simp` leaves it. -/
scoped macro "lk " s:str : term =>
  `((Option.map (fun x => x.2) (List.find? (fun p => p.1 == $s) env)).getD 0)

set_option hygiene false in
/-- An identity-placed call site by the callee's contract, the callee's formals computed by
evaluation; the precondition and the rank are left, unfolded. -/
scoped macro "callk" : tactic => `(tactic| (
  refine callKP_id _ (params_of_find rfl) ⟨_, rfl⟩ (by decide) rfl rfl ?_ ?_ <;>
    simp only [K, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip, List.zipWith,
      List.cons_append, List.nil_append, List.find?, nexpr_eval, Out, Block, Flag, preCell,
      preSwap, preSwapC, preRegSwap, preMCP] <;>
    simp))

set_option hygiene false in
/-- A shifted call site by the callee's contract. -/
scoped macro "callk_shift" : tactic => `(tactic| (
  refine callKP_shift _ (params_of_find rfl) ⟨_, rfl⟩ (by decide) rfl rfl ?_ ?_ <;>
    simp only [K, FormalRV.Symbolic.ScalarEnv.get_varEnv, List.map, List.zip, List.zipWith,
      List.cons_append, List.nil_append, List.find?, nexpr_eval, Out, Block, Flag, preCell,
      preSwap, preSwapC, preRegSwap, preMCP] <;>
    simp))

/-- Split the obligations: conjunctions, binders, a `decide p = true` by `p`, leaf runs by the run
and backend checks, and arithmetic by `omega`.  Call sites are left open. -/
scoped macro "obl" : tactic => `(tactic| (
  repeat' (first
    | (refine Or.inl ⟨?_, by decide⟩)
    | apply And.intro
    | apply decide_eq_true
    | intro)
  all_goals (try omega)))

/-- `obl`, then every remaining call site by its callee's contract. -/
scoped macro "auto_adm" : tactic => `(tactic| (obl; all_goals (try (callk; all_goals obl))))

end FormalRV.Audit.Vanilla.Compilation.Admission
