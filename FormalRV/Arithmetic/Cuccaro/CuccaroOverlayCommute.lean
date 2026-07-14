/-
  FormalRV.Arithmetic.Cuccaro.CuccaroOverlayCommute -- GENERIC overlay-commute
  machinery for the Cuccaro conditional add/sub gadgets (shared arithmetic layer).

  A control-bit `overlay` layers a list of bit-updates (control register contents)
  onto a base bit-function.  The Cuccaro conditional add/sub gadgets and the
  uncontrolled offset add-const gadget all COMMUTE past an overlay of controls
  that sit outside the gadget's workspace `[q_start, q_start + 2*bits + 1)` (and,
  for the conditional gadgets, are distinct from the flag qubit).  An `update` at
  a position not touched by an overlay likewise commutes past it.

  These lemmas are entirely about the Cuccaro adder machinery -- they only consult
  `sqir_conditionalAddConstGate_commute_update_outside_fun`,
  `cuccaro_addConstGate_commute_update_outside_workspace`, and `update_comm`.
  They previously lived in the Audit layer
  (`FormalRV/Audit/Gidney2025/EkeraHastadOracleCorrect.lean`); moved DOWN here so
  BOTH that Audit file and the CFS reduce-per-window fold can reuse them without a
  layering violation (CFS must not import an Audit file).

  This file is ASCII-only (no Unicode anywhere, including comments).  No
  sorry/admit/axiom/native_decide.
-/
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRCondAdd
import FormalRV.Arithmetic.Cuccaro.CuccaroSQIRDirtyFlag.CuccaroControlledModularAddCorrectness
import FormalRV.Verifier.ProofGate

namespace FormalRV.BQAlgo

open FormalRV.Framework
open FormalRV.Framework.Gate

/-! ## The control-bit overlay. -/

/-- Layer a list of bit-updates (control register contents) onto a base
    bit-function. -/
def overlay (L : List (Prod Nat Bool)) (f : Nat -> Bool) : Nat -> Bool :=
  L.foldr (fun pb g => update g pb.1 pb.2) f

@[simp] theorem overlay_nil (f : Nat -> Bool) : overlay [] f = f := rfl

theorem overlay_cons (pb : Prod Nat Bool) (L : List (Prod Nat Bool)) (f : Nat -> Bool) :
    overlay (pb :: L) f = update (overlay L f) pb.1 pb.2 := rfl

/-! ## The conditional gadgets commute past a list of control updates. -/

/-- **A conditional-add gadget commutes past a list of control-bit updates**,
    provided every update sits outside the gadget's workspace
    `[q_start, q_start + 2*bits + 1)` and is not the flag qubit. -/
theorem condAdd_commute_overlay (bits q_start N flagPos : Nat) (L : List (Prod Nat Bool))
    (f : Nat -> Bool)
    (hL : forall pb, List.Mem pb L ->
      And (Or (pb.1 < q_start) (q_start + 2 * bits + 1 <= pb.1)) (Ne pb.1 flagPos)) :
    Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos) (overlay L f)
      = overlay L (Gate.applyNat (sqir_conditionalAddConstGate bits q_start N flagPos) f) := by
  induction L with
  | nil => rfl
  | cons pb rest ih =>
      rw [overlay_cons]
      rw [sqir_conditionalAddConstGate_commute_update_outside_fun bits q_start N flagPos pb.1 pb.2
            (overlay rest f) (hL pb (List.mem_cons_self ..)).1 (hL pb (List.mem_cons_self ..)).2]
      rw [ih (fun pb' hpb' => hL pb' (List.mem_cons_of_mem _ hpb'))]
      rw [overlay_cons]

/-- **A conditional-sub gadget commutes past a list of control-bit updates** (same as add). -/
theorem condSub_commute_overlay (bits q_start N flagPos : Nat) (L : List (Prod Nat Bool))
    (f : Nat -> Bool)
    (hL : forall pb, List.Mem pb L ->
      And (Or (pb.1 < q_start) (q_start + 2 * bits + 1 <= pb.1)) (Ne pb.1 flagPos)) :
    Gate.applyNat (sqir_conditionalSubConstGate bits q_start N flagPos) (overlay L f)
      = overlay L (Gate.applyNat (sqir_conditionalSubConstGate bits q_start N flagPos) f) := by
  unfold sqir_conditionalSubConstGate
  exact condAdd_commute_overlay bits q_start (2 ^ bits - N) flagPos L f hL

/-! ## An update commutes past an overlay of controls not touching it. -/

/-- **An update at `p` commutes past an overlay of controls not touching `p`.** -/
theorem update_overlay_comm (p : Nat) (b : Bool) (L : List (Prod Nat Bool)) (f : Nat -> Bool)
    (hp : forall pb, List.Mem pb L -> Ne pb.1 p) :
    update (overlay L f) p b = overlay L (update f p b) := by
  induction L with
  | nil => rfl
  | cons pb rest ih =>
      rw [overlay_cons, overlay_cons,
          update_comm (overlay rest f) pb.1 p pb.2 b (hp pb (List.mem_cons_self ..)),
          ih (fun pb' hpb' => hp pb' (List.mem_cons_of_mem _ hpb'))]

/-! ## The uncontrolled offset gadget commutes past a list of control updates. -/

/-- **The uncontrolled offset gadget commutes past an overlay of controls outside
    the workspace.** -/
theorem addConst_commute_overlay (bits q_start c : Nat) (L : List (Prod Nat Bool)) (f : Nat -> Bool)
    (hL : forall pb, List.Mem pb L -> Or (pb.1 < q_start) (q_start + 2 * bits + 1 <= pb.1)) :
    Gate.applyNat (cuccaro_addConstGate bits q_start c) (overlay L f)
      = overlay L (Gate.applyNat (cuccaro_addConstGate bits q_start c) f) := by
  induction L with
  | nil => rfl
  | cons pb rest ih =>
      rw [overlay_cons,
          cuccaro_addConstGate_commute_update_outside_workspace bits q_start c pb.1 pb.2
            (overlay rest f) (hL pb (List.mem_cons_self ..)),
          ih (fun pb' hpb' => hL pb' (List.mem_cons_of_mem _ hpb')), overlay_cons]

end FormalRV.BQAlgo

#verify_clean FormalRV.BQAlgo.condAdd_commute_overlay
#verify_clean FormalRV.BQAlgo.condSub_commute_overlay
#verify_clean FormalRV.BQAlgo.update_overlay_comm
#verify_clean FormalRV.BQAlgo.addConst_commute_overlay
