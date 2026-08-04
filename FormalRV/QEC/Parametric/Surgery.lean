/-
  FormalRV.QEC.Parametric.Surgery
  ───────────────────────────────
  **THE PPM → LATTICE-SURGERY COMPILER.**  Definitions only; theorems in `SurgeryCorrect.lean`.

  Each PPM statement is lowered to EXPLICIT lattice surgery — request helpers, open the seam
  (merge), run `d` rounds of syndrome extraction, close the seam (split), release helpers, apply the
  classical Pauli-frame update.  Nothing else happens.

  ## The design, and why it is easy

  Helper (ancilla / magic) patches and the routing between them are supplied by a **virtual
  machine**: the compiler emits `request`/`release` SYSCALLS and never allocates or routes a qubit.
  That is the assumption, and it is what makes this tractable — the compiler does not have to solve
  placement, which is the genuinely hard research problem (`COMPILER_DESIGN.md` §4-§5).

  Because of that, the compiler is a **structure-preserving map**: `seq ↦ seq`, `forRange ↦ forRange`
  with the SAME loop variable and the SAME symbolic bounds. The loop structure is not touched, not
  unrolled, not re-derived. `compile_forRange` (in the proof module) is `rfl`.

  ## What the emitted object is

  A `LSProg` — the same shape as the source `QecProgS`, with each statement replaced by its surgery
  phase list. So the compiled program is still parametric and still printable, by construction
  rather than by effort.
-/
import FormalRV.QEC.Parametric.RoutingContract

namespace FormalRV.QEC.Parametric

open FormalRV.PPM.Prog

/-! ## §1. The virtual machine's interface.

The compiler asks; the VM supplies. Everything about placement, routing and reuse lives behind
this request and is assumed to succeed. -/

/-- **THE MAGIC SPECIES.**  A `|T⟩` and a `|CCZ⟩` come from different factories at different cost,
so they must never be summed into one number.  Keeping them apart in the SYNTAX is what makes an
accurate factory count possible downstream. -/
inductive MagicKind where
  /-- One `|T⟩` state, occupying ONE logical patch. -/
  | tState
  /-- One `|CCZ⟩` state, occupying THREE logical patches. -/
  | cczState
  deriving DecidableEq, Repr, Inhabited

/-- Logical patches one magic state occupies.  ⚠ A `|CCZ⟩` is ONE state on THREE patches — states
and patches are different quantities and conflating them triples the factory demand. -/
def MagicKind.patches : MagicKind → Nat
  | .tState => 1
  | .cczState => 3

/-- **THE SYSCALL PAYLOAD.**  What the VM must supply for one surgery: at most one magic STATE (of
a named species), the logical patches it occupies, and routing channels wide enough to join the
merge's patches at distance `d`. -/
structure HelperReq where
  /-- The magic state consumed, if any.  `none` for a plain joint measurement. -/
  magic : Option MagicKind
  /-- Logical patches the magic state occupies (`0` when `magic = none`). -/
  magicPatches : Nat
  /-- Routing channels the VM must open, from the `RoutingSpec` contract. -/
  routingWidth : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## §2. Explicit lattice-surgery phases.

`merge` and `split` are separate constructors, and `extract` carries the round count, so the
syndrome extraction is present in the SYNTAX and cannot be silently dropped. -/

/-- One phase of explicitly compiled lattice surgery. -/
inductive LSPhase where
  /-- SYSCALL: ask the VM for helper patches and routing. -/
  | request (h : HelperReq)
  /-- Open the seam: join `patches` along the boundary of type `axis`. -/
  | merge (axis : PKind) (patches : List IdxExpr)
  /-- Open the seam whose axis is selected at runtime by the parity of `sel` (Litinski's
  selective destruction — the one adaptive primitive the π/8 block needs). -/
  | condMerge (sel : List IdxExpr) (axisT : PKind) (patchesT : List IdxExpr)
              (axisE : PKind) (patchesE : List IdxExpr)
  /-- Run `rounds` rounds of merged-code syndrome extraction.  `rounds = d`. -/
  | extract (rounds : Nat)
  /-- Close the seam. -/
  | split
  /-- SYSCALL: hand the helpers back. -/
  | release (h : HelperReq)
  /-- Classical Pauli-frame update — ZERO physical operations. -/
  | frame (op : LogicalOp)
  /-- Outcome-conditioned classical Pauli-frame update — ZERO physical operations. -/
  | condFrameP (parity : List IdxExpr) (op : LogicalOp)
  deriving DecidableEq, Repr, Inhabited

/-- The compiled program: the SAME shape as `QecProgS`, so loops stay loops. -/
inductive LSProg where
  | skip
  | phases (ps : List LSPhase)
  | seq (a b : LSProg)
  | forRange (v : String) (lo hi : IdxExpr) (body : LSProg)
  deriving Inhabited

/-! ## §3. The per-statement lowering.

One surgery = `request ⨾ merge ⨾ extract d ⨾ split ⨾ release`.  A `useCCZ` is three of them.
Frame updates emit no surgery at all. -/

/-- The helper request for a merge spanning `k` patches at distance `d`, priced by the routing
contract.  The magic patch count is DERIVED from the species, never supplied. -/
def reqFor (S : RoutingSpec) (d : Nat) (m : Option MagicKind) (k : Nat) : HelperReq :=
  { magic := m
    magicPatches := match m with | none => 0 | some kd => kd.patches
    routingWidth := S.ancillaPerMerge k d }

/-- Open a seam, run `d` rounds of syndrome extraction, close it. -/
def mergeBlock (d : Nat) (axis : PKind) (patches : List IdxExpr) : List LSPhase :=
  [ .merge axis patches, .extract d, .split ]

/-- One complete surgery: syscall, merge block, syscall. -/
def oneSurgery (S : RoutingSpec) (d : Nat) (m : Option MagicKind) (axis : PKind)
    (patches : List IdxExpr) : List LSPhase :=
  let h := reqFor S d m patches.length
  [ .request h ] ++ mergeBlock d axis patches ++ [ .release h ]

/-- **THE COMPILER, PER STATEMENT.**  Dispatches on all six constructors. -/
def compileStmt (S : RoutingSpec) (d : Nat) : QecStmtS → List LSPhase
  | .meas _ op => oneSurgery S d none op.axis op.wires
  | .measSel _ sel opT opE =>
      let k := max opT.wires.length opE.wires.length
      let h := reqFor S d none k
      [ .request h
      , .condMerge sel opT.axis opT.wires opE.axis opE.wires
      , .extract d, .split, .release h ]
  | .magicT q m =>
      -- gate teleportation: ONE |T⟩, one joint Z̄⊗Z̄ merge, then the S-correction
      oneSurgery S d (some .tState) PKind.z [q, m] ++ [ .condFrameP [q] ⟨PKind.z, [q]⟩ ]
  | .magicCCZ a b c mA mB mC =>
      -- ⚠ ONE |CCZ⟩ state on THREE patches, consumed by THREE merges that SHARE it.
      -- One request/release for the state; three merge blocks against it.
      let h := reqFor S d (some .cczState) 2
      [ .request h ]
        ++ mergeBlock d PKind.z [a, mA]
        ++ mergeBlock d PKind.z [b, mB]
        ++ mergeBlock d PKind.z [c, mC]
        ++ [ .release h, .condFrameP [a, b, c] ⟨PKind.z, [a, b, c]⟩ ]
  | .frameUpd op => [ .frame op ]
  | .condFrame par op => [ .condFrameP par op ]

/-- **THE COMPILER.**  Structure-preserving: `seq ↦ seq`, and `forRange` keeps its loop variable and
its symbolic bounds.  The loop is not touched. -/
def compile (S : RoutingSpec) (d : Nat) : QecProgS → LSProg
  | .skip => .skip
  | .stmt s => .phases (compileStmt S d s)
  | .seq a b => .seq (compile S d a) (compile S d b)
  | .forRange v lo hi b => .forRange v lo hi (compile S d b)

/-! ## §4. Reading the compiled object back.

Resource and attribution are computed FROM the emitted phases, not from the source — so a count
cannot silently ignore the compiler. -/

/-- The merges a phase list actually opens, as (axis, patches).  A `condMerge` contributes BOTH
branches, since either may be the one executed. -/
def emittedMerges : List LSPhase → List (PKind × List IdxExpr)
  | [] => []
  | .merge a ps :: rest => (a, ps) :: emittedMerges rest
  | .condMerge _ aT pT aE pE :: rest => (aT, pT) :: (aE, pE) :: emittedMerges rest
  | _ :: rest => emittedMerges rest

/-- The merges a SOURCE statement intends to perform. -/
def intendedMerges : QecStmtS → List (PKind × List IdxExpr)
  | .meas _ op => [(op.axis, op.wires)]
  | .measSel _ _ opT opE => [(opT.axis, opT.wires), (opE.axis, opE.wires)]
  | .magicT q m => [(PKind.z, [q, m])]
  | .magicCCZ a b c mA mB mC => [(PKind.z, [a, mA]), (PKind.z, [b, mB]), (PKind.z, [c, mC])]
  | .frameUpd _ => []
  | .condFrame _ _ => []

/-- Total syndrome-extraction rounds a phase list runs. -/
def emittedRounds : List LSPhase → Nat
  | [] => 0
  | .extract r :: rest => r + emittedRounds rest
  | _ :: rest => emittedRounds rest

/-- Number of seams opened. -/
def emittedMergeCount : List LSPhase → Nat
  | [] => 0
  | .merge _ _ :: rest => 1 + emittedMergeCount rest
  | .condMerge _ _ _ _ _ :: rest => 1 + emittedMergeCount rest
  | _ :: rest => emittedMergeCount rest

/-- Number of seams closed. -/
def emittedSplitCount : List LSPhase → Nat
  | [] => 0
  | .split :: rest => 1 + emittedSplitCount rest
  | _ :: rest => emittedSplitCount rest

/-- Peak routing width requested by a phase list. -/
def emittedRoutingPeak : List LSPhase → Nat
  | [] => 0
  | .request h :: rest => max h.routingWidth (emittedRoutingPeak rest)
  | _ :: rest => emittedRoutingPeak rest

/-- Magic patches requested at peak. -/
def emittedHelperPeak : List LSPhase → Nat
  | [] => 0
  | .request h :: rest => max h.magicPatches (emittedHelperPeak rest)
  | _ :: rest => emittedHelperPeak rest

/-- **|T⟩ STATES CONSUMED** by a phase list — one per `request` naming `tState`. -/
def emittedTStates : List LSPhase → Nat
  | [] => 0
  | .request h :: rest =>
      (match h.magic with | some .tState => 1 | _ => 0) + emittedTStates rest
  | _ :: rest => emittedTStates rest

/-- **|CCZ⟩ STATES CONSUMED** by a phase list.  Counted SEPARATELY from `|T⟩`: different factory,
different cost, and summing them would silently pick a CCZ→T conversion factor. -/
def emittedCczStates : List LSPhase → Nat
  | [] => 0
  | .request h :: rest =>
      (match h.magic with | some .cczState => 1 | _ => 0) + emittedCczStates rest
  | _ :: rest => emittedCczStates rest

/-! ## §5. Whole-program resource, O(syntax), read off the COMPILED object. -/

/-- Total rounds: `trips × body`, loop never expanded. -/
def lsRounds (env : String → Nat) : LSProg → Nat
  | .skip => 0
  | .phases ps => emittedRounds ps
  | .seq a b => lsRounds env a + lsRounds env b
  | .forRange v lo hi b =>
      (hi.eval env - lo.eval env) * lsRounds (fun t => if t = v then 0 else env t) b

/-- Total seams opened: `trips × body`. -/
def lsMerges (env : String → Nat) : LSProg → Nat
  | .skip => 0
  | .phases ps => emittedMergeCount ps
  | .seq a b => lsMerges env a + lsMerges env b
  | .forRange v lo hi b =>
      (hi.eval env - lo.eval env) * lsMerges (fun t => if t = v then 0 else env t) b

/-- Peak routing width — a `max`, since the VM reclaims on `release`. -/
def lsRoutingPeak : LSProg → Nat
  | .skip => 0
  | .phases ps => emittedRoutingPeak ps
  | .seq a b => max (lsRoutingPeak a) (lsRoutingPeak b)
  | .forRange _ _ _ b => lsRoutingPeak b

/-- Peak helper patches. -/
def lsHelperPeak : LSProg → Nat
  | .skip => 0
  | .phases ps => emittedHelperPeak ps
  | .seq a b => max (lsHelperPeak a) (lsHelperPeak b)
  | .forRange _ _ _ b => lsHelperPeak b

end FormalRV.QEC.Parametric
