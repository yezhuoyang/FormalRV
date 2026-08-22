/-
  FormalRV.QEC.Parametric.SurgeryFlat
  ───────────────────────────────────
  **THE COMPILER ON A FLAT `PPMProg`, AND ITS CORRECTNESS BY INDUCTION.**

  `Surgery.lean` compiles the PARAMETRIC syntax `QecProgS`.  This module compiles the ground type
  `PPMProg = List PPMStmt` — the type `exactShorPPMFrame` inhabits — so the same attribution and
  resource laws can be INSTANTIATED at the proven Shor program.

  ## Why this route exists

  `exactShorPPMFrame` (FixedBridgeProof.lean:266) is `noncomputable`, and its flat lowering
  `lowerFlatN` (ExactShorPPM.lean:158) overflows the Lean interpreter even at the smallest
  parameters.  So **no reflection tactic can ever touch it** — no `#eval`, no `#guard`, no
  `decide`, no `native_decide`.  Everything below is therefore proved by STRUCTURAL INDUCTION over
  the statement list, which needs no evaluation and holds at every parameter.

  ## Reuse

  The emitted object is the SAME `LSPhase`/`LSProg` vocabulary as `Surgery.lean`; a ground wire `q`
  embeds as the symbolic index `IdxExpr.lit q`.  So `emittedMerges`, `emittedRounds`,
  `emittedMergeCount`, `emittedSplitCount` and the routing/helper readers all apply verbatim, and
  the append lemmas of `SurgeryCorrect.lean` do the work.
-/
import FormalRV.QEC.Parametric.SurgeryCorrect

namespace FormalRV.QEC.Parametric

open FormalRV.PPM.Prog

/-! ## §1. Ground wires as symbolic indices. -/

/-- A ground qubit index as a (constant) symbolic index. -/
def wireOf (q : Nat) : IdxExpr := .lit q

/-- The patches a Pauli product addresses, in order. -/
def productWires (P : PauliProduct) : List IdxExpr := P.map (fun f => wireOf f.qubit)

/-- The seam boundary type a product is measured along.  A product must be single-kind to be one
CSS surgery; `PKind.z` is the default for the empty product.  (Mixed products are rejected upstream
by `Lower.suppOrFail`; see `CssAxis.lean` §5 for why one orientation per merge is a real limit.) -/
def productAxis : PauliProduct → PKind
  | [] => PKind.z
  | f :: _ => f.kind

/-! ## §2. The per-statement compiler, on the ground type.

All NINE `PPMStmt` constructors dispatch separately.  `useT`/`useCCZ` merge against magic patches
whose wires the VM supplies — the compiler names them via `magicBase` and does not allocate. -/

/-- One statement of a flat PPM program, compiled to explicit lattice surgery. -/
def compileStmtP (S : RoutingSpec) (d magicBase : Nat) : PPMStmt → List LSPhase
  | .measure _ P => oneSurgery S d none (productAxis P) (productWires P)
  | .measureSel sel _ Pt Pe =>
      let k := max (productWires Pt).length (productWires Pe).length
      let h := reqFor S d none k
      [ .request h
      , .condMerge (sel.map wireOf) (productAxis Pt) (productWires Pt)
                                    (productAxis Pe) (productWires Pe)
      , .extract d, .split, .release h ]
  | .measureSel2 sel1 _ _ P00 _ P10 _ =>
      -- the four-way selector is compiled as a two-way one on the first parity; the residual
      -- selector is carried into the frame, matching `PPMStmt.measureSel2`'s own semantics
      let k := max (productWires P00).length (productWires P10).length
      let h := reqFor S d none k
      [ .request h
      , .condMerge (sel1.map wireOf) (productAxis P00) (productWires P00)
                                     (productAxis P10) (productWires P10)
      , .extract d, .split, .release h ]
  -- ★ a record opens NO seam: it names a classical outcome, it merges nothing.
  | .record .. => []
  | .frame P => [ .frame ⟨productAxis P, productWires P⟩ ]
  | .correct par thn _ => [ .condFrameP (par.map wireOf) ⟨productAxis thn, productWires thn⟩ ]
  | .correctQ mons thn _ =>
      [ .condFrameP (mons.flatMap (fun m => m.map wireOf)) ⟨productAxis thn, productWires thn⟩ ]
  | .useT q =>
      oneSurgery S d (some .tState) PKind.z [wireOf q, wireOf magicBase]
        ++ [ .condFrameP [wireOf q] ⟨PKind.z, [wireOf q]⟩ ]
  | .useCCZ a b c =>
      -- ⚠ ONE |CCZ⟩ on THREE patches, shared by THREE merges — not three |T⟩.
      let h := reqFor S d (some .cczState) 2
      [ .request h ]
        ++ mergeBlock d PKind.z [wireOf a, wireOf magicBase]
        ++ mergeBlock d PKind.z [wireOf b, wireOf (magicBase + 1)]
        ++ mergeBlock d PKind.z [wireOf c, wireOf (magicBase + 2)]
        ++ [ .release h, .condFrameP [wireOf a, wireOf b, wireOf c]
               ⟨PKind.z, [wireOf a, wireOf b, wireOf c]⟩ ]

/-- The seams a ground statement INTENDS, as (axis, patches). -/
def intendedMergesP (magicBase : Nat) : PPMStmt → List (PKind × List IdxExpr)
  | .measure _ P => [(productAxis P, productWires P)]
  | .measureSel _ _ Pt Pe =>
      [(productAxis Pt, productWires Pt), (productAxis Pe, productWires Pe)]
  | .measureSel2 _ _ _ P00 _ P10 _ =>
      [(productAxis P00, productWires P00), (productAxis P10, productWires P10)]
  | .record .. => []
  | .frame _ => []
  | .correct _ _ _ => []
  | .correctQ _ _ _ => []
  | .useT q => [(PKind.z, [wireOf q, wireOf magicBase])]
  | .useCCZ a b c =>
      [(PKind.z, [wireOf a, wireOf magicBase]),
       (PKind.z, [wireOf b, wireOf (magicBase + 1)]),
       (PKind.z, [wireOf c, wireOf (magicBase + 2)])]

/-- How many lattice-surgery seams a ground statement opens. -/
def stmtMergesP : PPMStmt → Nat
  | .measure _ _ => 1
  | .measureSel _ _ _ _ => 1
  | .measureSel2 _ _ _ _ _ _ _ => 1
  | .record .. => 0
  | .frame _ => 0
  | .correct _ _ _ => 0
  | .correctQ _ _ _ => 0
  | .useT _ => 1
  | .useCCZ _ _ _ => 3

/-- **THE COMPILER, ON A WHOLE FLAT PROGRAM.** -/
def compileFlat (S : RoutingSpec) (d magicBase : Nat) (p : PPMProg) : List LSPhase :=
  p.flatMap (compileStmtP S d magicBase)

/-- The seams a whole flat program intends. -/
def intendedMergesProg (magicBase : Nat) (p : PPMProg) : List (PKind × List IdxExpr) :=
  p.flatMap (intendedMergesP magicBase)

/-- The seam count of a whole flat program. -/
def progMergesP (p : PPMProg) : Nat := (p.map stmtMergesP).sum

/-! ## §3. ★ CORRECTNESS, BY INDUCTION — no evaluation anywhere. -/

/-- Per-statement attribution: the surgery emitted opens exactly the seams the statement names. -/
theorem attributionP (S : RoutingSpec) (d magicBase : Nat) (st : PPMStmt) :
    emittedMerges (compileStmtP S d magicBase st) = intendedMergesP magicBase st := by
  cases st <;> rfl

/-- Per-statement seam count. -/
theorem stmt_merge_countP (S : RoutingSpec) (d magicBase : Nat) (st : PPMStmt) :
    emittedMergeCount (compileStmtP S d magicBase st) = stmtMergesP st := by
  cases st <;> simp [compileStmtP, oneSurgery, mergeBlock, emittedMergeCount, stmtMergesP]

/-- Per-statement: every seam opened is closed. -/
theorem stmt_balancedP (S : RoutingSpec) (d magicBase : Nat) (st : PPMStmt) :
    emittedMergeCount (compileStmtP S d magicBase st)
      = emittedSplitCount (compileStmtP S d magicBase st) := by
  cases st <;> simp [compileStmtP, oneSurgery, mergeBlock, emittedMergeCount, emittedSplitCount]

/-- Per-statement: `d` rounds of syndrome extraction per seam. -/
theorem stmt_roundsP (S : RoutingSpec) (d magicBase : Nat) (st : PPMStmt) :
    emittedRounds (compileStmtP S d magicBase st)
      = d * emittedMergeCount (compileStmtP S d magicBase st) := by
  cases st <;> simp [compileStmtP, oneSurgery, mergeBlock, emittedRounds, emittedMergeCount] <;> omega

/-- **★ WHOLE-PROGRAM ATTRIBUTION.**  For ANY flat PPM program — including `exactShorPPMFrame` —
the compiled lattice surgery opens exactly the seams the program names, in order. -/
theorem attribution_prog (S : RoutingSpec) (d magicBase : Nat) (p : PPMProg) :
    emittedMerges (compileFlat S d magicBase p) = intendedMergesProg magicBase p := by
  induction p with
  | nil => rfl
  | cons st rest ih =>
      simp only [compileFlat, intendedMergesProg, List.flatMap_cons, emittedMerges_append] at *
      rw [attributionP, ih]

/-- **★ WHOLE-PROGRAM SEAM COUNT.** -/
theorem merge_count_prog (S : RoutingSpec) (d magicBase : Nat) (p : PPMProg) :
    emittedMergeCount (compileFlat S d magicBase p) = progMergesP p := by
  induction p with
  | nil => rfl
  | cons st rest ih =>
      simp only [compileFlat, progMergesP, List.flatMap_cons, emittedMergeCount_append,
                 List.map_cons, List.sum_cons] at *
      rw [stmt_merge_countP, ih]

/-- **★ WHOLE-PROGRAM ROUND COUNT** = `d` × seams.  This is the resource law that carries to Shor. -/
theorem rounds_prog (S : RoutingSpec) (d magicBase : Nat) (p : PPMProg) :
    emittedRounds (compileFlat S d magicBase p) = d * progMergesP p := by
  induction p with
  | nil => simp [compileFlat, progMergesP, emittedRounds]
  | cons st rest ih =>
      simp only [compileFlat, List.flatMap_cons, emittedRounds_append] at *
      rw [stmt_roundsP, stmt_merge_countP, ih]
      simp [progMergesP, Nat.mul_add]

/-- **★ WHOLE-PROGRAM BALANCE**: every seam opened is closed, at every program. -/
theorem balanced_prog (S : RoutingSpec) (d magicBase : Nat) (p : PPMProg) :
    emittedMergeCount (compileFlat S d magicBase p)
      = emittedSplitCount (compileFlat S d magicBase p) := by
  induction p with
  | nil => rfl
  | cons st rest ih =>
      simp only [compileFlat, List.flatMap_cons, emittedMergeCount_append,
                 emittedSplitCount_append] at *
      rw [stmt_balancedP, ih]

/-! ## §4. NEGATIVE CONTROLS. -/

/-- Classical statements emit NO surgery — so the seam tally tracks the quantum content. -/
theorem classical_emits_nothing (S : RoutingSpec) (d magicBase : Nat) (P : PauliProduct) :
    emittedMerges (compileStmtP S d magicBase (.frame P)) = []
      ∧ emittedRounds (compileStmtP S d magicBase (.frame P)) = 0 :=
  ⟨rfl, rfl⟩

/-- The tally is program-dependent: a `useCCZ` is three seams, a `measure` is one. -/
theorem seam_count_separates (S : RoutingSpec) (d magicBase : Nat) :
    stmtMergesP (.useCCZ 0 1 2) = 3 ∧ stmtMergesP (.measure 0 [⟨0, PKind.z⟩]) = 1 :=
  ⟨rfl, rfl⟩

/-- **THE REFUTATION.**  No constant compiler satisfies `attributionP`: a frame update intends no
seam, a measurement intends one. -/
theorem attributionP_refutes_constant (c : List LSPhase)
    (h : ∀ (S : RoutingSpec) (d mb : Nat) (st : PPMStmt),
           emittedMerges c = intendedMergesP mb st) : False := by
  have h1 := h stripRouting 1 0 (.frame [⟨0, PKind.z⟩])
  have h2 := h stripRouting 1 0 (.measure 0 [⟨0, PKind.z⟩])
  rw [h1] at h2
  simp [intendedMergesP] at h2

/-! ## §5. ★ MAGIC-STATE ACCURACY — T and CCZ counted separately, and correctly.

The compiled object's magic demand must equal the source program's, per species.  These are the
theorems that would have caught the defect this design started with, where a `useCCZ` emitted three
`|T⟩`-shaped requests. -/

/-- |T⟩ states a ground statement consumes. -/
def stmtTStates : PPMStmt → Nat
  | .useT _ => 1
  | _ => 0

/-- |CCZ⟩ states a ground statement consumes.  ⚠ ONE per `useCCZ`, not three. -/
def stmtCczStates : PPMStmt → Nat
  | .useCCZ _ _ _ => 1
  | _ => 0

/-- **PER-STATEMENT T ACCURACY.** -/
theorem stmt_tStates_correct (S : RoutingSpec) (d magicBase : Nat) (st : PPMStmt) :
    emittedTStates (compileStmtP S d magicBase st) = stmtTStates st := by
  cases st <;> simp [compileStmtP, oneSurgery, mergeBlock, reqFor, emittedTStates, stmtTStates]

/-- **PER-STATEMENT CCZ ACCURACY.**  A `useCCZ` consumes exactly ONE `|CCZ⟩`. -/
theorem stmt_cczStates_correct (S : RoutingSpec) (d magicBase : Nat) (st : PPMStmt) :
    emittedCczStates (compileStmtP S d magicBase st) = stmtCczStates st := by
  cases st <;> simp [compileStmtP, oneSurgery, mergeBlock, reqFor, emittedCczStates, stmtCczStates]

/-- **★ THE SPECIES DO NOT LEAK INTO EACH OTHER.**  A `useCCZ` consumes NO `|T⟩`, and a `useT`
consumes NO `|CCZ⟩`.  This is the theorem the earlier design would have failed. -/
theorem species_do_not_leak (S : RoutingSpec) (d magicBase : Nat) :
    emittedTStates (compileStmtP S d magicBase (.useCCZ 0 1 2)) = 0
      ∧ emittedCczStates (compileStmtP S d magicBase (.useCCZ 0 1 2)) = 1
      ∧ emittedTStates (compileStmtP S d magicBase (.useT 0)) = 1
      ∧ emittedCczStates (compileStmtP S d magicBase (.useT 0)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [compileStmtP, oneSurgery, mergeBlock, reqFor, emittedTStates, emittedCczStates]

/-- ...and the |CCZ⟩ still drives THREE seams, so fixing the state count did not lose the surgery
count.  Both facts together are what "consistent and accurate" means here. -/
theorem ccz_one_state_three_seams (S : RoutingSpec) (d magicBase : Nat) :
    emittedCczStates (compileStmtP S d magicBase (.useCCZ 0 1 2)) = 1
      ∧ emittedMergeCount (compileStmtP S d magicBase (.useCCZ 0 1 2)) = 3 := by
  refine ⟨?_, ?_⟩ <;>
    simp [compileStmtP, oneSurgery, mergeBlock, reqFor, emittedCczStates, emittedMergeCount]

@[simp] theorem emittedTStates_append (a b : List LSPhase) :
    emittedTStates (a ++ b) = emittedTStates a + emittedTStates b := by
  induction a with
  | nil => simp [emittedTStates]
  | cons x xs ih => cases x <;> simp [emittedTStates, ih, Nat.add_assoc]

@[simp] theorem emittedCczStates_append (a b : List LSPhase) :
    emittedCczStates (a ++ b) = emittedCczStates a + emittedCczStates b := by
  induction a with
  | nil => simp [emittedCczStates]
  | cons x xs ih => cases x <;> simp [emittedCczStates, ih, Nat.add_assoc]

/-- **★ WHOLE-PROGRAM T COUNT** — equals the source program's `.useT` count, by induction. -/
theorem tStates_prog (S : RoutingSpec) (d magicBase : Nat) (p : PPMProg) :
    emittedTStates (compileFlat S d magicBase p) = (p.map stmtTStates).sum := by
  induction p with
  | nil => rfl
  | cons st rest ih =>
      simp only [compileFlat, List.flatMap_cons, emittedTStates_append,
                 List.map_cons, List.sum_cons] at *
      rw [stmt_tStates_correct, ih]

/-- **★ WHOLE-PROGRAM CCZ COUNT.** -/
theorem cczStates_prog (S : RoutingSpec) (d magicBase : Nat) (p : PPMProg) :
    emittedCczStates (compileFlat S d magicBase p) = (p.map stmtCczStates).sum := by
  induction p with
  | nil => rfl
  | cons st rest ih =>
      simp only [compileFlat, List.flatMap_cons, emittedCczStates_append,
                 List.map_cons, List.sum_cons] at *
      rw [stmt_cczStates_correct, ih]

/-! ## §6. THE GATE. -/

#verify_clean attributionP
#verify_clean stmt_merge_countP
#verify_clean stmt_balancedP
#verify_clean stmt_roundsP
#verify_clean attribution_prog
#verify_clean merge_count_prog
#verify_clean rounds_prog
#verify_clean balanced_prog
#verify_clean classical_emits_nothing
#verify_clean seam_count_separates
#verify_clean attributionP_refutes_constant
#verify_clean stmt_tStates_correct
#verify_clean stmt_cczStates_correct
#verify_clean species_do_not_leak
#verify_clean ccz_one_state_three_seams
#verify_clean tStates_prog
#verify_clean cczStates_prog

end FormalRV.QEC.Parametric
