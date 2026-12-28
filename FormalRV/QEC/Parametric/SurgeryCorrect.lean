import FormalRV.QEC.Parametric.Surgery
import FormalRV.Verifier.ProofGate

/-!
# Correctness of the PPM to lattice-surgery compiler

This module proves the compiler of `Surgery` correct for arbitrary statements, programs, routing
contracts and distances. `attribution` shows that the merges emitted for a statement are exactly the
merges it intends, and `merge_split_balanced`, `extraction_is_d_per_merge` and `helpers_balanced`
show that merges and splits balance, each merge carries `d` rounds of extraction, and every
requested helper is released. `compile_forRange` and `compile_seq` show that loops and sequencing
are preserved, and `lsRounds_eq_d_mul_merges` reads the round count off the compiled program as `d`
times its merges. The negative controls `compile_separates_arity`, `compile_separates_axis`,
`compile_separates_ccz` and `attribution_refutes_constant_compilers` rule out a constant compiler,
and the logical CNOT is a worked example (`cnot_seams`, `cnot_rounds`, `cnot_routing_peak`). That
the merged code is CSS, the geometry of the seam, and that the virtual machine can satisfy a request
are not proved here.
-/

namespace FormalRV.QEC.Parametric

open FormalRV.PPM.Prog

/-! ## §0. Additivity of the readers over `++` — `useCCZ` concatenates three surgeries. -/

@[simp] theorem emittedRounds_append (a b : List LSPhase) :
    emittedRounds (a ++ b) = emittedRounds a + emittedRounds b := by
  induction a with
  | nil => simp [emittedRounds]
  | cons p ps ih => cases p <;> simp [emittedRounds, ih, Nat.add_assoc]

@[simp] theorem emittedMergeCount_append (a b : List LSPhase) :
    emittedMergeCount (a ++ b) = emittedMergeCount a + emittedMergeCount b := by
  induction a with
  | nil => simp [emittedMergeCount]
  | cons p ps ih => cases p <;> simp [emittedMergeCount, ih, Nat.add_assoc]

@[simp] theorem emittedSplitCount_append (a b : List LSPhase) :
    emittedSplitCount (a ++ b) = emittedSplitCount a + emittedSplitCount b := by
  induction a with
  | nil => simp [emittedSplitCount]
  | cons p ps ih => cases p <;> simp [emittedSplitCount, ih, Nat.add_assoc]

@[simp] theorem emittedMerges_append (a b : List LSPhase) :
    emittedMerges (a ++ b) = emittedMerges a ++ emittedMerges b := by
  induction a with
  | nil => simp [emittedMerges]
  | cons p ps ih => cases p <;> simp [emittedMerges, ih]

/-! ## §1. Attribution — the compiler emits the merges the statement names. -/

/-- **The correctness theorem.**  For every statement, every routing contract and every distance,
the lattice surgery the compiler emits opens exactly the seams the PPM statement intends — same
boundary axes, same patches, same order.

This is what "the merge/split correctly implements the PPM gadget" means at this level: a `measure`
of `P` becomes a merge along `P`'s axis over `P`'s patches; a `useT` becomes a `Z̄⊗Z̄` merge against
its magic patch; a `useCCZ` becomes three such merges; a frame update becomes no merge at all. -/
theorem attribution (S : RoutingSpec) (d : Nat) (s : QecStmtS) :
    emittedMerges (compileStmt S d s) = intendedMerges s := by
  cases s <;> rfl

/-- **The seam count is the surgery count.**  Stated against `stmtMerges` (`RoutingContract.lean`),
not against `(intendedMerges s).length` — those genuinely differ, and the difference is physical: a
`measureSel` opens one seam whose measured axis is chosen at runtime from two candidates, so it
contributes one surgery but two entries to `intendedMerges`.  Conflating them would over-count
every selective destruction in the program, i.e. every π/8 rotation in Shor. -/
theorem merge_count_correct (S : RoutingSpec) (d : Nat) (s : QecStmtS) :
    emittedMergeCount (compileStmt S d s) = stmtMerges s := by
  cases s <;> simp [compileStmt, oneSurgery, mergeBlock, emittedMergeCount, stmtMerges]

/-- A `measureSel` opens one seam but has two intended merges, one for each operator it may measure.
The seam count and the length of `intendedMerges` therefore differ on this statement. -/
theorem selective_has_one_seam_two_candidates (S : RoutingSpec) (d : Nat)
    (dst : IdxExpr) (sel : List IdxExpr) (opT opE : LogicalOp) :
    emittedMergeCount (compileStmt S d (.measSel dst sel opT opE)) = 1
      ∧ (intendedMerges (.measSel dst sel opT opE)).length = 2 :=
  ⟨rfl, rfl⟩

/-- A frame update emits no surgery — classical bookkeeping stays classical. -/
theorem frame_emits_no_merge (S : RoutingSpec) (d : Nat) (op : LogicalOp) :
    emittedMerges (compileStmt S d (.frameUpd op)) = [] := rfl

/-- ...and no syndrome extraction either. -/
theorem frame_emits_no_rounds (S : RoutingSpec) (d : Nat) (op : LogicalOp) :
    emittedRounds (compileStmt S d (.frameUpd op)) = 0 := rfl

/-! ## §2. Structure — merge/split balanced, extraction present. -/

/-- **Every seam opened is closed.**  At every statement, contract and distance. -/
theorem merge_split_balanced (S : RoutingSpec) (d : Nat) (s : QecStmtS) :
    emittedMergeCount (compileStmt S d s) = emittedSplitCount (compileStmt S d s) := by
  cases s <;> simp [compileStmt, oneSurgery, mergeBlock, emittedMergeCount, emittedSplitCount]

/-- **The syndrome extraction is there, and it is `d` rounds per seam.**  Total rounds = `d` ×
the number of seams — so a compiler that dropped the extraction, or ran it once instead of `d`
times, fails this at every `d`. -/
theorem extraction_is_d_per_merge (S : RoutingSpec) (d : Nat) (s : QecStmtS) :
    emittedRounds (compileStmt S d s) = d * emittedMergeCount (compileStmt S d s) := by
  cases s <;>
    simp [compileStmt, oneSurgery, mergeBlock, emittedRounds, emittedMergeCount]; omega

/-- A quantum statement emits a strictly positive number of extraction rounds when `d > 0` — the
anti-degeneracy check that rules out a compiler emitting empty surgeries. -/
theorem quantum_stmt_extracts (S : RoutingSpec) (d : Nat) (hd : 0 < d)
    (dst : IdxExpr) (op : LogicalOp) :
    0 < emittedRounds (compileStmt S d (.meas dst op)) := by
  show 0 < d + 0
  omega

/-- **Helpers are returned.**  Every `request` is matched by a `release` of the same payload, so the
VM's ledger balances — the compiler never leaks a helper patch. -/
theorem helpers_balanced (S : RoutingSpec) (d : Nat) (s : QecStmtS) :
    (compileStmt S d s).countP (fun p => match p with | .request _ => true | _ => false)
      = (compileStmt S d s).countP (fun p => match p with | .release _ => true | _ => false) := by
  cases s <;> rfl

/-! ## §3. Parametricity — the compiler does not touch the loop. -/

/-- **Loops pass through unchanged**: same loop variable, same symbolic bounds, body compiled once.
The compiler never unrolls, never evaluates a bound, and never needs to know the trip count. -/
theorem compile_forRange (S : RoutingSpec) (d : Nat) (v : String) (lo hi : IdxExpr)
    (b : QecProgS) :
    compile S d (.forRange v lo hi b) = .forRange v lo hi (compile S d b) := rfl

/-- Sequential composition passes through unchanged. -/
theorem compile_seq (S : RoutingSpec) (d : Nat) (a b : QecProgS) :
    compile S d (.seq a b) = .seq (compile S d a) (compile S d b) := rfl

/-- A statement compiles to exactly its phase list. -/
theorem compile_stmt (S : RoutingSpec) (d : Nat) (s : QecStmtS) :
    compile S d (.stmt s) = .phases (compileStmt S d s) := rfl

/-! ## §4. Resource — read off the compiled object, O(syntax). -/

/-- The loop rule for rounds: `trips × body`, cost independent of the trip count. -/
theorem lsRounds_forRange (env : String → Nat) (v : String) (lo hi : IdxExpr) (p : LSProg) :
    lsRounds env (.forRange v lo hi p)
      = (hi.eval env - lo.eval env) * lsRounds (fun t => if t = v then 0 else env t) p := rfl

/-- **The routing peak does not grow with the loop** — the VM reclaims on `release`, so a loop needs
its body's routing, not its body's routing times the trip count. -/
theorem lsRoutingPeak_forRange (v : String) (lo hi : IdxExpr) (p : LSProg) :
    lsRoutingPeak (.forRange v lo hi p) = lsRoutingPeak p := rfl

/-- Same for helper patches. -/
theorem lsHelperPeak_forRange (v : String) (lo hi : IdxExpr) (p : LSProg) :
    lsHelperPeak (.forRange v lo hi p) = lsHelperPeak p := rfl

/-- **Rounds = `d` × seams, for a whole program.**  Lifts §2's per-statement law over `seq` and
`forRange` by induction — so the headline round count is traceable to the per-seam law and the seam
tally, and to nothing else. -/
theorem lsRounds_eq_d_mul_merges (S : RoutingSpec) (d : Nat) (env : String → Nat) (p : QecProgS) :
    lsRounds env (compile S d p) = d * lsMerges env (compile S d p) := by
  induction p generalizing env with
  | skip => simp [compile, lsRounds, lsMerges]
  | stmt s => exact extraction_is_d_per_merge S d s
  | seq a b iha ihb => simp [compile, lsRounds, lsMerges, iha, ihb, Nat.mul_add]
  | forRange v lo hi b ih =>
      simp only [compile, lsRounds, lsMerges, ih]
      rw [Nat.mul_left_comm]

/-! ## §5. Negative controls — the theorems are about the compiler.

Each of these fails for a compiler that ignores its input, which is the failure mode `#verify_clean`
cannot see. -/

/-- A one-patch measurement and a two-patch measurement compile to different surgery. -/
theorem compile_separates_arity (S : RoutingSpec) (d : Nat) :
    emittedMerges (compileStmt S d (.meas (.lit 0) ⟨PKind.z, [.lit 0]⟩))
      ≠ emittedMerges (compileStmt S d (.meas (.lit 0) ⟨PKind.z, [.lit 0, .lit 1]⟩)) := by
  simp [attribution, intendedMerges]

/-- A `Z` measurement and an `X` measurement compile to different seam boundary types — the
distinction that decides whether the merge is a CSS surgery at all. -/
theorem compile_separates_axis (S : RoutingSpec) (d : Nat) :
    emittedMerges (compileStmt S d (.meas (.lit 0) ⟨PKind.z, [.lit 0]⟩))
      ≠ emittedMerges (compileStmt S d (.meas (.lit 0) ⟨PKind.x, [.lit 0]⟩)) := by
  simp [attribution, intendedMerges]

/-- A `useCCZ` compiles to three seams, a `measure` to one. -/
theorem compile_separates_ccz (S : RoutingSpec) (d : Nat) :
    emittedMergeCount (compileStmt S d
        (.magicCCZ (.lit 0) (.lit 1) (.lit 2) (.lit 3) (.lit 4) (.lit 5))) = 3
      ∧ emittedMergeCount (compileStmt S d (.meas (.lit 0) ⟨PKind.z, [.lit 0]⟩)) = 1 :=
  ⟨rfl, rfl⟩

/-- **The refutation.**  No constant function can satisfy `attribution`: a compiler ignoring its
input emits the same merges for a frame update (which intends none) and for a measurement (which
intends one).  So §1 is not satisfiable by a look-alike. -/
theorem attribution_refutes_constant_compilers
    (c : List LSPhase)
    (h : ∀ (S : RoutingSpec) (d : Nat) (s : QecStmtS), emittedMerges c = intendedMerges s) :
    False := by
  have h1 := h stripRouting 1 (.frameUpd ⟨PKind.z, [.lit 0]⟩)
  have h2 := h stripRouting 1 (.meas (.lit 0) ⟨PKind.z, [.lit 0]⟩)
  rw [h1] at h2
  simp [intendedMerges] at h2

/-! ## §6. Worked example: the logical CNOT, compiled.

`M_{Z̄₀Z̄₁} ⨾ M_{X̄₁X̄₂} ⨾ M_{Z̄₁}` — the lattice-surgery CNOT, as three surgeries. -/

/-- The CNOT as a parametric PPM program. -/
def cnotProgS : QecProgS :=
  .seq (.stmt (.meas (.lit 0) ⟨PKind.z, [.lit 0, .lit 1]⟩))
    (.seq (.stmt (.meas (.lit 1) ⟨PKind.x, [.lit 1, .lit 2]⟩))
      (.stmt (.meas (.lit 2) ⟨PKind.z, [.lit 1]⟩)))

/-- **The compiled CNOT opens exactly the three seams the PPM program names** — a `Z` merge over
patches {0,1}, an `X` merge over {1,2}, and the ancilla read on {1}. -/
theorem cnot_seams (S : RoutingSpec) (d : Nat) :
    emittedMerges (compileStmt S d (.meas (.lit 0) ⟨PKind.z, [.lit 0, .lit 1]⟩))
        = [(PKind.z, [IdxExpr.lit 0, IdxExpr.lit 1])]
      ∧ emittedMerges (compileStmt S d (.meas (.lit 1) ⟨PKind.x, [.lit 1, .lit 2]⟩))
        = [(PKind.x, [IdxExpr.lit 1, IdxExpr.lit 2])]
      ∧ emittedMerges (compileStmt S d (.meas (.lit 2) ⟨PKind.z, [.lit 1]⟩))
        = [(PKind.z, [IdxExpr.lit 1])] :=
  ⟨rfl, rfl, rfl⟩

/-- The compiled CNOT runs `3d` rounds of syndrome extraction — three seams, `d` rounds each, at
every `d`. -/
theorem cnot_rounds (S : RoutingSpec) (d : Nat) (env : String → Nat) :
    lsRounds env (compile S d cnotProgS) = d * 3 := by
  rw [lsRounds_eq_d_mul_merges]
  rfl

/-- Its routing peak is one merge's demand — the seams are opened and closed in sequence. -/
theorem cnot_routing_peak (d : Nat) :
    lsRoutingPeak (compile stripRouting d cnotProgS) = 2 * d := by
  simp [compile, cnotProgS, lsRoutingPeak, compileStmt, oneSurgery, mergeBlock,
        emittedRoutingPeak, reqFor, stripRouting, Nat.max_def]
  omega

/-! ## §7. The gate. -/

#verify_clean attribution
#verify_clean merge_count_correct
#verify_clean selective_has_one_seam_two_candidates
#verify_clean frame_emits_no_merge
#verify_clean frame_emits_no_rounds
#verify_clean merge_split_balanced
#verify_clean extraction_is_d_per_merge
#verify_clean quantum_stmt_extracts
#verify_clean helpers_balanced
#verify_clean compile_forRange
#verify_clean compile_seq
#verify_clean compile_stmt
#verify_clean lsRounds_forRange
#verify_clean lsRoutingPeak_forRange
#verify_clean lsHelperPeak_forRange
#verify_clean lsRounds_eq_d_mul_merges
#verify_clean compile_separates_arity
#verify_clean compile_separates_axis
#verify_clean compile_separates_ccz
#verify_clean attribution_refutes_constant_compilers
#verify_clean cnot_seams
#verify_clean cnot_rounds
#verify_clean cnot_routing_peak

end FormalRV.QEC.Parametric
