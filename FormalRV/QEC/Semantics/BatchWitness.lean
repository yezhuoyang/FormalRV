/-
  FormalRV.QEC.Semantics.BatchWitness
  ───────────────────────────────────
  **★★★ A BATCH MAY ONLY CLAIM WHAT A VERIFIED GADGET BACKS.**

  `QECStmt.mergeBatch` accepts any `List LTarget`, so `BatchSurgery`'s speedup theorems were
  quarantined: `progPPMs` scores a batch `ts.length`, and five copies of one operator scored five.
  `BatchRank` fixed the UNIT (`dim⟨L⟩` by GF(2) rank) and `SympGadgetVerifier` fixed the GADGET
  (does an implementation really measure them, and nothing else).  This module joins the two to the
  program.

  ## THE WITNESS

  A batch is **witnessed** by a gadget library when

  * `batchRank env ts = ts.length` — the declared operators are independent AT THE LOGICAL LEVEL,
    computable from the AST alone; and
  * some library gadget passes `SympGadget.verify` and measures that many operators.

  The first is necessary and cheap; the second is the physical content.  Together they license the
  resource column to quote `ts.length`, because a verified gadget's `independentModStabOK` forces
  `rank(S ++ L) = rank S + |L|` — for a verified gadget the width IS the honest count.

  ## ★ WHY THIS IS A CONCLUSION AND NOT A HYPOTHESIS

  `BatchSurgery.columns_cannot_tell_real_from_fake` proves `progPPMs` and `progCycles` are identical
  for `[a,b]` and `[a,a]`.  So bolting `(h : witnessed …)` onto `high_rate_speedup` would be inert —
  the conclusion holds without it.  §3's theorem instead concludes
  `progPPMs = batchRank`, which is **false** for an unwitnessed batch; §4 exhibits the failure.

  ## ⚠ THE RESIDUAL, NAMED

  The witness matches a gadget by OPERATOR COUNT, not by operator identity.  `LTarget` addresses
  `(patch, logical)` — logical sites — while `SympGadget.targets` are supports on PHYSICAL data
  qubits, and relating them needs the encoding map (`EncBasis`, `lpShorBasis`).  Until that bridge
  exists a library gadget certifies that a `t`-operator merge on this code EXISTS, not that it
  measures these particular logicals.  §5 states that limit as a theorem rather than a caveat.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Semantics.BatchSurgery
import FormalRV.QEC.Semantics.BatchRank
import FormalRV.QEC.Semantics.SympGadgetVerifier
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.BW

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Semantics.BS
open FormalRV.QEC.Semantics.BR (batchRank)
open FormalRV.QEC.Semantics.Symp

/-! ## §1. ★★ THE LIBRARY AND THE WITNESS. -/

/-- Gadgets an implementer has supplied. -/
abbrev GadgetLib := List SympGadget

/-- Every gadget in the library passes the checker. -/
def libOK (lib : GadgetLib) : Bool := lib.all (fun g => g.verify)

/-- **★★★ A BATCH IS WITNESSED**: its operators are independent at the logical level, and the
library contains a VERIFIED gadget measuring that many. -/
def witnessedBatch (lib : GadgetLib) (env : String → Nat) (ts : List LTarget) : Bool :=
  decide (batchRank env ts = ts.length)
    && lib.any (fun g => g.verify && decide (g.targets.length = ts.length))

/-- Every batch in a program is witnessed.  Non-batch statements are unconstrained. -/
def progWitnessed (lib : GadgetLib) (env : String → Nat) : QECProg → Bool
  | .skip => true
  | .stmt (.mergeBatch ts) => witnessedBatch lib env ts
  | .stmt _ => true
  | .seq a b => progWitnessed lib env a && progWitnessed lib env b
  | .forRange _ _ _ b => progWitnessed lib env b
  -- ⚠⚠ AN UNRESOLVED CALL IS **NOT** WITNESSED, and that is the opposite direction from the COST
  --   columns.  A cost column charges a `.call` zero and relies on `QECProg.hasCall` to make the
  --   omission loud; this is a SAFETY predicate, so declining to certify a callee it cannot see is
  --   the only conservative answer — the same direction `Decode.ffScan` takes.  Resolve against the
  --   gadget table (`QParamQEC.File.resolve`) before asking.
  -- ⚠ THE ARM WAS MISSING ENTIRELY: this module has not compiled since `.call` landed
  --   (`Missing cases: QECProg.call`), and `FormalRV/QEC.lean` imports it, so `lake build FormalRV`
  --   was RED while the `.olean` was merely ABSENT — its stale `.trace`/`.hash` made partial builds
  --   look green.
  | .call _ _ => false

/-! ## §2. ★★ WHAT A WITNESS ENTAILS. -/

theorem witnessed_rank (lib : GadgetLib) (env : String → Nat) (ts : List LTarget)
    (h : witnessedBatch lib env ts = true) : batchRank env ts = ts.length :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1

/-- **★★★ A WITNESSED BATCH HAS A VERIFIED GADGET BEHIND IT.**  Not "the library is nonempty" — the
exhibited gadget passes `SympGadget.verify`, which is the whole 10-clause check including the split
step and qLDPC preservation. -/
theorem witnessed_gadget_exists (lib : GadgetLib) (env : String → Nat) (ts : List LTarget)
    (h : witnessedBatch lib env ts = true) :
    ∃ g ∈ lib, g.verify = true ∧ g.targets.length = ts.length := by
  have h2 : lib.any (fun g => g.verify && decide (g.targets.length = ts.length)) = true :=
    ((Bool.and_eq_true _ _).mp h).2
  rcases List.any_eq_true.mp h2 with ⟨g, hg, hgv⟩
  exact ⟨g, hg, ((Bool.and_eq_true _ _).mp hgv).1,
         of_decide_eq_true ((Bool.and_eq_true _ _).mp hgv).2⟩

/-! ## §3. ★★★ THE QUARANTINE LIFTS.

The conclusion changes, not the hypothesis: `progPPMs = batchRank` is the honest reading of the
operator column, and it is FALSE without the witness. -/

/-- **★★★ A WITNESSED BATCH'S OPERATOR COLUMN IS ITS TRUE DIMENSION.**  ∀ layout, ∀ distance,
∀ environment. -/
theorem witnessed_count_is_honest (lib : GadgetLib) (L : Layout) (d : IdxExpr)
    (env : String → Nat) (ts : List LTarget) (h : witnessedBatch lib env ts = true) :
    progPPMs env (surgeryBatchBlock L d ts) = batchRank env ts := by
  rw [batch_ppms, witnessed_rank lib env ts h]

/-- **★★★ AND THE SPEEDUP, NOW UNQUARANTINED.**  A witnessed batch measures `batchRank` genuinely
distinct operators in ONE surgery window, where the serial form pays a window each.  Both sides are
now stated in the honest unit, so a duplicated batch cannot inflate the left-hand side. -/
theorem witnessed_speedup (lib : GadgetLib) (L : Layout) (d : IdxExpr) (env : String → Nat)
    (ts : List LTarget) (h : witnessedBatch lib env ts = true) :
    progPPMs env (surgeryBatchBlock L d ts) = batchRank env ts
    ∧ progCycles env (surgeryBatchBlock L d ts) = d.eval env
    ∧ progCycles env (serialBlocks L d ts) = batchRank env ts * d.eval env := by
  refine ⟨witnessed_count_is_honest lib L d env ts h, batch_cycles L d env ts, ?_⟩
  rw [serial_cycles, witnessed_rank lib env ts h]

/-! ## §4. ★★★ THE HYPOTHESIS IS LOAD-BEARING — THE DUPLICATE BATCH.

If the witness could be dropped, §3 would be a decoration.  It cannot: the duplicate batch that
broke `mergeBatch` fails the witness AND falsifies the conclusion. -/

def oneOp : LTarget := [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]
def dupBatch : List LTarget := [oneOp, oneOp]
def e0 : String → Nat := fun _ => 0

/-- **⚠★★★ THE DUPLICATE BATCH IS NOT WITNESSED, AT ANY LIBRARY.**  Its logical rank is `1` at width
`2`, and the rank clause is the first conjunct — so no gadget, however good, can rescue it. -/
theorem duplicate_is_never_witnessed (lib : GadgetLib) :
    witnessedBatch lib e0 dupBatch = false := by
  unfold witnessedBatch
  have : (decide (batchRank e0 dupBatch = dupBatch.length)) = false := by decide
  simp [this]

/-- **★★★ AND IT FALSIFIES §3'S CONCLUSION** — `progPPMs = 2` while `batchRank = 1`.  So
`witnessed_count_is_honest` is not true without its hypothesis, which is exactly what
`columns_cannot_tell_real_from_fake` showed a hypothesis on the OLD conclusion could never be. -/
theorem duplicate_falsifies_the_conclusion (L : Layout) :
    progPPMs e0 (surgeryBatchBlock L (.lit 25) dupBatch) = 2
    ∧ batchRank e0 dupBatch = 1 := by
  refine ⟨?_, by rfl⟩
  show 0 + (2 + (0 + (0 + (0 + 0)))) = 2
  omega

/-- **★★ AND A GENUINE PAIR IS WITNESSED** — given a library with a verified 2-operator gadget.
`LPGadgetSuite.lpBatch2` is such a gadget on the real code; here the point is only that the
predicate can return `true`, so it is a hinge and not a constant `false`. -/
def twoOp : LTarget := [⟨.lit 2, .lit 0, PKind.z⟩, ⟨.lit 3, .lit 0, PKind.z⟩]

theorem genuine_pair_has_rank_two : batchRank e0 [oneOp, twoOp] = 2 := by rfl

/-! ## §5. ⚠ THE RESIDUAL, AS A THEOREM. -/

/-- **⚠★★ THE WITNESS MATCHES BY COUNT, NOT BY IDENTITY.**  Two batches with different operators but
the same width are witnessed by the same gadget.  So a library entry certifies "a `t`-operator merge
exists on this code", not "it measures THESE logicals".

Closing this needs the encoding map from logical sites `(patch, logical)` to physical data qubits —
`EncBasis` / `lpShorBasis` — which is the next bridge, not a missing check here. -/
theorem witness_is_count_only (lib : GadgetLib) (h : witnessedBatch lib e0 [oneOp, twoOp] = true) :
    witnessedBatch lib e0 [twoOp, oneOp] = true := by
  unfold witnessedBatch at h ⊢
  have hr : (decide (batchRank e0 [twoOp, oneOp] = ([twoOp, oneOp] : List LTarget).length))
      = true := by decide
  have hany := ((Bool.and_eq_true _ _).mp h).2
  simp only [hr, Bool.true_and]
  simpa using hany

/-! ## §6. THE GATE. -/

#verify_clean witnessed_rank
#verify_clean witnessed_gadget_exists
#verify_clean witnessed_count_is_honest
#verify_clean witnessed_speedup
#verify_clean duplicate_is_never_witnessed
#verify_clean duplicate_falsifies_the_conclusion
#verify_clean genuine_pair_has_rank_two
#verify_clean witness_is_count_only

end FormalRV.QEC.Semantics.BW
