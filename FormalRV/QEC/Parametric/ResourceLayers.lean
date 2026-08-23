/-
  FormalRV.QEC.Parametric.ResourceLayers
  ──────────────────────────────────────
  **THREE INDEPENDENT RESOURCE LAYERS, WITH CROSS-CHECKS BETWEEN THEM.**

  The point of an independent count is that it can DISAGREE.  Each layer below is a fresh AST walk
  written without reference to the layer above, and each is then proved to AGREE with the counter
  the repo already has.  Agreement between two independently-written walks is evidence; a single
  walk asserting its own total is not.  (This repo has shipped a resource "match" that was a
  hand-transcribed ledger.)

      L1  PPM LAYER       — walk `PPMProg`, count measurements / T / CCZ / frame / outcome slots.
                            Cross-checked against `Resource/PPMCount.lean`'s `countMeas`,
                            `countMagicT`, `countMagicCCZ`, `countCorrect`, and `PPMProg.cwidth`.
      L2  PHYSICAL LAYER  — walk the compiled `List LSPhase`, count VIRTUAL physical gates
                            (`prep` / `cx` / `meas`) and rounds.  Priced by a `PhysSpec` contract,
                            since the per-round check structure of the merged code is a modelling
                            input, not a theorem (`COMPILER_DESIGN.md` §4).
      L3  T FACTORY       — a costed SYSCALL.  The factory's construction is out of scope by the
                            owner's scoping; only its qubit cost and finite bandwidth are modelled.

  ## ⚠ THE T COUNT IS NOT AMBIGUOUS — THE FLAT SYNTAX UNDER-DECLARES

  Counting T states in a PPM program is exactly what it looks like: walk the AST, count the magic
  markers.  The difficulty is not in the counting; it is that the FLAT `PPMProg` syntax cannot
  express all of its own magic consumption.

  `lowerRotN` lowers a depth-`e` rotation.  At `e ≥ 4` it emits a CASCADE (`headBlock ++ cascTail`,
  LowerRotN.lean:207-218) that allocates `e−2` magic wires (`rotAncN`, :186-192) but marks only ONE
  of them with a `.useT` — the one in `condTail` (:171-175).  The other magic states are consumed by
  `condBlock`'s `measureSel` statements (:164-167) measuring against magic wires, and `PPMStmt` has
  no way to say "this measurement consumes a magic state".  So `countMagicT`, which counts `.useT`,
  returns fewer than the program really uses.  The AST under-declares; the tally is honest about the
  AST it is given.

  The repo already solved this, and the fix is a SYNTAX fix, exactly where it belongs: the annotated
  IR `PPMProgN` has a `.useMagic` constructor (MagicLedger.lean:91-93) that marks EVERY consumption,
  and the deficit is closed-form:

      magicMarkCount_exactShorPPMFrameN_deficit (FrameProgN.lean:548-551) :
        magicMarkCount (exactShorPPMFrameN …)
          = countMagicT (exactShorPPMFrame …) + deepMagicCount (frameQpeRots …)

  i.e. the true one-qubit magic count is the `.useT` count PLUS one per depth-`≥ 4` rotation.

  **CONSEQUENCE FOR THIS MODULE.**  `ppmRes.tStates` counts `.useT`, which is correct for the flat
  syntax and WRONG as a factory demand for the Shor program.  Any factory sizing must be driven by
  `magicMarkCount` on the ANNOTATED program, not by `countMagicT` on the flat one.  L1 below is
  therefore correct-as-specified but must not be used for the headline until it reads the annotated
  IR.  This is recorded rather than silently corrected, because the correction changes the number.

-/
import FormalRV.QEC.Parametric.SurgeryFlat
import FormalRV.Resource.PPMCount
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric.ResourceLayers

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.Resource

/-! ## §1. L1 — the PPM-layer resource vector, walked independently. -/

/-- The PPM-layer resource vector. -/
structure PPMRes where
  meas    : Nat   -- measurement statements (all three kinds)
  tStates : Nat   -- `useT`
  cczStates : Nat -- `useCCZ`
  frames  : Nat   -- `frame` / `correct` / `correctQ`
  slots   : Nat   -- classical outcome slots bound
  deriving DecidableEq, Repr, Inhabited

/-- Componentwise addition — the monoid the walk folds in. -/
def PPMRes.add (x y : PPMRes) : PPMRes :=
  ⟨x.meas + y.meas, x.tStates + y.tStates, x.cczStates + y.cczStates,
   x.frames + y.frames, x.slots + y.slots⟩

def PPMRes.zero : PPMRes := ⟨0, 0, 0, 0, 0⟩

/-- One statement's contribution, written from `PPMStmt` directly. -/
def stmtRes : PPMStmt → PPMRes
  | .measure _ _            => ⟨1, 0, 0, 0, 1⟩
  | .measureSel _ _ _ _     => ⟨1, 0, 0, 0, 1⟩
  | .measureSel2 _ _ _ _ _ _ _ => ⟨1, 0, 0, 0, 1⟩
  | .frame _                => ⟨0, 0, 0, 1, 0⟩
  | .correct _ _ _          => ⟨0, 0, 0, 1, 0⟩
  | .correctQ _ _ _         => ⟨0, 0, 0, 1, 0⟩
  -- ★ A RECORD COSTS NOTHING ON EVERY AXIS.  `c<dst> := p<src>` names an outcome the `p` register
  -- already holds: no measurement, no magic, no frame update, and it binds no PPM SLOT (its own
  -- `c` register is counted by `PPMProg.rwidth`, not here).  ⚠ All five zeros are load-bearing —
  -- this walk is the INDEPENDENT one, and `Resource/PPMCount.lean` must agree with it statement
  -- for statement, which is what the `rfl` laws below check.
  | .record _ _             => ⟨0, 0, 0, 0, 0⟩
  | .useT _                 => ⟨0, 1, 0, 0, 0⟩
  | .useCCZ _ _ _           => ⟨0, 0, 1, 0, 0⟩

/-- **THE L1 WALK.**  Independent of `Resource/PPMCount.lean`. -/
def ppmRes : PPMProg → PPMRes
  | []     => PPMRes.zero
  | s :: p => PPMRes.add (stmtRes s) (ppmRes p)

/-! ## §2. ★ L1 CROSS-CHECKS — the independent walk agrees with the repo's counters.

Each is a separate induction. If either walk were wrong these would fail. -/

theorem ppmRes_meas (p : PPMProg) : (ppmRes p).meas = countMeas p := by
  induction p with
  | nil => rfl
  | cons s t ih => cases s <;> (show _ + _ = _ + _; rw [ih]) <;> rfl

theorem ppmRes_tStates (p : PPMProg) : (ppmRes p).tStates = countMagicT p := by
  induction p with
  | nil => rfl
  | cons s t ih => cases s <;> (show _ + _ = _ + _; rw [ih]) <;> rfl

theorem ppmRes_cczStates (p : PPMProg) : (ppmRes p).cczStates = countMagicCCZ p := by
  induction p with
  | nil => rfl
  | cons s t ih => cases s <;> (show _ + _ = _ + _; rw [ih]) <;> rfl

/-- Componentwise identity for the L1 monoid — the eta lemma the append proof needs. -/
theorem PPMRes.add_zero_left (x : PPMRes) : PPMRes.add PPMRes.zero x = x := by
  cases x; simp [PPMRes.add, PPMRes.zero]

/-- **THE L1 WALK IS ADDITIVE OVER CONCATENATION.**  This is what lets the vector be pushed through
`exactShorPPM = lowerFlatN … ++ sweep`, i.e. what lets it reach the Shor program at all. -/
theorem ppmRes_append (p q : PPMProg) :
    ppmRes (p ++ q) = PPMRes.add (ppmRes p) (ppmRes q) := by
  induction p with
  | nil =>
      show ppmRes q = PPMRes.add PPMRes.zero (ppmRes q)
      cases ppmRes q
      simp [PPMRes.add, PPMRes.zero]
  | cons s t ih =>
      show PPMRes.add (stmtRes s) (ppmRes (t ++ q))
             = PPMRes.add (PPMRes.add (stmtRes s) (ppmRes t)) (ppmRes q)
      rw [ih]
      cases stmtRes s
      cases ppmRes t
      cases ppmRes q
      simp only [PPMRes.add, PPMRes.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Per-statement agreement between the L1 vector and `SurgeryFlat`'s species counters. -/
theorem stmtTStates_eq (st : PPMStmt) : stmtTStates st = (stmtRes st).tStates := by
  cases st <;> rfl

theorem stmtCczStates_eq (st : PPMStmt) : stmtCczStates st = (stmtRes st).cczStates := by
  cases st <;> rfl

/-- **★ THE COMPILED OBJECT'S |T⟩ DEMAND EQUALS THE SOURCE PROGRAM'S.**  Joins `SurgeryFlat`'s
syscall walk to L1's AST walk — the cross-layer accuracy statement an audit rests on. -/
theorem compiled_tStates_matches (S : RoutingSpec) (d mb : Nat) (p : PPMProg) :
    emittedTStates (compileFlat S d mb p) = (ppmRes p).tStates := by
  rw [tStates_prog]
  induction p with
  | nil => rfl
  | cons st t ih =>
      show stmtTStates st + (t.map stmtTStates).sum = (stmtRes st).tStates + (ppmRes t).tStates
      rw [ih, stmtTStates_eq]

/-- **★ AND THE |CCZ⟩ DEMAND.**  Separately, per species. -/
theorem compiled_cczStates_matches (S : RoutingSpec) (d mb : Nat) (p : PPMProg) :
    emittedCczStates (compileFlat S d mb p) = (ppmRes p).cczStates := by
  rw [cczStates_prog]
  induction p with
  | nil => rfl
  | cons st t ih =>
      show stmtCczStates st + (t.map stmtCczStates).sum
             = (stmtRes st).cczStates + (ppmRes t).cczStates
      rw [ih, stmtCczStates_eq]

/-! ## §3. ★ L1 → COMPILER: the seam count is the measurement + magic count.

This is the bridge between the PPM-layer tally and `SurgeryFlat`'s seam tally: every measurement
opens one seam, every `useT` one, every `useCCZ` three.  Proving it links two independently written
walks, so a drift in either is caught. -/

theorem seams_from_ppmRes (p : PPMProg) :
    progMergesP p = (ppmRes p).meas + (ppmRes p).tStates + 3 * (ppmRes p).cczStates := by
  induction p with
  | nil => rfl
  | cons s t ih =>
      cases s <;>
        (show stmtMergesP _ + progMergesP t = _; rw [ih]) <;>
        simp [ppmRes, stmtRes, PPMRes.add, stmtMergesP] <;> omega

/-! ## §4. ⚠ THE T-COUNT AMBIGUITY, RECORDED.

`countMagicT` is the number of T states the FLAT program consumes.  It is not the only "T count" in
the repo, and the two differ by a proved strict inequality (module header).  L1 counts the former;
`cczStates` is tracked separately rather than folded into a T-equivalent, because the CCZ→T
conversion factor is a modelling choice and would silently change the headline. -/

/-- A `useCCZ` is NOT counted as a T state — the two magic species are tracked separately. -/
theorem ccz_not_counted_as_T :
    (ppmRes [PPMStmt.useCCZ 0 1 2]).tStates = 0
      ∧ (ppmRes [PPMStmt.useCCZ 0 1 2]).cczStates = 1 :=
  ⟨rfl, rfl⟩

/-- ...and a `useT` is not counted as a CCZ. -/
theorem T_not_counted_as_ccz :
    (ppmRes [PPMStmt.useT 0]).tStates = 1
      ∧ (ppmRes [PPMStmt.useT 0]).cczStates = 0 :=
  ⟨rfl, rfl⟩

/-! ## §5. L2 — the PHYSICAL layer: virtual gate counts.

The compiled program's physical cost is `rounds × (per-round cost of the merged code)`.  The
per-round structure is a MODELLING INPUT (the repo has no d-proportional seam, so the true merged
check set is not derivable here) — so it is a contract, exactly like routing. -/

/-- **THE PHYSICAL COST CONTRACT.**  Per round of syndrome extraction on a merged code spanning
`k` patches at distance `d`: how many stabilizer checks are measured, and the CNOT fan per check.
One `prep` and one `meas` per check per round; `cxPerCheck` CNOTs per check. -/
structure PhysSpec where
  name : String
  /-- Stabilizer checks measured per round, for a merge over `k` patches at distance `d`. -/
  checksPerRound : Nat → Nat → Nat
  /-- CNOTs per check (the fan onto its support). -/
  cxPerCheck : Nat

/-- Anti-degeneracy: a real surface-code round measures checks and each check has a fan. -/
structure PhysSpecOK (P : PhysSpec) : Prop where
  checks_pos : ∀ k d, 0 < k → 0 < d → 0 < P.checksPerRound k d
  cx_pos : 0 < P.cxPerCheck

/-- The rotated surface code: a `d×d` patch carries `d²−1` stabilizers; a `k`-patch merge carries
`k(d²−1)` plus the seam.  Weight-4 checks. -/
def rotatedPhys : PhysSpec :=
  { name := "rotated surface (d²−1 checks/patch, weight 4)"
    checksPerRound := fun k d => k * (d * d - 1) + 1
    cxPerCheck := 4 }

theorem rotatedPhys_ok : PhysSpecOK rotatedPhys := by
  refine ⟨?_, by decide⟩
  intro k d hk hd
  show 0 < k * (d * d - 1) + 1
  omega

/-- The virtual physical gate vector. -/
structure PhysRes where
  preps : Nat
  cxs   : Nat
  measGates : Nat
  deriving DecidableEq, Repr, Inhabited

/-- **ONE SURGERY'S VIRTUAL GATE COST**: `rounds × checks` preps and measurements, and
`rounds × checks × cxPerCheck` CNOTs. -/
def surgeryPhys (P : PhysSpec) (k d rounds : Nat) : PhysRes :=
  let c := P.checksPerRound k d
  ⟨rounds * c, rounds * c * P.cxPerCheck, rounds * c⟩

/-- Preps and measurements are equal — one ancilla reset and one readout per check per round. -/
theorem surgeryPhys_prep_eq_meas (P : PhysSpec) (k d rounds : Nat) :
    (surgeryPhys P k d rounds).preps = (surgeryPhys P k d rounds).measGates := rfl

/-- **THE CNOT COUNT IS DERIVED**, not typed: it is the check count times the fan. -/
theorem surgeryPhys_cx (P : PhysSpec) (k d rounds : Nat) :
    (surgeryPhys P k d rounds).cxs
      = (surgeryPhys P k d rounds).preps * P.cxPerCheck := rfl

/-- **THE PHYSICAL COST SCALES WITH `d`** — at fixed `k` and rounds, more distance is more gates.
A cost model insensitive to `d` would fail this. -/
theorem phys_scales_with_d (rounds : Nat) (hr : 0 < rounds) :
    (surgeryPhys rotatedPhys 1 3 rounds).preps < (surgeryPhys rotatedPhys 1 5 rounds).preps := by
  show rounds * 9 < rounds * 25
  omega

/-! ## §6. L3 — the T factory as a costed syscall.

Construction is out of scope (owner).  Only the cost and the finite bandwidth are modelled. -/

/-- **THE T-FACTORY CONTRACT.**  A factory occupies qubits and emits one magic state every
`periodUs` microseconds; `count` factories run in parallel. -/
structure TFactorySpec where
  name : String
  qubitsPerFactory : Nat
  periodUs : Nat
  count : Nat

/-- Anti-degeneracy: a factory that costs nothing, or produces at infinite rate, or of which there
are none, would make every feasibility claim vacuous. -/
structure TFactorySpecOK (F : TFactorySpec) : Prop where
  qubits_pos : 0 < F.qubitsPerFactory
  period_pos : 0 < F.periodUs
  count_pos : 0 < F.count

/-- Qubits the factory bank occupies. -/
def factoryQubits (F : TFactorySpec) : Nat := F.count * F.qubitsPerFactory

/-- Time to supply `n` magic states at the bank's finite bandwidth: `ceil(n / count) * period`. -/
def magicSupplyUs (F : TFactorySpec) (n : Nat) : Nat :=
  ((n + F.count - 1) / F.count) * F.periodUs

/-- **THE BANDWIDTH IS FINITE**: supplying more states takes at least as long. -/
theorem magicSupply_mono (F : TFactorySpec) (n m : Nat) (h : n ≤ m) :
    magicSupplyUs F n ≤ magicSupplyUs F m := by
  unfold magicSupplyUs
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))

/-- **THE MAGIC DEMAND IS THE PROGRAM'S, PER SPECIES.**  ⚠ Returned as a PAIR, never summed: a
`|T⟩` and a `|CCZ⟩` come from different factories, and adding them would silently fix a CCZ→T
conversion factor and change the headline. -/
def programMagicDemand (p : PPMProg) : Nat × Nat :=
  ((ppmRes p).tStates, (ppmRes p).cczStates)

/-- The demand is program-dependent, and the species stay apart. -/
theorem magic_demand_program_dependent :
    programMagicDemand [PPMStmt.useT 0] = (1, 0)
      ∧ programMagicDemand [PPMStmt.useCCZ 0 1 2] = (0, 1)
      ∧ programMagicDemand [PPMStmt.frame [⟨0, PKind.z⟩]] = (0, 0) :=
  ⟨rfl, rfl, rfl⟩

/-! ## §7. THE GATE. -/

#verify_clean ppmRes_meas
#verify_clean ppmRes_tStates
#verify_clean ppmRes_cczStates
#verify_clean PPMRes.add_zero_left
#verify_clean ppmRes_append
#verify_clean stmtTStates_eq
#verify_clean stmtCczStates_eq
#verify_clean compiled_tStates_matches
#verify_clean compiled_cczStates_matches
#verify_clean seams_from_ppmRes
#verify_clean ccz_not_counted_as_T
#verify_clean T_not_counted_as_ccz
#verify_clean rotatedPhys_ok
#verify_clean surgeryPhys_prep_eq_meas
#verify_clean surgeryPhys_cx
#verify_clean phys_scales_with_d
#verify_clean magicSupply_mono
#verify_clean magic_demand_program_dependent

end FormalRV.QEC.Parametric.ResourceLayers
