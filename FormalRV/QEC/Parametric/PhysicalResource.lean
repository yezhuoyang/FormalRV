/-
  FormalRV.QEC.Parametric.PhysicalResource
  ────────────────────────────────────────
  **THE BOTTOM LAYER — PHYSICAL QUBITS AND PHYSICAL GATES.  THIS IS THE NUMBER THAT MATTERS.**

  Everything above this file (PPM statement counts, seam counts, rotation censuses) exists to
  DEBUG this layer: when a physical number looks wrong, the upper tallies localise which layer
  drifted.  They are not the deliverable.  The deliverable is: how many physical qubits, and how
  many physical `prep`/`cx`/`meas` operations, does the compiled program run.

  ## What a physical operation is here

  `PhysOp` is `prep b q | cx c t | meas b q` (PhysCircuit.lean:56-61) over virtual physical qubits.
  A syndrome-extraction round of a code with `C` stabilizer checks emits, per check, exactly
  `1 prep + |supp| cx + 1 meas` (`CheckBlock.ops`, PhysCircuit.lean:252-259).  So one `extract r`
  phase on a merge spanning `k` patches at distance `d` costs

      r · C(k,d) preps,   r · C(k,d) measurements,   r · C(k,d) · w  CNOTs

  with `C` and `w` supplied by the `PhysSpec` contract (`ResourceLayers.lean` §5) — the per-round
  check structure is a modelling input, not a theorem, because this repo has no d-proportional seam.

  ## Why the walk carries the arity

  `LSPhase.extract` records the round count but not which merge it belongs to; the arity lives in
  the preceding `merge`/`condMerge`.  The walk below therefore threads the current arity, so the
  count is read off the phase list ALONE — no reference to the source program.  That is what makes
  it an independent bottom-layer audit rather than a restatement of the upper one.
-/
import FormalRV.QEC.Parametric.ResourceLayers
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Parametric.PhysicalResource

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.ResourceLayers

/-! ## §1. The physical resource vector and its monoid. -/

def PhysRes.add (x y : PhysRes) : PhysRes :=
  ⟨x.preps + y.preps, x.cxs + y.cxs, x.measGates + y.measGates⟩

def PhysRes.zero : PhysRes := ⟨0, 0, 0⟩

/-- Total physical operations — the gate count. -/
def PhysRes.total (x : PhysRes) : Nat := x.preps + x.cxs + x.measGates

/-! ## §2. ★ THE BOTTOM-LAYER WALK.

Threads the current merge arity so `extract` can be priced.  Reads the compiled phase list and
nothing else. -/

def physWalk (P : PhysSpec) (d : Nat) : Nat → List LSPhase → PhysRes
  | _, [] => PhysRes.zero
  | _, LSPhase.merge _ ps :: rest => physWalk P d ps.length rest
  | _, LSPhase.condMerge _ _ pT _ pE :: rest =>
      physWalk P d (max pT.length pE.length) rest
  | k, LSPhase.extract r :: rest =>
      PhysRes.add (surgeryPhys P k d r) (physWalk P d k rest)
  | k, _ :: rest => physWalk P d k rest

/-- Physical cost of a compiled phase list, starting with no open merge. -/
def physOfPhases (P : PhysSpec) (d : Nat) (ps : List LSPhase) : PhysRes :=
  physWalk P d 0 ps

/-! ## §3. Whole-program, O(syntax): loops stay loops. -/

/-- **TOTAL PHYSICAL OPERATIONS** of a compiled program — `trips × body`, loop never expanded. -/
def physProg (P : PhysSpec) (d : Nat) (env : String → Nat) : LSProg → PhysRes
  | .skip => PhysRes.zero
  | .phases ps => physOfPhases P d ps
  | .seq a b => PhysRes.add (physProg P d env a) (physProg P d env b)
  | .forRange v lo hi b =>
      let body := physProg P d (fun t => if t = v then 0 else env t) b
      let n := hi.eval env - lo.eval env
      ⟨n * body.preps, n * body.cxs, n * body.measGates⟩

/-- **PEAK PHYSICAL QUBITS.**  Data patches are resident for the whole program; routing and magic
patches are reclaimed on `release`, so the peak is data + the largest simultaneous demand. -/
def physQubits (P : PhysSpec) (d dataPatches : Nat) (p : LSProg) : Nat :=
  dataPatches * (d * d) + lsRoutingPeak p + lsHelperPeak p * (d * d)

/-! ## §4. ★ THE LAWS. -/

/-- **THE LOOP RULE.**  A loop's physical gate count is `trips ×` its body's — computed from the
syntax, at any trip count. -/
theorem physProg_forRange (P : PhysSpec) (d : Nat) (env : String → Nat)
    (v : String) (lo hi : IdxExpr) (b : LSProg) :
    (physProg P d env (.forRange v lo hi b)).preps
      = (hi.eval env - lo.eval env)
        * (physProg P d (fun t => if t = v then 0 else env t) b).preps := rfl

/-- **PREPS AND MEASUREMENTS BALANCE** at every extract: one ancilla reset and one readout per
check per round.  A walk that lost a measurement would break this. -/
theorem extract_prep_eq_meas (P : PhysSpec) (d k r : Nat) :
    (surgeryPhys P k d r).preps = (surgeryPhys P k d r).measGates := rfl

/-- **THE CNOT COUNT IS DERIVED** from the check count and the fan — not typed. -/
theorem extract_cx_derived (P : PhysSpec) (d k r : Nat) :
    (surgeryPhys P k d r).cxs = (surgeryPhys P k d r).preps * P.cxPerCheck := rfl

/-- **PHYSICAL OPERATIONS SCALE WITH THE ROUND COUNT**, hence with `d` through `extract d`. -/
theorem phys_scales_with_rounds (P : PhysSpec) (d k r₁ r₂ : Nat) (h : r₁ ≤ r₂) :
    (surgeryPhys P k d r₁).preps ≤ (surgeryPhys P k d r₂).preps :=
  Nat.mul_le_mul_right _ h

/-! ## §5. ★ CROSS-LAYER DEBUGGING CHECKS.

The upper tallies exist to localise drift.  These are the checks that make them useful: if the
physical walk disagrees with the seam walk about how many extracts ran, one of them is wrong. -/

/-- Extracts seen by the physical walk, counted independently of `emittedRounds`. -/
def extractRounds : List LSPhase → Nat
  | [] => 0
  | LSPhase.extract r :: rest => r + extractRounds rest
  | _ :: rest => extractRounds rest

/-- **THE PHYSICAL WALK AND THE SEAM WALK SEE THE SAME EXTRACTS.**  `emittedRounds` is
`SurgeryFlat`'s tally; `extractRounds` is this layer's.  Written independently, proved equal — so a
drift between the layers is caught rather than averaged. -/
theorem extractRounds_eq_emittedRounds (ps : List LSPhase) :
    extractRounds ps = emittedRounds ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [extractRounds, emittedRounds, ih]

/-- A phase list with no `extract` costs nothing physical — classical frame updates are free all
the way down to the hardware. -/
theorem no_extract_no_cost (P : PhysSpec) (d : Nat) (op : LogicalOp) :
    physOfPhases P d [LSPhase.frame op] = PhysRes.zero := rfl

/-- **THE COST IS PROGRAM-DEPENDENT.**  Two extracts cost strictly more than one, at any nonzero
check count — so a constant tally fails. -/
theorem phys_cost_program_dependent (P : PhysSpec) (d k r : Nat)
    (hc : 0 < P.checksPerRound k d) (hr : 0 < r) :
    (physOfPhases P d [LSPhase.merge PKind.z (List.replicate k (IdxExpr.lit 0)),
                       LSPhase.extract r]).preps
      < (physOfPhases P d [LSPhase.merge PKind.z (List.replicate k (IdxExpr.lit 0)),
                           LSPhase.extract r, LSPhase.extract r]).preps := by
  simp only [physOfPhases, physWalk, PhysRes.add, PhysRes.zero, surgeryPhys,
             List.length_replicate]
  have : 0 < r * P.checksPerRound k d := Nat.mul_pos hr hc
  omega

/-! ## §6. ★ THE T FACTORY AT THE BOTTOM LAYER.

The factory is a SYSCALL: its construction is out of scope, its qubit cost and finite bandwidth are
modelled (`TFactorySpec`, `ResourceLayers.lean` §6).  What the bottom layer adds is that the factory
qubits are PHYSICAL and sit alongside the computation's. -/

/-- **TOTAL PHYSICAL QUBITS INCLUDING THE FACTORY BANK.** -/
def physQubitsWithFactory (P : PhysSpec) (F : TFactorySpec) (d dataPatches : Nat)
    (p : LSProg) : Nat :=
  physQubits P d dataPatches p + factoryQubits F

/-- The factory bank strictly increases the device's qubit budget whenever it is real — the
anti-degeneracy consequence of `TFactorySpecOK`. -/
theorem factory_costs_qubits (P : PhysSpec) (F : TFactorySpec) (d dataPatches : Nat)
    (p : LSProg) (hF : TFactorySpecOK F) :
    physQubits P d dataPatches p < physQubitsWithFactory P F d dataPatches p := by
  unfold physQubitsWithFactory factoryQubits
  have := hF.count_pos
  have := hF.qubits_pos
  have h : 0 < F.count * F.qubitsPerFactory := Nat.mul_pos ‹0 < F.count› ‹0 < F.qubitsPerFactory›
  omega

/-! ## §7. THE GATE. -/

#verify_clean physProg_forRange
#verify_clean extract_prep_eq_meas
#verify_clean extract_cx_derived
#verify_clean phys_scales_with_rounds
#verify_clean extractRounds_eq_emittedRounds
#verify_clean no_extract_no_cost
#verify_clean phys_cost_program_dependent
#verify_clean factory_costs_qubits

end FormalRV.QEC.Parametric.PhysicalResource
