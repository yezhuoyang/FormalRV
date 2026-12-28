import FormalRV.QEC.Parametric.ResourceLayers
import FormalRV.Verifier.ProofGate

/-!
# Physical qubit and gate counts of compiled lattice-surgery programs

This module counts the physical qubits and `prep`/`cx`/`meas` operations of a compiled
lattice-surgery program, the bottom layer that the PPM, seam and rotation tallies above it serve to
debug. `physWalk` reads only the phase list, threading the arity of the current merge so that each
`extract r` is priced by `surgeryPhys` under a `PhysSpec` contract, and `physProg` extends the count
to whole `LSProg` programs in time linear in the syntax, keeping loops as loops
(`physProg_forRange`). `physQubits` and `physQubitsWithFactory` give the qubit count without and
with the T factory (`factory_costs_qubits`). The laws `extract_prep_eq_meas`, `extract_cx_derived`
and `phys_scales_with_rounds` hold for every spec, and `extractRounds_eq_emittedRounds` cross-checks
the walk's round count against the compiler's reader.
-/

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

/-! ## §2. The bottom-layer walk.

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

/-- **Total physical operations** of a compiled program — `trips × body`, loop never expanded. -/
def physProg (P : PhysSpec) (d : Nat) (env : String → Nat) : LSProg → PhysRes
  | .skip => PhysRes.zero
  | .phases ps => physOfPhases P d ps
  | .seq a b => PhysRes.add (physProg P d env a) (physProg P d env b)
  | .forRange v lo hi b =>
      let body := physProg P d (fun t => if t = v then 0 else env t) b
      let n := hi.eval env - lo.eval env
      ⟨n * body.preps, n * body.cxs, n * body.measGates⟩

/-- **Peak physical qubits.**  Data patches are resident for the whole program; routing and magic
patches are reclaimed on `release`, so the peak is data + the largest simultaneous demand. -/
def physQubits (P : PhysSpec) (d dataPatches : Nat) (p : LSProg) : Nat :=
  dataPatches * (d * d) + lsRoutingPeak p + lsHelperPeak p * (d * d)

/-! ## §4. The laws. -/

/-- **The loop rule.**  A loop's physical gate count is `trips ×` its body's — computed from the
syntax, at any trip count. -/
theorem physProg_forRange (P : PhysSpec) (d : Nat) (env : String → Nat)
    (v : String) (lo hi : IdxExpr) (b : LSProg) :
    (physProg P d env (.forRange v lo hi b)).preps
      = (hi.eval env - lo.eval env)
        * (physProg P d (fun t => if t = v then 0 else env t) b).preps := rfl

/-- **Preps and measurements balance** at every extract: one ancilla reset and one readout per
check per round.  A walk that lost a measurement would break this. -/
theorem extract_prep_eq_meas (P : PhysSpec) (d k r : Nat) :
    (surgeryPhys P k d r).preps = (surgeryPhys P k d r).measGates := rfl

/-- **The CNOT count is derived** from the check count and the fan — not typed. -/
theorem extract_cx_derived (P : PhysSpec) (d k r : Nat) :
    (surgeryPhys P k d r).cxs = (surgeryPhys P k d r).preps * P.cxPerCheck := rfl

/-- **Physical operations scale with the round count**, hence with `d` through `extract d`. -/
theorem phys_scales_with_rounds (P : PhysSpec) (d k r₁ r₂ : Nat) (h : r₁ ≤ r₂) :
    (surgeryPhys P k d r₁).preps ≤ (surgeryPhys P k d r₂).preps :=
  Nat.mul_le_mul_right _ h

/-! ## §5. Cross-layer debugging checks.

The upper tallies exist to localise drift.  These are the checks that make them useful: if the
physical walk disagrees with the seam walk about how many extracts ran, one of them is wrong. -/

/-- Extracts seen by the physical walk, counted independently of `emittedRounds`. -/
def extractRounds : List LSPhase → Nat
  | [] => 0
  | LSPhase.extract r :: rest => r + extractRounds rest
  | _ :: rest => extractRounds rest

/-- **The physical walk and the seam walk see the same extracts.**  `emittedRounds` is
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

/-- **The cost is program-dependent.**  Two extracts cost strictly more than one, at any nonzero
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

/-! ## §6. The T factory at the bottom layer.

The factory is a syscall: its construction is out of scope, its qubit cost and finite bandwidth are
modelled (`TFactorySpec`, `ResourceLayers.lean` §6).  What the bottom layer adds is that the factory
qubits are physical and sit alongside the computation's. -/

/-- **Total physical qubits including the factory bank.** -/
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

/-! ## §7. The gate. -/

#verify_clean physProg_forRange
#verify_clean extract_prep_eq_meas
#verify_clean extract_cx_derived
#verify_clean phys_scales_with_rounds
#verify_clean extractRounds_eq_emittedRounds
#verify_clean no_extract_no_cost
#verify_clean phys_cost_program_dependent
#verify_clean factory_costs_qubits

end FormalRV.QEC.Parametric.PhysicalResource
