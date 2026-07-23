/-
  FormalRV.Audit.Gidney2025.EHCoherentOracleResourceVector

  CLAIM 2 (Gidney2025 resource layer): a FULL resource vector carried by the SAME object as the
  Gidney2025 semantic success proof, mirroring the CainXu2026 ledger.

  Target object = the value-bridged EFFICIENT coherent modular-exponentiation oracle
  `ehCoherentModexpOracle2` (CombineExpBridgeCapstone.lean), NOT the exponential SELECT
  (`selectTruncEHModexpOf`) and NOT a disconnected paper-schedule formula.  On the physical seed the
  efficient oracle's VALUE equals the exponential SELECT unconditionally
  (`ehCoherentModexpOracle2_seed_bridge`), so success and resource ride ONE named object.

  Reuse-only discipline: the ONLY resource-vector type is `RVec`, the ONLY folds are `uRVec`/`comRVec`,
  and the ONLY gate counters are the shared `Resource.countToffoli/countCNOT/countX/countI` +
  `Gate.tcount`.  No new counter or vector type is defined here; every lemma below is a NEW closed-form
  fact about EXISTING shared counters applied to the coherent oracle.

  Axis status (see the scoping note at the head of the ledger):
    * meas    : CLOSED = 0 (reversible Gate, no measurement).
    * qubit   : CLOSED = dim (ambientWidth); comSupportWidth <= dim from well-typedness.
    * T / Toffoli : CLOSED except ONE named multiply-fold term
                    `Resource.countToffoli (coherentResidueVec ...)` (the windowed-multiply CX/CCX split,
                    the only sub-gadget lacking an exact count -- carried as `gidney25ResidueToffoliObligation`).
    * depth   : sequential `Resource.depth`, splits additively (`depth_gidney25CoherentOracle_split`).

  No sorry/admit/axiom/native_decide.  Pure ASCII.
-/
import FormalRV.Shor.CFS.CombineExpBridgeCapstone
import FormalRV.Resource.BaseComResourceVector
import FormalRV.Resource.GateCount
import FormalRV.Shor.Resource.PhysAdderDecomp
import FormalRV.Shor.Resource.PhysBaseMulDecomp
import FormalRV.Arithmetic.GateToUCom
import FormalRV.Arithmetic.ModMult.Internal.ToffoliCount
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.ResourceVector

set_option autoImplicit false

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.CFS
open FormalRV.Resource
open FormalRV.Shor.Resource
open FormalRV.Arithmetic (shiftGate)
open FormalRV.Shor.WindowedCircuit (windowedModNMulInPlace tcount_windowedModNMulInPlace)

/-! ## Section 1. Per-gadget Toffoli counts (closed forms on existing shared counters). -/

/-- The Cuccaro flag-controlled add-of-constant carries `2 * bits` Toffolis (its `tcount` is `14 * bits`
    and `tcount = 7 * countToffoli`). -/
theorem countToffoli_sqir_conditionalAddConstGate (bits q Nc f : Nat) :
    Resource.countToffoli (sqir_conditionalAddConstGate bits q Nc f) = 2 * bits := by
  have h1 : Resource.countT (sqir_conditionalAddConstGate bits q Nc f) = 14 * bits := by
    rw [Resource.countT_eq_tcount]
    exact tcount_sqir_conditionalAddConstGate bits q Nc f
  have h2 : Resource.countT (sqir_conditionalAddConstGate bits q Nc f)
      = 7 * Resource.countToffoli (sqir_conditionalAddConstGate bits q Nc f) :=
    Resource.countT_eq_seven_countToffoli _
  omega

/-- `combineExp` = fold of the Cuccaro add over `nx + ny` exponent bits: `(nx + ny) * (2 * M)` Toffolis. -/
theorem countToffoli_combineExp (M rBase nx ny d eBase : Nat) :
    Resource.countToffoli (combineExp M rBase nx ny d eBase) = (nx + ny) * (2 * M) := by
  unfold combineExp
  rw [countToffoli_foldl_seq
        (fun j => sqir_conditionalAddConstGate M rBase (combineWeight nx d j) (eBase + j))
        (2 * M)
        (fun j => countToffoli_sqir_conditionalAddConstGate M rBase (combineWeight nx d j) (eBase + j))]
  simp only [List.length_range, show Resource.countToffoli Gate.I = 0 from rfl, Nat.zero_add]

/-- The 3-CNOT wire swap carries no Toffolis. -/
theorem countToffoli_SWAP (a b : Nat) : Resource.countToffoli (FormalRV.CFS.SWAP a b) = 0 := by
  unfold FormalRV.CFS.SWAP; rfl

/-- The 3-CNOT wire swap carries 3 CNOTs. -/
theorem countCNOT_SWAP (a b : Nat) : Resource.countCNOT (FormalRV.CFS.SWAP a b) = 3 := by
  unfold FormalRV.CFS.SWAP; rfl

/-- `gatherExp` = fold of `SWAP` over `M` pairs: 0 Toffolis. -/
theorem countToffoli_gatherExp (M rBase dimBase : Nat) :
    Resource.countToffoli (gatherExp M rBase dimBase) = 0 := by
  unfold gatherExp
  rw [countToffoli_foldl_seq
        (fun k => FormalRV.CFS.SWAP (dimBase + k) (rBase + 2 * k + 1))
        0
        (fun k => countToffoli_SWAP (dimBase + k) (rBase + 2 * k + 1))]
  simp only [Nat.mul_zero, Nat.add_zero, show Resource.countToffoli Gate.I = 0 from rfl]

/-- `gatherExp` = fold of `SWAP` over `M` pairs: `3 * M` CNOTs. -/
theorem countCNOT_gatherExp (M rBase dimBase : Nat) :
    Resource.countCNOT (gatherExp M rBase dimBase) = 3 * M := by
  unfold gatherExp
  rw [countCNOT_foldl_seq
        (fun k => FormalRV.CFS.SWAP (dimBase + k) (rBase + 2 * k + 1))
        3
        (fun k => countCNOT_SWAP (dimBase + k) (rBase + 2 * k + 1))]
  simp only [List.length_range, show Resource.countCNOT Gate.I = 0 from rfl, Nat.zero_add]
  ring

/-- `uncombineExp = Gate.reverse combineExp` has the SAME Toffoli count as `combineExp`. -/
theorem countToffoli_uncombineExp (M rBase nx ny d eBase : Nat) :
    Resource.countToffoli (uncombineExp M rBase nx ny d eBase) = (nx + ny) * (2 * M) := by
  unfold uncombineExp
  rw [countToffoli_reverse]
  exact countToffoli_combineExp M rBase nx ny d eBase

/-- The routed loop-4 accumulation carries `steps.length * (10 * (accBits + 1) + 2)` Toffolis
    (its `tcount` is `steps.length * (70 * (accBits + 1) + 14) = 7 * that`). -/
theorem countToffoli_loop4Routed (accBits Q : Nat) (haccBits : 1 <= accBits)
    (steps : List (Prod Nat Nat)) :
    Resource.countToffoli (loop4Routed accBits Q steps)
      = steps.length * (10 * (accBits + 1) + 2) := by
  have h1 : Resource.countT (loop4Routed accBits Q steps)
      = steps.length * (70 * (accBits + 1) + 14) := by
    rw [Resource.countT_eq_tcount]
    exact loop4Routed_tcount accBits Q haccBits steps
  have h2 : Resource.countT (loop4Routed accBits Q steps)
      = 7 * Resource.countToffoli (loop4Routed accBits Q steps) :=
    Resource.countT_eq_seven_countToffoli _
  have h3 : steps.length * (70 * (accBits + 1) + 14)
      = 7 * (steps.length * (10 * (accBits + 1) + 2)) := by ring
  have h4 : 7 * Resource.countToffoli (loop4Routed accBits Q steps)
      = 7 * (steps.length * (10 * (accBits + 1) + 2)) := by
    rw [<- h2, h1, h3]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h4

/-! ## Section 2. The lifted `BaseCom` object (SAME object the seed bridge speaks about). -/

/-- The Gidney2025 coherent modular-exponentiation oracle at the canonical seed-bridge schedule
    (`Q = N / 2^t`, `steps = truncSteps ... filtered`).  This is EXACTLY the `Gate` whose value on the
    physical seed equals the exponential SELECT (`ehCoherentModexpOracle2_seed_bridge`). -/
noncomputable def gidney25CoherentOracle
    (M rBase accBits w bits numWin g N numP nx ny d t : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) : Gate :=
  ehCoherentModexpOracle2 M rBase accBits w bits numWin g N numP nx ny d (N / 2 ^ t) P ainvOf
    ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0))

/-- The number of accumulation steps (loop-4 length) at the canonical schedule. -/
noncomputable def gidney25NumSteps (P : Nat -> Nat) (numP N bits t : Nat) : Nat :=
  ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)).length

/-- The lifted density-circuit object: `Com.embedU (Gate.toUCom dim (gidney25CoherentOracle ...))`.
    This is the object that enters the `comRVec` fold -- the SAME lift CainXu counts. -/
noncomputable def gidney25CoherentOracleCom
    (dim M rBase accBits w bits numWin g N numP nx ny d t : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) : BaseCom dim :=
  Com.embedU (Gate.toUCom dim
    (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf))

/-! ## Section 3. The master resource-vector identity (unconditional, all axes in own counters). -/

/-- **Master identity.**  The lifted coherent oracle's resource vector is the exact `uRVec_toUCom`
    record: every field is a fixed polynomial in the object's own four Gate-level counters.  Holds
    UNCONDITIONALLY (no well-typedness needed) -- this is the full resource vector on the SAME object. -/
theorem comRVec_gidney25CoherentOracleCom
    (dim M rBase accBits w bits numWin g N numP nx ny d t : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
      = { t := 7 * Resource.countToffoli
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
          s := 0,
          h := 2 * Resource.countToffoli
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
          x := Resource.countX
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
          idc := Resource.countI
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
          cnot := 6 * Resource.countToffoli
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                + Resource.countCNOT
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
          oneQ := 9 * Resource.countToffoli
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                + Resource.countX
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                + Resource.countI
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
          gates := 15 * Resource.countToffoli
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                + Resource.countX
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                + Resource.countI
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                + Resource.countCNOT
                (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
          meas := 0,
          ambientWidth := dim } := by
  unfold gidney25CoherentOracleCom
  rw [comRVec_embedU, uRVec_toUCom]

/-- Measurement axis: CLOSED = 0 (reversible Gate). -/
theorem meas_gidney25CoherentOracleCom
    (dim M rBase accBits w bits numWin g N numP nx ny d t : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)).meas
      = 0 := by
  rw [comRVec_gidney25CoherentOracleCom]

/-- Clifford-S axis: CLOSED = 0. -/
theorem s_gidney25CoherentOracleCom
    (dim M rBase accBits w bits numWin g N numP nx ny d t : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)).s
      = 0 := by
  rw [comRVec_gidney25CoherentOracleCom]

/-- Qubit axis (ambient width): CLOSED = dim. -/
theorem ambientWidth_gidney25CoherentOracleCom
    (dim M rBase accBits w bits numWin g N numP nx ny d t : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P
        ainvOf)).ambientWidth = dim := by
  rw [comRVec_gidney25CoherentOracleCom]

/-- T axis (own counter form): `.t = 7 * countToffoli`. -/
theorem t_gidney25CoherentOracleCom
    (dim M rBase accBits w bits numWin g N numP nx ny d t : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P
        ainvOf)).t
      = 7 * Resource.countToffoli
          (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf) := by
  rw [comRVec_gidney25CoherentOracleCom]

/-! ## Section 4. T / Toffoli closed form modulo the named multiply-fold term; depth split. -/

/-- **Toffoli axis, closed except the named multiply-fold term.**  Every stage except
    `coherentResidueVec` (the windowed-multiply fold) has an exact closed count; `coherentResidueVec`
    is the honest stop (only a lower bound is known for its CX/CCX split). -/
theorem countToffoli_gidney25CoherentOracle_decomp
    (M rBase accBits w bits numWin g N numP nx ny d t : Nat) (haccBits : 1 <= accBits)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    Resource.countToffoli
        (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
      = 4 * M * (nx + ny)
        + gidney25NumSteps P numP N bits t * (10 * (accBits + 1) + 2)
        + Resource.countToffoli (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) := by
  unfold gidney25CoherentOracle ehCoherentModexpOracle2 ehResidueStage
  simp only [Resource.countToffoli_seq, countToffoli_combineExp, countToffoli_gatherExp,
    countToffoli_uncombineExp]
  rw [countToffoli_loop4Routed accBits (N / 2 ^ t) haccBits
        (((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)).map
          (fun tt => (resBitIdx accBits w bits numWin tt.1 tt.2.1, tt.2.2))),
      List.length_map]
  unfold gidney25NumSteps
  ring

/-- **Depth axis** (sequential Gate depth): splits additively at the top `Gate.seq`.  There is no
    shared parallel-depth counter for this object, so depth is reported as the shared sequential
    `Resource.depth`. -/
theorem depth_gidney25CoherentOracle_split
    (M rBase accBits w bits numWin g N numP nx ny d t : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    Resource.depth (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
      = Resource.depth (ehResidueStage M rBase accBits w bits numWin g N numP nx ny d P ainvOf)
        + Resource.depth (loop4Routed accBits (N / 2 ^ t)
            (((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)).map
              (fun tt => (resBitIdx accBits w bits numWin tt.1 tt.2.1, tt.2.2)))) := by
  unfold gidney25CoherentOracle ehCoherentModexpOracle2
  rfl

/-! ## Section 5. The carried honest-stop obligation (multiply-fold CX/CCX split). -/

/-- **The single named honest-stop sub-goal** (Addendum 2): the exact Toffoli count of the coherent
    residue vector -- equivalently the exact CX/CCX split of `windowedModNMulInPlace`.  Only a lower
    bound (`coherentMulStep_tcount_lower`) is known; carried as a ledger hypothesis. -/
def gidney25ResidueToffoliObligation
    (accBits w bits numWin g N M numP : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) (cRes : Nat) : Prop :=
  Resource.countToffoli (coherentResidueVec accBits w bits numWin g N M numP P ainvOf) = cRes

/-- **Non-vacuity of the obligation**: it is inhabited at the actual (well-defined) count. -/
theorem gidney25ResidueToffoliObligation_inhabited
    (accBits w bits numWin g N M numP : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    gidney25ResidueToffoliObligation accBits w bits numWin g N M numP P ainvOf
      (Resource.countToffoli (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)) :=
  rfl

/-! ## Section 6. Well-typedness of the lifted object (carried `Gate.WellTyped` -> BaseComWellTyped). -/

/-- From `Gate.WellTyped dim G` the lifted density object is `BaseComWellTyped`. -/
theorem baseComWellTyped_gidney25CoherentOracleCom
    (dim M rBase accBits w bits numWin g N numP nx ny d t : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (hwt : Gate.WellTyped dim
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)) :
    BaseComWellTyped
      (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf) := by
  unfold gidney25CoherentOracleCom
  exact wellTyped_toUCom_of_Gate_WellTyped dim
    (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf) hwt

/-! ## Section 7. THE CLAIM-2 LEDGER (success + full resource vector on ONE object). -/

/-- **CLAIM 2 -- the Gidney2025 resource ledger.**  About the single named object
    `gidney25CoherentOracleCom dim ...` (the value-bridged efficient coherent oracle), conjoins:

      (A) SUCCESS -- on the physical seed the oracle's VALUE equals the exponential SELECT
          (`ehCoherentModexpOracle2_seed_bridge`, the certified GAP-1 weld);
      (B) RESOURCE -- the full `comRVec` vector (master `uRVec_toUCom` record, every axis expressed);
      (C) WELL-TYPED -- `BaseComWellTyped` of the same lifted object;
      (D) QUBIT -- support width <= dim and ambient width = dim;
      (E) MEAS -- measurement count = 0;
      (F) T -- the T-count closed to `7 * (4*M*(nx+ny) + L*(10*(accBits+1)+2) + cRes)`;
      (G) TOFFOLI -- the Toffoli count closed to `4*M*(nx+ny) + L*(10*(accBits+1)+2) + cRes`,

    where `cRes` is the ONE carried multiply-fold count (`gidney25ResidueToffoliObligation`) -- the only
    sub-gadget without an exact closed count.  Success and resource ride the SAME object. -/
theorem gidney25_coherentOracle_claim2_ledger
    (dim M rBase accBits w bits numWin g N numP nx ny d t e sIn : Nat)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (hlayout : gidney25Dim accBits w bits numWin numP + (nx + ny) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : nx + ny <= M) (hM : 1 <= M) (hwrap : combinedExp nx d e < 2 ^ M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (he : e < 2 ^ (nx + ny))
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPf : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (combinedExp nx d e) j k < P j /\
        residueConst g N (P j) (combinedExp nx d e) k * ainvssOf (combinedExp nx d e) j k % (P j) = 1)
    (hwt : Gate.WellTyped dim
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf))
    (cRes : Nat)
    (hRes : gidney25ResidueToffoliObligation accBits w bits numWin g N M numP P ainvOf cRes) :
    -- (A) SUCCESS: value weld to the exponential SELECT on the physical seed.
    (Gate.applyNat
        (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e sIn)
      = Gate.applyNat
          (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e sIn))
    -- (B) RESOURCE: the full master resource vector on the SAME lifted object.
    /\ (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
        = { t := 7 * Resource.countToffoli
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            s := 0,
            h := 2 * Resource.countToffoli
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            x := Resource.countX
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            idc := Resource.countI
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            cnot := 6 * Resource.countToffoli
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countCNOT
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            oneQ := 9 * Resource.countToffoli
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countX
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countI
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            gates := 15 * Resource.countToffoli
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countX
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countI
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countCNOT
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            meas := 0,
            ambientWidth := dim })
    -- (C) WELL-TYPED.
    /\ BaseComWellTyped
        (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
    -- (D) QUBIT: support width <= dim.
    /\ comSupportWidth
        (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf) <= dim
    -- (D) QUBIT: ambient width = dim.
    /\ (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P
          ainvOf)).ambientWidth = dim
    -- (E) MEAS = 0.
    /\ (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P
          ainvOf)).meas = 0
    -- (F) T-count closed modulo the named multiply-fold term.
    /\ (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P
          ainvOf)).t
        = 7 * (4 * M * (nx + ny)
                + gidney25NumSteps P numP N bits t * (10 * (accBits + 1) + 2) + cRes)
    -- (G) Toffoli-count closed modulo the named multiply-fold term.
    /\ Resource.countToffoli
        (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
        = 4 * M * (nx + ny)
          + gidney25NumSteps P numP N bits t * (10 * (accBits + 1) + 2) + cRes := by
  -- (G) the Toffoli closed form (with the carried multiply-fold count substituted).
  have hToff : Resource.countToffoli
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
      = 4 * M * (nx + ny)
        + gidney25NumSteps P numP N bits t * (10 * (accBits + 1) + 2) + cRes := by
    rw [countToffoli_gidney25CoherentOracle_decomp M rBase accBits w bits numWin g N numP nx ny d t
          haccBits P ainvOf]
    unfold gidney25ResidueToffoliObligation at hRes
    rw [hRes]
  exact And.intro
    -- (A) SUCCESS
    (by
      unfold gidney25CoherentOracle
      exact ehCoherentModexpOracle2_seed_bridge M rBase accBits w bits numWin g N numP nx ny d t e sIn
        P ainvssOf ainvOf hlayout hdisj hMle hM hwrap hnumP hw hbits haccBits h2t he hP hPf)
    (And.intro
      -- (B) RESOURCE
      (comRVec_gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
    (And.intro
      -- (C) WELL-TYPED
      (baseComWellTyped_gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t
        P ainvOf hwt)
    (And.intro
      -- (D) support width <= dim
      (comSupportWidth_le_ambient_of_wellTyped _
        (baseComWellTyped_gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t
          P ainvOf hwt))
    (And.intro
      -- (D) ambient width = dim
      (ambientWidth_gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t
        P ainvOf)
    (And.intro
      -- (E) meas = 0
      (meas_gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
    (And.intro
      -- (F) T-count
      (by
        rw [t_gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf,
            hToff])
      -- (G) Toffoli count
      hToff))))))

/-! ## Section 7b. GAP 1 DISCHARGED -- exact closed form for `countToffoli (coherentResidueVec ...)`.

  The residue-stage Toffoli count is NOT a bare numeral.  The per-step controlled multiply
  (`coherentMulStep = controlGate flag anc (windowedModNMulInPlace ...)`) promotes every inner CNOT to a
  Toffoli and triples every inner Toffoli (`countToffoli_controlGate`), and the windowed multiply's CNOT
  count is the DATA-DEPENDENT QROM word-load count (`lookupReadAt` fires one CNOT per set bit of each
  table entry).  So the exact Toffoli count is a closed FORMULA carrying that data-dependent QROM sum --
  exactly the CainXu `qromTableCnot`-style shape.  This closes the last numeric axis: `cRes` becomes a
  proven closed form (`gidney25ResidueToffoli`), no longer a free hypothesis.  (GAP2ResourceCount flagged
  `controlTcount = 7*#CX + 21*#CCX` as having "no closed form" -- true at the tcount level, but at the
  countCNOT/countToffoli level the CX/CCX split IS available, which is what unblocks the closure.) -/

/-- **The control-count decomposition** -- the lemma the T-count level could not express.  Controlling a
    gate maps `X -> CX`, `CX -> CCX`, `CCX -> 3*CCX`, so it turns every inner CNOT into a Toffoli and
    triples every inner Toffoli. -/
theorem countToffoli_controlGate (flag anc : Nat) (G : Gate) :
    Resource.countToffoli (controlGate flag anc G)
      = Resource.countCNOT G + 3 * Resource.countToffoli G := by
  induction G with
  | I => rfl
  | X t => rfl
  | CX c t => rfl
  | CCX a b c => rfl
  | seq g1 g2 ih1 ih2 =>
      show Resource.countToffoli (Gate.seq (controlGate flag anc g1) (controlGate flag anc g2)) = _
      rw [Resource.countToffoli_seq, ih1, ih2, Resource.countCNOT_seq, Resource.countToffoli_seq]
      ring

/-- Relabeling preserves the Toffoli count (only `CCX` count, index-independent). -/
theorem countToffoli_shiftGate (b : Nat) (G : Gate) :
    Resource.countToffoli (shiftGate b G) = Resource.countToffoli G := by
  induction G with
  | I => rfl
  | X q => rfl
  | CX c t => rfl
  | CCX a c e => rfl
  | seq g1 g2 ih1 ih2 => simp only [shiftGate, Resource.countToffoli_seq, ih1, ih2]

/-- Toffoli count of a `seq`-fold with VARYING per-step cost = sum of the per-step counts (mirror of
    `WindowedCircuit.tcount_foldl_seq_sum`, at the `Resource.countToffoli` counter). -/
theorem countToffoli_foldl_seq_sum {A : Type} (step : A -> Gate) (L : List A) (init : Gate) :
    Resource.countToffoli (L.foldl (fun g a => Gate.seq g (step a)) init)
      = Resource.countToffoli init + (L.map (fun a => Resource.countToffoli (step a))).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a rest ih =>
      rw [List.foldl_cons, ih (Gate.seq init (step a))]
      simp only [Resource.countToffoli_seq, List.map_cons, List.sum_cons]
      ring

/-- The uncontrolled windowed mod-N multiply is data-INDEPENDENT in Toffolis: `tcount = 7*countToffoli`
    and `tcount_windowedModNMulInPlace = 2*numWin*(56*w*2^w + 56*bits) = 7*(16*numWin*(w*2^w+bits))`. -/
theorem countToffoli_windowedModNMulInPlace (w bits a ainv N numWin : Nat) :
    Resource.countToffoli (windowedModNMulInPlace w bits a ainv N numWin)
      = 16 * numWin * (w * 2 ^ w + bits) := by
  have h7 : 7 * Resource.countToffoli (windowedModNMulInPlace w bits a ainv N numWin)
      = 7 * (16 * numWin * (w * 2 ^ w + bits)) := by
    rw [<- Resource.countT_eq_seven_countToffoli, Resource.countT_eq_tcount,
        tcount_windowedModNMulInPlace]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h7

/-- The per-step controlled multiply's Toffoli count: the multiply's CNOTs (data-dependent QROM load)
    become Toffolis, plus 3x the multiply's own Toffolis. -/
theorem countToffoli_coherentMulStep (w bits a ainv pj numWin flag anc : Nat) :
    Resource.countToffoli (coherentMulStep w bits a ainv pj numWin flag anc)
      = Resource.countCNOT (windowedModNMulInPlace w bits a ainv pj numWin)
        + 48 * numWin * (w * 2 ^ w + bits) := by
  unfold coherentMulStep
  rw [countToffoli_controlGate, countToffoli_windowedModNMulInPlace]
  ring

/-- The per-prime residue fold's Toffoli count is the fold-SUM of per-step counts (general `g`, `N`;
    mirror of `tcount_coherentResidueSeq`). -/
theorem countToffoli_coherentResidueSeq_gen (w bits pj numWin g N M eBase anc : Nat)
    (ainv : Nat -> Nat) :
    Resource.countToffoli (coherentResidueSeq w bits pj numWin g N M eBase anc ainv)
      = ((List.range M).map (fun k =>
          Resource.countToffoli
            (coherentMulStep w bits (Mconst g N k % pj) (ainv k) pj numWin (eBase + k) anc))).sum := by
  show Resource.countToffoli (coherentResidueSeqUpto w bits pj numWin g N eBase anc ainv M) = _
  unfold coherentResidueSeqUpto
  rw [countToffoli_foldl_seq_sum
    (fun k => coherentMulStep w bits (Mconst g N k % pj) (ainv k) pj numWin (eBase + k) anc)
    (List.range M) Gate.I]
  rw [show Resource.countToffoli Gate.I = 0 from rfl, Nat.zero_add]

/-- The per-prime residue fold's Toffoli count in fully-substituted closed form. -/
theorem countToffoli_coherentResidueSeq_closed (w bits pj numWin g N M eBase anc : Nat)
    (ainv : Nat -> Nat) :
    Resource.countToffoli (coherentResidueSeq w bits pj numWin g N M eBase anc ainv)
      = ((List.range M).map (fun k =>
          Resource.countCNOT (windowedModNMulInPlace w bits (Mconst g N k % pj) (ainv k) pj numWin)
            + 48 * numWin * (w * 2 ^ w + bits))).sum := by
  rw [countToffoli_coherentResidueSeq_gen]
  refine congrArg List.sum (List.map_congr_left (fun k _ => ?_))
  exact countToffoli_coherentMulStep w bits (Mconst g N k % pj) (ainv k) pj numWin (eBase + k) anc

/-- The residue vector's Toffoli count is the fold-SUM over primes of per-prime fold counts (the block
    `shiftGate` is count-invariant; mirror of `tcount_coherentDlogResidueVec`). -/
theorem countToffoli_coherentResidueVec (accBits w bits numWin g N M numP : Nat) (P : Nat -> Nat)
    (ainvOf : Nat -> Nat -> Nat) :
    Resource.countToffoli (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
      = ((List.range numP).map (fun j =>
          Resource.countToffoli (coherentResidueSeq w bits (P j) numWin g N M
            ((numP - j) * residueWidth w bits numWin)
            ((numP - j) * residueWidth w bits numWin + M) (ainvOf j)))).sum := by
  show Resource.countToffoli
      (coherentResidueVecUpto accBits w bits numWin g N M numP P ainvOf numP) = _
  unfold coherentResidueVecUpto
  rw [countToffoli_foldl_seq_sum
    (fun j => shiftGate (residueBlockBase accBits w bits numWin j)
      (coherentResidueSeq w bits (P j) numWin g N M
        ((numP - j) * residueWidth w bits numWin)
        ((numP - j) * residueWidth w bits numWin + M) (ainvOf j)))
    (List.range numP) Gate.I]
  rw [show ((List.range numP).map (fun j =>
        Resource.countToffoli (shiftGate (residueBlockBase accBits w bits numWin j)
          (coherentResidueSeq w bits (P j) numWin g N M
            ((numP - j) * residueWidth w bits numWin)
            ((numP - j) * residueWidth w bits numWin + M) (ainvOf j)))))
      = ((List.range numP).map (fun j =>
        Resource.countToffoli (coherentResidueSeq w bits (P j) numWin g N M
          ((numP - j) * residueWidth w bits numWin)
          ((numP - j) * residueWidth w bits numWin + M) (ainvOf j))))
      from List.map_congr_left (fun j _ => countToffoli_shiftGate _ _)]
  rw [show Resource.countToffoli Gate.I = 0 from rfl, Nat.zero_add]

/-- **The closed-form residue-stage Toffoli count** (a fixed arithmetic expression in the parameters --
    NOT a circuit-walking counter; it only references the shared `Resource.countCNOT`).  The
    data-dependent QROM word-load CNOTs of the windowed multiply, promoted to Toffolis by the per-step
    control, appear as the inner `countCNOT (windowedModNMulInPlace ...)` term. -/
def gidney25ResidueToffoli (w bits numWin g N M numP : Nat) (P : Nat -> Nat)
    (ainvOf : Nat -> Nat -> Nat) : Nat :=
  ((List.range numP).map (fun j =>
    ((List.range M).map (fun k =>
      Resource.countCNOT (windowedModNMulInPlace w bits (Mconst g N k % (P j)) (ainvOf j k) (P j) numWin)
        + 48 * numWin * (w * 2 ^ w + bits))).sum)).sum

/-- **GAP 1 -- exact closed form for `countToffoli (coherentResidueVec ...)`.** -/
theorem countToffoli_coherentResidueVec_closed (accBits w bits numWin g N M numP : Nat)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    Resource.countToffoli (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
      = gidney25ResidueToffoli w bits numWin g N M numP P ainvOf := by
  rw [countToffoli_coherentResidueVec]
  unfold gidney25ResidueToffoli
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  exact countToffoli_coherentResidueSeq_closed w bits (P j) numWin g N M
    ((numP - j) * residueWidth w bits numWin)
    ((numP - j) * residueWidth w bits numWin + M) (ainvOf j)

/-- **The carried obligation is DISCHARGED** at the proven closed form -- `cRes` is now a theorem, not
    a free assumption. -/
theorem gidney25ResidueToffoli_discharges (accBits w bits numWin g N M numP : Nat) (P : Nat -> Nat)
    (ainvOf : Nat -> Nat -> Nat) :
    gidney25ResidueToffoliObligation accBits w bits numWin g N M numP P ainvOf
      (gidney25ResidueToffoli w bits numWin g N M numP P ainvOf) :=
  countToffoli_coherentResidueVec_closed accBits w bits numWin g N M numP P ainvOf

/-- **GAP 1 -- the Toffoli axis as a fully-closed form (no `cRes` hypothesis).** -/
theorem gidney25_coherentOracle_toffoli_closed
    (M rBase accBits w bits numWin g N numP nx ny d t : Nat) (haccBits : 1 <= accBits)
    (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    Resource.countToffoli
        (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
      = 4 * M * (nx + ny)
        + gidney25NumSteps P numP N bits t * (10 * (accBits + 1) + 2)
        + gidney25ResidueToffoli w bits numWin g N M numP P ainvOf := by
  rw [countToffoli_gidney25CoherentOracle_decomp M rBase accBits w bits numWin g N numP nx ny d t
        haccBits P ainvOf, countToffoli_coherentResidueVec_closed]

/-- **GAP 1 -- the CLAIM-2 ledger with `cRes` DISCHARGED** (no carried multiply-fold hypothesis): the
    T and Toffoli axes are the proven closed form `gidney25ResidueToffoli`.  Obtained by instantiating
    the parametric ledger at the discharged obligation. -/
theorem gidney25_coherentOracle_claim2_ledger_closed
    (dim M rBase accBits w bits numWin g N numP nx ny d t e sIn : Nat)
    (P : Nat -> Nat) (ainvssOf : Nat -> Nat -> Nat -> Nat) (ainvOf : Nat -> Nat -> Nat)
    (hlayout : gidney25Dim accBits w bits numWin numP + (nx + ny) <= rBase)
    (hdisj : gidney25Dim accBits w bits numWin numP + M < rBase)
    (hMle : nx + ny <= M) (hM : 1 <= M) (hwrap : combinedExp nx d e < 2 ^ M)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 <= accBits)
    (h2t : 2 ^ t <= N) (he : e < 2 ^ (nx + ny))
    (hP : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvOf j k < P j /\ (Mconst g N k % P j) * ainvOf j k % (P j) = 1)
    (hPf : forall j, j < numP -> 1 < P j /\ 2 * P j <= 2 ^ bits /\
      forall k, k < M -> ainvssOf (combinedExp nx d e) j k < P j /\
        residueConst g N (P j) (combinedExp nx d e) k * ainvssOf (combinedExp nx d e) j k % (P j) = 1)
    (hwt : Gate.WellTyped dim
      (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)) :
    (Gate.applyNat
        (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e sIn)
      = Gate.applyNat
          (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e sIn))
    /\ (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
        = { t := 7 * Resource.countToffoli
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            s := 0,
            h := 2 * Resource.countToffoli
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            x := Resource.countX
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            idc := Resource.countI
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            cnot := 6 * Resource.countToffoli
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countCNOT
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            oneQ := 9 * Resource.countToffoli
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countX
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countI
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            gates := 15 * Resource.countToffoli
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countX
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countI
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
                  + Resource.countCNOT
                  (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf),
            meas := 0,
            ambientWidth := dim })
    /\ BaseComWellTyped
        (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
    /\ comSupportWidth
        (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P ainvOf) <= dim
    /\ (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P
          ainvOf)).ambientWidth = dim
    /\ (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P
          ainvOf)).meas = 0
    /\ (comRVec (gidney25CoherentOracleCom dim M rBase accBits w bits numWin g N numP nx ny d t P
          ainvOf)).t
        = 7 * (4 * M * (nx + ny)
                + gidney25NumSteps P numP N bits t * (10 * (accBits + 1) + 2)
                + gidney25ResidueToffoli w bits numWin g N M numP P ainvOf)
    /\ Resource.countToffoli
        (gidney25CoherentOracle M rBase accBits w bits numWin g N numP nx ny d t P ainvOf)
        = 4 * M * (nx + ny)
          + gidney25NumSteps P numP N bits t * (10 * (accBits + 1) + 2)
          + gidney25ResidueToffoli w bits numWin g N M numP P ainvOf :=
  gidney25_coherentOracle_claim2_ledger dim M rBase accBits w bits numWin g N numP nx ny d t e sIn
    P ainvssOf ainvOf hlayout hdisj hMle hM hwrap hnumP hw hbits haccBits h2t he hP hPf hwt
    (gidney25ResidueToffoli w bits numWin g N M numP P ainvOf)
    (gidney25ResidueToffoli_discharges accBits w bits numWin g N M numP P ainvOf)

/-! ## Section 7c. GAP 2 -- HONEST STOP (weld to the full Claim-1 success capstone).

  GOAL: upgrade the SUCCESS conjunct (A) from the seed-bridge VALUE equality to the certified Claim-1
  capstone `ge2021_ekeraHastad_expectedShots_endToEnd` (EHWeldedExpectedShotsEndToEnd.lean:53), so the
  ledger states "the object that factors RSA-2048 has this resource vector".

  VERDICT: this is a GENUINE RE-DERIVATION, NOT a bounded congruence -- so it is an honest STOP, and the
  seed-bridge value equality (conjunct A) is retained as the task-approved minimum.  Three precise
  blocking sub-goals, each real new content:

    (SG1) ORACLE-PARAMETRIC CIRCUIT.  The capstone rides `ehPeriodFindingCircuitBR` (EHPeriodFinding.lean
          :75), which SYNTACTICALLY hard-wires `selectTruncEHModexpOf` (it is not a free Gate argument).
          Swapping in `ehCoherentModexpOracle2` requires a new circuit def (an oracle-parametric variant),
          then re-stating the whole welded family -- `ehWeldedGoodPairProbPlus`, `weldedSepGoodMass`,
          `weldedMarginalPlus`, `WeldedDirectPlusMaskingA2PerOutcome` -- on that new object.

    (SG2) MARGINAL CONGRUENCE.  The seed bridge gives `Gate.applyNat g_eff seed = Gate.applyNat g_SEL seed`
          only for the single-basis seed inputs `selectTruncSeedInput ... e s`.  The capstone consumes the
          Born MARGINAL of the circuit on the uniform superposition `sum_{x,y,s} amp . f_to_vec (... seed)`.
          The missing lemma is `uc_eval (toUCom g_eff) * psi = uc_eval (toUCom g_SEL) * psi` FROM
          applyNat-agreement on every basis vector of `psi` (a linearity argument over `f_to_vec`), which
          then propagates through the fixed `bitrev;bitrev;IQFT` tail to equal two-register marginals.
          This needs the seed-bridge side conditions (`hwrap`, `hP`, `hPf`) for ALL `e < 2^(nx+ny)` in the
          superposition support -- a forall-e strengthening of the current single-e hypotheses.

    (SG3) A2 TRANSPORT.  `WeldedDirectPlusMaskingA2PerOutcome` (EHWeldedPerOutcomeA2.lean:98) is stated
          about the SELECT circuit's `weldedMarginalPlus`.  GIVEN (SG2) the two marginals are equal, so A2
          transports for free (same marginal) -- but only after (SG1)+(SG2) put both circuits' marginals
          in scope and prove them equal.

  Difficulty: ~350-700 lines of genuine new proof (mostly SG1 re-statement surface + SG2 linearity).  The
  seed-bridge VALUE weld already achieved in conjunct (A) IS the honest minimum: it certifies the counted
  object behaves as the exponential SELECT on the seed; the full success weld is the named further step
  above. -/

/-! ## Section 8. Non-vacuity witnesses (computed on the CLOSED FORM, not the noncomputable object). -/

/-- Witness: the closed Toffoli form at concrete params `M=1, nx=ny=1, accBits=1, L=2, cRes=5` is `57`. -/
example : 4 * 1 * (1 + 1) + 2 * (10 * (1 + 1) + 2) + 5 = 57 := by norm_num

/-- Witness: the closed T form (7 * Toffoli) at the same params is `399`. -/
example : 7 * (4 * 1 * (1 + 1) + 2 * (10 * (1 + 1) + 2) + 5) = 399 := by norm_num

/-- Witness: the `combineExp` closed form at `nx=ny=1, M=1` is `4`. -/
example : (1 + 1) * (2 * 1) = 4 := by norm_num

/-- Witness: the `loop4Routed` closed form at `L=2, accBits=1` is `44`. -/
example : 2 * (10 * (1 + 1) + 2) = 44 := by norm_num

/-- Witness: the carried obligation is jointly satisfiable (inhabited at the true count). -/
example (accBits w bits numWin g N M numP : Nat) (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    gidney25ResidueToffoliObligation accBits w bits numWin g N M numP P ainvOf
      (Resource.countToffoli (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)) :=
  gidney25ResidueToffoliObligation_inhabited accBits w bits numWin g N M numP P ainvOf

/-- Witness (GAP 1 closed form): at one prime, one exponent bit the residue-stage Toffoli count
    collapses to a single QROM-load term plus the data-independent Toffoli structure. -/
example (w bits numWin g N : Nat) (P : Nat -> Nat) (ainvOf : Nat -> Nat -> Nat) :
    gidney25ResidueToffoli w bits numWin g N 1 1 P ainvOf
      = Resource.countCNOT (windowedModNMulInPlace w bits (Mconst g N 0 % P 0) (ainvOf 0 0) (P 0) numWin)
        + 48 * numWin * (w * 2 ^ w + bits) := by
  simp [gidney25ResidueToffoli, List.range_one]

/-- Witness: the data-independent Toffoli-structure constant `48*numWin*(w*2^w+bits)` at
    `numWin=1, w=1, bits=1` is `144`. -/
example : 48 * 1 * (1 * 2 ^ 1 + 1) = 144 := by norm_num

/-! ## Section 9. `#verify_clean` gates. -/

#verify_clean countToffoli_sqir_conditionalAddConstGate
#verify_clean countToffoli_combineExp
#verify_clean countToffoli_gatherExp
#verify_clean countCNOT_gatherExp
#verify_clean countToffoli_uncombineExp
#verify_clean countToffoli_loop4Routed
#verify_clean comRVec_gidney25CoherentOracleCom
#verify_clean countToffoli_gidney25CoherentOracle_decomp
#verify_clean depth_gidney25CoherentOracle_split
#verify_clean baseComWellTyped_gidney25CoherentOracleCom
#verify_clean gidney25_coherentOracle_claim2_ledger
-- GAP 1 discharge:
#verify_clean countToffoli_controlGate
#verify_clean countToffoli_shiftGate
#verify_clean countToffoli_windowedModNMulInPlace
#verify_clean countToffoli_coherentMulStep
#verify_clean countToffoli_coherentResidueSeq_closed
#verify_clean countToffoli_coherentResidueVec
#verify_clean countToffoli_coherentResidueVec_closed
#verify_clean gidney25ResidueToffoli_discharges
#verify_clean gidney25_coherentOracle_toffoli_closed
#verify_clean gidney25_coherentOracle_claim2_ledger_closed

end FormalRV.Audit.Gidney2025.ResourceVector
