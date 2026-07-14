/-
  FormalRV.Shor.CFS.CoherentResidueBridge — Milestone 5: weld `loop4Routed` onto the coherent residue
  vector, and reduce the GAP-1 full-wire bridge to `selectTruncEHModexpOf` to ONE named sub-lemma.

  ## Scope

  `ehCoherentModexpOracle = Gate.seq coherentResidueVec (loop4Routed …)` — the polynomial coherent
  `|e⟩`-oracle (M1-M4b) with the SHARED masked-dot tail, IDENTICAL to the tail `selectTruncEHModexpOf`
  collapses to (same `Q = N≫t`, same `resBitIdx` controls, same `truncSteps`).

  ## What is PROVEN (unconditional reduction)

  `ehCoherentModexpOracle_seed_bridge_of_residueStageEq`: the full-wire seed bridge
  `applyNat ehCoherentModexpOracle seed = applyNat selectTruncEHModexpOf seed` FOLLOWS, with NO assumed
  bridge, from a single residue-stage equality `hstage` — via the proven collapse
  `selectTruncEHModexpOf_seed_eq_gidney25` (M1) → `gidney25ApproxModexp` → `residueFold`, and
  `seq`-congruence on the SHARED `loop4Routed` tail.  This isolates ALL remaining GAP-1 content into
  `hstage`.

  ## THE SINGLE NAMED OPEN SUB-LEMMA (honest stop — GAP 1 is REDUCED, not yet closed)

  `CoherentResidueVecEqResidueFoldSeed` (= `hstage`): the FULL-WIRE equality of the two residue stages
  on the seed input — `coherentResidueVec` (reads `|e⟩ = E`) acts identically to the fixed-`E`
  `residueFold` (shifted above the accumulator).  It has THREE parts, each TRUE (but each needs a
  full-state lemma neither circuit currently exposes — only the *decode* is exposed by
  `residueFold_correct`/M4b `coherentResidueVec_correct`):
    (a) **residue bits** — both blocks are `mulInputOf(modexpProd g N M E % P j)` (bit-for-bit, not
        just a value match): needs `coherentResidueVec`'s per-block `blockReady` (M4b exposes only the
        y-register decode) AND `residueFold`'s per-block `ModNMulReady` (not exposed);
    (b) **`|e⟩` register** — both leave `E`: `coherentResidueVec` by M4b returns-clean; `residueFold`
        is fixed-`E`, touches nothing at/above `gidney25Dim` (`residueFold_fixes_above`);
    (c) **scratch + control-ancilla** — both clean: M4b returns-clean + `residueFold`'s in-place clean
        scratch.

  This file does NOT assert `hstage`, does NOT gate a claimed-closed bridge on `False`, and does NOT
  relabel the value-level residue match (which M4b already proves) as the full-wire equality.  Closing
  it requires the two per-block full-state lemmas above.

  No `sorry`/`admit`/`native_decide`/new axioms.  New file; no existing decl modified.
-/
import FormalRV.Shor.CFS.CoherentResidueVecCorrect
import FormalRV.Shor.CFS.EHEfficientModexpOracle

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic

/-- **The welded coherent modexp oracle**: the coherent `|e⟩`-windowed residue vector, then the SHARED
    `loop4Routed` masked-dot tail (identical to the tail `selectTruncEHModexpOf` collapses to). -/
def ehCoherentModexpOracle (accBits w bits numWin g N M numP Q : Nat) (P : Nat → Nat)
    (ainvOf : Nat → Nat → Nat) (steps : List (Nat × Nat × Nat)) : Gate :=
  Gate.seq (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
    (loop4Routed accBits Q
      (steps.map (fun t => (resBitIdx accBits w bits numWin t.1 t.2.1, t.2.2))))

/-- **THE SINGLE NAMED OPEN SUB-LEMMA (GAP 1's remaining content).**  The residue-stage FULL-WIRE
    equality on the seed input: the coherent `|e⟩`-reading `coherentResidueVec` acts identically (on
    EVERY wire) to the fixed-`E` `residueFold` (shifted above the accumulator), at `E = combinedExp nx d e`.
    See the file header for its three parts (residue bits / `|e⟩` / scratch), each true, each needing a
    per-block full-state lemma.  Stated, not asserted. -/
def CoherentResidueVecEqResidueFoldSeed
    (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat) (ainvOf : Nat → Nat → Nat)
    (accBits w bits numWin g N nx ny d M numP : Nat) (e s : Nat) : Prop :=
  Gate.applyNat (coherentResidueVec accBits w bits numWin g N M numP P ainvOf)
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
    = Gate.applyNat (shiftGate (accSpan accBits)
        (residueFold P (ainvssOf (combinedExp nx d e)) numP w bits numWin g N (combinedExp nx d e) M))
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)

/-- **★ THE GAP-1 BRIDGE, REDUCED (unconditionally) TO THE NAMED SUB-LEMMA ★.**  Given the residue-stage
    full-wire equality `hstage` (= `CoherentResidueVecEqResidueFoldSeed`), the welded coherent oracle
    acts IDENTICALLY to the exponential `selectTruncEHModexpOf` on the seed input, over the full `|e⟩`
    domain.  Proof: the proven collapse `selectTruncEHModexpOf_seed_eq_gidney25` (M1) rewrites the RHS
    to `gidney25ApproxModexp = seq (shiftGate accSpan residueFold) (loop4Routed …)`; both oracles then
    share the IDENTICAL `loop4Routed` tail, so `seq`-congruence closes it via `hstage`.  NO assumed
    bridge; the ONLY open input is `hstage`, the single named residue-stage sub-lemma. -/
theorem ehCoherentModexpOracle_seed_bridge_of_residueStageEq
    (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat) (ainvOf : Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (e s : Nat) (he : e < 2 ^ (nx + ny))
    (hstage : CoherentResidueVecEqResidueFoldSeed P ainvssOf ainvOf accBits w bits numWin g N nx ny d
      M numP e s) :
    Gate.applyNat (ehCoherentModexpOracle accBits w bits numWin g N M numP (N / 2 ^ t) P ainvOf
          ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
      = Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) := by
  rw [selectTruncEHModexpOf_seed_eq_gidney25 P ainvssOf numP w bits numWin g N nx ny d M accBits t
        hnumP hw hbits haccBits h2t e s he]
  unfold ehCoherentModexpOracle gidney25ApproxModexp
  simp only [CoherentResidueVecEqResidueFoldSeed] at hstage
  rw [Gate.applyNat_seq, Gate.applyNat_seq, hstage]

#verify_clean ehCoherentModexpOracle
#verify_clean ehCoherentModexpOracle_seed_bridge_of_residueStageEq

end FormalRV.CFS
