/-
  FormalRV.Shor.CFS.EHEfficientModexpOracle — the surviving SEMANTIC-BRIDGE link between the two
  CFS modexp oracles.

  ## Scope (semantic bridge = GAP 1; NOT the resource-faithful loop1 = GAP 2)

  This file is one step of the SEMANTIC bridge (GAP 1): the goal is a polynomial coherent
  `|e⟩`-controlled oracle that computes `residueFold`'s PSEUDO-residue
  `modexpProd g N M E % p_j` (= `residueFold_correct`'s value; NEVER the naïve `g^E mod p_j` — the
  multipliers `Mconst g N k = g^(2^k) mod N` are reduced mod `N` first, so `modexpProd % p_j` differs
  from `g^E mod p_j`) and CHAINS onto the proven oracle-collapse below.  The chosen construction is the
  DIRECT controlled-modmult of `residueFold`'s own per-bit chain (`controlGate` of
  `windowedModNMulInPlace` by `Mconst g N k % p_j`, per exponent bit), because it matches `residueFold`
  and hence composes with `selectTruncEHModexpOf_seed_eq_gidney25`.

  It is NOT the paper's resource-faithful arithmetic (GAP 2): the paper's efficient loop1 uses the
  discrete-log windowed lookup-add method (`S_{p_j} = Σ_k D_{p,k}·e_k` then `g_{p_j}^{S} mod p_j`),
  which reproduces the paper's ≈6.5×10⁹ Toffoli count.  The direct controlled-modmult path is
  polynomial but will NOT reproduce that count; it establishes semantic correctness only.

  ## RETIRED (deleted, not relabeled)

  An earlier attempt built the paper's dlog windowed LOOKUP-ADD skeleton
  (`copyWinIn`/`ehExpWindowStep`/`ehResidueBlockQ`/`ehResidueFoldQ`/`ehEfficientModexpOracle` + its
  T-count + `EHResidueStageEq`).  That is a DIFFERENT algorithm (the dlog sum `S_{p_j}`), it is OFF the
  direct-modmult bridge path, and it computed nothing usable toward this bridge (its residue-stage
  equality was false at `numP ≥ 1`).  Per the "delete misleading code, don't relabel" rule it has been
  DELETED.  Only the genuine oracle-collapse link below survives.
-/
import FormalRV.Shor.CFS.SelectTruncEHModexp

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo FormalRV.Arithmetic

/-- **★ THE TWO DISJOINT ORACLES, CONNECTED (proven, no open hypothesis) ★.**  On the clean `(x,y)`
    seed input, the EXPONENTIAL coherent SELECT `selectTruncEHModexpOf` acts EXACTLY as the
    fixed-`e` EFFICIENT residue-arithmetic oracle `gidney25ApproxModexp` at the collapsed combined
    exponent `E = combinedExp nx d e` — via the `selectGate` branch collapse
    (`selectGate_applyNat_eq_branch`, full function equality).  This is the missing link between the
    two previously-disjoint oracles: per basis exponent, the coherent SELECT IS the fixed-`e`
    efficient arithmetic.  The remaining step to an EFFICIENT COHERENT oracle is to make the residue
    stage `|e⟩`-windowed (the direct controlled-modmult of `residueFold`'s chain — see the scope note
    and `CoherentResidueWellTyped`). -/
theorem selectTruncEHModexpOf_seed_eq_gidney25
    (P : Nat → Nat) (ainvssOf : Nat → Nat → Nat → Nat)
    (numP w bits numWin g N nx ny d M accBits t : Nat)
    (hnumP : 0 < numP) (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (h2t : 2 ^ t ≤ N) (e s : Nat) (he : e < 2 ^ (nx + ny)) :
    Gate.applyNat (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
      = Gate.applyNat
          (gidney25ApproxModexp P (ainvssOf (combinedExp nx d e)) numP w bits numWin g N
            (combinedExp nx d e) M accBits (N / 2 ^ t)
            ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) := by
  have hQpos : 0 < N / 2 ^ t := Nat.div_pos h2t (Nat.two_pow_pos t)
  have hwt := selectTruncModexpBodyOf_wellTyped P ainvssOf numP w bits numWin g N M accBits t
    hnumP hw hbits haccBits hQpos
  have hbranch : Gate.applyNat
        (selectTruncEHModexpOf P ainvssOf numP w bits numWin g N nx ny d M accBits t)
        (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
      = Gate.applyNat
          (selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e))
          (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s) := by
    unfold selectTruncEHModexpOf
    exact selectGate_applyNat_eq_branch (gidney25Dim accBits w bits numWin numP)
      (gidney25Dim accBits w bits numWin numP + (nx + ny)) (nx + ny)
      (selectModexpDim accBits w bits numWin numP (nx + ny))
      (fun e' => selectTruncModexpBodyOf P ainvssOf numP w bits numWin g N M accBits t (combinedExp nx d e'))
      (fun e' => wellTyped_mono _ (by simp only [selectModexpDim]; omega) (hwt (combinedExp nx d e')))
      (fun e' k => wellTyped_avoids _ _ (Nat.le_add_right _ _) _ (hwt (combinedExp nx d e')))
      (fun e' k => wellTyped_avoids _ _ (by omega) _ (hwt (combinedExp nx d e')))
      (le_refl _) (by simp only [selectModexpDim]; omega)
      (selectTruncSeedInput accBits w bits numWin numP (nx + ny) e s)
      (selectTruncSeedInput_scratch accBits w bits numWin numP (nx + ny) e s) e he
      (selectTruncSeedInput_decode accBits w bits numWin numP (nx + ny) e s he)
  rw [hbranch]
  simp only [selectTruncModexpBodyOf]

#verify_clean selectTruncEHModexpOf_seed_eq_gidney25

end FormalRV.CFS
