/-
  FormalRV.QEC.Semantics.BatchRank
  ────────────────────────────────
  **★★★ THE HONEST OPERATOR COLUMN: `dim⟨L⟩`, NOT `|L|`.**

  ## ⚠ THE UNIT WAS WRONG

  `Resource.stmtPPMs` scores a batch as `ts.length`.  That is not the paper's quantity.  Cain–Xu
  define high-rate surgery by `dim ker H_X'ᵀ = t > 1`, and the merging requirement
  `⟨L⟩ = f_X'ᵀ ker(H_X'ᵀ)` (`main.tex:435`) makes the constraint on a target list
  **`dim⟨L⟩ ≤ t`** — a DIMENSION of the group generated, never a length.  `L` is written as a SET
  throughout (`main.tex:414`, `:542`); duplicates are not expressible in the paper's own notation,
  which is why it never had to forbid them.

  Consequences, both measured:

  * Five copies of one operator have `dim⟨L⟩ = 1`.  They are a LOW-rate (`t = 1`) gadget, and the
    honest count is **1**, not 5.
  * Three pairwise-distinct, pairwise-commuting operators can still be dependent —
    `P₃ = P₁·P₂` gives `dim⟨L⟩ = 2` at `|L| = 3`.  So de-duplication is also the wrong fix.

  ## ★★★ WHY THIS IS A COLUMN AND NOT A SIDE CONDITION

  `BatchSurgery.columns_cannot_tell_real_from_fake` proves `progPPMs` and `progCycles` are IDENTICAL
  for `[a,b]` and `[a,a]`.  So **no hypothesis on `ts` can ever be load-bearing** for a conclusion
  phrased in those columns — adding `(h : batchWellFormed ts)` to the speedup theorem would be a
  decoration that changes nothing.  The CONCLUSION has to change.  `batchRank` is that changed
  conclusion: it reports 1 for the duplicate batch with no hypothesis anyone can forget.

  ## ⚠ WHAT THIS IS NOT

  Rank independence and logical disjointness are INDEPENDENT conditions — neither implies the other
  — and a real gadget needs both, plus Cain–Xu's three fault-tolerance obligations, which the paper
  instantiates only at `t = 1`.  §5 exhibits the independence rather than asserting it.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QEC.Kernel.LPauli
import FormalRV.QEC.GF2Rank
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Semantics.BR

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.LPauli
open FormalRV.Framework.LDPC

/-! ## §1. ★★ THE SYMPLECTIC ENCODING OF A GROUND TARGET. -/

/-- The site a factor acts on: a `(patch, logical)` pair. -/
def siteOf (f : GFactor) : Nat × Nat := (f.patch, f.logical)

/-- Every site any target in the batch mentions, once. -/
def sitesOf (gs : List GTarget) : List (Nat × Nat) :=
  (gs.flatMap (fun t => t.map siteOf)).eraseDups

/-- `X`-component of a Pauli kind. -/
def xbitK : PKind → Bool
  | .x => true
  | .y => true
  | .z => false

/-- `Z`-component of a Pauli kind. -/
def zbitK : PKind → Bool
  | .x => false
  | .y => true
  | .z => true

/-- **★★ THE SYMPLECTIC ROW** of a ground target over a site basis: the `X` bits followed by the `Z`
bits.  A `Y` factor sets both, so the encoding is faithful on all three kinds — which matters,
because `LFactor.kind` admits `.y` and a CSS-only encoding would silently check nothing there. -/
def encodeTarget (sites : List (Nat × Nat)) (t : GTarget) : BoolVec :=
  sites.map (fun s => t.any (fun f => decide (siteOf f = s) && xbitK f.kind))
    ++ sites.map (fun s => t.any (fun f => decide (siteOf f = s) && zbitK f.kind))

/-- **★★★ `dim⟨L⟩` — THE PAPER'S `t`, COMPUTED.**  The GF(2) rank of the batch's symplectic rows.
Env-relative, because `LFactor.patch`/`.logical` are `IdxExpr`: two syntactically different
expressions can name the same site, and `LPauli.syntax_differs_semantics_agrees` records exactly
that.  A syntactic check here would be unsound, not merely weak. -/
def batchRank (env : String → Nat) (ts : List LTarget) : Nat :=
  rank ((ts.map (groundTarget env)).map
          (encodeTarget (sitesOf (ts.map (groundTarget env)))))

/-! ## §2. ★★★ THE MEASURED HOLE, CLOSED BY ARITHMETIC. -/

def env0 : String → Nat := fun _ => 0

/-- One logical operator spanning two patches. -/
def oneOp : LTarget := [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]
/-- A second, on disjoint sites. -/
def twoOp : LTarget := [⟨.lit 2, .lit 0, PKind.z⟩, ⟨.lit 3, .lit 0, PKind.z⟩]

/-- **★★★ THE DUPLICATE BATCH IS ONE OPERATOR.**  `BatchSurgery`'s measured hole — five copies
scoring `progPPMs = 5` — reports `1` in the honest unit.  No hypothesis, no gate: the number is
simply right, so the fake speedup is not expressible rather than merely refused. -/
theorem duplicate_batch_has_rank_one :
    batchRank env0 [oneOp, oneOp, oneOp, oneOp, oneOp] = 1 := by rfl

/-- ...while a genuinely independent pair has rank two, so the column is not collapsing
everything. -/
theorem disjoint_pair_has_rank_two : batchRank env0 [oneOp, twoOp] = 2 := by rfl

/-- **★★ IDENTITY TARGETS CONTRIBUTE NOTHING** — an empty target encodes to the zero row, so a batch
of them has rank `0`.  This closes the second route to a fake speedup that every disjointness
predicate admits (`logicallyDisjoint [] x = true` for all `x`). -/
theorem identity_batch_has_rank_zero : batchRank env0 [[], [], []] = 0 := by rfl

/-- **★★★ AND DE-DUPLICATION WOULD NOT HAVE BEEN ENOUGH.**  Three pairwise-DISTINCT operators with
`P₃ = P₁·P₂`: `|L| = 3` but `dim⟨L⟩ = 2`.  A `Nodup` check accepts this batch; the rank does not. -/
theorem distinct_but_dependent :
    batchRank env0 [[⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩],
                    [⟨.lit 1, .lit 0, PKind.z⟩, ⟨.lit 2, .lit 0, PKind.z⟩],
                    [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 2, .lit 0, PKind.z⟩]] = 2 := by rfl

/-! ## §3. ★★ THE COLUMN IS SOUND AS AN UPPER BOUND. -/

private def redStep (acc : BoolMat) (row : BoolVec) : BoolMat :=
  if (reduceVec acc row).any id then acc ++ [reduceVec acc row] else acc

private theorem redStep_len (acc : BoolMat) (row : BoolVec) :
    (redStep acc row).length ≤ acc.length + 1 := by
  show (if (reduceVec acc row).any id then acc ++ [reduceVec acc row] else acc).length
      ≤ acc.length + 1
  split <;> simp

private theorem foldl_redStep_len : ∀ (mat : BoolMat) (acc : BoolMat),
    (mat.foldl redStep acc).length ≤ acc.length + mat.length
  | [],      acc => by simp
  | r :: rs, acc => by
      have ih := foldl_redStep_len rs (redStep acc r)
      have h1 := redStep_len acc r
      show (rs.foldl redStep (redStep acc r)).length ≤ acc.length + (r :: rs).length
      simp only [List.length_cons]
      omega

/-- The GF(2) rank never exceeds the row count — `rowReduce` keeps at most one pivot per row. -/
theorem rank_le_rows (mat : BoolMat) : rank mat ≤ mat.length := by
  show (mat.foldl redStep []).length ≤ mat.length
  have h := foldl_redStep_len mat []
  simpa using h

/-- **★★ THE RANK NEVER EXCEEDS THE BATCH WIDTH** — so replacing `ts.length` by `batchRank` can only
lower the reported operator count, never inflate it.  ∀ env, ∀ batch: the substitution is safe in
the conservative direction. -/
theorem batchRank_le_length (env : String → Nat) (ts : List LTarget) :
    batchRank env ts ≤ ts.length := by
  have h := rank_le_rows ((ts.map (groundTarget env)).map
    (encodeTarget (sitesOf (ts.map (groundTarget env)))))
  simp only [List.length_map] at h
  exact h

/-! ## §4. ★★ THE SYMBOLIC TRAP, EXHIBITED.

`batchRank` is env-relative on purpose.  A syntactic predicate on `IdxExpr` would call these two
targets distinct; they are the same operator. -/

def envJ0 : String → Nat := fun s => if s = "j" then 0 else 0
def envJ7 : String → Nat := fun s => if s = "j" then 7 else 0

def tj : LTarget := [⟨.var "j", .lit 0, PKind.z⟩]
def t0 : LTarget := [⟨.lit 0, .lit 0, PKind.z⟩]

/-- **★★★ THE SAME BATCH IS RANK 1 OR RANK 2 DEPENDING ON THE ENVIRONMENT.**  At `j = 0` the two
targets ARE the same operator; at `j = 7` they are independent.  Any check stated on the syntax, or
at one fixed `env`, is unsound for exactly the parametric batches a compiler emits inside a
`forRange`. -/
theorem symbolic_aliasing_is_real :
    batchRank envJ0 [tj, t0] = 1 ∧ batchRank envJ7 [tj, t0] = 2 := by
  refine ⟨by rfl, by rfl⟩

/-! ## §5. ★★ RANK AND DISJOINTNESS ARE INDEPENDENT — BOTH ARE NEEDED. -/

/-- Ground-level disjointness: no shared site. -/
def gDisjoint (a b : GTarget) : Bool := a.all (fun f => b.all (fun g => ! sameSite f g))

/-- Pairwise, comparing only distinct positions (the `r :: rs` shape — `ts.all (fun a => ts.all …)`
would compare every target with itself and be false for every nonempty batch). -/
def batchDisjointAt (env : String → Nat) : List LTarget → Bool
  | []      => true
  | t :: ts => ts.all (fun u => gDisjoint (groundTarget env t) (groundTarget env u))
                 && batchDisjointAt env ts

/-- **★★★ RANK-INDEPENDENT BUT NOT DISJOINT.**  `X̄₀`, `X̄₁`, `X̄₀X̄₂` share site 0, yet the three are
GF(2)-independent.  So a rank check alone admits batches no union-of-disjoint-ancilla-systems gadget
can serve. -/
theorem rank_does_not_imply_disjoint :
    batchRank env0 [[⟨.lit 0, .lit 0, PKind.x⟩],
                    [⟨.lit 1, .lit 0, PKind.x⟩],
                    [⟨.lit 0, .lit 0, PKind.x⟩, ⟨.lit 2, .lit 0, PKind.x⟩]] = 3
    ∧ batchDisjointAt env0 [[⟨.lit 0, .lit 0, PKind.x⟩],
                            [⟨.lit 1, .lit 0, PKind.x⟩],
                            [⟨.lit 0, .lit 0, PKind.x⟩, ⟨.lit 2, .lit 0, PKind.x⟩]] = false := by
  refine ⟨by rfl, by rfl⟩

/-- **★★★ AND DISJOINT BUT RANK-DEFICIENT IS IMPOSSIBLE ONLY IF TARGETS ARE NON-IDENTITY** — empty
targets are pairwise disjoint and contribute nothing, so disjointness alone admits a rank-0 batch.
Both conjuncts, plus non-degeneracy, are required. -/
theorem disjoint_does_not_imply_rank :
    batchDisjointAt env0 [[], []] = true ∧ batchRank env0 [[], []] = 0 := by
  refine ⟨by rfl, by rfl⟩

/-- **★★ THE POSITIVE CONTROL** — a genuinely good batch passes both. -/
theorem good_batch_passes_both :
    batchRank env0 [oneOp, twoOp] = 2 ∧ batchDisjointAt env0 [oneOp, twoOp] = true := by
  refine ⟨by rfl, by rfl⟩

/-! ## §6. THE GATE. -/

#verify_clean duplicate_batch_has_rank_one
#verify_clean disjoint_pair_has_rank_two
#verify_clean identity_batch_has_rank_zero
#verify_clean distinct_but_dependent
#verify_clean rank_le_rows
#verify_clean batchRank_le_length
#verify_clean symbolic_aliasing_is_real
#verify_clean rank_does_not_imply_disjoint
#verify_clean disjoint_does_not_imply_rank
#verify_clean good_batch_passes_both

end FormalRV.QEC.Semantics.BR
