import FormalRV.QEC.Kernel.LPauli
import FormalRV.QEC.GF2Rank
-- §7's program column sums with `Resource.sumOver` — the same loop arm every other counted
--   column uses, so `ppmrank` and `ppms` cannot disagree about what a loop is.  No cycle:
--   `Kernel.Resource` imports only `Kernel.Syntax` and `ProofGate`.
import FormalRV.QEC.Kernel.Resource
import FormalRV.Verifier.ProofGate

/-!
# Batch rank: the operator count of a surgery batch

This module counts a batch of logical targets by `batchRank`, the GF(2) rank of their symplectic
encodings, which is the dimension of the group they generate rather than the list length, matching
Cain–Xu's constraint `dim⟨L⟩ ≤ t`. Five copies of one operator have rank 1, identity targets rank 0,
and three distinct but dependent operators rank 2 (`duplicate_batch_has_rank_one`,
`identity_batch_has_rank_zero`, `distinct_but_dependent`), and the rank never exceeds the length
(`batchRank_le_length`). Rank independence and logical disjointness are independent conditions
(`rank_does_not_imply_disjoint`, `disjoint_does_not_imply_rank`), and symbolic targets can alias
once grounded (`symbolic_aliasing_is_real`). The program column `progPPMRank` sits beside
`Resource.progPPMs`, is bounded by it (`progPPMRank_le_progPPMs`) and counts a duplicated batch once
(`duplicate_batch_is_caught_by_the_honest_column`).

The constraint comes from Cain–Xu (arXiv:2603.28627): high-rate surgery has `dim ker H_X'ᵀ = t > 1`,
and the merging requirement `⟨L⟩ = f_X'ᵀ ker(H_X'ᵀ)` bounds the dimension of the group the targets
generate, not their number; the paper writes `L` as a set. `Resource.stmtPPMs` counts a batch as
its length, and de-duplication would not fix that, since distinct operators can be dependent.

The rank is a separate column rather than a hypothesis on the targets because the length-based
columns cannot see the difference: `columns_cannot_tell_real_from_fake` (`BatchSurgery`) shows that
`progPPMs` and `progCycles` agree on the batches `[a, b]` and `[a, a]`, so no hypothesis on the
batch can matter to a conclusion stated in them. Neither column says the batch is physical: a real
gadget needs rank independence and disjointness together, plus Cain–Xu's fault-tolerance
obligations, which the paper instantiates only at `t = 1` and which this module does not address.
-/

namespace FormalRV.QEC.Semantics.BR

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.LPauli
open FormalRV.Framework.LDPC

/-! ## §1. The symplectic encoding of a ground target. -/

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

/-- **The symplectic row** of a ground target over a site basis: the `X` bits followed by the `Z`
bits.  A `Y` factor sets both, so the encoding is faithful on all three kinds — which matters,
because `LFactor.kind` admits `.y` and a CSS-only encoding would silently check nothing there. -/
def encodeTarget (sites : List (Nat × Nat)) (t : GTarget) : BoolVec :=
  sites.map (fun s => t.any (fun f => decide (siteOf f = s) && xbitK f.kind))
    ++ sites.map (fun s => t.any (fun f => decide (siteOf f = s) && zbitK f.kind))

/-- **`dim⟨L⟩` — the paper's `t`, computed.**  The GF(2) rank of the batch's symplectic rows.
Env-relative, because `LFactor.patch`/`.logical` are `IdxExpr`: two syntactically different
expressions can name the same site, and `LPauli.syntax_differs_semantics_agrees` records exactly
that.  A syntactic check here would be unsound, not merely weak. -/
def batchRank (env : String → Nat) (ts : List LTarget) : Nat :=
  rank ((ts.map (groundTarget env)).map
          (encodeTarget (sitesOf (ts.map (groundTarget env)))))

/-! ## §2. The measured hole, closed by arithmetic. -/

def env0 : String → Nat := fun _ => 0

/-- One logical operator spanning two patches. -/
def oneOp : LTarget := [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩]
/-- A second, on disjoint sites. -/
def twoOp : LTarget := [⟨.lit 2, .lit 0, PKind.z⟩, ⟨.lit 3, .lit 0, PKind.z⟩]

/-- **The duplicate batch is one operator.**  `BatchSurgery`'s measured hole — five copies
scoring `progPPMs = 5` — reports `1` in the honest unit.  No hypothesis, no gate: the number is
simply right, so the fake speedup is not expressible rather than merely refused. -/
theorem duplicate_batch_has_rank_one :
    batchRank env0 [oneOp, oneOp, oneOp, oneOp, oneOp] = 1 := by rfl

/-- ...while a genuinely independent pair has rank two, so the column is not collapsing
everything. -/
theorem disjoint_pair_has_rank_two : batchRank env0 [oneOp, twoOp] = 2 := by rfl

/-- **Identity targets contribute nothing** — an empty target encodes to the zero row, so a batch
of them has rank `0`.  This closes the second route to a fake speedup that every disjointness
predicate admits (`logicallyDisjoint [] x = true` for all `x`). -/
theorem identity_batch_has_rank_zero : batchRank env0 [[], [], []] = 0 := by rfl

/-- **And de-duplication would not have been enough.**  Three pairwise-distinct operators with
`P₃ = P₁·P₂`: `|L| = 3` but `dim⟨L⟩ = 2`.  A `Nodup` check accepts this batch; the rank does not. -/
theorem distinct_but_dependent :
    batchRank env0 [[⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 1, .lit 0, PKind.z⟩],
                    [⟨.lit 1, .lit 0, PKind.z⟩, ⟨.lit 2, .lit 0, PKind.z⟩],
                    [⟨.lit 0, .lit 0, PKind.z⟩, ⟨.lit 2, .lit 0, PKind.z⟩]] = 2 := by rfl

/-! ## §3. The column is sound as an upper bound. -/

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

/-- **The rank never exceeds the batch width** — so replacing `ts.length` by `batchRank` can only
lower the reported operator count, never inflate it.  ∀ env, ∀ batch: the substitution is safe in
the conservative direction. -/
theorem batchRank_le_length (env : String → Nat) (ts : List LTarget) :
    batchRank env ts ≤ ts.length := by
  have h := rank_le_rows ((ts.map (groundTarget env)).map
    (encodeTarget (sitesOf (ts.map (groundTarget env)))))
  simp only [List.length_map] at h
  exact h

/-! ## §4. The symbolic trap, exhibited.

`batchRank` is env-relative on purpose.  A syntactic predicate on `IdxExpr` would call these two
targets distinct; they are the same operator. -/

def envJ0 : String → Nat := fun s => if s = "j" then 0 else 0
def envJ7 : String → Nat := fun s => if s = "j" then 7 else 0

def tj : LTarget := [⟨.var "j", .lit 0, PKind.z⟩]
def t0 : LTarget := [⟨.lit 0, .lit 0, PKind.z⟩]

/-- **The same batch is rank 1 or rank 2 depending on the environment.**  At `j = 0` the two
targets are the same operator; at `j = 7` they are independent.  Any check stated on the syntax, or
at one fixed `env`, is unsound for exactly the parametric batches a compiler emits inside a
`forRange`. -/
theorem symbolic_aliasing_is_real :
    batchRank envJ0 [tj, t0] = 1 ∧ batchRank envJ7 [tj, t0] = 2 := by
  refine ⟨by rfl, by rfl⟩

/-! ## §5. Rank and disjointness are independent — both are needed. -/

/-- Ground-level disjointness: no shared site. -/
def gDisjoint (a b : GTarget) : Bool := a.all (fun f => b.all (fun g => ! sameSite f g))

/-- Pairwise, comparing only distinct positions (the `r :: rs` shape — `ts.all (fun a => ts.all …)`
would compare every target with itself and be false for every nonempty batch). -/
def batchDisjointAt (env : String → Nat) : List LTarget → Bool
  | []      => true
  | t :: ts => ts.all (fun u => gDisjoint (groundTarget env t) (groundTarget env u))
                 && batchDisjointAt env ts

/-- **Rank-independent but not disjoint.**  `X̄₀`, `X̄₁`, `X̄₀X̄₂` share site 0, yet the three are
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

/-- **And disjoint but rank-deficient is impossible only if targets are non-identity** — empty
targets are pairwise disjoint and contribute nothing, so disjointness alone admits a rank-0 batch.
Both conjuncts, plus non-degeneracy, are required. -/
theorem disjoint_does_not_imply_rank :
    batchDisjointAt env0 [[], []] = true ∧ batchRank env0 [[], []] = 0 := by
  refine ⟨by rfl, by rfl⟩

/-- **The positive control** — a genuinely good batch passes both. -/
theorem good_batch_passes_both :
    batchRank env0 [oneOp, twoOp] = 2 ∧ batchDisjointAt env0 [oneOp, twoOp] = true := by
  refine ⟨by rfl, by rfl⟩

/-! ## §7. The program column — `ppmrank`, beside `Resource.progPPMs`.

`Resource.progPPMs` counts what the text declares (`ts.length`); this counts what is independent
(`dim⟨L⟩`).  §2 measured the gap: the duplicate batch declares 3 and is worth 1.

**Both columns ship, and neither alone is enough.**  A single length-backed `ppms` would let a
`.qec` certify a fabricated speedup off its own `resource` line — `mergeBatch [P,P,P]` writes
`ppms: 3` and is worth 1.  `ppmrank` alone would make the declared width unstatable and re-conflate
the two quantities this module's header exists to separate.  With both,
`batchRank_le_length` (§3) is the law between them, and `ppms == ppmrank` in a file's own text is
exactly the rank clause of `BatchWitness.witnessedBatch` — the file states its independence.

`merges` stays **1** per seam and is not touched: a batch is one seam measuring several products.
That difference is the speedup; inflating the seam count would hide it again in a conflated column.
-/

/-- Independent logical Pauli products one statement measures.  Agrees with `Resource.stmtPPMs`
— and so with `Resource.stmtMerges` — on every arm but `mergeBatch`. -/
def stmtPPMRank (env : String → Nat) : QECStmt → Nat
  | .mergeOp _ _ => 1
  | .condMerge _ _ _ => 1
  | .mergeBatch ts => batchRank env ts
  | _ => 0

/-- **Total independent logical products**, summed exactly over the loop's trip values.

The `forRange` arm may not use the `trips × body` shortcut even where `progPPMs` could:
`symbolic_aliasing_is_real` (§4) exhibits a batch of rank 1 at `j = 0` and rank 2 at `j = 7`, so the
body's value at one index is not the loop's. -/
def progPPMRank (env : String → Nat) : QECProg → Nat
  | .skip => 0
  | .stmt s => stmtPPMRank env s
  | .seq a b => progPPMRank env a + progPPMRank env b
  | .forRange v lo hi body =>
      Resource.sumOver (lo.eval env) (hi.eval env - lo.eval env)
        (fun i => progPPMRank (Symbolic.Env.update env v i) body)
  -- An unresolved call costs 0 here and `QECProg.hasCall` is why that is not silent:
  --   resolve against the gadget table first (`QParamQEC.File.resolve`).  See `hasCall`.
  -- The arm is not optional, and its absence is not a compile-time nuisance but the live
  --   defect this column was written next to: `BatchWitness.progWitnessed` omitted it and that
  --   module had not compiled since `.call` landed, with its `.olean` absent while the stale
  --   `.trace`/`.hash` survived — a partial build that looked green.
  | .call _ _ => 0

/-! ### §7a. The columns, on real programs. -/

/-- A third operator, on sites nothing else touches. -/
def threeOp : LTarget := [⟨.lit 4, .lit 0, PKind.z⟩, ⟨.lit 5, .lit 0, PKind.z⟩]

/-- A batch-free program: merge, extract, merge. -/
def serialProg : QECProg :=
  .seq (.stmt (.mergeOp [⟨.lit 0, .lit 0, PKind.z⟩]))
    (.seq (.stmt (.extract (.lit 3))) (.stmt (.mergeOp [⟨.lit 1, .lit 0, PKind.z⟩])))
def batch3 : QECProg := .stmt (.mergeBatch [oneOp, twoOp, threeOp])
def batch3dup : QECProg := .stmt (.mergeBatch [oneOp, oneOp, oneOp])

/-- **The serial property.**  With no batch anywhere, all three columns are the same number — so
adding two columns changes nothing a pre-existing file could observe. -/
theorem serial_ppms_is_merges :
    Resource.progMerges env0 serialProg = 2
    ∧ Resource.progPPMs env0 serialProg = 2
    ∧ progPPMRank env0 serialProg = 2 := ⟨rfl, rfl, rfl⟩

/-- **And the speedup, made checkable.**  One seam, three products.  Before these columns the
number `3` appeared nowhere a `resource` line could name. -/
theorem width3_batch_is_one_seam :
    Resource.progMerges env0 batch3 = 1
    ∧ Resource.progPPMs env0 batch3 = 3
    ∧ progPPMRank env0 batch3 = 3 := ⟨rfl, rfl, rfl⟩

/-- **The fabricated speedup dies on the honest column, and only there.**  Same width, same
claim shape as `width3_batch_is_one_seam` — only the operators changed.  `merges` and `ppms` are
identical to the good batch's; `ppmrank` is `1`.  This is why `ppms` alone would be a column a file
could inflate from its own text. -/
theorem duplicate_batch_is_caught_by_the_honest_column :
    Resource.progMerges env0 batch3dup = 1
    ∧ Resource.progPPMs env0 batch3dup = 3
    ∧ progPPMRank env0 batch3dup = 1 := ⟨rfl, rfl, rfl⟩

/-- The `trips × body` shortcut for this column, with its side condition — the exact analogue of
`Resource.progMerges_forRange_uniform`.  The hypothesis is required and is not a formality here:
`symbolic_aliasing_is_real` (§4) is a body whose rank depends on the loop variable. -/
theorem progPPMRank_forRange_uniform (env : String → Nat) (v : String) (lo hi : IdxExpr)
    (b : QECProg) (c : Nat) (huni : ∀ i, progPPMRank (Symbolic.Env.update env v i) b = c) :
    progPPMRank env (.forRange v lo hi b) = (hi.eval env - lo.eval env) * c :=
  Resource.sumOver_uniform (fun i => progPPMRank (Symbolic.Env.update env v i) b) c huni _ _

/-- **Grounding first is not a style choice — it is what makes the ∀-env pin elaborate.**

`batchRank env0 [oneOp, twoOp, threeOp] = 3` closes by `rfl`; the same equation at a free `e` blows
the heartbeat budget at `whnf`.  Measured, and the discriminating variable is both size and
openness: at width **one** the free-`e` form closes by `rfl`, at width **three** it does not, while
the closed-env form closes at both.  With `e` free, every `IdxExpr.eval e [] (.lit k)` stays a
redex that the GF(2) reduction re-enters once per bit of a 12-wide vector.

So the grounding is done once, here, where it is cheap — the factors are all `.lit`, so the result
does not mention `e` at all — and the rank is then computed on a closed term.  This lemma is
about this batch: a batch with a `.var` patch does not ground env-independently, which is the whole
content of `symbolic_aliasing_is_real`. -/
theorem batch3_grounds (e : String → Nat) :
    [oneOp, twoOp, threeOp].map (groundTarget e)
      = [[⟨0, 0, PKind.z⟩, ⟨1, 0, PKind.z⟩], [⟨2, 0, PKind.z⟩, ⟨3, 0, PKind.z⟩],
         [⟨4, 0, PKind.z⟩, ⟨5, 0, PKind.z⟩]] := rfl

/-- **The loop arm reaches the trip count.**  ∀ n — a column blind to the loop would report the
body's `3` at every `n`. -/
theorem loop_of_batches (n : Nat) :
    Resource.progMerges (Symbolic.Env.update env0 "k" n) (.forRange "j" (.lit 0) (.var "k") batch3) = n
    ∧ progPPMRank (Symbolic.Env.update env0 "k" n) (.forRange "j" (.lit 0) (.var "k") batch3) = 3 * n := by
  -- The body's rank is env-independent **here** — every patch in `batch3` is a `.lit`, so no
  --   `IdxExpr.eval` reads the environment.  Discharging it once at a universally quantified `e`
  --   is what keeps the uniformity hypothesis cheap; inlining `(fun _ => rfl)` at the loop's own
  --   environment made the kernel re-run the whole GF(2) reduction under a non-closed `Symbolic.Env.update` chain
  --   and blew the heartbeat budget.
  --   Env-independence is a property of this batch, not of the column: `symbolic_aliasing_is_real`
  --   is a batch whose rank is 1 at `j = 0` and 2 at `j = 7`.
  have hb : ∀ (e : String → Nat), progPPMRank e batch3 = 3 := by
    intro e
    show rank (([oneOp, twoOp, threeOp].map (groundTarget e)).map
            (encodeTarget (sitesOf ([oneOp, twoOp, threeOp].map (groundTarget e))))) = 3
    rw [batch3_grounds e]
    rfl
  have h1 := Resource.progMerges_forRange_uniform (Symbolic.Env.update env0 "k" n) "j" (.lit 0) (.var "k")
               batch3 1 (fun _ => rfl)
  have h2 := progPPMRank_forRange_uniform (Symbolic.Env.update env0 "k" n) "j" (.lit 0) (.var "k")
               batch3 3 (fun i => hb _)
  have hk : (IdxExpr.var "k").eval (Symbolic.Env.update env0 "k" n) = n := rfl
  have hl : (IdxExpr.lit 0).eval (Symbolic.Env.update env0 "k" n) = 0 := rfl
  rw [hk, hl] at h1 h2
  omega

/-- **The law between the two columns**, per statement: the honest count can never exceed the
declared one, so substituting it is safe in the conservative direction. -/
theorem stmtPPMRank_le_stmtPPMs (env : String → Nat) (s : QECStmt) :
    stmtPPMRank env s ≤ Resource.stmtPPMs s := by
  cases s <;> simp only [stmtPPMRank, Resource.stmtPPMs] <;> try exact Nat.le_refl _
  exact batchRank_le_length _ _

/-- …and at program level, through the loop arm.  `sumOver_le` is what carries it past a
`forRange`, which is exactly where a compiler puts a batch. -/
theorem progPPMRank_le_progPPMs (env : String → Nat) : ∀ (p : QECProg),
    progPPMRank env p ≤ Resource.progPPMs env p
  | .skip => Nat.le_refl 0
  | .stmt s => stmtPPMRank_le_stmtPPMs env s
  | .seq a b => Nat.add_le_add (progPPMRank_le_progPPMs env a) (progPPMRank_le_progPPMs env b)
  | .forRange v _ _ b =>
      Resource.sumOver_le _ _ _ _ (fun i => progPPMRank_le_progPPMs (Symbolic.Env.update env v i) b)
  | .call _ _ => Nat.le_refl 0

/-- **The `.call` arm exists and its zero is guarded.**  `hasCall` is the companion that makes the
omission loud rather than silent. -/
theorem ppmrank_call_arm_is_zero_and_loud :
    progPPMRank env0 (.call "g" []) = 0 ∧ (QECProg.call "g" []).hasCall = true := ⟨rfl, rfl⟩

/-! ## §6. The gate. -/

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
#verify_clean serial_ppms_is_merges
#verify_clean width3_batch_is_one_seam
#verify_clean duplicate_batch_is_caught_by_the_honest_column
#verify_clean loop_of_batches
#verify_clean stmtPPMRank_le_stmtPPMs
#verify_clean progPPMRank_le_progPPMs
#verify_clean ppmrank_call_arm_is_zero_and_loud

end FormalRV.QEC.Semantics.BR
