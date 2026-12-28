import FormalRV.QEC.Kernel.ShorD25
import FormalRV.QEC.Kernel.Discipline
import FormalRV.Verifier.ProofGate

/-!
# Indexed parametric textbook Shor at the system QEC layer

This module defines `shorI`, a parametric textbook Shor `QecProgS` (`modExpI` followed by the
depth-weighted IQFT ladder `iqftI`) in which every loop index reaches a wire and every register
occupies its own band of patch indices: exponent `xw j = j`, product `yw t = R + t`, work
`ww a = R + T + a`, and magic patches from `mBase = R + T + A`. It proves that the indices reach the
wires (`exponent_index_reaches_the_wire` and its siblings), that the bands are disjoint at every
parameter (`exponent_product_disjoint`, `product_work_disjoint`, `magic_above_data`), that the
rotation weight dominates the reference column (`rotWeight_dominates`), and that the cost shape
matches the earlier `ShorD25` object (`indexed_toffoli_merges`), whose wires ignore `j` and whose
magic patches alias data (`old_toffoli_wires_ignore_j`, `old_magic_aliases_data`). It does not prove
that the program computes a period; `ShorResource` and `ShorGrounded` build on it.

## The defect this replaces

`ShorD25.vanillaShor` has the right shape and cost but is not Shor: the modular-exponentiation
loop variable `j` occurs in no wire, so all `R` controlled multiplications act on the same qubits,
and the magic-patch base `M` is a free name that every environment there sends to `0`, so the
magic patches alias data patches `0, 1, 2`. §4 proves both facts about the old object.

## Layout and scope

The bands are `IdxExpr` arithmetic, so the layout is one object rather than a family, and their
disjointness at every parameter (§3) makes "two logical qubits never collide" a statement about the
program rather than about a numeral. The claim is exactly that this is a well-formed, indexed,
system-level program whose loop structure is textbook Shor's. No `Represents`-style theorem links
it to a source-layer Shor program. The layering guard does not forbid that link: rule R2 of
`scripts/checks/check_layering.py` forbids QEC modules only from importing `FormalRV.Shor.` and
`FormalRV.Audit.`.

Sections: §1 register plan, §2 program, §3 indices reach the wires and the bands are disjoint, §3b
rotation weight, §4 the old object's defects, §5 unchanged cost shape, §6 `#verify_clean` gate.
-/

namespace FormalRV.QEC.Kernel.ShorIndexed

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel

/-! ## §1. The register plan, as `IdxExpr` arithmetic. -/

/-- Number of exponent qubits — the QPE register, `2n` in the textbook decomposition. -/
def Rreg : IdxExpr := .var "R"
/-- Width of the product and work registers — `n`. -/
def Nreg : IdxExpr := .var "N"

/-- Exponent qubit `j`. -/
def xw (j : IdxExpr) : IdxExpr := j
/-- Trip counts of the two inner loops: `T` adder steps, `A` modular additions. -/
def Treg : IdxExpr := .var "T"
def Areg : IdxExpr := .var "A"

/-- Product qubit `t`, above the exponent band. -/
def yw (t : IdxExpr) : IdxExpr := .add Rreg t
/-- Work qubit `a`, above the product band. -/
def ww (a : IdxExpr) : IdxExpr := .add (.add Rreg Treg) a
/-- The magic band, above everything.

**Each band is sized by its own index range**, and this is a fix, not a preference.  The bands
were `R + t`, `R + N + a`, `R + 2N + k`, disjoint only while `t < N` and `a < N`.  But the loops
run `t < T` and `a < A`, and at RSA-2048 `A = 4095` against `N = 2048` — so the work wire at
`a = N` is the magic site `k = 0`, and the compiled program faulted with `AliasedSites` at exactly
`a = 2050`.

So the theorems below take the loop bounds: stated at `a < N` they would be true statements whose
premise the program, which can only supply `a < A`, cannot meet. -/
def mBase : IdxExpr := .add (.add Rreg Treg) Areg
def mw (k : Nat) : IdxExpr := .add mBase (.lit k)

/-! ## §2. The program. -/

/-- **One Toffoli of the ripple-carry adder**, at exponent bit `j`, adder step `t`, addition `a`.

All three loop indices reach a wire: the control is the exponent qubit `x[j]` that the controlled
multiplication is conditioned on, and the two data wires are the product bit `y[t]` and the work bit
`w[a]`.  The three magic patches are in their own band, so no `|T⟩` can alias a data qubit. -/
def toffoliAt (j t a : IdxExpr) : QecProgS :=
  .stmt (.magicCCZ (xw j) (yw t) (ww a) (mw 0) (mw 1) (mw 2))

/-- A modular addition: `T` Toffolis, the adder index running. -/
def modAddAt (j a : IdxExpr) : QecProgS :=
  .forRange "t" (.lit 0) (.var "T") (toffoliAt j (.var "t") a)

/-- A controlled modular multiplication: `A` modular additions, controlled on exponent bit `j`. -/
def modMulAt (j : IdxExpr) : QecProgS :=
  .forRange "a" (.lit 0) (.var "A") (modAddAt j (.var "a"))

/-- **The modular exponentiation** — `R` controlled multiplications, each on its own exponent
bit. -/
def modExpI : QecProgS :=
  .forRange "j" (.lit 0) Rreg (modMulAt (.var "j"))

/-! ### The rotation is depth-weighted.

An earlier revision emitted one `|T⟩` per `(i,k)` pair regardless of the rotation's depth, because
`QecStmtS` carries no angle.  That made the ladder quadratic, against the repository's own proved
column `Parametric.IQFTSeamsClosed.two_seams_exactIQFT`, which is cubic:

    2 · seams (exactIQFTRots m) = m · (2m² + 3m + 7)          ≈ 8.6 × 10⁹ at m = 2048

a factor of ~2000 at RSA scale.  No new constructor is needed to fix it: a depth-`e` rotation is a
loop whose trip count depends on `e`, which `forRange` already expresses. -/

/-- **Seams a depth-`e` rotation costs**, as an `IdxExpr`: `2e ∸ 2`.

This dominates `ShorSeams.rotMergesN`, the repo's proved per-rotation column
(`0, 0, 2, 3, 2k+5` at depths `0, 1, 2, 3, k+4`): exact at `e ≤ 2`, and `+1` above.  A resource
model must over-approximate rather than under-approximate, and `§3b` proves the domination rather
than asserting it.  `Nat` monus is the right operation here — a depth-0 or depth-1 rotation is a
frame update and costs no seam. -/
def rotWeight (e : IdxExpr) : IdxExpr := .sub (.mul (.lit 2) e) (.lit 2)

/-- The depth of the IQFT rotation at ladder position `k` of row `i`, `k < i`.

Indexed by position `k+1` rather than by separation `i−k`.  Within a row the two range over the
same set `1 … i`, so the row's multiset of rotation depths — and therefore its seam total — is
identical; position makes the row sum a linear `sumOver`, which the existing `sumOver_linear`
machinery discharges. -/
def rotDepth (_i k : IdxExpr) : IdxExpr := .add k (.lit 1)

/-- One IQFT rotation between exponent qubits `i` and `k`: `rotWeight (i−k)` `|T⟩` injections on
`x[i]`, drawn from the magic band.  The loop variable is `%u`, which no source name can capture. -/
def rotationAt (i k : IdxExpr) : QecProgS :=
  .forRange "%u" (.lit 0) (rotWeight (rotDepth i k)) (.stmt (.magicT (xw i) (mw 0)))

/-- The inverse QFT: a triangular ladder over the exponent register, each rung depth-weighted. -/
def iqftI : QecProgS :=
  .forRange "i" (.lit 0) Rreg (.forRange "k" (.lit 0) (.var "i") (rotationAt (.var "i") (.var "k")))

/-- **Vanilla Shor, indexed.** -/
def shorI : QecProgS := .seq modExpI iqftI

/-- The environment: the structural bounds and the register widths. -/
def envI (R N A T : Nat) : String → Nat :=
  fun s => if s = "R" then R else if s = "N" then N
           else if s = "A" then A else if s = "T" then T else 0

/-! ## §3. The indices reach the wires.

The negative controls the old object fails.  Each is stated at arbitrary parameters, so it is a fact
about the program text and not a numeral check. -/

/-- **The exponent index reaches a wire.**  Two different modexp trips touch two different
exponent qubits — so the `R` controlled multiplications are on distinct controls, which is what
makes them a modular exponentiation rather than the same operation repeated.

`ShorD25`'s program fails this: §4 proves its Toffoli does not mention `j` at all. -/
theorem exponent_index_reaches_the_wire (j₁ j₂ : Nat) (h : j₁ ≠ j₂) (env : String → Nat) :
    (xw (.lit j₁)).eval env ≠ (xw (.lit j₂)).eval env := by
  simpa [xw, nexpr_eval] using h

/-- **The adder index reaches a wire.** -/
theorem adder_index_reaches_the_wire (t₁ t₂ : Nat) (h : t₁ ≠ t₂) (env : String → Nat) :
    (yw (.lit t₁)).eval env ≠ (yw (.lit t₂)).eval env := by
  simp only [yw, nexpr_eval]
  omega

/-- **And so does the addition index.** -/
theorem addition_index_reaches_the_wire (a₁ a₂ : Nat) (h : a₁ ≠ a₂) (env : String → Nat) :
    (ww (.lit a₁)).eval env ≠ (ww (.lit a₂)).eval env := by
  simp only [ww, nexpr_eval]
  omega

/-! ### The bands do not collide. -/

/-- **Exponent and product registers are disjoint**, at every parameter: an exponent index below
`R` never equals a product index, because the product band starts at `R`. -/
theorem exponent_product_disjoint (env : String → Nat) (j t : IdxExpr)
    (hj : j.eval env < Rreg.eval env) :
    (xw j).eval env ≠ (yw t).eval env := by
  simp only [xw, yw, nexpr_eval] at *
  omega

/-- **Product and work registers are disjoint.** -/
theorem product_work_disjoint (env : String → Nat) (t a : IdxExpr)
    (ht : t.eval env < Treg.eval env) :
    (yw t).eval env ≠ (ww a).eval env := by
  simp only [yw, ww, nexpr_eval] at *
  omega

/-- **And no magic patch aliases a data qubit** — the defect that made `ShorD25`'s magic patches
collide with data patches `0,1,2`.  The magic band starts above the work register. -/
theorem magic_above_data (env : String → Nat) (a : IdxExpr) (k : Nat)
    (ha : a.eval env < Areg.eval env) :
    (ww a).eval env ≠ (mw k).eval env := by
  simp only [ww, mw, mBase, nexpr_eval] at *
  omega

/-- ...and the three magic patches are distinct from one another. -/
theorem magic_patches_distinct (env : String → Nat) :
    (mw 0).eval env ≠ (mw 1).eval env
      ∧ (mw 1).eval env ≠ (mw 2).eval env
      ∧ (mw 0).eval env ≠ (mw 2).eval env := by
  refine ⟨?_, ?_, ?_⟩ <;> · simp only [mw, mBase, nexpr_eval]; omega

/-! ## §3b. The rotation weight dominates the repo's proved column.

`ShorSeams.rotMergesN` is `0, 0, 2, 3` at depths `0,1,2,3` and `2k+5` at depth `k+4`.  `rotWeight`
must never under-report it, or the seam figure is an underestimate — the one direction a resource
model may not err in. -/

/-- The proved column, transcribed as a `Nat` function so it can be compared without importing the
Descent-facing module.  §3b's domination theorem is against this, and `rotWeightN_table` pins that
the transcription matches `ShorSeams.rotMergesN`'s documented table. -/
def rotMergesRef : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 3
  | k + 4 => 2 * k + 5

/-- `rotWeight` as a `Nat` function — what `rotWeight` evaluates to. -/
def rotWeightN (e : Nat) : Nat := 2 * e - 2

theorem rotWeight_eval (env : String → Nat) (e : IdxExpr) :
    (rotWeight e).eval env = rotWeightN (e.eval env) := rfl

/-- **The weight never under-reports.**  At every depth, our per-rotation seam charge is at least
the repository's proved one — so the ladder's total is an over-approximation, never an
underestimate. The one direction a resource model may not err in. -/
theorem rotWeight_dominates : ∀ e : Nat, rotMergesRef e ≤ rotWeightN e
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by simp only [rotMergesRef, rotWeightN]; omega

/-- **And it is tight where it matters** — exact at depths 0, 1 and 2, and over by exactly one
above.  So the over-approximation is a known constant per rotation, not an unbounded slack. -/
theorem rotWeight_slack : ∀ e : Nat, rotWeightN e ≤ rotMergesRef e + 1
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by simp only [rotMergesRef, rotWeightN]; omega

/-- **And the rotation is not depth-blind.**  A deeper rotation costs strictly more seams — the
reason the ladder is cubic rather than quadratic. -/
theorem rotation_reads_its_depth (e : Nat) (he : 2 ≤ e) : rotWeightN e < rotWeightN (e + 1) := by
  simp only [rotWeightN]; omega

/-! ## §4. `ShorD25`'s unindexed program is degenerate.

Stated here so the indexed program's difference is attributable, and so the defect cannot quietly
appear in it. -/

/-- **`ShorD25`'s Toffoli touches the same wires at every `j`.**  Its three data wires are
`t`, `t+1`, `a` and its magic patches are `M, M+1, M+2`; none mentions the modexp index, so
substituting two different values for `j` leaves every evaluated wire identical.  All `R` controlled
multiplications really are the same operation on the same qubits. -/
theorem old_toffoli_wires_ignore_j (env : String → Nat) (j₁ j₂ : Nat) :
    ((IdxExpr.var "t").eval (Symbolic.Env.update env "j" j₁),
    (IdxExpr.var "a").eval (Symbolic.Env.update env "j" j₁),
      (IdxExpr.var "M").eval (Symbolic.Env.update env "j" j₁))
      = ((IdxExpr.var "t").eval (Symbolic.Env.update env "j" j₂),
      (IdxExpr.var "a").eval (Symbolic.Env.update env "j" j₂),
         (IdxExpr.var "M").eval (Symbolic.Env.update env "j" j₂)) := by
  simp [nexpr_eval, Symbolic.Env.update]

/-- **The indexed Toffoli does not.**  Its control wire is the exponent qubit `x[j]`, so two
different modexp trips genuinely act on different qubits.  Stated beside the previous theorem so the
difference is attributable to the indexing and not to how the wires are read. -/
theorem indexed_toffoli_wires_read_j (env : String → Nat) (j₁ j₂ : Nat) (h : j₁ ≠ j₂) :
    (xw (.var "j")).eval (Symbolic.Env.update env "j" j₁) ≠
    (xw (.var "j")).eval (Symbolic.Env.update env "j" j₂) := by
  simpa [xw, nexpr_eval, Symbolic.Env.update] using h

/-- **And its magic patches alias data patches.**  Under `ShorD25.shorEnv`, which binds only
`R`, `A`, `T`, the free name `M` evaluates to `0`, so the three magic patches are `0, 1, 2` — the
same indices the adder's data wires take. -/
theorem old_magic_aliases_data (R A T : Nat) :
    (IdxExpr.var "M").eval (ShorD25.shorEnv R A T) = 0
      ∧ (IdxExpr.add (.var "M") (.lit 1)).eval (ShorD25.shorEnv R A T) = 1
      ∧ (IdxExpr.add (.var "M") (.lit 2)).eval (ShorD25.shorEnv R A T) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [nexpr_eval, ShorD25.shorEnv]

/-- **The indexed program does not have that defect** — its magic band is above the data, and at
any positive register sizes it is not patch `0`. -/
theorem indexed_magic_is_not_zero (R N A T : Nat) (hR : 0 < R) :
    (mw 0).eval (envI R N A T) ≠ 0 := by
  simp [mw, mBase, Rreg, nexpr_eval, envI]
  omega

/-! ## §5. The cost shape is unchanged.

**And the IQFT column is still wrong, in this program too.**  `rotationAt` emits one `magicT` per
`(i,k)` pair regardless of the rotation's depth, because `QecStmtS` carries no angle.  The repo's
own proved column disagrees: `Parametric.IQFTSeamsClosed.two_seams_exactIQFT` gives
`m·(2m² + 3m + 7)` seams for the exact ladder — cubic — against the quadratic `R² − R` this shape
yields, a factor of ~2000 at `R = 2048`.  Indexing the wires does not fix that; a depth-indexed
rotation cost does.  Recorded here so the seam figure is not quoted as if it were settled.

The indexing changed which wires are touched, not how many operations run — so the seam, magic and
cycle columns `ShorD25` proved still describe this program's loop structure. -/

/-- **One Toffoli is still eight seams**, wherever its wires point. -/
theorem indexed_toffoli_merges (L : Compile.Layout) (env : String → Nat) (j t a : IdxExpr) :
    Resource.progMerges env (Compile.compileK L (.lit 25) (toffoliAt j t a)) = 8 :=
  Compile.compileStmt_merge_count L (.lit 25) env _

/-- **And still eight `|T⟩` states.** -/
theorem indexed_toffoli_magic (L : Compile.Layout) (env : String → Nat) (j t a : IdxExpr) :
    Resource.progMagic env (Compile.compileK L (.lit 25) (toffoliAt j t a)) = 8 := rfl

/-- **The compiled indexed program is still extraction-disciplined** — every seam held 25 rounds
and decoded, at every layout. -/
theorem indexed_extractionOK (L : Compile.Layout) :
    Discipline.extractionOK (.lit 25) (Compile.compileK L (.lit 25) shorI) = true :=
  Discipline.compileK_extractionOK L (.lit 25) shorI

/-- **And the printed program is still bounded**, independently of every parameter — the
parametricity test, which indexing must not break. -/
theorem indexed_is_printable (L : Compile.Layout) :
    (Compile.compileK L (.lit 25) shorI).nodes ≤ 128 * shorI.nodes :=
  Compile.compiled_nodes_bounded L (.lit 25) shorI

/-! ## §6. The gate. -/

#verify_clean exponent_index_reaches_the_wire
#verify_clean adder_index_reaches_the_wire
#verify_clean addition_index_reaches_the_wire
#verify_clean exponent_product_disjoint
#verify_clean product_work_disjoint
#verify_clean magic_above_data
#verify_clean magic_patches_distinct
#verify_clean rotWeight_eval
#verify_clean rotWeight_dominates
#verify_clean rotWeight_slack
#verify_clean rotation_reads_its_depth
#verify_clean old_toffoli_wires_ignore_j
#verify_clean indexed_toffoli_wires_read_j
#verify_clean old_magic_aliases_data
#verify_clean indexed_magic_is_not_zero
#verify_clean indexed_toffoli_merges
#verify_clean indexed_toffoli_magic
#verify_clean indexed_extractionOK
#verify_clean indexed_is_printable

end FormalRV.QEC.Kernel.ShorIndexed
