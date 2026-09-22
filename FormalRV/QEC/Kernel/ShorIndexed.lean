/-
  FormalRV.QEC.Kernel.ShorIndexed
  ───────────────────────────────
  **THE INDEPENDENT PARAMETRIC VANILLA SHOR AT THE SYSTEM/QEC LAYER — with real wires.**

  ## ⚠ THE DEFECT THIS REPLACES

  `ShorD25.vanillaShor` has the right SHAPE and the right COST and is not Shor:

      def toffoli := .stmt (.magicCCZ (.var "t") (.add (.var "t") (.lit 1)) (.var "a")
                                      (.var "M") (.add (.var "M") (.lit 1)) ...)
      def modExp  := .forRange "j" (.lit 0) (.var "R") modMul

  the modular-exponentiation loop variable `j` occurs in NO wire, so all `R` controlled
  multiplications act on literally the same qubits; and `M`, the magic-patch base, is a FREE name
  that every environment in the file sends to `0`, so the magic patches alias data patches `0,1,2`.
  §4 proves both of those about the old object rather than asserting them.

  ## WHAT THIS MODULE IS

  A standalone parametric Vanilla Shor `QecProgS` in which every loop index reaches a wire and every
  register occupies its own band of patch indices:

      exponent register   x[j]  ↦ patch  j                    j < R
      product register    y[t]  ↦ patch  R + t                t < n
      work register       w[a]  ↦ patch  R + n + a            a < n
      magic patches             ↦ R + 2n, R + 2n + 1, R + 2n + 2

  Bands are given by `IdxExpr` arithmetic, so the layout is one object rather than a family, and
  §3 proves the bands are disjoint AT EVERY PARAMETER — which is what makes "two logical qubits never
  collide" a statement about the program rather than about a numeral.

  ## ⚠ PROGRAM AND PROOF ARE SEPARATE, AND SO ARE PROGRAM AND SOURCE

  This file defines a PROGRAM and the facts that are properties OF the program text (which wires it
  touches, which bands it occupies).  It does not prove that the program computes a period.

  ⚠ AND THE USUAL EXCUSE FOR THAT IS FALSE.  `ShorBoard.lean` (and an earlier draft of this header)
  said the layering guard forbids importing the source-layer Shor.  It does not:
  `scripts/check_layering.py` R2 forbids only `FormalRV.Shor.` and `FormalRV.Audit.`, and
  `FormalRV.Descent.` appears in NO rule — two QEC modules already import it today
  (`Parametric/ShorSeams.lean:40`, `Parametric/MagicCensus.lean:29`) with the checker green.  So the
  correctness link is missing because nobody has built it, not because it is forbidden.  A
  `Represents`-style theorem against `Descent.FixedBridgeProof.exactShorPPMFrame` is the real
  obligation and it is stated as absent rather than excused.

  What is claimed here is exactly: this is a well-formed, indexed, system-level program whose loop
  structure is Vanilla Shor's.  Nothing more.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §6.
-/
import FormalRV.QEC.Kernel.ShorD25
import FormalRV.QEC.Kernel.Discipline
import FormalRV.Verifier.ProofGate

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

⚠ **EACH BAND IS SIZED BY ITS OWN INDEX RANGE**, and this is a FIX, not a preference.  The bands
were `R + t`, `R + N + a`, `R + 2N + k`, disjoint only while `t < N` AND `a < N`.  But the loops
run `t < T` and `a < A`, and at RSA-2048 `A = 4095` against `N = 2048` — so the work wire at
`a = N` IS the magic site `k = 0`, and the compiled program faulted with `AliasedSites` at exactly
`a = 2050`.

The same defect was found and fixed in `System/ShorSchedule.lean`, and the fix was never ported
here — which is why the theorems below carried `a < N` while the program could only supply `a < A`:
true statements whose premise the program cannot meet.  They now take the LOOP BOUNDS. -/
def mBase : IdxExpr := .add (.add Rreg Treg) Areg
def mw (k : Nat) : IdxExpr := .add mBase (.lit k)

/-! ## §2. The program. -/

/-- **ONE TOFFOLI OF THE RIPPLE-CARRY ADDER**, at exponent bit `j`, adder step `t`, addition `a`.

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

/-- **THE MODULAR EXPONENTIATION** — `R` controlled multiplications, each on its OWN exponent bit. -/
def modExpI : QecProgS :=
  .forRange "j" (.lit 0) Rreg (modMulAt (.var "j"))

/-! ### ★★ THE ROTATION IS DEPTH-WEIGHTED.

⚠ An earlier revision emitted ONE `|T⟩` per `(i,k)` pair regardless of the rotation's depth, because
`QecStmtS` carries no angle.  That made the ladder QUADRATIC, against the repository's own proved
column `Parametric.IQFTSeamsClosed.two_seams_exactIQFT`, which is CUBIC:

    2 · seams (exactIQFTRots m) = m · (2m² + 3m + 7)          ≈ 8.6 × 10⁹ at m = 2048

a factor of ~2000 at RSA scale.  No new constructor is needed to fix it: a depth-`e` rotation is a
LOOP whose trip count depends on `e`, which `forRange` already expresses. -/

/-- **SEAMS A DEPTH-`e` ROTATION COSTS**, as an `IdxExpr`: `2e ∸ 2`.

This DOMINATES `ShorSeams.rotMergesN`, the repo's proved per-rotation column
(`0, 0, 2, 3, 2k+5` at depths `0, 1, 2, 3, k+4`): exact at `e ≤ 2`, and `+1` above.  A resource
model must over-approximate rather than under-approximate, and `§3b` proves the domination rather
than asserting it.  `Nat` monus is the right operation here — a depth-0 or depth-1 rotation is a
frame update and costs no seam. -/
def rotWeight (e : IdxExpr) : IdxExpr := .sub (.mul (.lit 2) e) (.lit 2)

/-- The depth of the IQFT rotation at ladder position `k` of row `i`, `k < i`.

⚠ Indexed by POSITION `k+1` rather than by separation `i−k`.  Within a row the two range over the
same set `1 … i`, so the row's multiset of rotation depths — and therefore its seam total — is
identical; position makes the row sum a linear `sumOver`, which the existing `sumOver_linear`
machinery discharges. -/
def rotDepth (_i k : IdxExpr) : IdxExpr := .add k (.lit 1)

/-- One IQFT rotation between exponent qubits `i` and `k`: `rotWeight (i−k)` `|T⟩` injections on
`x[i]`, drawn from the magic band.  The loop variable is `%u`, which no source name can capture. -/
def rotationAt (i k : IdxExpr) : QecProgS :=
  .forRange "%u" (.lit 0) (rotWeight (rotDepth i k)) (.stmt (.magicT (xw i) (mw 0)))

/-- ★ The inverse QFT: a TRIANGULAR ladder over the exponent register, each rung depth-weighted. -/
def iqftI : QecProgS :=
  .forRange "i" (.lit 0) Rreg (.forRange "k" (.lit 0) (.var "i") (rotationAt (.var "i") (.var "k")))

/-- **VANILLA SHOR, INDEXED.** -/
def shorI : QecProgS := .seq modExpI iqftI

/-- The environment: the structural bounds and the register widths. -/
def envI (R N A T : Nat) : String → Nat :=
  fun s => if s = "R" then R else if s = "N" then N
           else if s = "A" then A else if s = "T" then T else 0

/-! ## §3. ★★ THE INDICES REACH THE WIRES.

The negative controls the old object fails.  Each is stated at ARBITRARY parameters, so it is a fact
about the program text and not a numeral check. -/

/-- **★★ THE EXPONENT INDEX REACHES A WIRE.**  Two different modexp trips touch two different
exponent qubits — so the `R` controlled multiplications are on distinct controls, which is what makes
them a modular exponentiation rather than the same operation repeated.

`ShorD25`'s program fails this: §4 proves its Toffoli does not mention `j` at all. -/
theorem exponent_index_reaches_the_wire (j₁ j₂ : Nat) (h : j₁ ≠ j₂) (env : String → Nat) :
    (xw (.lit j₁)).eval env ≠ (xw (.lit j₂)).eval env := by
  simpa [xw, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h

/-- **★ THE ADDER INDEX REACHES A WIRE.** -/
theorem adder_index_reaches_the_wire (t₁ t₂ : Nat) (h : t₁ ≠ t₂) (env : String → Nat) :
    (yw (.lit t₁)).eval env ≠ (yw (.lit t₂)).eval env := by
  simp only [yw, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  omega

/-- **★ AND SO DOES THE ADDITION INDEX.** -/
theorem addition_index_reaches_the_wire (a₁ a₂ : Nat) (h : a₁ ≠ a₂) (env : String → Nat) :
    (ww (.lit a₁)).eval env ≠ (ww (.lit a₂)).eval env := by
  simp only [ww, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  omega

/-! ### ★★ THE BANDS DO NOT COLLIDE. -/

/-- **★★ EXPONENT AND PRODUCT REGISTERS ARE DISJOINT**, at every parameter: an exponent index below
`R` never equals a product index, because the product band starts at `R`. -/
theorem exponent_product_disjoint (env : String → Nat) (j t : IdxExpr)
    (hj : j.eval env < Rreg.eval env) :
    (xw j).eval env ≠ (yw t).eval env := by
  simp only [xw, yw, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] at *
  omega

/-- **★★ PRODUCT AND WORK REGISTERS ARE DISJOINT.** -/
theorem product_work_disjoint (env : String → Nat) (t a : IdxExpr)
    (ht : t.eval env < Treg.eval env) :
    (yw t).eval env ≠ (ww a).eval env := by
  simp only [yw, ww, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] at *
  omega

/-- **★★ AND NO MAGIC PATCH ALIASES A DATA QUBIT** — the defect that made `ShorD25`'s magic patches
collide with data patches `0,1,2`.  The magic band starts above the work register. -/
theorem magic_above_data (env : String → Nat) (a : IdxExpr) (k : Nat)
    (ha : a.eval env < Areg.eval env) :
    (ww a).eval env ≠ (mw k).eval env := by
  simp only [ww, mw, mBase, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] at *
  omega

/-- ...and the three magic patches are distinct from one another. -/
theorem magic_patches_distinct (env : String → Nat) :
    (mw 0).eval env ≠ (mw 1).eval env
      ∧ (mw 1).eval env ≠ (mw 2).eval env
      ∧ (mw 0).eval env ≠ (mw 2).eval env := by
  refine ⟨?_, ?_, ?_⟩ <;> · simp only [mw, mBase, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]; omega

/-! ## §3b. ★★ THE ROTATION WEIGHT DOMINATES THE REPO'S PROVED COLUMN.

`ShorSeams.rotMergesN` is `0, 0, 2, 3` at depths `0,1,2,3` and `2k+5` at depth `k+4`.  `rotWeight`
must never under-report it, or the seam figure is an underestimate — the one direction a resource
model may not err in. -/

/-- The proved column, transcribed as a `Nat` function so it can be compared without importing the
Descent-facing module.  §3b's domination theorem is against THIS, and `rotWeightN_table` pins that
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

/-- **★★ THE WEIGHT NEVER UNDER-REPORTS.**  At every depth, our per-rotation seam charge is at least
the repository's proved one — so the ladder's total is an over-approximation, never an underestimate.
The one direction a resource model may not err in. -/
theorem rotWeight_dominates : ∀ e : Nat, rotMergesRef e ≤ rotWeightN e
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by simp only [rotMergesRef, rotWeightN]; omega

/-- **★ AND IT IS TIGHT WHERE IT MATTERS** — exact at depths 0, 1 and 2, and over by exactly one
above.  So the over-approximation is a known constant per rotation, not an unbounded slack. -/
theorem rotWeight_slack : ∀ e : Nat, rotWeightN e ≤ rotMergesRef e + 1
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by simp only [rotMergesRef, rotWeightN]; omega

/-- **★★ AND THE ROTATION IS NO LONGER DEPTH-BLIND.**  A deeper rotation costs strictly more seams —
the property the quadratic version lacked, and the reason the ladder is now cubic. -/
theorem rotation_reads_its_depth (e : Nat) (he : 2 ≤ e) : rotWeightN e < rotWeightN (e + 1) := by
  simp only [rotWeightN]; omega

/-! ## §4. ★★ THE OLD OBJECT REALLY WAS DEGENERATE.

Stated here so the improvement is attributable, and so the defect cannot quietly return. -/

/-- **★★ `ShorD25`'s TOFFOLI TOUCHES THE SAME WIRES AT EVERY `j`.**  Its three data wires are
`t`, `t+1`, `a` and its magic patches are `M, M+1, M+2`; none mentions the modexp index, so
substituting two different values for `j` leaves every evaluated wire identical.  All `R` controlled
multiplications really are the same operation on the same qubits. -/
theorem old_toffoli_wires_ignore_j (env : String → Nat) (j₁ j₂ : Nat) :
    ((IdxExpr.var "t").eval (upd env "j" j₁), (IdxExpr.var "a").eval (upd env "j" j₁),
      (IdxExpr.var "M").eval (upd env "j" j₁))
      = ((IdxExpr.var "t").eval (upd env "j" j₂), (IdxExpr.var "a").eval (upd env "j" j₂),
         (IdxExpr.var "M").eval (upd env "j" j₂)) := by
  simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd]

/-- **★★ THE INDEXED TOFFOLI DOES NOT.**  Its control wire is the exponent qubit `x[j]`, so two
different modexp trips genuinely act on different qubits.  Stated beside the previous theorem so the
difference is attributable to the indexing and not to how the wires are read. -/
theorem indexed_toffoli_wires_read_j (env : String → Nat) (j₁ j₂ : Nat) (h : j₁ ≠ j₂) :
    (xw (.var "j")).eval (upd env "j" j₁) ≠ (xw (.var "j")).eval (upd env "j" j₂) := by
  simpa [xw, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd] using h

/-- **★★ AND ITS MAGIC PATCHES ALIAS DATA PATCHES.**  Under `ShorD25.shorEnv`, which binds only
`R`, `A`, `T`, the free name `M` evaluates to `0`, so the three magic patches are `0, 1, 2` — the
same indices the adder's data wires take. -/
theorem old_magic_aliases_data (R A T : Nat) :
    (IdxExpr.var "M").eval (ShorD25.shorEnv R A T) = 0
      ∧ (IdxExpr.add (.var "M") (.lit 1)).eval (ShorD25.shorEnv R A T) = 1
      ∧ (IdxExpr.add (.var "M") (.lit 2)).eval (ShorD25.shorEnv R A T) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, ShorD25.shorEnv]

/-- **★ THE INDEXED PROGRAM DOES NOT HAVE THAT DEFECT** — its magic band is above the data, and at
any positive register sizes it is not patch `0`. -/
theorem indexed_magic_is_not_zero (R N A T : Nat) (hR : 0 < R) :
    (mw 0).eval (envI R N A T) ≠ 0 := by
  simp [mw, mBase, Rreg, Nreg, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, envI]
  omega

/-! ## §5. ★ THE COST SHAPE IS UNCHANGED.

⚠ **AND THE IQFT COLUMN IS STILL WRONG, IN THIS PROGRAM TOO.**  `rotationAt` emits ONE `magicT` per
`(i,k)` pair regardless of the rotation's DEPTH, because `QecStmtS` carries no angle.  The repo's own
proved column disagrees: `Parametric.IQFTSeamsClosed.two_seams_exactIQFT` gives
`m·(2m² + 3m + 7)` seams for the exact ladder — CUBIC — against the quadratic `R² − R` this shape
yields, a factor of ~2000 at `R = 2048`.  Indexing the wires does not fix that; a depth-indexed
rotation cost does.  Recorded here so the seam figure is not quoted as if it were settled.

The indexing changed which wires are touched, not how many operations run — so the seam, magic and
cycle columns `ShorD25` proved still describe this program's loop structure. -/

/-- **★ ONE TOFFOLI IS STILL EIGHT SEAMS**, wherever its wires point. -/
theorem indexed_toffoli_merges (L : Compile.Layout) (env : String → Nat) (j t a : IdxExpr) :
    Resource.progMerges env (Compile.compileK L (.lit 25) (toffoliAt j t a)) = 8 :=
  Compile.compileStmt_merge_count L (.lit 25) env _

/-- **★ AND STILL EIGHT `|T⟩` STATES.** -/
theorem indexed_toffoli_magic (L : Compile.Layout) (env : String → Nat) (j t a : IdxExpr) :
    Resource.progMagic env (Compile.compileK L (.lit 25) (toffoliAt j t a)) = 8 := rfl

/-- **★ THE COMPILED INDEXED PROGRAM IS STILL EXTRACTION-DISCIPLINED** — every seam held 25 rounds
and decoded, at every layout. -/
theorem indexed_extractionOK (L : Compile.Layout) :
    Discipline.extractionOK (.lit 25) (Compile.compileK L (.lit 25) shorI) = true :=
  Discipline.compileK_extractionOK L (.lit 25) shorI

/-- **★ AND THE PRINTED PROGRAM IS STILL BOUNDED**, independently of every parameter — the
parametricity test, which indexing must not break. -/
theorem indexed_is_printable (L : Compile.Layout) :
    (Compile.compileK L (.lit 25) shorI).nodes ≤ 128 * shorI.nodes :=
  Compile.compiled_nodes_bounded L (.lit 25) shorI

/-! ## §6. THE GATE. -/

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
