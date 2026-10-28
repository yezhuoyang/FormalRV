import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Programs
-- THE ONE STRUCTURAL TRAVERSAL (`FormalRV/QParamSpec/Core/Ledger.lean`): §13.3's cost loop rule is an
-- INSTANCE of it, at the `Cost` carrier, and so is MeasAdder's head/rest variant.
import FormalRV.QParamSpec.Core.Ledger
import FormalRV.QParamSpec.Basis.CostAlgebra
import FormalRV.QParamSpec.Basis.ZeroAtCalculus
import FormalRV.Shor.Program.Layering
-- §12 ONLY: `pad_u_conjTranspose` (the projector is Hermitian) and the SHIPPED Born read-off.
-- The second is what makes §2's `readsProb` an extension of the canonical read-off rather than a
-- second one — see §12's header.
import FormalRV.Core.UComUnitary
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
-- `Real.arcsin` is NOT in the `FormalRV` import closure (`Real.sin` / `Real.sqrt` are).  `S`'s
-- circuit-free object is `sin²((2k+1)·arcsin(2^(-n/2)))`, so the inverse-trig module is pulled in
-- explicitly rather than the angle being smuggled in as a free variable with a `sin θ = …` side
-- condition — which would let a proof pick a `θ` that suits it.
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
-- §21's ripple rule: the GENERAL scheduling lemma lives in `FormalRV.QParam.DepthOne`, beside the
-- depth merge, NOT in this spec file. Acyclic: nothing under `FormalRV/` imports `FormalRV/QParamSpec/`.
import FormalRV.QParam.DepthOne
-- the core's Born read-off, which `grover_readsProb_eq` ties `readsProb` to.
import FormalRV.QParamSpec.QParam.QParamBridge

/-!
# Grover spec: the program and the spec fields

This part fixes the program `groverProg`, its environment `groverEnv`, fuel `groverFuel` and lowering
`groverLower`, and defines the `GadgetSpec` fields: the layout precondition `GroverW`, the semantic
line `groverS` on the record-band marginal `readsProb`, the ancilla line `groverA`, the resource lines
`groverRcount` and `groverRdepth`, and the non-vacuity clauses `groverNmoves` and `groverNfalse`. It
keeps the compiled controls that pin the resource and vacuity findings (such as
`grover_loopsLive_is_vacuous` and `grover_W_separates`), names the obligations `grover_W` through
`grover_N`, and assembles them as `groverSpec`.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra
open FormalRV.QParamSpec.BasisZeroAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)

/-! ## §1. The program, its environment, and its fuel — the `GadgetSpec` data fields -/

/-- **THE CIRCUIT.**  Not a copy: the canonical term of `FormalRV/QParamSpec/Programs.lean`. -/
def groverProg : Circ := FormalRV.QParamSpec.Programs.grover

/-- Where its `call`s resolve.  Closure: `groverOracle → mcz → andChain`. -/
def groverGenv : GadgetEnv := FormalRV.QParamSpec.Oracles.exerciseGadgets

/-- The parameter point, as the program's five names.  `Circ` reads parameters out of a `VarEnv`,
so every obligation below is stated at `groverEnv n k s anc rec` and is therefore ∀-parametric in
all five at once. -/
def groverEnv (n k s anc rec : Nat) : VarEnv :=
  [("n", n), ("k", k), ("s", s), ("anc", anc), ("rec", rec)]

/-- Elaboration fuel.  `Circ.instantiate`'s fuel bounds CALL/NESTING depth only — a loop unrolls
every trip at the SAME fuel — so a CONSTANT is ∀-parametric in `n` and `k`.  `13` is the least
fuel at which the elaborate is `comReady` (§7 pins both the failure at `12` and the success at
`13`); `32` is taken for headroom.  Fuel is the one knob that fails SILENTLY (`elab_fuel_zero`);
here it cannot, because too little fuel leaves a `.call` and `Circ.toBaseCom` then returns `none`,
which is a FAILED `grover_W`, not a weaker theorem. -/
def groverFuel : VarEnv → Nat := fun _ => 32

/-- The elaborate at a parameter point — the ONE object every obligation below is stated about. -/
def groverElab (n k s anc rec : Nat) : Circ :=
  elabAt groverGenv [] (groverFuel (groverEnv n k s anc rec)) (groverEnv n k s anc rec) groverProg

/-- Its lowering into the repo's quantum IR, at width `dim`.  `elab → lower`, the canonical path,
no third arrow. -/
noncomputable def groverLower (dim n k s anc rec : Nat) : Option (BaseCom dim) :=
  (groverElab n k s anc rec).toBaseCom [] dim (groverEnv n k s anc rec) 0

/-! ## §2. `W` — well-formedness.  Highest priority: without these the claim is about another
operator (`SPEC_NORM.md` §1).  The language cannot state any of them. -/

/-! ### The preconditions, on the numbers.

* `2 ≤ n` — at `n < 2` the compile-time `ite (nonzero (n−2))` in `mcz` takes its `CZ 0 1` branch
  through ℕ-truncation, and that gate reads wire `1`, which is outside the input band.
* `s < 2^n` — the marked string is an `n`-bit string.  (There is NO hypothesis that the oracle
  "realises a phase flip": `groverOracle` is defined and `s` is a number — sharpening 2.)
  **THIS CLAUSE IS DECORATIVE AND IS KEPT AS DOCUMENTATION ONLY.**  §7's "`hs` IS DECORATIVE"
  `#guard` block pins that the elaborate at `s` and at `s + 2^n` are the SAME TERM, and `recProj` reads only
  `s.testBit i` for `i < n`; so every obligation below at `s` is the same proposition as at
  `s % 2^n`, and dropping this clause would change no truth value.  Do not cite it as a
  precondition anything needs.
* the ordered band layout — inputs `[0,n)`, then ancillas `[anc, anc+n−2)`, then records
  `[rec+n, rec+2n)`, all inside `dim` (sharpening 1).

`hdim` is `rec + n + n ≤ dim`.  The surface declares the program's classical register privately
  and 0-based (`program[q: rec + n, c: n]` in `FormalRV/Examples/Grover/GroverLegacy.prog`), and
  the parser resolves record slot `c[i]` to the physical wire `<program qubits> + i` =
  `(rec + n) + i`.  So the record band is `[rec+n, rec+2n)`, and `hdim` says it fits inside `dim`,
  which is what `gN_recCell_pure`'s `hr : r < dim` needs.  `hrec` is deliberately not relaxed to
  the weakest sufficient `anc + (n−2) ≤ rec + n`: relaxing a `W` clause strengthens every
  obligation guarded by it.

`k` is deliberately unconstrained: `k = 0` is a true and empty point of `S`, not a bad one.

The five clauses are not written in Lean.  They are the `requires` line of `GroverLegacy.spec`'s
`spec program:` block, and `grover_requires` below is that line's parse (`spec_def`, the same
mechanism and the same `parseChecked` as `prog_def grover`).  `GroverW` is the `holds` of it, under
the one interpreter, at this lane's parameter point `groverEnv n k s anc rec`, so the precondition
and the circuit it is a precondition for come from one text.

`GroverW` is a `def`, not a `structure`, and the five field names are theorems: `GroverW.hn` …
`GroverW.hdim` (§2b) are one-line projections through `GroverW_eq`, so `hW.hn` elaborates as dot
notation.  Structure-instance syntax does not apply to a `def`, so construction sites call
`GroverW.mk` (§2b), which takes the five proofs in order. -/
spec_def grover_requires from "FormalRV/Examples/Grover/GroverLegacy.spec" for "program"

/-- **THE PRECONDITIONS**, on the NUMBERS — the `holds` of the parsed `requires` at this lane's
    parameter point.  See the five clauses above and in the `.prog` file. -/
def GroverW (dim n k s anc rec : Nat) : Prop :=
  grover_requires.holds dim (groverEnv n k s anc rec) []

/-! ### §2b. The pin, and the five field names the rest of the tree still uses

`GroverW_eq` is `Iff.rfl` — a DEFINITIONAL equality, not an equivalence — so the parsed
precondition is not merely equivalent to the one this lane always proved under, it IS it.

WHY THE ACCESSORS ARE STATED WITH THEIR ARITHMETIC TYPES AND NOT AS `h.1`, `h.2.1`, …  An
`obtain`/`.1` against `GroverW` takes its hypotheses' STATED types from the whnf of the parse,
which names `GExpr.eval (("dim", dim) :: groverEnv n k s anc rec) [] …` rather than `n`.  Those
are defeq, but `omega` matches atoms SYNTACTICALLY, so a projection whose result feeds `omega`
must go through `(GroverW_eq …).mp` to recover the bare-variable spelling.  Doing it HERE, once,
inside the five accessors, is what keeps the ~25 downstream `hW.hn`/`hW.hdim` sites untouched —
they consume `2 ≤ n` and `rec + n + n ≤ dim` exactly as they did against the structure. -/

/-- **THE PIN: THE PARSED PRECONDITION IS THE ONE THIS LANE ALWAYS PROVED UNDER.**  `Iff.rfl`.
    Edit the `.prog` line and this breaks. -/
theorem GroverW_eq (dim n k s anc rec : Nat) :
    GroverW dim n k s anc rec ↔
      (2 ≤ n ∧ s < 2 ^ n ∧ n ≤ anc ∧ anc + (n - 2) ≤ rec ∧ rec + n + n ≤ dim) := Iff.rfl

/-- The five clauses, in field order — the `structure`'s constructor, as a theorem. -/
theorem GroverW.mk {dim n k s anc rec : Nat} (hn : 2 ≤ n) (hs : s < 2 ^ n) (hanc : n ≤ anc)
    (hrec : anc + (n - 2) ≤ rec) (hdim : rec + n + n ≤ dim) : GroverW dim n k s anc rec :=
  (GroverW_eq dim n k s anc rec).mpr ⟨hn, hs, hanc, hrec, hdim⟩

/-- `W1` — at `n < 2` `mcz`'s `CZ 0 1` branch reads wire `1`, outside the input band. -/
theorem GroverW.hn {dim n k s anc rec : Nat} (h : GroverW dim n k s anc rec) : 2 ≤ n :=
  ((GroverW_eq dim n k s anc rec).mp h).1

/-- `W2` — the marked string is an `n`-bit string.  DECORATIVE (`grover_hs_is_decorative`). -/
theorem GroverW.hs {dim n k s anc rec : Nat} (h : GroverW dim n k s anc rec) : s < 2 ^ n :=
  ((GroverW_eq dim n k s anc rec).mp h).2.1

/-- `W3` — the ancilla band clears the input band. -/
theorem GroverW.hanc {dim n k s anc rec : Nat} (h : GroverW dim n k s anc rec) : n ≤ anc :=
  ((GroverW_eq dim n k s anc rec).mp h).2.2.1

/-- `W4` — the record base clears the ancilla band.  `n - 2` is ℕ-monus on both sides. -/
theorem GroverW.hrec {dim n k s anc rec : Nat} (h : GroverW dim n k s anc rec) :
    anc + (n - 2) ≤ rec :=
  ((GroverW_eq dim n k s anc rec).mp h).2.2.2.1

/-- `W5` — the record band `[rec+n, rec+2n)` fits the device. -/
theorem GroverW.hdim {dim n k s anc rec : Nat} (h : GroverW dim n k s anc rec) :
    rec + n + n ≤ dim :=
  ((GroverW_eq dim n k s anc rec).mp h).2.2.2.2

/-- `W` in the record's shape.  Off the five-name shape the predicate is `False`, so no obligation
below is ever read at an environment the program was not written for. -/
def groverW (dim : Nat) (env : VarEnv) : Prop :=
  ∃ n k s anc rec : Nat, env = groverEnv n k s anc rec ∧ GroverW dim n k s anc rec

/-! ## §3. `S` — semantic action.  Exact, ∀-parametric, on the canonical path. -/

/-- The Grover angle: the unique `θ ∈ [0, π/2]` with `sin θ = 2^(−n/2)`.  `2^(−n/2)` is written
`1 / √(2^n)` to stay inside `Real.sqrt` rather than `rpow`. -/
noncomputable def groverAngle (n : Nat) : ℝ := Real.arcsin (1 / Real.sqrt ((2 : ℝ) ^ n))

/-- **THE PAPER'S CIRCUIT-FREE OBJECT** — `sin²((2k+1)·θ)`.  No asymptotics, no `O(·)`, and it
names no reference circuit (`SPEC_NORM.md` rule 2). -/
noncomputable def groverProb (n k : Nat) : ℝ :=
  Real.sin ((2 * (k : ℝ) + 1) * groverAngle n) ^ 2

/-- The projector "the band `[base, base+n)` reads the bits of `s`", where the parameter still
carries the historical name `rec`.  `groverS` (§3) applies it at `base := rec + n`, NOT at `rec`:
the record band is `[rec+n, rec+2n)` since the program's classical register is private and 0-based.
A product of
computational-basis projectors at DISTINCT wires, so it is itself a projector. -/
noncomputable def recProj (dim rec n s : Nat) : Square dim :=
  (List.range n).foldl (fun M i => M * proj (rec + i) dim (s.testBit i)) 1

/-- The Born read-off on the density rail: `tr(P_s · ρ)`.  Stated in ℂ rather than through `.re`,
which is STRONGER — it also asserts the imaginary part vanishes. -/
noncomputable def readsProb (dim rec n s : Nat) (ρ : DensityMat dim) : ℂ :=
  Matrix.trace (recProj dim rec n s * ρ)

/-- **`S`.**  From `|0…0⟩`, after `k` iterations, the probability that the record band reads `s`
is EXACTLY `sin²((2k+1)θ)`.  ∀ `n`, ∀ `k`, ∀ `s`, ∀ `anc`, ∀ `rec`, ∀ `dim`.

The obligation is about `C`, the program's own lowering — the circuit is not decoration.

**THE BAND BASE MOVED FROM `rec` TO `rec + n`, AND THE CLAIM'S CONTENT MOVED WITH IT.**  The
`.prog` surface writes `measure i -> c[i]` into the program's PRIVATE, 0-based classical register,
and the parser resolves `c[i]` to the physical wire `<program qubits> + i`; with
`program[q: rec + n, c: n]` that is `(rec + n) + i`.  `FormalRV.QParamSpec.Programs.grover`'s readout band is
therefore `Circ.mzInto (v "i") (add (add (v "rec") (v "n")) (v "i"))`, and an `S` still reading
`[rec, rec+n)` would be a claim about `n` wires the program never writes — TRUE and empty at every
`W`-admitted point rather than false, which is the worse failure.  Re-pointed, not weakened. -/
def groverS : ∀ dim : Nat, VarEnv → BaseCom dim → Prop :=
  fun dim env C => ∀ n k s anc rec : Nat, env = groverEnv n k s anc rec →
    GroverW dim n k s anc rec →
      readsProb dim (rec + n) n s (c_eval C (pureOf dim (fun _ => false)))
        = ((groverProb n k : ℝ) : ℂ)

/-! ## §4. `A` — ancilla cleanliness.  Its own line, never folded into `S`: no value proof detects
its failure (`SPEC_NORM.md` §3). -/

-- `ZeroAt` IS DEFINED IN `Basis/ZeroAtCalculus.lean` — it is the shape EVERY ancilla-
--   cleanliness obligation in the tree uses, not a Grover notion.  Opened above.

/-- **`A`.**  Every AND-chain ancilla returns to `|0⟩` after EVERY diffusion — not merely at the
end.

"After the `t`-th diffusion" is expressed WITHOUT naming a second circuit: the record loop measures
the input band and writes the record band, and touches no ancilla, so the ancilla state after `t`
diffusions is the ancilla state of the WHOLE program run at `k := t`.  Quantifying `t ≤ k` is
therefore exactly the per-iteration claim, stated about `groverProg` alone.

This is `A` at its hardest — an induction through the `k`-loop, through the `inv` that uncomputes
the chain, and the induction hypothesis is needed at every `t`, which is why `t` is quantified here
and not in `S`. -/
def groverA (dim : Nat) (env : VarEnv) : Prop :=
  ∀ n k s anc rec : Nat, env = groverEnv n k s anc rec → GroverW dim n k s anc rec →
    ∀ t : Nat, t ≤ k → ∀ C : BaseCom dim, groverLower dim n t s anc rec = some C →
      ∀ j : Nat, j < n - 2 → ZeroAt dim (anc + j) (c_eval C (pureOf dim (fun _ => false)))

/-! ## §5. `R` — resource.  An independent path: nothing in this section mentions `BaseCom`,
`c_eval` or a matrix, and nothing in §3/§4 mentions `Cost`.  They share only `groverProg`. -/

/-- How many of the low `n` bits of `s` are ZERO — the width of the oracle's X-mask, and the one
place the cost depends on the marked string. -/
def zeroBits (s n : Nat) : Nat := ((List.range n).filter (fun i => ! s.testBit i)).length

/-- **THE CLOSED FORM**, in the repo's shipped `Cost` vector.

`2n` Clifford for the opening H-layer plus the record loop's `n·X`; per iteration `4n`
(two H-layers and two X-layers of the diffusion) `+ 2·zeroBits(s,n)` (the oracle's two X-masks)
`+ 6` (two controlled-`Z`s at `crzCost 0 = {cliff := 3}` — one in the oracle's `mcz`, one in the
diffusion's); `4(n−2)` Toffoli per iteration at `7` T each; `n` measurements.

The `(n−2)` factors are ℕ-truncated ON PURPOSE: at `n = 2` `mcz` has no AND chain and the same
formula gives `0` Toffoli, so ONE expression covers `n ≥ 2`.  Pinned at five points in §7.

The record loop costs `n` Clifford, one per released qubit: the lowering honours `measure`'s
record index, so the readout cell is
`Circ.mzInto i ((rec+n)+i)` = `measure i ((rec+n)+i) ⨾ cif ((rec+n)+i) (X i)`, with no `CX` copy.
Checked at eleven parameter points (§7) and proved at abstract `n`, `k`, `s` by `groverProg_cost`
(§13.7). -/
def groverCost (n k s : Nat) : Cost :=
  { t     := 28 * k * (n - 2)
  , toff  := 4 * k * (n - 2)
  , cliff := 2 * n + k * (4 * n + 2 * zeroBits s n + 6)
  , rot   := 0
  , meas  := n }

/-- `R_count` in the record's shape: the predicate the symbolic cost expression would have to
satisfy — it must evaluate to the closed form at EVERY parameter point, which is what makes an
`R`-spec a spec rather than a measurement at one size. -/
def groverRcount (ce : CostExpr) : Prop :=
  ∀ n k s anc rec : Nat, 2 ≤ n → ce.eval (groverEnv n k s anc rec) [] = groverCost n k s

/-- **`R` DEPTH IS A PARALLELISM CLAIM**, and here the claim is that there is NO parallelism:
the Toffoli depth EQUALS the Toffoli count and no layer ever holds two gates, because every CCX of
the AND chain shares the previous ancilla.  Model: `Layering.toffoliDepth` / `maxLayerWidth`
(Cliffords propagate ready-times but occupy no layer) — the same pair as
`ExG_NestedShape.nested_R_depth`. -/
def groverRdepth : Prop :=
  ∀ n k s anc rec : Nat, 2 ≤ n →
    toffoliDepth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = 4 * k * (n - 2)
      ∧ maxLayerWidth (groverEnv n k s anc rec) [] (groverElab n k s anc rec) ≤ 1

/-! ## §6. `N` — non-vacuity.  Guards everything above. -/

/-- The `M = 2` companion of `groverProb`: with two marked strings the angle is
`arcsin(√(2/2^n))` and the mass splits between them, so the per-string probability is
`sin²((2k+1)θ₂)/2`.  Present ONLY as the second disjunct of `grover_N_false_at` — it is the
circuit-free object the two-solution falsifier compares against, and no circuit realises it here.
-/
noncomputable def groverProbTwo (n k : Nat) : ℝ :=
  Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin (Real.sqrt 2 / Real.sqrt ((2 : ℝ) ^ n))) ^ 2 / 2

/-- **A STATE THE GADGET MOVES** — and it is an `∃`, so it asserts that the two lowerings EXIST.
At `n = 2, s = 3, anc = 2, rec = 2, dim = 6` — record band `[rec+n, rec+2n) = {4,5}` — ONE Grover
iteration changes the record-band
distribution: `1/4 ↦ 1`.  `n = 2, k = 1` is the sharp point — Grover is EXACT on four elements. -/
def groverNmoves : Prop :=
  ∃ C₀ C₁ : BaseCom 6,
    groverLower 6 2 0 3 2 2 = some C₀ ∧ groverLower 6 2 1 3 2 2 = some C₁ ∧
      readsProb 6 4 2 3 (c_eval C₀ (pureOf 6 (fun _ => false)))
        ≠ readsProb 6 4 2 3 (c_eval C₁ (pureOf 6 (fun _ => false)))

/-- **`S` WITH THE ITERATION COUNT SHIFTED BY ONE.**  At `n = 2, k = 0` the record band reads `s`
with the `k = 1` probability.  A configuration where THE SPEC — not a reference value — is FALSE,
stated ON THE CIRCUIT: refuting it needs the `k = 0` lowering to EXIST and its record-band marginal
to be `1/4`, not `1`.  Stated in `∀ C, lowering = some C → …` form ON PURPOSE, so that its negation
is `∃ C, lowering = some C ∧ …` and a `none` lowering cannot refute it for free. -/
def groverNfalse_S_shifted : Prop :=
  ∀ C : BaseCom 6, groverLower 6 2 0 3 2 2 = some C →
    readsProb 6 4 2 3 (c_eval C (pureOf 6 (fun _ => false))) = ((groverProb 2 1 : ℝ) : ℂ)

/-- **THE RECORD BAND IS NEVER WRITTEN.**  `rec + 0` is still `|0⟩` at the end of the `n = 2,
k = 1` run.  False, because bit `0` of `s = 3` is set and Grover is exact there — so the record loop
is load-bearing and `A`'s band choice is not arbitrary.  Same `∀ C, … = some C → …` shape, same
reason. -/
def groverNfalse_A_band : Prop :=
  ∀ C : BaseCom 6, groverLower 6 2 1 3 2 2 = some C →
    ZeroAt 6 4 (c_eval C (pureOf 6 (fun _ => false)))

/-- **`R` IS BLIND TO THE MARKED STRING.**  The cost at `s = 9` equals the cost at `s = 0`.
False — `zeroBits 9 4 = 2` against `zeroBits 0 4 = 4`, a four-Clifford gap at `k = 1` — and it is
the ONLY disjunct that makes `N` guard the resource rail at all.  Compiled control in §7. -/
def groverNfalse_R_blind : Prop :=
  Circ.cost? (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = some (groverCost 4 1 0)

/-- **SIX NAMED CONFIGURATIONS WHERE THE SPEC IS FALSE**, as a DISJUNCTION — so `N_refuted` must
refute ALL SIX, not merely the easiest.

Disjuncts 1–3 alone do not guard the spec.  Disjuncts 1 and 2 are non-identities between
reference values and mention no circuit; disjunct 3 is a syntactic fact about `groverProg` already
discharged in §7.  The deletion test they all fail: replace `groverProb n k` by
`groverProb n (k+1)` inside `groverS` — wrong at every `k` — and `grover_N` is unchanged and still
true.  Disjuncts 4–6 each name a configuration at which `groverS`, `groverA`'s band, or
`grover_R_count` is false, and each mentions the lowering or the elaborate, so none of them
survives deleting the circuit.

1. **THE LOOP IS LOAD-BEARING (on the VALUE).**  `groverProb 2 1 = groverProb 2 0` says one
   iteration changes nothing.  False: `1 ≠ 1/4`.  (This is what `SPECS.md` §2's "false at `k = 0`"
   was reaching for; `k = 0` itself is a point where the spec is TRUE — sharpening 6.)  Discriminates
   a `k`-independent REFERENCE FORMULA, not a `k`-independent circuit claim.
2. **THE SPEC IS ABOUT ONE SOLUTION (on the VALUE).**  `groverProb 2 1 = groverProbTwo 2 1` says an
   oracle marking TWO strings would give the same number.  False: `1 ≠ 1/4`.  This is `SPECS.md`
   §2's headline falsifier, stated on the VALUE because sharpening 2 removed the free oracle the
   prose varied.  Same limitation as 1.
3. **THE CALLS MUST BE RESOLVED.**  `comReady` of the UNELABORATED program says `Circ.toBaseCom`
   would accept it.  False — `groverProg` is a `.call` tree — which makes `groverFuel` load-bearing.
   Syntactic, and already proved in §7, so this disjunct is free.
4. **`S` OFF BY ONE ITERATION** — `groverNfalse_S_shifted`, on the circuit.
5. **`A`'s BAND IS ARBITRARY** — `groverNfalse_A_band`, on the circuit.
6. **`R` IS BLIND TO `s`** — `groverNfalse_R_blind`, on the elaborate. -/
def groverNfalse : Prop :=
  groverProb 2 1 = groverProb 2 0
    ∨ groverProb 2 1 = groverProbTwo 2 1
    ∨ groverProg.comReady = true
    ∨ groverNfalse_S_shifted
    ∨ groverNfalse_A_band
    ∨ groverNfalse_R_blind

/-! ## §7. The compiled controls — the only proofs in this file

Every one of these is a fact the statements above depend on.  They are compiled so that the
resource closed form, the fuel choice and the two residuals cannot drift into prose. -/

/-- **The symbolic cost of Grover is available, at both `rknown`.**  Partial evaluation inlines
every call (`hasCall = false`), and the symbolic cost is `some`: `Circ.costN?`, `Circ.costSymN`
and `Layering.opSupports` charge an `.inv` its body's tally, in lockstep, under `Circ.revCostOk`
(`GateLang.lean` §8b), so the walk accepts the `.inv` with which `mcz` uncomputes its AND chain. -/
theorem grover_symbolic_cost_is_available :
    (Circ.pevalAt groverGenv [] [] 64 groverProg).hasCall = false
      ∧ (Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg)).isSome = true
      ∧ (Circ.costSym (Circ.pevalAt groverGenv [] (groverEnv 4 1 9 4 8) 64 groverProg)).isSome
          = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- **THE PERMISSIVE-CONSTANT TRAP IS CLOSED, AND THIS THEOREM RECORDS THAT.**

This was `grover_rknown_pin_reopens_the_symbolic_cost`, and it existed because the symbolic cost
succeeded ONLY when the loop bound was pinned in `rknown`: at `n := 2` the compile-time
`ite (nonzero (n−2))` folded to the chain-free `CZ 0 1` branch, no `.inv` survived, and
`Circ.costSym` succeeded — while at `n := 3` and at `rknown := []` it refused.  So a green
`R_holds` could be bought by pinning a loop bound, which `Norm.lean:170` forbids in prose and
nothing enforced.

⇒ **There is nothing left to buy.**  The `.inv` widening makes the walk succeed at `n := 3` and at
`rknown := []` as well, so the pin is no longer the difference between a costed program and a
refused one.  The three conjuncts are the same three points, now all `true`. -/
theorem grover_symbolic_cost_needs_no_rknown_pin :
    (Circ.costSym (Circ.pevalAt groverGenv [] [("n", 2)] 64 groverProg)).isSome = true
      ∧ (Circ.costSym (Circ.pevalAt groverGenv [] [("n", 3)] 64 groverProg)).isSome = true
      ∧ (Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg)).isSome = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

-- …AND WHAT THAT GREEN `R_holds` WOULD BE CLAIMING.  The `n := 2`-pinned term, costed at an
-- environment that says `n = 5`: FIVE measurements, ZERO Toffoli.  A five-qubit Grover whose
-- multi-control is free.  This is the content-free object the hole above hands out.
-- `cliff` FELL FROM `45` TO `40` — the five released qubits each lost the `CX` copy-out that
--   `Circ.mzRecord` needed and `Circ.mzInto` does not.  Re-measured, not adjusted.
#guard Circ.costN? 0 (groverEnv 5 1 21 5 10) []
         (Circ.pevalAt groverGenv [] [("n", 2)] 64 groverProg)
       = some { t := 0, toff := 0, cliff := 40, rot := 0, meas := 5 }

/-- **RESIDUAL (b), AS A FACT ABOUT GROVER.**  `GadgetSpec.loopsLive` cannot see `k = 0`: the
elaborate has no `forRange` node left, so `loopsRun` is `true` at `k = 0` exactly as at `k = 1`.
The record's zero-trip guard is therefore vacuous here. -/
theorem grover_loopsLive_is_vacuous :
    loopsRun [] (groverEnv 4 0 9 4 8) (groverElab 4 0 9 4 8) = true
      ∧ loopsRun [] (groverEnv 4 1 9 4 8) (groverElab 4 1 9 4 8) = true := by
  refine ⟨by rfl, by rfl⟩

/-- **…BUT THE ZERO-TRIP GUARD IS ALIVE ONE STEP EARLIER.**  On the SOURCE program the very same
walk REFUSES `k = 0` and `n = 0` and accepts `k = 1`.  So `loopsLive`'s vacuity is a property of
WHERE `GadgetSpec` applies the guard (after `elabAt`, which has already unrolled the loop away), not
a property of Grover — and the claim that "`N` bites instead" is false, since no disjunct of
`groverNfalse` mentions `k`.  This theorem is what makes the vacuity ATTRIBUTABLE. -/
theorem grover_zero_trip_guard_is_alive_at_source :
    loopsRun [] (groverEnv 3 0 5 3 6) groverProg = false
      ∧ loopsRun [] (groverEnv 0 1 0 0 0) groverProg = false
      ∧ loopsRun [] (groverEnv 3 1 5 3 6) groverProg = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- **THE FUEL IS NOT ARBITRARY.**  `11` leaves a `.call` (so `Circ.toBaseCom` returns `none`);
`12` is enough; `32` is the value taken.

**THE THRESHOLD FELL FROM 13 TO 12 WHEN `Circ.inv` WAS DELETED, AND THAT IS THE DELETION
MEASURED.**  `mcz`'s uncompute used to be `.inv (.call "andChain" …)` — TWO nodes, and
`instantiate` spends one fuel level per node, so the reversal cost a level of its own.  It is now
`.call "!rev!andChain" …`: ONE node, resolved in one step, because the direction rides on the name
rather than on a wrapper.  Measured, not argued — `comReady` first holds at 12. -/
theorem grover_fuel_threshold :
    (Circ.instantiate groverGenv [] 11 (groverEnv 4 1 9 4 8) groverProg).comReady = false
      ∧ (Circ.instantiate groverGenv [] 12 (groverEnv 4 1 9 4 8) groverProg).comReady = true
      ∧ (groverElab 4 1 9 4 8).comReady = true := by
  refine ⟨by rfl, by rfl, by rfl⟩

/-- **DISJUNCT 3 OF `grover_N_false_at`, DISCHARGED.**  The unelaborated program is not
`comReady`. -/
theorem grover_prog_is_not_comReady : groverProg.comReady = false := by rfl

/-- **`W` IS SATISFIABLE, AND IT IS SATISFIED AT THE POINT `N` USES.**  `LoweringCert`'s lesson:
a precondition nothing can meet blocks every defect by blocking everything, so the bar has to be
shown to admit something.  `dim = 6`, `n = 2`, `s = 3`, `anc = 2`, `rec = 2` is exactly
`groverNmoves`'s configuration — the sharp point where Grover is exact. -/
theorem grover_W_is_inhabited : GroverW 6 2 1 3 2 2 ∧ groverW 6 (groverEnv 2 1 3 2 2) :=
  have h : GroverW 6 2 1 3 2 2 :=
    GroverW.mk (by omega) (by omega) (by omega) (by omega) (by omega)
  ⟨h, ⟨2, 1, 3, 2, 2, rfl, h⟩⟩

/-- **AND THE INHABITATION ABOVE IS AT THE ONE POINT WHERE THE EXERCISE IS COMPILED AWAY.**
At `n = 2` the `ite` erases the AND chain, the ancilla band, the `.inv` and every Toffoli, so
`grover_W_is_inhabited` witnesses `W` at a point where `groverA` is `∀ j < 0` and `hanc`/`hrec`
constrain a parameter the circuit never reads (the `#guard` block below).  This is the same
`W`, inhabited at `n = 4`, where the chain, the two ancillas `[4,6)` and the `.inv` are all LIVE
and the elaborate carries `4·k·(n−2) = 8` Toffoli.

`dim` MOVED FROM `12` TO `16` — the record band of this configuration is `[rec+n, rec+2n)`
= `[12,16)`, not `[8,12)` (see `GroverW.hdim`).  `12` no longer satisfies `W` here; `16` is the
least width that does.  The chain / ancilla / Toffoli content of the point is unchanged. -/
theorem grover_W_is_inhabited_with_a_live_chain :
    GroverW 16 4 1 9 4 8 ∧ groverW 16 (groverEnv 4 1 9 4 8) :=
  have h : GroverW 16 4 1 9 4 8 :=
    GroverW.mk (by omega) (by norm_num) (by omega) (by omega) (by omega)
  ⟨h, ⟨4, 1, 9, 4, 8, rfl, h⟩⟩

/-- **…and it is not `True`.**  Five configurations, one per field of `GroverW`:
`n = 1` (`mcz` reads the out-of-band wire `1`); an `s` too wide for the input band (`hs` is
decorative, see `GroverW.hs`); an ancilla band colliding with the input band; a record base below
the top of the ancilla band; and a record band running off the end of `dim`. -/
theorem grover_W_separates :
    ¬ GroverW 6 1 1 1 1 2 ∧ ¬ GroverW 6 2 1 4 2 4 ∧ ¬ GroverW 8 3 1 7 2 5
      ∧ ¬ GroverW 9 3 1 5 4 4 ∧ ¬ GroverW 5 2 1 3 2 2 :=
  ⟨fun h => by have := h.hn; omega,
   fun h => by have := h.hs; omega,
   fun h => by have := h.hanc; omega,
   fun h => by have := h.hrec; omega,
   fun h => by have := h.hdim; omega⟩

-- `hs : s < 2^n` IS DECORATIVE — the compiled proof.  `13 ≥ 2^3` and `25 ≥ 2^4` both VIOLATE the
-- clause, and both elaborate to the SAME TERM as an admitted `s`.  The elaborate reads `s` only
-- through `GPred.testBit s i` for `i < n`, and `recProj` likewise, so every obligation in this file
-- at `s` is the same proposition as at `s % 2^n`.  Dropping `hs` would change no truth value.
#guard groverElab 3 2 5 3 6 = groverElab 3 2 13 3 6
#guard groverElab 4 1 9 4 8 = groverElab 4 1 25 4 8
#guard Circ.cost? (groverEnv 3 2 13 3 6) [] (groverElab 3 2 13 3 6) = some (groverCost 3 2 13)

-- `anc` IS AN UNREAD PARAMETER AT `n = 2` — the compiled proof, and the reason
-- `grover_W_is_inhabited` and `groverNmoves` are not enough on their own.  Moving `anc` from `2` to
-- `99` changes NOTHING at `n = 2`, and changes the term at `n = 3`.  `Circ.wires` at `n = 2` is
-- `{0,1,4,5}` — the ancilla wire `2` never appears — and the Toffoli count there is `0`.
#guard groverElab 2 1 3 2 2 = groverElab 2 1 3 99 2
#guard ¬ (groverElab 3 1 5 3 6 = groverElab 3 1 5 99 6)
#guard (Circ.cost? (groverEnv 2 1 3 2 2) [] (groverElab 2 1 3 2 2)).map Cost.toff = some 0
#guard (Circ.cost? (groverEnv 3 1 5 3 6) [] (groverElab 3 1 5 3 6)).map Cost.toff = some 4

-- THE MASK COUNTER, PINNED.  `zeroBits` is the only place `R` depends on the marked string,
-- so a wrong reading of it would silently shift every Clifford count.
#guard zeroBits 3 2 = 0
#guard zeroBits 0 2 = 2
#guard zeroBits 5 3 = 1
#guard zeroBits 9 4 = 2

-- THE CLOSED FORM, PINNED AT FIVE PARAMETER POINTS (`n = 2,3,4`; `k = 0,1,2`; `s` with 0, 1 and
-- 2 zero bits).  `#guard` at small scale is the sanity check the spec is NOT stated as
-- (`SPEC_NORM.md` rule 1) — `grover_R_count` below is the claim.
#guard Circ.cost? (groverEnv 2 1 3 2 2) [] (groverElab 2 1 3 2 2) = some (groverCost 2 1 3)
#guard Circ.cost? (groverEnv 2 1 0 2 2) [] (groverElab 2 1 0 2 2) = some (groverCost 2 1 0)
#guard Circ.cost? (groverEnv 3 1 7 3 4) [] (groverElab 3 1 7 3 4) = some (groverCost 3 1 7)
#guard Circ.cost? (groverEnv 3 2 5 3 6) [] (groverElab 3 2 5 3 6) = some (groverCost 3 2 5)
#guard Circ.cost? (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = some (groverCost 4 1 9)
#guard Circ.cost? (groverEnv 4 0 9 4 8) [] (groverElab 4 0 9 4 8) = some (groverCost 4 0 9)

-- …AND BEYOND THE ORIGINAL SIX.  The closed form was pinned only at `n ≤ 4`, `k ≤ 2`; these are
-- the points an adversarial pass added, including a `k` well above `n` and an all-zero `s`.
#guard Circ.cost? (groverEnv 5 3 21 5 10) [] (groverElab 5 3 21 5 10) = some (groverCost 5 3 21)
#guard Circ.cost? (groverEnv 6 2 40 6 12) [] (groverElab 6 2 40 6 12) = some (groverCost 6 2 40)
#guard Circ.cost? (groverEnv 7 1 100 7 14) [] (groverElab 7 1 100 7 14) = some (groverCost 7 1 100)
#guard Circ.cost? (groverEnv 3 5 5 3 6) [] (groverElab 3 5 5 3 6) = some (groverCost 3 5 5)
#guard Circ.cost? (groverEnv 4 4 0 4 8) [] (groverElab 4 4 0 4 8) = some (groverCost 4 4 0)

-- THE `R` FALSIFIER OF `N` (disjunct 6), COMPILED: the cost at `s = 9` is NOT the cost at
-- `s = 0`.  Without this `N` says nothing whatever about the resource rail.
#guard ¬ (groverCost 4 1 9 = groverCost 4 1 0)
#guard ¬ (Circ.cost? (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = some (groverCost 4 1 0))

-- AND THE DEPTH CLAIM, AT THE SAME POINTS: depth = Toffoli count, width ≤ 1.
#guard toffoliDepth (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = 4 * 1 * (4 - 2)
#guard maxLayerWidth (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) ≤ 1
#guard toffoliDepth (groverEnv 3 2 5 3 6) [] (groverElab 3 2 5 3 6) = 4 * 2 * (3 - 2)
#guard maxLayerWidth (groverEnv 3 2 5 3 6) [] (groverElab 3 2 5 3 6) ≤ 1
#guard toffoliDepth (groverEnv 5 3 21 5 10) [] (groverElab 5 3 21 5 10) = 4 * 3 * (5 - 2)
#guard maxLayerWidth (groverEnv 5 3 21 5 10) [] (groverElab 5 3 21 5 10) ≤ 1
#guard toffoliDepth (groverEnv 6 2 40 6 12) [] (groverElab 6 2 40 6 12) = 4 * 2 * (6 - 2)
#guard maxLayerWidth (groverEnv 6 2 40 6 12) [] (groverElab 6 2 40 6 12) ≤ 1
-- THIS ONE IS `0 = 0` AND CARRIES NO INFORMATION — kept only to mark that it does not.
#guard toffoliDepth (groverEnv 2 1 3 2 2) [] (groverElab 2 1 3 2 2) = 4 * 1 * (2 - 2)

-- WHY THAT GUARD IS UNINFORMATIVE, AND WHY `R_depth` MUST STAY ON THE ELABORATE.
-- `Layering.toffoliDepth` returns `0` — NOT `none` — on a term it cannot walk.  On the
-- call-bearing SOURCE program it reports `0` while the real Toffoli depth at that point is `8`; the
-- partial evaluate and the elaborate both report `8`.  So the `n = 2` guard above is satisfied by a
-- REFUSAL exactly as by a correct walk, and a depth line on an unelaborated term could be silently
-- wrong.  Residual (c).
#guard toffoliDepth (groverEnv 4 1 9 4 8) [] groverProg = 0
#guard toffoliDepth (groverEnv 4 1 9 4 8) [] (Circ.pevalAt groverGenv [] [] 64 groverProg) = 8
#guard toffoliDepth (groverEnv 4 1 9 4 8) [] (groverElab 4 1 9 4 8) = 8

-- THE `n = 1` / `n = 0` DEGENERACIES OF SHARPENING 6 ARE REAL, NOT ASSUMED: at `n ≤ 1` the
-- `mcz` gadget emits `CZ 0 1`, a gate that reads wire `1` — outside an input band of width `n`.
-- (That is why `2 ≤ n` is in `W`; it is NOT why the formula fails, because it does not fail.)
#guard (Circ.instantiate groverGenv [] 32 (groverEnv 1 1 1 1 2) groverProg).comReady = true
#guard 1 ∈ Circ.wires (groverEnv 1 1 1 1 2) [] (Circ.instantiate groverGenv [] 32
          (groverEnv 1 1 1 1 2) groverProg)

/-! ## §8. The five obligations, named per `SPEC_NORM.md` §7

Each is the record's field type at Grover's field values.  A proof lane turns each `def … : Prop`
into a `theorem` of the same name-stem. -/

/-- **`grover_W`** — at every `W`-admitted point the program LOWERS and the lowering DOES SOMETHING
(`GadgetSpec.lowers`), and no loop is empty (`GadgetSpec.loopsLive`).  The second conjunct is
vacuous here; see residual (b). -/
def grover_W : Prop :=
  ∀ (dim : Nat) (env : VarEnv), groverW dim env →
    (∃ C : BaseCom dim,
        (elabAt groverGenv [] (groverFuel env) env groverProg).toBaseCom [] dim env 0 = some C
          ∧ 0 < comOps C)
      ∧ loopsRun [] env (elabAt groverGenv [] (groverFuel env) env groverProg) = true

/-- **`grover_S`** — the exact amplitude law, on the program's own lowering. -/
def grover_S : Prop :=
  ∀ (dim : Nat) (env : VarEnv), groverW dim env → ∀ C : BaseCom dim,
    (elabAt groverGenv [] (groverFuel env) env groverProg).toBaseCom [] dim env 0 = some C →
      groverS dim env C

/-- **`grover_A`** — the ancillas are clean after every diffusion. -/
def grover_A : Prop := ∀ (dim : Nat) (env : VarEnv), groverW dim env → groverA dim env

/-- **`grover_R_count`** — the DISCHARGEABLE resource rail: the shipped concrete cost walk on the
elaborate equals the closed form at EVERY parameter point.  Independent of `S`/`A`: it mentions no
`BaseCom`, no `dim` and no state. -/
def grover_R_count : Prop :=
  ∀ n k s anc rec : Nat, 2 ≤ n →
    Circ.cost? (groverEnv n k s anc rec) [] (groverElab n k s anc rec) = some (groverCost n k s)

/-- **`grover_R_count_symbolic` — DISCHARGED** by `FormalRV.Examples.Grover.SClose.grover_R_holds`.
`GadgetSpec.R_holds`'s exact shape AT `rknown := []`: `grover_symbolic_cost_is_available` shows the
symbolic walk succeeds there, and `GroverSClose` §8 proves the resulting `CostExpr` evaluates to
`groverCost n k s` at every parameter point with `2 ≤ n`.  Stated rather than omitted, because a
residual that is not in the build is a residual that gets forgotten — and this one got closed.

**DO NOT "CLOSE" THIS BY MOVING `rknown`.**  `grover_symbolic_cost_needs_no_rknown_pin` shows
`rknown := [("n", 2)]` makes the first conjunct TRUE — by folding the multi-control away.  What
still fails there is `groverRcount`'s `∀ n ≥ 2`; a lane that ALSO weakens `R_count` to the `n = 2`
slice gets a green `GadgetSpec` claiming a five-qubit Grover costs zero Toffoli.  The `∀ n ≥ 2` in
`groverRcount` is the only thing standing between this record and that. -/
def grover_R_count_symbolic : Prop :=
  ∃ ce : CostExpr, Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg) = some ce
    ∧ groverRcount ce

/-! ### Calibration for `grover_R_count_symbolic` — the closed form agrees with the symbolic
walk at eight spread parameter points, now that the walk exists.

THIS IS NOT THE SPEC AND MUST NOT BE READ AS ONE (`SPEC_NORM.md` rule 1): `groverRcount` demands
the equality at EVERY `n k s` with `2 ≤ n`, and eight points are eight points.  What they are for is
calibration — before the widening the symbolic walk was `none`, so there was no `ce` to compare
anything against and no way to tell a wrong closed form from an unreachable one.  Now there is.

THE TWO `n = 2` ROWS ARE THE INTERESTING ONES: there `mcz`'s compile-time `ite (nonzero (n−2))`
takes the CHAIN-FREE `CZ 0 1` branch, so the Toffoli terms vanish — and `groverCost`'s
`4·k·(n−2)` vanishes with them.  A parametric proof must case-split exactly there.

AND THE ARITHMETIC IS ℕ: at `n = 2` the factor `n − 2` is `0` by truncation, not by cancellation,
which is why `2 ≤ n` is a hypothesis of `groverRcount` and not a convenience. -/
private def groverRcountAt (n k s : Nat) : Bool :=
  (Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg)).map
      (fun ce => CostExpr.eval (groverEnv n k s (n + 1) (2 * n + 2)) [] ce)
    == some (groverCost n k s)

#guard groverRcountAt 2 1 3
#guard groverRcountAt 2 2 1
#guard groverRcountAt 3 1 5
#guard groverRcountAt 3 2 0
#guard groverRcountAt 4 1 9
#guard groverRcountAt 4 3 6
#guard groverRcountAt 5 1 21
#guard groverRcountAt 6 2 40

-- ATTRIBUTABLE NEGATIVE CONTROL — the guards above are not satisfied by just any closed form.
-- Shifting the iteration count by one makes the comparison FALSE at a point where the correct form
-- holds, so the eight `#guard`s are discriminating rather than decorative.
#guard ((Circ.costSym (Circ.pevalAt groverGenv [] [] 64 groverProg)).map
          (fun ce => CostExpr.eval (groverEnv 4 1 9 5 10) [] ce)
        == some (groverCost 4 2 9)) = false

/-- **`grover_R_depth`** — depth equals the Toffoli count; no layer holds two gates. -/
def grover_R_depth : Prop := groverRdepth

/-- **`grover_N`** — a state the gadget moves, AND all three named falsifying configurations are
genuinely false. -/
def grover_N : Prop := groverNmoves ∧ ¬ groverNfalse

/-! ## §9. The assembler — the check that §8 really is `GadgetSpec`

It compiles TODAY, with no `sorry`: the seven obligations are hypotheses, not axioms, and their
types are the record's field types at Grover's field values.  A missing or mis-quantified line
below would be a TYPE ERROR here, which is the whole point of turning prose into a record.

**AND IT IS NOW APPLIED, AT THE FIELD VALUES CHOSEN BELOW, WITH ZERO HYPOTHESES.**
`FormalRV/QParamSpec/FormalRV.Examples.Grover.SClose.lean` §9's `groverSpecFull` is this record with all six obligations
supplied by name — `grover_R_holds` (§8 there) discharges `hRsym` at `rknown := []`, the honest
point, with `groverRcount`'s `∀ n k s anc rec, 2 ≤ n` intact.

**THIS BLOCK USED TO SAY "It can never be APPLIED at the field values chosen below" AND THAT
WAS WRONG TWICE OVER.**  It was already stale when written — `rknown := []` makes `hRsym`
REACHABLE (`grover_symbolic_cost_is_available`, §7), which is the opposite of unreachable — and it
is now refuted outright by a proof.  What remains TRUE and load-bearing is the warning below
`grover_R_count_symbolic`: `rknown` is a FIELD, pinning the loop bound `n := 2` in it folds the
multi-control away (`grover_symbolic_cost_needs_no_rknown_pin`), and the `∀ n ≥ 2` in
`groverRcount` is the only thing standing between this record and a green claim that a five-qubit
Grover costs zero Toffoli.  `rknown := []` stays. -/
noncomputable def groverSpec
    (hW : grover_W) (hS : grover_S) (hA : grover_A)
    (hRsym : grover_R_count_symbolic) (hRd : grover_R_depth)
    (hN : grover_N) : GadgetSpec where
  name        := "grover"
  prog        := groverProg
  genv        := groverGenv
  aenv        := []
  fuel        := groverFuel
  W           := groverW
  S           := groverS
  lowers      := fun dim env h => (hW dim env h).1
  loopsLive   := fun dim env h => (hW dim env h).2
  S_holds     := hS
  A           := groverA
  A_holds     := hA
  rknown      := []
  rfuel       := 64
  R_count     := groverRcount
  R_holds     := hRsym
  R_depth     := groverRdepth
  R_depth_holds := hRd
  N_moves     := groverNmoves
  N_moves_holds := hN.1
  N_false_at  := groverNfalse
  N_refuted   := hN.2

/-- …and the assembled spec really carries THE program, not a lookalike. -/
theorem groverSpec_prog
    (hW : grover_W) (hS : grover_S) (hA : grover_A)
    (hRsym : grover_R_count_symbolic) (hRd : grover_R_depth) (hN : grover_N) :
    (groverSpec hW hS hA hRsym hRd hN).prog = FormalRV.QParamSpec.Programs.grover := rfl

#verify_clean FormalRV.Examples.Grover.Spec.grover_symbolic_cost_is_available
#verify_clean FormalRV.Examples.Grover.Spec.grover_symbolic_cost_needs_no_rknown_pin
#verify_clean FormalRV.Examples.Grover.Spec.grover_loopsLive_is_vacuous
#verify_clean FormalRV.Examples.Grover.Spec.grover_zero_trip_guard_is_alive_at_source
#verify_clean FormalRV.Examples.Grover.Spec.grover_fuel_threshold
#verify_clean FormalRV.Examples.Grover.Spec.grover_prog_is_not_comReady
#verify_clean FormalRV.Examples.Grover.Spec.grover_W_is_inhabited
#verify_clean FormalRV.Examples.Grover.Spec.grover_W_is_inhabited_with_a_live_chain
#verify_clean FormalRV.Examples.Grover.Spec.grover_W_separates
#verify_clean FormalRV.Examples.Grover.Spec.groverSpec_prog

end FormalRV.Examples.Grover.Spec
