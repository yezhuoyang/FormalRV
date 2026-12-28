import FormalRV.QParamSpec.Norm
import FormalRV.QParamSpec.Programs
-- Reuse, not rebuild: `circDepth` is the repo's own ASAP depth model, whose docstring
-- (`FormalRV/QParam/ExH_QFT.lean`) says in as many words that it is "the merge the depth clause of
-- `R` requires".  Verified green at head before importing.
import FormalRV.QParam.ExH_QFT
-- Reuse: `outcomeProb` is the repo's Born read-off over `c_eval` output, and `pureOf` is its
-- basis state.  §3 generalises `outcomeProb` from one wire to a band and proves the two agree.
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail
-- the core's band projector, Born read-off and `|−⟩` projector, which §13 ties DJ's spellings to.
import FormalRV.QParamSpec.QParam.QParamBridge
-- the `|−⟩` state `minusAt` and its kickback lemmas, which §12.5 builds on.
import FormalRV.QParamSpec.Basis.MinusKickback
import FormalRV.QParamSpec.Basis.CostAlgebra
import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation

/-!
# Deutsch–Jozsa spec: the program and the spec fields

This part fixes `djProg`, its environment readers (`djN`, `djA`, `djRec`, `djRecBase`) and fuel, and
proves the promise as a theorem (`dj_promise`, through `djF_exists_set_bit` and `djF_balanced`). It
defines the record's fields: well-formedness `dj_W`, the read-off `probAllRecordsZero` over the
record projector `recProj`, the semantic action `dj_S`, ancilla cleanliness `dj_A` with `minusProj`,
the resource lines `dj_R_count` and `dj_R_depth`, and the non-vacuity clauses `dj_N_moves` and
`dj_N_false_at`. `DJObligations` lists the obligations and `djSpec` assembles the record; the part
ends with the two vacuity findings as compiled facts, the `#guard` sanity checks and the verifier
gate over what it states.
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.DJ.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.QParam (elabAt)
open FormalRV.QParam.ExH (circDepth)
open FormalRV.Shor.Program.Layering (opSupports)
open FormalRV.Shor.ProgramAdapters.CircBornRail (outcomeProb)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)
open FormalRV.QParamSpec.Basis (minusAt minusAt_update_self cnot_minusAt z_minusAt x_minusAt)
open Matrix

/-! ## §0. The object under spec, and its three parameters

`djProg` is an `abbrev` of `FormalRV.QParamSpec.Programs.dj`, not a copy.  One program, one place
(`SPEC_NORM.md` rule 4); `djSpec_prog` (§8) pins the identity by `rfl`. -/

/-- **The circuit.**  `dj` in `FormalRV/QParamSpec/Programs.lean`. -/
abbrev djProg : Circ := FormalRV.QParamSpec.Programs.dj

/-- **Where its one `call` resolves.**  `djOracle` is an entry of `exerciseGadgets` in
`FormalRV/QParamSpec/Oracles.lean`. -/
abbrev djGenv : GadgetEnv := FormalRV.QParamSpec.Oracles.exerciseGadgets

/-- The input-band width, read out of the environment exactly as the program reads it. -/
def djN (env : VarEnv) : Nat := (GExpr.var "n").eval env []
/-- The secret.  A number, not an opaque oracle environment — that is the point of §1. -/
def djA (env : VarEnv) : Nat := (GExpr.var "a").eval env []
/-- The `rec` parameter.  It is not the base of the record band.  `DJLegacy.prog` declares
    `program[q: rec + n, c: n]`: `rec + n` is the program's qubit width and `c` is a private,
    0-based classical register that `FormalRV/QParamSpec/Parser.lean` places immediately above it.
    So `rec` is the width of the data-plus-padding band and the records start at `rec + n`.  Use
    `djRecBase`, never `djRec`, wherever a wire is meant. -/
def djRec (env : VarEnv) : Nat := (GExpr.var "rec").eval env []

/-- **The base of the record band, on the device.**  Record slot `i` is the physical wire
    `djRecBase env + i` — the surface's `measure i -> c[i]` resolved against `q: rec + n`.

    Every claim in this file about a record wire reads `djRecBase env + i`, not `djRec env + i`.
    The difference is an offset, not a mechanism: `recBandAssign`, `recBand_minusAt`, `recStep`,
    `probAllRecordsZero` and `sched_recordBand` all take the band base as a parameter; only what
    DJ passes for it differs. -/
def djRecBase (env : VarEnv) : Nat := djRec env + djN env

/-- Elaboration fuel.  A constant, and that is a claim: `Circ.instantiate` unrolls a loop at one
    fuel level (`Circ.runOnC` in `FormalRV/QParam/GateLang/GuardsAndSemantics.lean`, the `foldl`
    passes `fuel` unchanged into the body), so the fuel this program needs is bounded by its AST
    depth and does not grow with `n`.  `64` is the same figure `FormalRV/QParamSpec/DJ.lean:32`
    already uses; the `lowers` obligation is what checks it. -/
def djFuel : VarEnv → Nat := fun _ => 64

/-! ## §1. The promise is a theorem, not a hypothesis

`djOracle` is defined (an entry of `exerciseGadgets` in `FormalRV/QParamSpec/Oracles.lean`): one
`CX i n` for each `i < n` with bit `i` of `a` set.  So the function it realises is the 𝔽₂-linear
functional `f_a(x) = ⟨a, x⟩ mod 2`, and the Deutsch–Jozsa promise — *constant or balanced* — is a
fact about a number.

This is where the spec is strongest, and it is also where `W5` (`a < 2ⁿ`) earns its place: the
oracle loop only tests bits below `n`, so `a = 2ⁿ` is a nonzero secret realising the constant
function.  §7 turns that into the falsifying configuration. -/

/-- `f_a(x) = ⟨a, x⟩ mod 2` over the low `n` bits — the function `djOracle` realises.
    Structural, not a `foldl`, so induction on `n` is available to the proof lane. -/
def djF : Nat → Nat → Nat → Bool
  | 0,     _, _ => false
  | (k+1), a, x => xor (a.testBit k && x.testBit k) (djF k a x)

/-- **Proved — the constant half.**  `a = 0 ⟹ f_a ≡ 0`. -/
theorem djF_zero (n x : Nat) : djF n 0 x = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [djF, ih]

/-! ### §1.1–§1.3 — the three lemmas the balanced half needs.

Bit order.  `dj_S` (§4) reads the record band through `recProj` (§3), a product of per-wire
projectors, and a conjunction over wires is invariant under any relabelling of them, so `dj_S`
carries no bit-order convention and needs no endianness bridge.  The one convention is that
`djF n a x` reads bit `i` of `x` for wire `i`, exactly as the oracle's
`GPred.testBit (var "a") (var "i")` (`Oracles.lean`) does; that agreement is what `S_holds`
consumes.  The promise below is also unaffected by any relabelling of the input wires, because a
relabelling is a bijection of `range (2ⁿ)`. -/

/-- **§1.1 — `djF n a` reads only the low `n` bits of its argument.**  Needed twice below, and it
    is also the formal content of "the oracle loop runs over `i < n`". -/
theorem djF_congr (a : Nat) : ∀ (n x y : Nat), (∀ i, i < n → x.testBit i = y.testBit i) →
    djF n a x = djF n a y := by
  intro n
  induction n with
  | zero => intro x y _; rfl
  | succ k ih =>
      intro x y h
      simp only [djF]
      rw [h k (Nat.lt_succ_self k), ih x y (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- **§1.2 — the involution flips the value.**  At any set bit `j < n` of the secret,
    `x ↦ x ^^^ 2ʲ` negates `f_a`.  This is the whole content of "a nonzero 𝔽₂-linear functional is
    2-to-1": the map is a fixed-point-free involution of `range (2ⁿ)` exchanging the two fibres. -/
theorem djF_flip (a : Nat) : ∀ (n j x : Nat), j < n → a.testBit j = true →
    djF n a (x ^^^ 2 ^ j) = ! djF n a x := by
  intro n
  induction n with
  | zero => intro j x hj _; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro j x hj ha
      have hbits : ∀ i, i ≠ j → (x ^^^ 2 ^ j).testBit i = x.testBit i := by
        intro i hi
        rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (Ne.symm hi), Bool.xor_false]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hk : (x ^^^ 2 ^ j).testBit k = x.testBit k := hbits k (by omega)
        simp only [djF, hk, ih j x hlt ha]
        cases (a.testBit k && x.testBit k) <;> cases (djF k a x) <;> rfl
      · subst heq
        have hself : (x ^^^ 2 ^ j).testBit j = ! x.testBit j := by
          rw [Nat.testBit_xor, Nat.testBit_two_pow_self]
          cases x.testBit j <;> rfl
        have hrest : djF j a (x ^^^ 2 ^ j) = djF j a x :=
          djF_congr a j _ _ (fun i hi => hbits i (by omega))
        simp only [djF, hself, hrest, ha]
        cases x.testBit j <;> cases (djF j a x) <;> rfl

/-- **§1.3 — why `W5` is a `W` clause.**  A nonzero secret that fits in `n` bits has a set bit
    below `n` — and the oracle loop only reads bits below `n`.  Drop `a < 2ⁿ` and this fails: `§7`'s
    `a = 2` at `n = 1` is nonzero with no set bit in range, so §1.2 has no `j` to work with. -/
theorem djF_exists_set_bit (a n : Nat) (h0 : a ≠ 0) (hlt : a < 2 ^ n) :
    ∃ j, j < n ∧ a.testBit j = true := by
  by_contra hcon
  apply h0
  refine Nat.eq_of_testBit_eq (fun i => ?_)
  rw [Nat.zero_testBit]
  by_cases hi : i < n
  · by_contra hb
    exact hcon ⟨i, hi, by simpa using hb⟩
  · exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **Proved — the balanced half.**  `0 < n`, `a < 2ⁿ`, `a ≠ 0 ⟹ |f_a⁻¹(1)| = 2ⁿ⁻¹`.

    The fibre over `1` and the fibre over `0` are exchanged by `x ↦ x ^^^ 2ʲ` (§1.2), which is
    injective and maps `range (2ⁿ)` into itself (`Nat.xor_lt_two_pow`), so the two have equal
    cardinality and sum to `2ⁿ`. -/
theorem djF_balanced (n a : Nat) (hn : 0 < n) (hlt : a < 2 ^ n) (h0 : a ≠ 0) :
    ((Finset.range (2 ^ n)).filter (fun x => djF n a x = true)).card = 2 ^ (n - 1) := by
  obtain ⟨j, hjn, hja⟩ := djF_exists_set_bit a n h0 hlt
  have h2j : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by omega) hjn
  have hinv : ∀ x : Nat, (x ^^^ 2 ^ j) ^^^ 2 ^ j = x := by
    intro x; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hinj : Function.Injective (fun x : Nat => x ^^^ 2 ^ j) := by
    intro x y hxy
    have h := congrArg (fun z => z ^^^ 2 ^ j) hxy
    simpa [hinv] using h
  have himg : (Finset.range (2 ^ n)).filter (fun x => ¬ (djF n a x = true))
      = ((Finset.range (2 ^ n)).filter (fun x => djF n a x = true)).image
          (fun x => x ^^^ 2 ^ j) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hy, hfy⟩
      refine ⟨y ^^^ 2 ^ j, ⟨Nat.xor_lt_two_pow hy h2j, ?_⟩, hinv y⟩
      rw [djF_flip a n j y hjn hja]
      simpa using hfy
    · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
      refine ⟨Nat.xor_lt_two_pow hx h2j, ?_⟩
      rw [djF_flip a n j x hjn hja, hfx]
      simp
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ n))
      (fun x => djF n a x = true)
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_range] at hsum
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
  omega

/-- **The spec line, kept as a citable `Prop`** — and now discharged immediately below.  It was a
    field of `DJObligations` in the first draft of this file; that field is gone. -/
def dj_promise_balanced : Prop :=
  ∀ n a : Nat, 0 < n → a < 2 ^ n → a ≠ 0 →
    ((Finset.range (2 ^ n)).filter (fun x => djF n a x = true)).card = 2 ^ (n - 1)

/-- **Proved.** -/
theorem dj_promise_balanced_holds : dj_promise_balanced := djF_balanced

/-- **The Deutsch–Jozsa promise, in one statement, and as an iff.**

    Under `W1` (`0 < n`) and `W5` (`a < 2ⁿ`) — and under nothing else —
    * `f_a` is constant **iff** `a = 0`, and
    * otherwise it is exactly balanced.

    The `↔` is the strengthening that matters: the textbook promise is a disjunction assumed of an
    opaque oracle, and here it is a dichotomy proved of the defined one, with the decision problem
    identified — "is the black box constant?" *is* "is `a = 0`?".  That is what makes `S` (§4) a
    statement about Deutsch–Jozsa rather than about an arbitrary circuit.

    Both hypotheses are `W` clauses, and neither is removable: without `0 < n` the function is the
    empty one (constant and vacuously "balanced" at `2⁻¹ = 1`… `2^(0-1) = 2^0 = 1 ≠ 0`, so the
    balanced arm is outright false at `n = 0`); without `a < 2ⁿ`, `§7`'s configuration is a
    counterexample to the forward direction. -/
theorem dj_promise (n a : Nat) (hn : 0 < n) (ha : a < 2 ^ n) :
    ((∀ x, djF n a x = false) ↔ a = 0)
      ∧ (a ≠ 0 → ((Finset.range (2 ^ n)).filter (fun x => djF n a x = true)).card =
      2 ^ (n - 1)) := by
  refine ⟨⟨fun hconst => ?_, fun h0 x => by subst h0; exact djF_zero n x⟩,
          fun h0 => djF_balanced n a hn ha h0⟩
  by_contra h0
  have hcard := djF_balanced n a hn ha h0
  have hpos : 0 < ((Finset.range (2 ^ n)).filter (fun x => djF n a x = true)).card := by
    rw [hcard]; exact pow_pos (by omega) (n - 1)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hx
  have h1 := hx.2
  rw [hconst x] at h1
  exact Bool.noConfusion h1

/-! ## §2. `W` — well-formedness.  highest priority, and five clauses

Each clause is here because without it the rest of the spec is about a different operator.  The
`SPECS.md` prose had three of the five; `W2`/`W3` are new (see the delta table in the module
docstring). -/

/-! ### `dj_W dim env` — the precondition, as the record's `W` field.

    * `W1  0 < n`      — at `n = 0` every loop is zero-trip, the program elaborates to `X(0) ⨾ H(0)`
                         and no record is ever written (`§9`, compiled).  `S` would then be a claim
                         about an empty band, which `recProj` reports as `1` unconditionally.
    * `W2  n + 1 ≤ dim` — the data band `[0,n]` fits.  `BaseUCom.proj q dim b` at `q ≥ dim` is not
                         the projector `S`/`A` are about, so this is a precondition of meaning.
    * `W3  rec + n + n ≤ dim` — the record band `[rec+n, rec+2n)` (`djRecBase`) fits, same
                         reason.
    * `W4  n < rec`     — records disjoint from the data band `[0,n]`.  Without it the readout
                         cell `mzInto i (rec+n+i)` collides with the data band: at `rec = 0` slot
                         `i` is wire `n + i`, so slot `0` aliases the target (`§10`,
                         `#guard`-shown).
    * `W5  a < 2ⁿ`      — the secret lives in the band the oracle reads.  The load-bearing one:
                         drop it and `f_a` can be constant with `a ≠ 0`, which falsifies `S`
                         outright (`§7`).

    Note `djN`/`djA`/`djRec` return `0` for an unbound name, so `W1` already forces `env` to bind
    `"n"`; no separate "env is well-formed" clause is needed.

    The five clauses are not written in Lean.  They are the `requires` line of `DJLegacy.spec`'s
    `spec program:` block, and `dj_requires` below is that line's parse (`spec_def`, the same
    mechanism as `prog_def dj`).  `dj_W` is the `holds` of it under the one interpreter, so the
    precondition and the circuit it is a precondition for come from one text.  `dj_W_eq` pins the
    clauses above to it by `Iff.rfl`: the two are definitionally equal, not merely equivalent. -/
spec_def dj_requires from "FormalRV/Examples/DJ/DJLegacy.spec" for "program"

/-- **`dj_W dim env` — the precondition, as the record's `W` field.**  The `holds` of the parsed
    `requires`; see the five clauses above and in the `.prog` file. -/
def dj_W (dim : Nat) (env : VarEnv) : Prop := dj_requires.holds dim env []

/-- **The pin: the parsed precondition is the one this file always proved under.**

    `Iff.rfl` — so it is a defeq, not an equivalence, and every consumer that projects `dj_W`
    (`hw.1`, `hw.2.2.2.2`) or `show`s it at a closed environment keeps working untouched.

    Where it is needed explicitly.  An `obtain ⟨…⟩ := hw` gets its hypotheses' stated types from
    whnf of `dj_W dim env`, which names `GExpr.eval (("dim", dim) :: env) …` rather than `djN env`.
    Those are defeq, but `omega` matches atoms syntactically, so an `obtain` whose result feeds
    `omega` must go through `(dj_W_eq _ _).mp` to recover the `djN`/`djRec`/`djRecBase` spelling.
    Four sites below do exactly that, and it is the whole cost of the migration. -/
theorem dj_W_eq (dim : Nat) (env : VarEnv) :
    dj_W dim env ↔
      (0 < djN env
       ∧ djN env + 1 ≤ dim
       ∧ djRecBase env + djN env ≤ dim
       ∧ djN env < djRec env
       ∧ djA env < 2 ^ djN env) := Iff.rfl

/-! ## §3. The one definition this lane adds — and it is a merge, not a rail

`FormalRV/QParamSpec/Norm.lean` records the residual: *"`S` for a measured program has no helper
yet … `FormalRV/QParam/` ships no probability read-off"*.  That is half right.
`outcomeProb` in `FormalRV/Shor/ProgramAdapters/Semantics/Measured/CircBornRail.lean` does ship one
—

    `outcomeProb dim ρ n b = (Tr (P_b ρ P_bᴴ)).re`

— over exactly the objects `c_eval` produces.  It is single-wire, and Deutsch–Jozsa reads `n` wires
jointly, which is not the product of the marginals.  So the only thing added here is the band
generalisation, with the same formula, the same projector `BaseUCom.proj` and the same `.re`.

`probAllRecordsZero_one` proves the two agree at one wire.  That is the evidence that this is an
extension of the canonical read-off and not a second one. -/

/-- The projector onto "every wire of `[rec, rec+n)` reads `0`".

    `List.prod`, not `Finset.prod`: matrix multiplication is not commutative, so `∏` over a `Finset`
    does not typecheck.  The factors do commute (distinct wires), which is why the order is
    immaterial — but that is a theorem, not a typeclass. -/
noncomputable def recProj (dim rec n : Nat) : Square dim :=
  ((List.range n).map (fun i => BaseUCom.proj (rec + i) dim false)).prod

/-- **The joint born read-off.**  `Tr(P ρ Pᴴ)`, exactly `CircBornRail.outcomeProb`'s formula with
    the one-wire projector replaced by the band projector. -/
noncomputable def probAllRecordsZero (dim : Nat) (ρ : DensityMat dim) (rec n : Nat) : ℝ :=
  (Matrix.trace (recProj dim rec n * ρ * (recProj dim rec n)ᴴ)).re

/-- **Proved — at one wire it is the shipped read-off.**  No second rail. -/
theorem probAllRecordsZero_one (dim : Nat) (ρ : DensityMat dim) (r : Nat) :
    probAllRecordsZero dim ρ r 1 = outcomeProb dim ρ r false := by
  show (Matrix.trace (((List.range 1).map (fun i => BaseUCom.proj (r + i) dim false)).prod * ρ *
        (((List.range 1).map (fun i => BaseUCom.proj (r + i) dim false)).prod)ᴴ)).re = _
  simp [outcomeProb]

/-- **Proved — and at zero wires it is content-free.**  `recProj dim rec 0 = 1`, so
    `probAllRecordsZero dim ρ rec 0 = (Tr ρ).re = 1` for every normalised state.  This is why
    `W1` is a clause and not a convenience: without `0 < n` the `S` field below says `1 = 1`. -/
theorem recProj_zero (dim rec : Nat) : recProj dim rec 0 = 1 := rfl

/-- The projector onto `|−⟩` at wire `q` — `H · P₁ · H`.  Built from shipped objects only; `A2`
    needs it because `|−⟩` is not a computational-basis state and `BaseUCom.proj` only speaks that
    basis. -/
noncomputable def minusProj (q dim : Nat) : Square dim :=
  uc_eval (BaseUCom.H q) * BaseUCom.proj q dim true * uc_eval (BaseUCom.H q)

/-! ## §4. `S` — the semantic action, on the canonical path -/

/-- **`dj_S` — the record's `S` field.**  From `|0…0⟩`, the probability that all `n` record slots
    read `0` is `1` when `a = 0` and `0` when `a ≠ 0`.

    ∀-parametric in `dim` and `env` by the record's construction — `GadgetSpec.S_holds` quantifies
    over both, so this is never a claim at one size.

    The claim is about `C`, the lowering of `djProg` — `GadgetSpec.S_holds` supplies `C` only
    together with the equation `(elabAt …).toBaseCom … = some C`, so the circuit cannot be
    decoration.  Both branches are stated in one equation on purpose: an implementation that got
    the constant case right and the balanced case wrong satisfies neither half of a split spec
    without it being visible.

    The band base is `djRecBase env`, not `djRec env`: the `n` record slots are the wires
    `[rec+n, rec+2n)`.  With `W4` the wires `[rec, rec+n)` are untouched padding, so a statement
    at `djRec env` would read `1` unconditionally and its `a ≠ 0` branch would be refutable at
    every environment. -/
def dj_S (dim : Nat) (env : VarEnv) (C : BaseCom dim) : Prop :=
  probAllRecordsZero dim (c_eval C (pureOf dim (fun _ => false))) (djRecBase env) (djN env)
    = if djA env = 0 then 1 else 0

/-! ## §5. `A` — ancilla cleanliness.  mandatory, never folded into `S`, and honest -/

/-- **`dj_A` — the record's `A` field.  Three clauses, and the third is the honesty.**

    * `A1` — every input wire `i < n` is returned to `|0⟩`.  A real cleanliness claim, and one
      `SPECS.md` §1 does not make: `Circ.mzInto q c` measures into the slot and resets
      (`measure q c ⨾ cif c (X q)`), so after the read loop the whole input band is `|0⟩` again.
    * `A2` — the target wire `n` is returned in the known state `|−⟩`.
    * `A3` — and it is not `|0⟩`.  `SPECS.md` §1 says the target is "stated honestly rather
      than claimed clean"; `A3` makes that statement refutable.  `A3` is not an independent
      guard: given `A2` and `Tr ρ = 1`, `Tr (P₀ ρ P₀ᴴ) = 1/2 ≠ 1`, so `A3` follows.  It is kept
      because weakening `A` into a cleanliness claim would require deleting a field, which is
      visible; it does not count as a third independent clause.  `A1` and `A2` are independent
      of `S`: `S` constrains only the record band, so a program returning garbage on the input
      band and on the target satisfies `S` and fails both.

    Support-in-the-eigenspace (`P ρ Pᴴ = ρ`) rather than a partial trace: a state supported in the
    range of `P ⊗ I` for a rank-one `P` on one wire is that wire's pure state tensored with the
    rest, so this is the product-state claim without needing a tensor decomposition.

    Vacuity: `∀ C, lowering = some C → …` is vacuous where the lowering is `none`.  It is not
    vacuous at a `W`-admitted point, because `GadgetSpec.lowers` (a mandatory field) says the
    lowering is `some` there.  This is exactly the dependence the record was built to force. -/
def dj_A (dim : Nat) (env : VarEnv) : Prop :=
  ∀ C : BaseCom dim,
    (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C →
      (∀ i, i < djN env →
          BaseUCom.proj i dim false * c_eval C (pureOf dim (fun _ => false))
            * (BaseUCom.proj i dim false)ᴴ = c_eval C (pureOf dim (fun _ => false)))
      ∧ minusProj (djN env) dim * c_eval C (pureOf dim (fun _ => false))
          * (minusProj (djN env) dim)ᴴ = c_eval C (pureOf dim (fun _ => false))
      ∧ BaseUCom.proj (djN env) dim false * c_eval C (pureOf dim (fun _ => false))
          * (BaseUCom.proj (djN env) dim false)ᴴ ≠ c_eval C (pureOf dim (fun _ => false))

/-! ## §6. `R` — resource.  an independent path; it does not elaborate

Nothing in this section mentions `BaseCom`, `c_eval` or a matrix, and nothing in §4/§5 mentions
`Cost`.  The two paths share the program and nothing else — that is the norm's rule 4, made
structural.

And `R` does not go through `elabAt`.  `Circ.instantiate` unrolls every loop at the environment,
so an R-claim routed through it is a measurement at one size.  The entry point is `Circ.pevalAt`,
which inlines the `call` and leaves the loops symbolic (`Circ.toGate` in
`FormalRV/QParam/GateLang/CircAndGadgets.lean`). -/

/-- Compile-time-known parameters for costing.  Empty, and it must stay that way: the oracle's
    `ite (testBit a i)` reads the loop binder `i`, which `Circ.peval1` never adds to `known`
    (`Circ.applyNat` in `FormalRV/QParam/GateLang/CircAndGadgets.lean`), so the branch stays
    symbolic as a `CostExpr.iteE` no matter what is put here.  Putting `n` here would be worse than
    useless — it would fix the size. -/
def dj_rknown : VarEnv := []

/-- Call-inlining fuel for `pevalAt`.  Unrelated to `djFuel`: that one elaborates, this one does
    not.  `8` is checked sufficient by the `#guard` in §10 (`costSym` is `none` on a `.call`). -/
def dj_rfuel : Nat := 8

/-- The number of set bits of `a` below `n` — the oracle's own gate count, now that the oracle is
    a definition rather than a parameter. -/
def popCountBelow (n a : Nat) : Nat := ((List.range n).filter (fun i => a.testBit i)).length

/-- **The closed-form cost.**  `2n+1` H + `1` X + `popCount` CX + `n` fixup Cliffords, and `n`
    measurements.  See the module docstring's delta table: `SPECS.md` §1's `2n+2` H is wrong and its
    X count omits the `mzRecord` fixup entirely.

    `meas := n` is the cost model's count, not the lowered program's.  `Circ.mzInto q c` is
    `measure q c ⨾ cif c (X q)`, i.e. two measurement events per input wire: `Circ.costSymN`
    prices `.measure` at `meas := 1` and prices `.cif` at the cost of its body only, while
    `Circ.toBaseCom` lowers `cif c b` to `Com.meas c b cskip`, a real measurement.  So the
    `S`-path lowering of this program contains `2n` `Com.meas` nodes and the `R`-path reports
    `meas = n`.  `dj_R_count` is an equation about `Circ.costSym`'s output and that equation is
    true, but it is not "the program measures `n` times".  The discrepancy is in `costSymN`; this
    is the one place where the two independent paths disagree about the same program, and it is
    stated here. -/
-- `cliff` fell from `4n + 2 + popCount` to `3n + 2 + popCount` — exactly one Clifford per
-- Released qubit, and it is the record migration measured.  The release was
-- `Circ.mzRecord i (rec+i)`, whose `CX i (rec+i)` copied the outcome to a durable wire; that copy
-- existed only because `Circ.toBaseCom` discarded `measure`'s record index.  The measurement now
-- writes `rec+i` itself, so the cell is `Circ.mzInto` and the copy is gone.  Re-measured, not
-- adjusted to fit.
def djCost (n a : Nat) : Cost := { cliff := 3 * n + 2 + popCountBelow n a, meas := n }

/-- **`dj_R_count` — the record's `R_count` field.**

    No side condition.  The identity holds at every environment and every array environment,
    including the `W`-excluded ones — a resource claim does not need the semantic preconditions,
    and saying so is what makes `R` an independent path rather than a corollary of `S`.

    Composed with `GadgetSpec.R_holds_at_every_env` this yields `Circ.costN? 0 env' aenv' (pevalAt
    …) = some (djCost …)` for all `env'`, `aenv'` — the ∀-parametric reading. -/
def dj_R_count (ce : CostExpr) : Prop :=
  ∀ (env : VarEnv) (aenv : ArrEnv), ce.eval env aenv = djCost (djN env) (djA env)

/-- **`dj_R_depth` — the record's `R_depth` field.  A parallelism claim, and it is sharp.**

    The gate count is `4n + 2 + p` operations but the depth is `p + 5` — independent of `n`.  That
    gap is the obligation (`SPEC_NORM.md` §4): the `H` layers and the two readout layers each act on
    pairwise-disjoint wires and collapse to one layer each, while the oracle's `p` CNOTs all share
    the target wire `n` and cannot collapse at all.

    The `p = 0` case is a different number (`4`, not `5`), because with no CNOT the target wire
    never gates an input wire and one layer disappears.  Folding the two cases into a single
    formula would be false; `SPECS.md` §1's `4 + depth(U_f) + 1` does exactly that.

    **This field was `p + 6` / `5` and that claim is now false.**  It is not weakened here, it is
    Corrected: the readout cell is `Circ.mzInto i ((rec+n)+i)` —
    `measure i ((rec+n)+i) ⨾ cif ((rec+n)+i) (X i)` — which lowers to two operations on
    `{i, rec+i}`, where `Circ.mzRecord` lowered to three (collapse, `CX` copy, reset).  The band
    contributes exactly one layer fewer.  Re-measured by the §R `#guard` at twelve parameter points
    and proved at abstract `n`, `a`, `rec` by `dj_depth_eq`.

    **And the `∃ sups` clause is not decoration.**  `Layering.supportsOf` is `(opSupports …).getD
    []` (`supportsOf` in `FormalRV/Shor/Program/Layering.lean`), so an un-inlined `call` makes
    `circDepth` report `0` — a depth claim about a program that was never analysed.  `§9` compiles
    that fact.  `dj_rfuel` is what discharges the clause, and stating it here is what stops the
    depth line being vacuous.

    Hypotheses are `W1` and `W4` — the two clauses the value depends on (`W4` because a record wire
    aliasing the data band changes the schedule).  `W2`/`W3`/`W5` are irrelevant to depth and are
    deliberately not assumed. -/
def dj_R_depth : Prop :=
  ∀ env : VarEnv, 0 < djN env → djN env < djRec env →
    (∃ sups, opSupports env [] 0 [] []
        (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg) = some sups)
    ∧ circDepth env [] (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
        = (if popCountBelow (djN env) (djA env) = 0 then 4
           else popCountBelow (djN env) (djA env) + 5)


/-! ## §7. `N` — non-vacuity.  a state it moves, and a configuration where it is false -/

/-- The balanced demo: `n = 3`, `a = 1` (`f(x) = x₀`), records at `4`.
`FormalRV/QParamSpec/DJ.lean:28`. -/
def djEnvBalanced : VarEnv := [("n", 3), ("a", 1), ("rec", 4)]
/-- The constant demo: `n = 3`, `a = 0` (`f ≡ 0`), records at `4`.
`FormalRV/QParamSpec/DJ.lean:30`. -/
def djEnvConstant : VarEnv := [("n", 3), ("a", 0), ("rec", 4)]

/-- **`dj_N_moves` — the record's `N_moves` field.  Maximal separation, witnessed.**

    Not "the state changes" — the two demo environments are driven to the two endpoints of the
    probability interval by the same circuit, differing only in the parameter `a`.  An `∃`, so it
    cannot be discharged by a tautology; and it names both lowerings, so it cannot be discharged
    without the circuit.

    The `CB ≠ CC` conjunct.  The two probability clauses are `dj_S` at the two demo
    environments unfolded (`djRecBase = 7`, `djN = 3`, `djA = 1` resp. `0`), and `dj_W 10` holds at
    both (`dj_W_is_satisfiable`, §7), so without the conjunct the field would be an instance of
    `S`, not a guard on it.  The conjunct is not derivable from `S` at any environment: it says the
    parameter `a` is live in the circuit — the two demos are two different lowered programs, not
    one program whose spec RHS branches on `a`.  That is the failure `N` exists to catch: a spec
    whose `if djA env = 0` is decided by the statement instead of by the gates. -/
def dj_N_moves : Prop :=
  ∃ CB CC : BaseCom 10,
      (elabAt djGenv [] (djFuel djEnvBalanced) djEnvBalanced djProg).toBaseCom [] 10 djEnvBalanced 0
        = some CB
    ∧ (elabAt djGenv [] (djFuel djEnvConstant) djEnvConstant djProg).toBaseCom [] 10 djEnvConstant 0
        = some CC
    ∧ probAllRecordsZero 10 (c_eval CB (pureOf 10 (fun _ => false))) 7 3 = 0
    ∧ probAllRecordsZero 10 (c_eval CC (pureOf 10 (fun _ => false))) 7 3 = 1
    -- Not implied by `S`: the two demos are different lowered programs.  `#guard` (§10) already
    -- pinned the two elaborates apart; this lifts that to the `BaseCom` the spec actually speaks
    -- of.
    ∧ CB ≠ CC

/-- **The named falsifying configuration.**  `n = 1`, `a = 2`, `rec = 2`, at `dim = 4`.

    `a ≠ 0`, so `dj_S` demands probability `0`.  But `2 = 2¹`, so bit `0` of `a` is clear and the
    oracle loop — which reads only bits below `n` — emits no CNOT at all: the elaborated program is
    `H(0) ⨾ X(1) ⨾ H(1) ⨾ H(0) ⨾ measure 0 -> c[0] ⨾ when c[0]: X(0)`, whose record reads `0` with
    probability `1`.  So the claim is false there, and `N_refuted` says so.
    The record slot `c[0]` is wire `rec + n = 3`, NOT wire `2` — see `djRecBase`.

    Attributable: `djEnvOverflow_violates_exactly_W5` below shows `W1`–`W4` all hold at this
    configuration.  The falsification is caused by exactly one missing clause — which is what a
    negative control has to demonstrate to be worth anything. -/
def djEnvOverflow : VarEnv := [("n", 1), ("a", 2), ("rec", 2)]

/-- **`dj_N_false_at` — the record's `N_false_at` field.**  `dj_S` itself, at `djEnvOverflow`.

    Not vacuous-by-`none`: `§10` `#guard`s that the lowering at this configuration is `some`. -/
def dj_N_false_at : Prop :=
  ∀ C : BaseCom 4,
    (elabAt djGenv [] (djFuel djEnvOverflow) djEnvOverflow djProg).toBaseCom [] 4 djEnvOverflow 0
        = some C →
      dj_S 4 djEnvOverflow C

/-- **Proved — the three parameters really are what the name says.** -/
theorem djEnvOverflow_params :
    djN djEnvOverflow = 1 ∧ djA djEnvOverflow = 2 ∧ djRec djEnvOverflow = 2 := ⟨rfl, rfl, rfl⟩

/-- **Proved — and so are the two demo environments'.** -/
theorem djEnvBalanced_params :
    djN djEnvBalanced = 3 ∧ djA djEnvBalanced = 1 ∧ djRec djEnvBalanced = 4 := ⟨rfl, rfl, rfl⟩

/-- **Proved.** -/
theorem djEnvConstant_params :
    djN djEnvConstant = 3 ∧ djA djEnvConstant = 0 ∧ djRec djEnvConstant = 4 := ⟨rfl, rfl, rfl⟩

/-- **The positive control — `dj_W` is satisfiable, and at the two `N` witnesses.**

    Every obligation in `DJObligations` is guarded by `dj_W dim env →`.  If the five-clause
    conjunction were unsatisfiable, all of them — `lowers`, `S_holds`, `A_holds`, `loopsLive`,
    `loopsLiveSource` — would be vacuously true, and `djSpec` would assemble a `GadgetSpec` whose
    every semantic field is content-free.  The negative control
    (`djEnvOverflow_violates_exactly_W5`, which by design does not satisfy `W`) cannot alone
    distinguish "the precondition is sharp" from "the precondition is empty"; this is the
    positive one.

    This is an inhabitation check at one point and is deliberately not the claim: `dj_W` is
    ∀-quantified in the record and satisfiable at every `n ≥ 1`, `rec > n`, `dim ≥ rec + 2n`,
    `a < 2ⁿ`.

    `dim = 10`: at `n = 3, rec = 4` the device is `rec + n = 7` qubits plus `n = 3` record wires
    at `[7,10)`, so `W3` (the record band fits) is false at any smaller `dim`. -/
theorem dj_W_is_satisfiable : dj_W 10 djEnvBalanced ∧ dj_W 10 djEnvConstant := by
  constructor
  · show 0 < 3 ∧ 3 + 1 ≤ 10 ∧ 4 + 3 + 3 ≤ 10 ∧ 3 < 4 ∧ 1 < 2 ^ 3
    norm_num
  · show 0 < 3 ∧ 3 + 1 ≤ 10 ∧ 4 + 3 + 3 ≤ 10 ∧ 3 < 4 ∧ 0 < 2 ^ 3
    norm_num

/-- **Proved — the negative control is attributable.**  At `djEnvOverflow` the first four
    `W` clauses hold and only `W5` fails.  So `§7`'s falsification is caused by the absence of
    `a < 2ⁿ` and by nothing else — the property `negative-control-must-be-attributable` demands and
    that a config failing three clauses at once cannot supply. -/
theorem djEnvOverflow_violates_exactly_W5 :
    0 < djN djEnvOverflow
    ∧ djN djEnvOverflow + 1 ≤ 4
    ∧ djRecBase djEnvOverflow + djN djEnvOverflow ≤ 4
    ∧ djN djEnvOverflow < djRec djEnvOverflow
    ∧ ¬ (djA djEnvOverflow < 2 ^ djN djEnvOverflow) := by
  obtain ⟨hn, ha, hr⟩ := djEnvOverflow_params
  simp only [djRecBase, hn, ha, hr]
  norm_num

/-- **The negative control is about `dj_W` itself.**

    `djEnvOverflow_violates_exactly_W5` above restates the five clauses by hand and never
    mentions `dj_W`, which is the parse of a spec line; on its own the control would keep
    compiling while the parsed precondition said something else.  This corollary derives the
    refutation of the parsed object from the hand-written clause list, through `dj_W_eq`, so
    editing the spec line breaks it. -/
theorem djEnvOverflow_violates_dj_W : ¬ dj_W 4 djEnvOverflow := by
  intro h
  obtain ⟨_, _, _, _, ha⟩ := (dj_W_eq 4 djEnvOverflow).mp h
  exact djEnvOverflow_violates_exactly_W5.2.2.2.2 ha

/-- **Proved — and the mechanism is the promise failing.**  At `n = 1, a = 2` the function
    `f_a` is identically zero, i.e. Constant, although `a ≠ 0`.  This is `§1`'s balanced half being
    false without `W5`, and it is the reason `dj_S` is false at `djEnvOverflow`. -/
theorem djF_overflow_is_constant (x : Nat) : djF 1 2 x = false := by
  show xor (Nat.testBit 2 0 && x.testBit 0) (djF 0 2 x) = false
  simp [djF]

/-! ## §8. The record — every field, and the eight obligations that remain -/

/-- **The obligation bundle.**  One field per proof field of `GadgetSpec`, plus `loopsLiveSource`
    (`§9`): nine fields.  There is no promise field, since `dj_promise` is proved (see the note
    at the end of this structure).

    Read this structure as the honest ledger of what is not proved.  It is not a convenience: it
    is the list a reviewer must be shown discharged before `djSpec` denotes anything. -/
structure DJObligations : Prop where
  /-- `GadgetSpec.lowers` — the program lowers at every `W`-admitted point, and does ≥ 1
  operation. -/
  lowers : ∀ (dim : Nat) (env : VarEnv), dj_W dim env →
    ∃ C : BaseCom dim,
      (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C ∧ 0 < comOps C
  /-- `GadgetSpec.loopsLive`.  See `§9`: as the record states it, this field is vacuous. -/
  loopsLive : ∀ (dim : Nat) (env : VarEnv), dj_W dim env →
    loopsRun [] env (elabAt djGenv [] (djFuel env) env djProg) = true
  /-- **An extra obligation, on the source program.**  The loop-liveness guard on the source
      program, where the loops still exist.  `§9` proves the record's own field cannot do this
      job.

      This guard is partial.  `loopsRun` has no `.call` arm, so it falls through to
      `| _, _ => true`: this field sees the three loops of `djProg` and is blind to `djOracle`'s
      own `forRange i ∈ [0, n)` (`Oracles.lean`), which lives behind `gc "djOracle"`.  It is `W1`
      (`0 < n`) that excludes the oracle's zero-trip point, not this field.  The `.call` blindness
      is a property of `loopsRun`, not of this program. -/
  loopsLiveSource : ∀ (dim : Nat) (env : VarEnv), dj_W dim env → loopsRun [] env djProg = true
  /-- `GadgetSpec.S_holds` — §4, at every `W`-admitted point, on the program's own lowering. -/
  S_holds : ∀ (dim : Nat) (env : VarEnv), dj_W dim env → ∀ C : BaseCom dim,
    (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C → dj_S dim env C
  /-- `GadgetSpec.A_holds` — §5, all three clauses including the not-clean one. -/
  A_holds : ∀ (dim : Nat) (env : VarEnv), dj_W dim env → dj_A dim env
  /-- `GadgetSpec.R_holds` — the symbolic cost exists and is the closed form of §6. -/
  R_holds : ∃ ce : CostExpr,
    Circ.costSym (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg) = some ce ∧ dj_R_count ce
  /-- `GadgetSpec.R_depth_holds` — §6's parallelism claim, with its own non-vacuity clause. -/
  R_depth_holds : dj_R_depth
  /-- `GadgetSpec.N_moves_holds` — §7's maximal separation. -/
  N_moves_holds : dj_N_moves
  /-- `GadgetSpec.N_refuted` — §7's configuration really is one where the spec is false. -/
  N_refuted : ¬ dj_N_false_at
  -- There is no `promise` field.  The bridge from `W` to the Deutsch–Jozsa problem — without
  -- which `dj_S` is a true statement about a circuit that might not be solving DJ at all — was a
  -- field here in the first draft.  It is now `dj_promise` (§1), proved, so it is a hypothesis of
  -- nothing.  Removing a discharged obligation is the only kind of shrinkage this ledger allows.

/-- **The Deutsch–Jozsa specification**, as an inhabitant of the spec record —
    modulo exactly the obligations listed above, and nothing else.

    Every one of the five categories is a field here.  Delete any line and this does not compile;
    that is the whole point of turning prose into a record. -/
def djSpec (h : DJObligations) : GadgetSpec where
  name       := "dj"
  prog       := djProg
  genv       := djGenv
  aenv       := []
  fuel       := djFuel
  W          := dj_W
  S          := dj_S
  lowers     := h.lowers
  loopsLive  := h.loopsLive
  S_holds    := h.S_holds
  A          := dj_A
  A_holds    := h.A_holds
  rknown     := dj_rknown
  rfuel      := dj_rfuel
  R_count    := dj_R_count
  R_holds    := h.R_holds
  R_depth    := dj_R_depth
  R_depth_holds := h.R_depth_holds
  N_moves    := dj_N_moves
  N_moves_holds := h.N_moves_holds
  N_false_at := dj_N_false_at
  N_refuted  := h.N_refuted

/-- **Proved — the spec carries *this* circuit.**  By `rfl`, so no restatement can drift. -/
theorem djSpec_prog (h : DJObligations) : (djSpec h).prog = FormalRV.QParamSpec.Programs.dj := rfl

/-- **Proved — and *this* oracle.**  `genv` is a field, so the oracle is part of the spec rather
    than an assumption about an unnamed environment. -/
theorem djSpec_genv (h : DJObligations) :
    (djSpec h).genv = FormalRV.QParamSpec.Oracles.exerciseGadgets := rfl

/-- **Proved — the payoff, for free.**  `GadgetSpec.S_on_the_circuit` applies verbatim: at every
    `W`-admitted point the elaboration of `FormalRV.QParamSpec.Programs.dj` lowers, does at least
    one operation, and satisfies `dj_S`.  No extra hypothesis, no second statement of the spec. -/
theorem djSpec_S_on_the_circuit (h : DJObligations) (dim : Nat) (env : VarEnv)
    (hw : dj_W dim env) :
    ∃ C : BaseCom dim,
      (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C
        ∧ 0 < comOps C ∧ dj_S dim env C :=
  GadgetSpec.S_on_the_circuit (djSpec h) dim env hw

/-- **Proved — and the `R` line is ∀-parametric, also for free.**  One symbolic expression, and it
    computes the concrete count at every environment. -/
theorem djSpec_R_at_every_env (h : DJObligations) :
    ∃ ce : CostExpr, dj_R_count ce ∧
      ∀ (env' : VarEnv) (aenv' : ArrEnv),
        Circ.costN? 0 env' aenv' (Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg)
          = some (ce.eval env' aenv') :=
  GadgetSpec.R_holds_at_every_env (djSpec h)

/-- **The program decides Deutsch–Jozsa — and this is the line §1 is for.**

    `dj_S` says the record band reads all-zero with probability `1` iff `djA env = 0`, and
    `dj_promise` says `f_a` is constant iff `a = 0`.  On its own `dj_S` is a statement about a
    number `a`; composing the two is the whole algorithm, and it is one `↔`:

        the record band reads all-zero  ⟺  `f_a` is constant

    with one oracle query, at every `W`-admitted parameter point, on the program's own lowering.
    It is a corollary of `DJObligations`, not a discharge of it: nothing here is proved about the
    circuit that `S_holds` did not already assert.  What it adds is that the assertion is about
    Deutsch–Jozsa — `W5` and `W1` are consumed here, by `dj_promise`, and not only by `S`. -/
theorem dj_decides_constancy (h : DJObligations) (dim : Nat) (env : VarEnv) (hw : dj_W dim env)
    (C : BaseCom dim)
    (hC : (elabAt djGenv [] (djFuel env) env djProg).toBaseCom [] dim env 0 = some C) :
    probAllRecordsZero dim (c_eval C (pureOf dim (fun _ => false))) (djRecBase env) (djN env) = 1
      ↔ (∀ x, djF (djN env) (djA env) x = false) := by
  have hw1 : 0 < djN env := hw.1
  have hw5 : djA env < 2 ^ djN env := hw.2.2.2.2
  have hS : probAllRecordsZero dim (c_eval C (pureOf dim (fun _ => false))) (djRecBase env)
        (djN env)
      = if djA env = 0 then 1 else 0 :=
    h.S_holds dim env hw C hC
  rw [hS, (dj_promise (djN env) (djA env) hw1 hw5).1]
  by_cases h0 : djA env = 0 <;> simp [h0]

/-! ## §9. Two vacuity findings, as compiled facts

Both are about guards that do not guard.  Neither is repairable from
`FormalRV/Examples/DJ/GadgetSpec.lean`; both are stated here so they cannot close by assertion. -/

/-- The zero-trip environment: `n = 0`, `a = 1`, records at `4`. -/
def djEnvZero : VarEnv := [("n", 0), ("a", 1), ("rec", 4)]

/-- **Finding 1 — `GadgetSpec.loopsLive` is vacuous as the record states it.**

    `FormalRV/QParamSpec/Norm.lean` applies `loopsRun` to `elabAt genv aenv (fuel env) env prog`.
    But `elabAt` is `Circ.instantiate` (`FormalRV/QParam/GateLang/CostAndInstantiation.lean`), which
    unrolls every `forRange` into a `.seq` chain (`Circ.runOnC` in
    `FormalRV/QParam/GateLang/GuardsAndSemantics.lean`).  The elaborated term therefore contains no
    loop constructor at all, and `loopsRun`'s catch-all arm returns `true` — at every environment,
    for every program, including the zero-trip ones the field exists to exclude.

    Below: at `n = 0` the field's own test passes on the elaborated term and fails on the source.
    `DJObligations.loopsLiveSource` is this lane's repair; the record's field should be moved onto
    `prog` (a one-token change in `Norm.lean`, which is another lane's file). -/
theorem loopsLive_is_vacuous_on_the_elaborated_term :
    loopsRun [] djEnvZero (elabAt djGenv [] (djFuel djEnvZero) djEnvZero djProg) = true
      ∧ loopsRun [] djEnvZero djProg = false :=
  ⟨rfl, rfl⟩

/-- **And the zero-trip point is a real degeneracy, not an assumed one.**  At `n = 0` the whole
    Deutsch–Jozsa program elaborates to two gates on wire `0` and performs no measurement — so
    there is no record band, and `S`'s "all `n` records read `0`" is a claim about the empty set,
    which `recProj_zero` reports as `1` unconditionally.  That is why `n = 0` is listed as a
    vacuity and not as `SPECS.md` §1's falsifying configuration. -/
theorem djEnvZero_is_a_real_degeneracy :
    Circ.cost djEnvZero [] (elabAt djGenv [] (djFuel djEnvZero) djEnvZero djProg)
      = { cliff := 2 } := rfl

/-- **Finding 2 — the shipped depth model reports `0` on an un-inlined program.**

    `Layering.supportsOf` ends in `.getD []` (`FormalRV/Shor/Program/Layering.lean`), and
    `opSupports` is `none` on a `.call`.  So `circDepth` of any program with an unresolved call is
    `0` — a depth claim that passes for a circuit nobody analysed.  This is the same `.getD` failure
    mode the repo already removed once, from `Circ.toBaseCom!` (`Circ.toBaseCom` in
    `FormalRV/Shor/Program/GateLangLower.lean`).

    `dj_R_depth`'s `∃ sups` clause is what closes it here. -/
theorem circDepth_is_vacuous_on_an_uninlined_call :
    opSupports djEnvBalanced [] 0 [] [] djProg = none
      ∧ circDepth djEnvBalanced [] djProg = 0 :=
  ⟨rfl, rfl⟩

/-! ## §10. `#guard` sanity checks — small scale, untrusted evaluator, never the claim

`SPEC_NORM.md` rule 1 and the project rule: instantiation is a sanity check.  Each of these pins a
number the ∀-parametric statement above predicts; a divergence means the closed form is wrong. -/

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

private def djPeval : Circ := Circ.pevalAt djGenv [] dj_rknown dj_rfuel djProg
private def djElab (env : VarEnv) : Circ := elabAt djGenv [] (djFuel env) env djProg
private def envAt (n a rec : Nat) : VarEnv := [("n", n), ("a", a), ("rec", rec)]

-- §1's promise, at small scale.  A sanity check on a proved theorem, not the claim: `djF_balanced`
-- is ∀-parametric and these are eight points of it.  They exist so that a later edit to `djF` that
-- breaks the modelling (rather than the arithmetic) is caught — the theorem would still be true of
-- the changed function.
#guard rep "promise: balanced count = 2^(n-1) at every 0 < a < 2^n, n ≤ 4"
  ([1,2,3,4].all (fun n =>
    (List.range (2 ^ n)).all (fun a =>
      a == 0 || ((List.range (2 ^ n)).filter (fun x => djF n a x)).length == 2 ^ (n - 1))))
#guard rep "promise: a = 0 is constant, n ≤ 5"
  ([0,1,2,3,4,5].all (fun n => (List.range (2 ^ n)).all (fun x => ! djF n 0 x)))
-- …and without `W5` it is false.  `n = 1, a = 2`: nonzero secret, zero-count fibre, i.e. Constant.
#guard rep "promise: FAILS at n = 1, a = 2 (the W5 violation)"
  (((List.range 2).filter (fun x => djF 1 2 x)).length == 0)

-- `dj_rfuel` really does inline the call: `costSym` is `none` on a `.call`.
#guard rep "R: pevalAt at dj_rfuel is call-free" (Circ.costSym djPeval).isSome

-- `dj_R_count`, at eight parameter points.
#guard rep "R count = djCost"
  ([(1,1),(2,1),(3,1),(3,7),(4,13),(5,0),(6,63),(0,1)].all
    (fun p => Circ.cost (envAt p.1 p.2 (p.1+1)) [] djPeval == djCost p.1 p.2))

-- and the elaborated program agrees with the R-path object, at every one of them: the two paths
-- share only the program, and this is the check that they have not drifted apart.
#guard rep "R: pevalAt cost = elabAt cost"
  ([(1,1),(2,1),(3,1),(3,7),(4,13),(5,0),(6,63)].all
    (fun p => Circ.cost (envAt p.1 p.2 (p.1+1)) [] djPeval
              == Circ.cost (envAt p.1 p.2 (p.1+1)) [] (djElab (envAt p.1 p.2 (p.1+1)))))

-- `dj_R_depth`, at twelve parameter points, including both branches of the `p = 0` split.
-- The release has no `CX` layer between the measurement and the reset, so the depth is `p + 5`
-- (and `4` at `p = 0`): popCount 0,1,3,6 ↦ depth 4,6,8,11.
#guard rep "R depth = p + 5 (p > 0) / 4 (p = 0)"
  ([(1,1),(2,1),(3,1),(3,7),(4,15),(3,0),(5,0),(4,5),(5,16),(6,63),(2,2),(1,0)].all
    (fun p =>
      circDepth (envAt p.1 p.2 (p.1+1)) [] djPeval
        == (if popCountBelow p.1 p.2 == 0 then 4 else popCountBelow p.1 p.2 + 5)))

-- The depth is below the gate count — the parallelism claim has content.
#guard rep "R: depth < gate count at n = 6"
  (circDepth (envAt 6 63 7) [] djPeval
    < (Circ.cost (envAt 6 63 7) [] djPeval).cliff + (Circ.cost (envAt 6 63 7) [] djPeval).meas)

-- `N` moves: the two demo instances are different circuits (the oracle parameter is live).
#guard rep "N: balanced instance ≠ constant instance" (djElab djEnvBalanced != djElab djEnvConstant)

-- `N` false at: the elaborated term is in `toBaseCom`'s domain at `djEnvOverflow`, so
-- `dj_N_false_at`'s `∀ C, … = some C → …` is not vacuous-by-`none`.
-- `Circ.toBaseCom` is `noncomputable` (its `Rz` arm carries `Real.pi`), so it cannot be
-- `#guard`ed directly; `Circ.comReady` (`FormalRV/Shor/Program/GateLangLower.lean`) is the
-- computable domain test and is exact for this program, which contains no quantum `ctrl` — the one
-- case `comReady` admits and `toBaseCom` can still refuse.
#guard rep "N: djEnvOverflow is in toBaseCom's domain" (djElab djEnvOverflow).comReady
-- … and the oracle there is empty, which is why `S` fails: no CNOT, zero oracle cost.
#guard rep "N: djEnvOverflow oracle is empty" (popCountBelow 1 2 == 0)
#guard rep "N: djEnvOverflow has no CNOT from the oracle"
  ((Circ.cost djEnvOverflow [] (djElab djEnvOverflow)).cliff == 3 * 1 + 2)

-- `W4`, the second falsifying configuration.  At `rec = 0` record slot `0` is wire `rec + n = n`
-- — the target.  The readout would measure and reset the borrowed `|−⟩` wire, and `A2` would be
-- false; at `n = 2, rec = 0` the readout is `measure(0) → c[2]`.  No self-controlled `CX(0, 0)`
-- occurs: `Circ.mzInto` has no `CX` leg, and the record base is `rec + n`, so `rec = 0` puts no
-- slot on wire `0`.
#guard rep "W4: at rec = 0 record slot 0 IS the target wire n"
  (((Circ.pretty (djElab (envAt 2 1 0))).splitOn "measure(0) → c[2]").length == 2)
#guard rep "W4: and the old `CX(0, 0)` claim is DEAD — zero occurrences"
  (((Circ.pretty (djElab (envAt 2 1 0))).splitOn "CX(0, 0)").length == 1)
-- …while a `W4`-admitted point puts the slots above everything: at `n = 2, rec = 3` the readout
-- is `measure(0) → c[5]` / `measure(1) → c[6]`, i.e. `[rec+n, rec+2n) = [5,7)`.
#guard rep "W4: at rec = 3, n = 2 the record band is [5,7)"
  (((Circ.pretty (djElab (envAt 2 1 3))).splitOn "measure(0) → c[5]").length == 2
    && ((Circ.pretty (djElab (envAt 2 1 3))).splitOn "measure(1) → c[6]").length == 2)

/-! ## §10b. Verifier gate — every theorem this file states as proved -/

#verify_clean FormalRV.Examples.DJ.Spec.djF_zero
#verify_clean FormalRV.Examples.DJ.Spec.djF_congr
#verify_clean FormalRV.Examples.DJ.Spec.djF_flip
#verify_clean FormalRV.Examples.DJ.Spec.djF_exists_set_bit
#verify_clean FormalRV.Examples.DJ.Spec.djF_balanced
#verify_clean FormalRV.Examples.DJ.Spec.dj_promise_balanced_holds
#verify_clean FormalRV.Examples.DJ.Spec.dj_promise
#verify_clean FormalRV.Examples.DJ.Spec.probAllRecordsZero_one
#verify_clean FormalRV.Examples.DJ.Spec.recProj_zero
#verify_clean FormalRV.Examples.DJ.Spec.djEnvOverflow_params
#verify_clean FormalRV.Examples.DJ.Spec.djEnvBalanced_params
#verify_clean FormalRV.Examples.DJ.Spec.djEnvConstant_params
#verify_clean FormalRV.Examples.DJ.Spec.dj_W_is_satisfiable
#verify_clean FormalRV.Examples.DJ.Spec.dj_decides_constancy
-- the two that tie this file to `FormalRV/Examples/DJ/DJLegacy.prog`'s `spec program:` block
#verify_clean FormalRV.Examples.DJ.Spec.dj_W_eq
#verify_clean FormalRV.Examples.DJ.Spec.djEnvOverflow_violates_dj_W
#verify_clean FormalRV.Examples.DJ.Spec.djEnvOverflow_violates_exactly_W5
#verify_clean FormalRV.Examples.DJ.Spec.djF_overflow_is_constant

end FormalRV.Examples.DJ.Spec
