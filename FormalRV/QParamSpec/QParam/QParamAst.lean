/-
  FormalRV.QParamSpec.QParamAst — **`FormalRV/QParamSpec/QParam/GRAMMAR.md` §6 (STATE ASSERTIONS) AND §7 (THE SURFACE),
  AS DATA, WITH ONE INTERPRETER EACH.**

  Layer 2 of the spec language.  Layer 1 is `FormalRV/QParamSpec/QParamExpr.lean` (§1's numeric tower
  and §2's logic); this file adds the two things that had NOTHING behind them: the 408 kets / 270
  `⊗`s / 220 `{{ … }}` assertions of §6, and the five surface lines of §7.

  ## ★ §6 IS LAYERED, AND THE LAYERING IS LOAD-BEARING

  The grammar does not define `⊗` on states.  It defines it on WRITERS:

  > `⊗` is legal **between writers only**, on **disjoint** bands.  A writer denotes a band-writing
  > function, so `⊗` is composition — no Kronecker product exists in this repo for arbitrary bands.
  > Two superpositions cannot be `⊗`-ed; write the double sum.

  So the three levels are DIFFERENT TYPES here, exactly as they are in the grammar — `Band`,
  `Writer`, `Ket` — and `⊗` lives on `Writer` alone.  Collapsing them into one type would make
  `superposition ⊗ superposition` writable, which is the thing the grammar forbids and which no
  Kronecker product in this repo could interpret.

  ## THE DENOTATION

  A writer denotes `BasisFn → Superposition`: given the ambient basis assignment it returns a
  formal superposition, because `|+⟩` and `|−⟩` are PRIMITIVE writers (§6) that return two terms,
  not one.  ⚠ They were previously called "sugar" for a `ket`, which made `writer ⊗ |−⟩`
  ungrammatical and ruled out the phase-kickback idiom at 7 sites; they are primitive here.

  ⚠ **BIT ORDER IS LSB-FIRST, FOR EVERY BAND FORM** (§6): `|x⟩_q[a,b)` gives bit 0 to wire `a`,
  and `|x⟩_q[lo,hi : s)` gives bit `j` to wire `lo + s*j`.  The strided case was previously
  undefined, which left every strided ket in `MeasAdder` and `Gidney2025` ambiguous.
-/
import FormalRV.QParamSpec.QParam.QParamExpr

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.QParamSpec

/-! ## §0 CARRIERS -/

/-- A computational-basis assignment.  Wires and record slots share ONE index space, which is the
    repo's own convention (`records-are-zero-based-and-private-per-gadget`). -/
abbrev BasisFn := Nat → Bool

/-- A FORMAL superposition: a list of (amplitude, basis assignment) terms.  ⚠ Deliberately a list
    and not a function — `Σ v < e . ket` and `ket + ket` are CONCATENATION, so the representation
    must keep terms apart rather than pre-summing them. -/
abbrev Superposition := List (ℂ × BasisFn)

/-- Write bit `b` at wire `w`. -/
def setAt (f : BasisFn) (w : Nat) (b : Bool) : BasisFn :=
  fun k => if k == w then b else f k

theorem setAt_ne (g : BasisFn) (u w : Nat) (b : Bool) (h : w ≠ u) : setAt g u b w = g w := by
  simp [setAt, h]

/-! ## §1 BANDS — `GRAMMAR.md` §6, three forms, on `q` and on `c` -/

-- ⚠ `Space` is LAYER 1's (`QParamExpr.lean`): a band is read as a VALUE there
-- (`SExpr.bandRead`) and written as a WRITER target here, and one notion must serve both.
-- `|x⟩_c[…]` remains ILLEGAL (§7) — `c` bands appear only on `outcomes` — and the checker
-- refuses it rather than silently accepting a ket over the classical register.

/-- `q[e₁,e₂)` · `q[e₁,e₂ : s)` · `q[e]` -/
inductive Band where
  /-- `q[lo, hi)` — contiguous -/
  | range  (sp : Space) (lo hi : SExpr)
  /-- `q[lo, hi : s)` — STRIDED: `lo, lo+s, lo+2s, … < hi`, i.e. `max(0, ceil((hi-lo)/s))` wires -/
  | strided (sp : Space) (lo hi s : SExpr)
  /-- `q[e]` — a single wire -/
  | one    (sp : Space) (e : SExpr)
  /-- `c[map k < n . e]`: ordered wires, with `k` locally bound in `e`. -/
  | mapped (sp : Space) (index : String) (count position : SExpr)
  deriving Repr, Inhabited, Lean.ToExpr

/-- The record base: `q[j]` is wire `j`; `c[j]` is wire `rbase + j`.  See `Ctx.rbase` for why this
    is a FIELD and not a lookup of a variable called `rec`. -/
def Ctx.recBase (c : Ctx) : Nat := c.rbase

/-- The wires a band names, LSB-first, **in the one index space shared by qubits and records**. -/
noncomputable def Band.wires (de : DefEnv) (fuel : Nat) (c : Ctx) : Band → List Nat
  | .range sp lo hi =>
      let o := if sp == .c then c.recBase else 0
      let a := toN (SExpr.evalF de fuel c lo)
      let b := toN (SExpr.evalF de fuel c hi)
      (List.range (b - a)).map (fun j => o + a + j)
  | .strided sp lo hi s =>
      let o := if sp == .c then c.recBase else 0
      let a := toN (SExpr.evalF de fuel c lo)
      let b := toN (SExpr.evalF de fuel c hi)
      let st := toN (SExpr.evalF de fuel c s)
      if st == 0 then [] else
        (List.range ((b - a + st - 1) / st)).map (fun j => o + a + st * j)
  | .one sp e => [(if sp == .c then c.recBase else 0) + toN (SExpr.evalF de fuel c e)]
  | .mapped sp index count position =>
      let origin := if sp == .c then c.recBase else 0
      (List.range (toN (SExpr.evalF de fuel c count))).map (fun k : Nat ↦
        origin + toN (SExpr.evalF de fuel (c.withVar index (k : ℂ)) position))

/-! ## §2 WRITERS — `GRAMMAR.md` §6.  `⊗` LIVES HERE AND NOWHERE ELSE. -/

inductive Writer where
  /-- `|e⟩_band` — the LSB-first binary expansion of `e` across the band's wires -/
  | ketE  (e : SExpr) (b : Band)
  /-- `|0⟩_band` / `|1⟩_band` — every wire of the band at that bit -/
  | ketConst (bit : Bool) (b : Band)
  /-- ★ `|+⟩_band` and `|−⟩_band` are PRIMITIVE, not sugar.  Meaning (§6):
      `|+⟩_q[k] ≡ Σ b < 2 . (1/√2)·|b⟩`, `|−⟩_q[k] ≡ Σ b < 2 . ((-1)^b/√2)·|b⟩`. -/
  | ketPlus  (b : Band)
  | ketMinus (b : Band)
  /-- `writer ⊗ writer` — composition on DISJOINT bands. -/
  | tensor (l r : Writer)
  deriving Repr, Inhabited, Lean.ToExpr

/-- Write the LSB-first expansion of `v` across `ws`. -/
def writeBits (ws : List Nat) (v : Nat) (f : BasisFn) : BasisFn :=
  (ws.zipIdx).foldl (fun g p => setAt g p.1 (Nat.testBit v p.2)) f

/-- Every basis assignment of a band, with the `±`-writer amplitudes. -/
noncomputable def branchOver (ws : List Nat) (sign : Bool) : List (ℂ × (BasisFn → BasisFn)) :=
  ws.foldl
    (fun acc w =>
      acc.flatMap (fun p =>
        [ (p.1 * (1 / (Real.sqrt 2 : ℝ)), fun f => setAt (p.2 f) w false)
        , (p.1 * ((if sign then -1 else 1) / (Real.sqrt 2 : ℝ)), fun f => setAt (p.2 f) w true) ]))
    [((1 : ℂ), id)]

/-- ★ **THE ONE DENOTATION OF A WRITER.**  `BasisFn → Superposition`, because `|+⟩`/`|−⟩` are
    primitive and return two terms per wire.  `⊗` is COMPOSITION — the right writer runs on each
    branch the left produced, which is exactly "no Kronecker product" (§6). -/
noncomputable def Writer.denote (de : DefEnv) (fuel : Nat) (c : Ctx) :
    Writer → BasisFn → Superposition
  | .ketE e b, f =>
      [(1, writeBits (b.wires de fuel c) (toN (SExpr.evalF de fuel c e)) f)]
  | .ketConst bit b, f =>
      [(1, (b.wires de fuel c).foldl (fun g w => setAt g w bit) f)]
  | .ketPlus b, f  => (branchOver (b.wires de fuel c) false).map (fun p => (p.1, p.2 f))
  | .ketMinus b, f => (branchOver (b.wires de fuel c) true).map  (fun p => (p.1, p.2 f))
  | .tensor l r, f =>
      (Writer.denote de fuel c l f).flatMap (fun p =>
        (Writer.denote de fuel c r p.2).map (fun q => (p.1 * q.1, q.2)))

/-! ## §3 KETS — `ket ::= writer | e * ket | Σ v < e . ket | ket + ket | α(e)` -/

inductive Ket where
  | w      (x : Writer)
  | smul   (e : SExpr) (k : Ket)
  | sum    (v : String) (bound : SExpr) (k : Ket)
  | add    (l r : Ket)
  /-- `α(e)` — an amplitude application standing alone as a coefficient. -/
  | ampAt  (name : String) (i : SExpr)
  /-- ★★★ `⊗ v < e . ket` — THE INDEXED TENSOR, and it exists for exactly one reason: a register
      made of a SYMBOLIC number of disjoint segments.

      `Writer.tensor` is BINARY, so a `k`-segment postcondition — `k` independent adders at bases
      `j*(2*gSep+3)`, the oblivious-runway shape — was **not expressible**: you cannot write a
      `k`-fold `⊗` when `k` is a parameter, and no band form spans a non-arithmetic layout.
      `Σ v < e . ket` already binds a variable this way; the missing piece was the same binder over
      COMPOSITION instead of SUPERPOSITION.

      ⚠ WHY IT IS ON `Ket` AND NOT ON `Writer`, where §6 says `⊗` lives.  `Writer.denote` fixes its
      `Ctx` BEFORE the match, so a `Writer` arm cannot re-enter itself under `c.withVar` — the
      binder would have nowhere to bind.  `Ket.denote` already takes `Ctx` after the colon (that is
      how `.sum` works), so the indexed form is a drop-in there and a signature change nowhere else.

      ★ SOUNDNESS IS BY CONSTRUCTION: the denotation below is the ITERATED `Writer.tensor` — the
      same left-to-right composition, `n` times, with the empty product at `n = 0` denoting the
      identity `[(1, f)]`.  It introduces no new notion of state.

      ⚠ NOT COVERED, DELIBERATELY: there is no binary `⊗` at KET level, so a fixed part outside the
      fold has to live inside the body.  Disjointness of the `v`-indexed bands is the author's
      obligation exactly as it already is for binary `⊗` (§6) — this constructor does not weaken
      that check, it inherits it. -/
  | tensorIx (v : String) (bound : SExpr) (k : Ket)
  deriving Repr, Inhabited, Lean.ToExpr

noncomputable def Ket.denote (de : DefEnv) (fuel : Nat) : Ctx → Ket → BasisFn → Superposition
  | c, .w x,        f => Writer.denote de fuel c x f
  | c, .smul e k,   f =>
      let s := SExpr.evalF de fuel c e
      (Ket.denote de fuel c k f).map (fun p => (s * p.1, p.2))
  | c, .add l r,    f => Ket.denote de fuel c l f ++ Ket.denote de fuel c r f
  | c, .ampAt nm i, f => [(c.lookupAmp nm (toN (SExpr.evalF de fuel c i)), f)]
  | c, .sum v bd k, f =>
      let n := toN (SExpr.evalF de fuel c bd)
      (List.range n).flatMap (fun j => Ket.denote de fuel (c.withVar v (j : ℂ)) k f)
  -- ★ `⊗ v < e . k` — the ITERATED `Writer.tensor`, and nothing else.  `.tensor` runs the right
  -- writer on each branch the left produced (`Writer.denote`); this runs the body at `v = 0`, then
  -- at `v = 1` on each of those branches, and so on.  At `n = 0` the fold returns its seed
  -- `[(1, f)]`, which is the empty product — the identity — exactly as it should be.
  | c, .tensorIx v bd k, f =>
      let n := toN (SExpr.evalF de fuel c bd)
      (List.range n).foldl
        (fun acc j =>
          acc.flatMap (fun p =>
            (Ket.denote de fuel (c.withVar v (j : ℂ)) k p.2).map (fun q => (p.1 * q.1, q.2))))
        [((1 : ℂ), f)]

/-- `assert ::= {{ ket }}`, optionally `within ||.|| <= e`.

## ⚠⚠⚠ WHY `err` EXISTS — THE OBLIGATION USED TO BE STRONGER THAN THE TEXT IT CAME FROM

Until 2026-08-25 this structure had ONE field, and `SpecParse.semanticLines` CUT the
`within ||.|| <= e` suffix off a `.qppm` `ensures` line before `parseSpecBlock` ever saw it (it is an
appended suffix, and `parseAssertion` requires the line to close on `}}`).  So an artifact that said

    ensures {{ … }}  within ||.|| <= (n·synthEps[j+1])

became a block asserting the EXACT ket, and `Obligation.ppmSpecSat` over it demanded an exact
triple.  ⇒ every approximate unit carried an obligation STRICTLY STRONGER than its own source, and
`¬ ppmSpecSat` for `rzLadder`/`rungCell` refuted the exact READING rather than the artifact's claim.
There was nowhere to put the bound: `assertion_has_no_error_term` proved two assertions agreeing on
their ket were EQUAL.

★ `none` is "exact", and the field DEFAULTS to it — so all 178 existing `{ ket := … }` construction
sites (measured; zero positional `Assertion.mk`) are unchanged, and no already-proved row moves.

⚠⚠ **CARRYING THE BOUND IS NOT THE SAME AS CHECKING IT.**  `Meaning.specTriple`'s two arms are
EQUALITIES; an approximate claim needs a NORM on `DensityMat`, which this layer does not have.  So
this field is presently PARSED AND CARRIED and **not yet consumed** — exactly the split
`Obligation.lean` already draws for `outcomes`.  Nothing may read a green row as evidence that an
error bound was verified.
⚠ And the bound must end up REAL-valued: `SynthError.nat_bound_unsound_or_trivial` proves an ℕ
reading is either unsound (`0`, below the true error) or trivial (`≥ 1`, above the operator-norm
diameter), with nothing in between. -/
structure Assertion where
  ket : Ket
  /-- the `within ||.|| <= e` bound, if the source line carried one.  `none` = an EXACT claim. -/
  err : Option SExpr := none
  /-- ★★★★★ **THE CLASSICAL CONJUNCTS — `c[lo, hi) = e`, WRITTEN AS AN EQUATION.**

      ⚠⚠ **A RECORD IS NOT A QUANTUM STATE AND MUST NEVER BE WRITTEN AS A KET.**  `|v⟩_c[…]` does
      denote the right object (a projector onto the computational-basis subspace where those wires
      read `v`), but the notation SIGNALS that a superposition is possible there, which for a
      classical register it is not.  A column says what the record holds with an EQUATION, in this
      field, and the quantum half stays in `ket`.

      ★ Defaulted to `[]`, so every block that names no record, every `{ ket := … }` literal and
      every `rfl` pin on one is unaffected. -/
  creg : List (Band × SExpr) := []
  deriving Repr, Inhabited, Lean.ToExpr

/-! ## §4 THE SURFACE — `GRAMMAR.md` §7, EXACTLY FIVE LINES -/

/-- The ten `resource` keys.  ⚠ ONE KEY, ONE METRIC (§7): `depth:` is total-operation ASAP depth,
    `toffdepth:` is Toffoli-layer depth, `width:` is max layer width, `qubits:` is a COUNT of
    distinct wires touched — NOT a band, and NOT `width:`. -/
inductive ResKey where
  | toffoli | t | clifford | rot | meas
  | depth | toffdepth | width | ops | qubits
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- ⚠ A key MAY be omitted — EXCEPT the five `Cost` keys, where an omitted `toffoli:` would read
    as *a claim of zero* (§7).  So this is an association list and "absent" is a real state the
    elaborator can see, not a default. -/
abbrev Resource := List (ResKey × SExpr)

/-- `outcomes` — either `none`, or `Pr[ event ] ⋈ e`. -/
inductive Outcomes where
  | none
  /-- `Pr[ cband = e ] ⋈ bound` — the classical-register read-off, LSB-first (§6). -/
  | prCmp (band : Band) (val : SExpr) (op : CmpOp) (bound : SExpr)
  /-- `Pr[ P ] ⋈ bound` for a general parsed predicate, e.g. `rFound(c[0,m), m, r, a, N)`. -/
  | prPred (pred : SProp') (op : CmpOp) (bound : SExpr)
  /-- ★★ `Pr[…] ⋈ e ∧ Pr[…] ⋈ e` — outcomes may be a CONJUNCTION of probability claims.
      `primer.prog` writes `Pr[ c[0] = 0 ] = (cos(theta))^2 ∧ Pr[ c[0] = 1 ] = (sin(theta))^2`.
      ⚠ FOUND BY RUNNING THE PARSER OVER THE CORPUS, not by reading §7: the single-claim type
      silently could not state a two-outcome distribution, which is the most ordinary thing a
      measurement has. -/
  | and (l r : Outcomes)
  deriving Inhabited, Repr, Lean.ToExpr

/-- ★★★ **A SPEC BLOCK — the five lines, and nothing else.**
    ⚠ `requires` is the only line that was ever read before this file existed. -/
structure SpecBlock where
  unit     : String
  /-- the `∀ v < e .` / `∀α .` prefix binders the block opens with -/
  binders  : List (String × Option SExpr)  -- (name, some bound) = ∀v<e ; (name, none) = ∀α
  requires : SProp'
  assumes  : Option Assertion
  ensures  : Option Assertion
  outcomes : Outcomes
  resource : Resource
  /-- ★ The `q:` expression of the unit's declaration line — `program[q: rec + n, c: n]` gives
      `some (rec + n)`.  THIS is the record base: `c[j]` is wire `qWidth + j`.  Parsed from the
      file, so a lane never supplies it. -/
  qWidth   : Option SExpr := none
  /-- Select the authored subnormalized record branch of an exact ensures assertion. -/
  given    : Option (Band × SExpr) := none
  deriving Inhabited, Lean.ToExpr

/-! ## §5 ★★★ THE ONE INTERPRETER FOR A SPEC BLOCK

⚠ There is exactly one function from `SpecBlock` to `Prop`, and it is this one.  Every column of
`GadgetSpec` must be a projection of it, never a Lean restatement — that is the law this whole
file exists to make satisfiable. -/

/-- Apply the block's prefix binders to a body. -/
noncomputable def underBinders (de : DefEnv) (fuel : Nat) :
    List (String × Option SExpr) → Ctx → (Ctx → Prop) → Prop
  | [],                  c, k => k c
  | (v, some bd) :: bs,  c, k =>
      ∀ j : Nat, j < toN (SExpr.evalF de fuel c bd) →
        underBinders de fuel bs (c.withVar v (j : ℂ)) k
  | (a, none) :: bs,     c, k =>
      ∀ g : ℕ → ℂ, underBinders de fuel bs { c with amps := (a, g) :: c.amps } k

/-- The precondition column, as a `Prop`. -/
noncomputable def SpecBlock.pre (b : SpecBlock) (de : DefEnv) (fuel : Nat) (c : Ctx) : Prop :=
  underBinders de fuel b.binders c (fun c' => SProp'.holds de fuel c' b.requires)

/-! ## §5 ★★★★★★ THE WIRES AN ASSERTION **NAMES** — the primitive the `none` arm was missing

⚠⚠ **WHY THIS EXISTS.**  `specTriple`'s `| none =>` arm is a FULL `dim`-wide density equality, and
`Assertion.toVec` pads every UNNAMED wire with `|0⟩`.  A MEASURING block leaves a MIXTURE on its
record band, so that equality is FALSE of it — not hard, false.  Confirmed numerically on
`primer`'s `gadgetPaper` (2026-08-24): the DATA marginal matches the target exactly at
`n = 1,2,3` for real and complex `α`, while the record wire comes back maximally mixed
(`diag = [0.5, 0.5]`); a control reading `Rz(d+i,0)` as the identity instead of `Z` breaks the
data marginal too, so the block's kickback cancellation is sound and it is the OBLIGATION that is
wrong.  `QParamMeaning.lean` says the same in terms — it keeps `specTripleTooStrong` as a negative
example, gives DJ as the identical evidence, and states the intent: *"A KET NAMES A BAND, AND A KET
ASSERTION CONSTRAINS ONLY THAT BAND."*  ⚠ The fix it points at, `specTripleStabilises`, was never
written.

★ **THE FIRST THING THE FIX NEEDS IS THIS FUNCTION**, under every candidate design: to say
"stabilised on the wires the assertion names, free elsewhere" you must be able to COMPUTE that set.
`Band.wires` (§1) gives it for a band; these lift it to a writer and to a general ket.  Nothing
here changes any existing meaning — it is additive, and `specTriple` is untouched. -/

/-- the wires a WRITER names.  `tensor` is composition on disjoint bands, so the wires append. -/
noncomputable def Writer.wires (de : DefEnv) (fuel : Nat) (c : Ctx) : Writer → List Nat
  | .ketE _ b     => b.wires de fuel c
  | .ketConst _ b => b.wires de fuel c
  | .ketPlus b    => b.wires de fuel c
  | .ketMinus b   => b.wires de fuel c
  | .tensor l r   => Writer.wires de fuel c l ++ Writer.wires de fuel c r

/-- the wires a KET names.

⚠ THE BINDERS ARE WHY THIS IS NOT A ONE-LINER.  A `Σ v < e . k` (and an indexed `⊗`) may have
BAND EXPRESSIONS THAT MENTION `v` — `Lookup`'s segment bands do — so the named set is the union
over the binder's whole range, taken in the same `c.withVar` the denotation uses.  Reading the body
at the outer `c` would name the wrong wires at every `v ≠ 0`, silently.

⚠ `ampAt` NAMES NOTHING.  `α(e)` is a coefficient standing alone; it contributes an amplitude and
no wire.  Returning `[]` is the honest answer, not a gap. -/
noncomputable def Ket.wires (de : DefEnv) (fuel : Nat) : Ctx → Ket → List Nat
  | c, .w x           => Writer.wires de fuel c x
  | c, .smul _ k      => Ket.wires de fuel c k
  | c, .add l r       => Ket.wires de fuel c l ++ Ket.wires de fuel c r
  | _, .ampAt _ _     => []
  | c, .sum v bd k    =>
      (List.range (toN (SExpr.evalF de fuel c bd))).flatMap
        (fun j => Ket.wires de fuel (c.withVar v (j : ℂ)) k)
  | c, .tensorIx v bd k =>
      (List.range (toN (SExpr.evalF de fuel c bd))).flatMap
        (fun j => Ket.wires de fuel (c.withVar v (j : ℂ)) k)

/-- the wires an ASSERTION names. -/
noncomputable def Assertion.wires (de : DefEnv) (fuel : Nat) (c : Ctx) (a : Assertion) : List Nat :=
  Ket.wires de fuel c a.ket

end FormalRV.QParamSpec.QParamSpec
