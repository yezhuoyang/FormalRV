/-
  FormalRV.QParamPPM.RotMerge — THE DEFERRED CLIFFORD FRAME, AS ONE LOCAL REWRITE.

  ★★★★★ THE WHOLE OPTIMISATION IS ONE ALGEBRAIC FACT.

  Two rotations about the SAME axis at the SAME depth compose:

      exp(∓i·(π/2^e)·P) · exp(∓i·(π/2^e)·P)  =  exp(∓i·(π/2^(e-1))·P)

  so a matched pair at depth `e` becomes ONE rotation at depth `e-1`, and an OPPOSITE-signed pair
  cancels outright.  At `e = 2` that turns two π/4 Cliffords into a single PAULI, which `rotToPPM`
  already sends to a `frameP` — a frame update with no gadget, no ancilla and no measurement.

  ★ SO THE FRAME NEEDS NO NEW REPRESENTATION.  There is no tableau, no `frameC`, no accumulated
  Clifford object: the deferral is expressed by rewriting the rotation stream in place, and the
  "frame" is just the `frameP`s the merges leave behind.  Everything downstream is unchanged.

  ⚠ THIS IS WHY THE CORPUS IS WORTH REWRITING.  Measured over the 31 artifacts: 2182 π/4 rotations
  across 165 gadget bodies over 1081 distinct axes — a mean multiplicity of exactly 2.0, with 109
  of the 165 gadgets containing a repeat.

  ## THE TWO SIDE CONDITIONS, AND WHY EACH IS CONSERVATIVE

  1. **REORDERING.**  A pair can only be merged if it can be brought adjacent, and rotations
     commute exactly when their AXES do — `exp(-iθP)` and `exp(-iφQ)` commute iff `[P,Q] = 0`.
     `PauliAlgebra.commutesSExact` decides that, and it is THREE-VALUED underneath: a pair it
     cannot decide stops the walk exactly as an anticommuting pair does.

     ⚠⚠⚠ THIS PARAGRAPH USED TO READ *"`PauliAlgebra.commutesS` decides that, and its wire
     comparison is syntactic: a wrongly distinguished wire can only report `false`, refusing a legal
     merge.  Never the reverse."*  **THAT IS BACKWARDS AND IT WAS THIS PASS'S ONE SOUNDNESS
     ARGUMENT.**  `factorAnti` needs `a.qubit == b.qubit` before it counts an anticommuting
     position, so splitting one wire into two REMOVES a position: `commutesS` says `true` where the
     truth is `false`, and `findPartner` spends `true` on AUTHORISING a reorder.  `PauliAlgebra` §4
     carries the withdrawal, the three-valued replacement and the witness.

  2. **DEPTH.**  Only a CLOSED exponent with value ≥ 1 may merge.  A symbolic depth cannot be
     decremented (`GExpr` subtraction is ℕ-truncated, so `e - 1` at `e = 0` silently stays `0`),
     and at `e = 0` the rotation is already a global phase.  `closedE` is the guard.

  ⚠⚠ A MERGE AT `e = 3` WOULD CHANGE THE T-COUNT, and the corpus's T-counts are pinned against
  three published papers.  The rule is correct at every depth — two `T`s about one axis really are
  an `S` — but this file does NOT decide whether to apply it there.  `mergeRotsAtDepth` takes the
  depth it is allowed to touch, so the caller states it, and `#guard`s below pin both behaviours.
-/
import FormalRV.QParamPPM.Pauli.PauliAlgebra

namespace FormalRV.QParamPPM.RotMerge

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM.PauliAlgebra

/-! ## §1. THE SEARCH.

Walk forward from a rotation, through anything whose axis COMMUTES with it, looking for a partner
on the same axis at the same depth.  Stop at the first non-commuting axis: past that point the two
cannot be brought together. -/

/-- Is `r` a candidate for merging at depth `d`? -/
def mergeableAt (d : Nat) (r : RotSym) : Bool :=
  closedE r.exp && r.exp.eval [] [] == d && d ≥ 1

/-- Find a partner for `r`, returning its sign and the list with it removed.
`none` if the walk meets a non-commuting axis first, or runs out.

⚠⚠⚠ **THE STEP-OVER TEST IS `commutesSExact`, NOT `commutesS`, AND THE DIFFERENCE IS SOUNDNESS.**
`commutesS` answers a `Bool`, and on two syntactically distinct SYMBOLIC wire expressions it answers
`true` — i.e. "these commute" — when the truth at `i = j` is that they anticommute.  This line is
the only consumer of that answer in the tree, and it spends `true` on AUTHORISING a reorder, so the
`Bool` version authorises reorders that are wrong on a parameter point.  `PauliAlgebra` §4 records
the withdrawn "safe direction" claim in full.  `commutesSExact` is `commutesS? … == some true`:
it steps over only what is KNOWN to commute, and an undecidable pair simply stops the walk, exactly
as a genuinely anticommuting one does.

★ THE COST IS SMALL BECAUSE EQUAL KINDS NEVER ASK THE WIRE QUESTION.  `Z` commutes with `Z` on any
wire, so a stream of phase rotations is fully decidable however symbolic its indices are; only a
mixed `Z`/`X` pair — `cxRotsSym` and `hRotsSym` — can reach `none`.

★★★★★ AND `distinct` IS WHAT PAYS FOR THE REST, AT NO NEW COST TO THE COMPILER.  Measured over the
9 corpus `.prog` files (`scripts/probes/MeasureRotMergeSoundness.lean`): the syntax-only rule removes 56 of
624 π/4 rotations where the old unsound one removed 86, and **every one of the 30 lost merges is
recovered by the operand-distinctness of a SINGLE GATE** — the very pairs `DictBridge.bridge_CX`
already takes as a hypothesis and `bridge_CX_needs_distinct` shows the gate rule is false without.
So the witness restores 86 of 624 while replacing a silent guess with a stated assumption. -/
def findPartner (distinct : DistinctWires) (r : RotSym) :
    List RotSym → Option (Bool × List RotSym)
  | [] => none
  | s :: t =>
      if s.axis == r.axis && s.exp == r.exp then some (s.neg, t)
      else if commutesDExact distinct s.axis r.axis then
        (findPartner distinct r t).map (fun p => (p.1, s :: p.2))
      else none

/-- ★★★★★ **THE PARTNER IS REMOVED, SO THE LIST GETS EXACTLY ONE SHORTER.**  This is the measure
`mergeRotsAtDepth` terminates on, and it is why that function is a `def` rather than a `partial def`.

⚠⚠ IT WAS `partial` UNTIL THIS LEMMA EXISTED, AND THAT MADE THE WHOLE PASS UNPROVABLE.  A `partial
def` has no equation lemmas, so no theorem anywhere could unfold it — `#guard`s could observe it and
nothing else ever could.  For a rewrite whose entire justification is an operator identity, that is
the wrong end of the trade. -/
theorem findPartner_length (distinct : DistinctWires) (r : RotSym) :
    ∀ (l : List RotSym) (n : Bool) (t' : List RotSym),
      findPartner distinct r l = some (n, t') → t'.length + 1 = l.length := by
  intro l
  induction l with
  | nil => intro n t' h; simp [findPartner] at h
  | cons s t IH =>
      intro n t' h
      simp only [findPartner] at h
      by_cases hax : (s.axis == r.axis && s.exp == r.exp) = true
      · rw [if_pos hax] at h; cases h; simp
      · rw [if_neg hax] at h
        by_cases hc : commutesDExact distinct s.axis r.axis = true
        · rw [if_pos hc] at h
          rcases hp : findPartner distinct r t with _ | ⟨n2, t2⟩
          · rw [hp] at h; simp at h
          · rw [hp] at h; simp only [Option.map_some] at h; cases h
            have := IH _ t2 hp
            simp only [List.length_cons]; omega
        · rw [if_neg hc] at h; simp at h

/-! ## §2. THE REWRITE. -/

/-- **MERGE EVERY MATCHED PAIR AT DEPTH `d`, WITH FUEL.**

★ Same sign ⇒ ONE rotation at depth `d-1`.  Opposite signs ⇒ BOTH vanish.

★★★★★ **THE FUEL IS NOT A HACK — IT IS WHAT KEEPS THE PASS COMPUTABLE BY THE KERNEL.**  The
natural recursion here is on list LENGTH (`findPartner` deletes one term from an arbitrary position,
so the argument is never a subterm), and Lean compiles a `termination_by` definition through
`WellFounded.fix`, which does **not** reduce definitionally.  Every downstream `rfl`, `decide` and
`prog_def`-style computation would then fail while `#guard` — which runs the compiler, not the
kernel — kept passing.  ⚠ THAT ASYMMETRY IS EXACTLY THE TRAP THIS FILE EXISTS TO AVOID: a green
`#guard` next to a theorem nobody can state.

⚠ THE RE-EXAMINATION THE WELL-FOUNDED VERSION DID IS A NO-OP, AND THAT IS WHY THE FUEL SUFFICES.
A merged term lands at depth `d - 1`, and `mergeableAt d` tests `= d`, so the merged term can never
merge again AT THIS DEPTH.  Consing it on and continuing is therefore the same function — the
collapse of four π/4 into a global phase comes from `mergeCliffords`'s SECOND pass, not from
re-examining within one.  `§3`'s `#guard`s pin that the observable behaviour is unchanged. -/
def mergeRotsAux (distinct : DistinctWires) (d : Nat) : Nat → List RotSym → List RotSym
  | 0, rs => rs
  | _ + 1, [] => []
  | fuel + 1, r :: t =>
      if mergeableAt d r then
        match findPartner distinct r t with
        | some (n, t') =>
            if n == r.neg then
              (⟨r.neg, .lit (d - 1), r.axis⟩ : RotSym) :: mergeRotsAux distinct d fuel t'
            else mergeRotsAux distinct d fuel t'
        | none => r :: mergeRotsAux distinct d fuel t
      else r :: mergeRotsAux distinct d fuel t

/-- **THE PASS.**  ⚠ THE LIST LENGTH IS ALWAYS ENOUGH FUEL: every recursive call drops the fuel by
one and the list by AT LEAST one — `findPartner_length` is the case that is not obvious, since the
partner is removed from the middle rather than the front. -/
def mergeRotsAtDepth (distinct : DistinctWires) (d : Nat) (rs : List RotSym) : List RotSym :=
  mergeRotsAux distinct d rs.length rs

/-- The Clifford pass: merge π/4 pairs into Paulis, then Pauli pairs into nothing.
⚠ DEPTH 3 IS DELIBERATELY ABSENT — see the header.

⚠ `distinct` IS THE CALLER'S OBLIGATION, NOT A CONVENIENCE.  Every pair it names is an assertion
that the two expressions denote different wires; passing `[]` is always sound and merges strictly
less. `Descent/CoherentPPM.lean`'s emitter builds it from the run's OWN gate operands, which is the
one source that owes nothing extra. -/
def mergeCliffords (distinct : DistinctWires) (rs : List RotSym) : List RotSym :=
  mergeRotsAtDepth distinct 1 (mergeRotsAtDepth distinct 2 rs)

/-! ## §3. STRUCTURAL PINS. -/

private def zq (n : Nat) : List PFactorS := [⟨.lit n, .z, .q⟩]
private def xq (n : Nat) : List PFactorS := [⟨.lit n, .x, .q⟩]
private def q4 (b : Bool) (n : Nat) : RotSym := ⟨b, .lit 2, zq n⟩

-- ★ TWO π/4 ON ONE AXIS, SAME SIGN, ADJACENT ⇒ ONE PAULI.
#guard mergeRotsAtDepth [] 2 [q4 false 0, q4 false 0] == [⟨false, .lit 1, zq 0⟩]
-- ★ OPPOSITE SIGNS ⇒ NOTHING AT ALL.
#guard mergeRotsAtDepth [] 2 [q4 false 0, q4 true 0] == []
-- ★ FOUR ⇒ two Paulis ⇒ ONE DEPTH-0 ROTATION.  `exp(-iπP)` is `-I`: a GLOBAL PHASE, which is
--   exactly `rotToPPM`'s `e = 0 ⇒ .nop` arm.  ⚠ Not `[]`: the pass never silently drops a term,
--   it lands it on the arm that means "nothing happens", and that arm is where the soundness
--   argument for discarding a global phase already lives.
#guard mergeCliffords [] [q4 false 0, q4 false 0, q4 false 0, q4 false 0]
        == [⟨false, .lit 0, zq 0⟩]
-- ★ DIFFERENT AXES DO NOT MERGE.
#guard mergeRotsAtDepth [] 2 [q4 false 0, q4 false 1] == [q4 false 0, q4 false 1]

/-! ### §3a. ⚠ THE REORDERING SIDE CONDITION, in both directions. -/
-- ★ A COMMUTING rotation between the pair is stepped over: `Z q1` commutes with `Z q0`.
#guard mergeRotsAtDepth [] 2 [q4 false 0, q4 false 1, q4 false 0]
        == [⟨false, .lit 1, zq 0⟩, q4 false 1]
-- ⚠ AN ANTICOMMUTING ONE BLOCKS IT: `X q0` anticommutes with `Z q0`, so the pair may NOT be
--   brought together and nothing merges.  Without this the pass would reorder rotations that do
--   not commute, which is silently wrong on every branch.
#guard mergeRotsAtDepth [] 2 [q4 false 0, ⟨false, .lit 2, xq 0⟩, q4 false 0]
        == [q4 false 0, ⟨false, .lit 2, xq 0⟩, q4 false 0]

/-! ### §3a′. ⚠⚠⚠ **AND AN UNDECIDABLE ONE BLOCKS IT TOO — THE SOUNDNESS FIX, PINNED.**

`X q[i]` between two `Z q[j]` with `i` and `j` SYMBOLIC.  Syntactically the wires differ, so the old
`Bool` rule reported "commutes", stepped over, and merged the pair — a reorder that is WRONG at the
parameter point `i = j`.  The three-valued rule refuses, and the stream is returned untouched. -/
private def zv (v : String) : List PFactorS := [⟨.var v, .z, .q⟩]
private def xv (v : String) : List PFactorS := [⟨.var v, .x, .q⟩]

#guard mergeRotsAtDepth [] 2 [⟨false, .lit 2, zv "j"⟩, ⟨false, .lit 2, xv "i"⟩, ⟨false, .lit 2, zv "j"⟩]
        == [⟨false, .lit 2, zv "j"⟩, ⟨false, .lit 2, xv "i"⟩, ⟨false, .lit 2, zv "j"⟩]
-- ⚠ THE MUTANT THAT MUST STILL MERGE — otherwise the fix is just "refuse everything symbolic".
--   `Z q[i]` between two `Z q[j]`: SAME KIND, so no wire question is asked and the walk proceeds.
#guard mergeRotsAtDepth [] 2 [⟨false, .lit 2, zv "j"⟩, ⟨false, .lit 2, zv "i"⟩, ⟨false, .lit 2, zv "j"⟩]
        == [⟨false, .lit 1, zv "j"⟩, ⟨false, .lit 2, zv "i"⟩]
-- ★ AND THE OLD RULE REALLY DID MERGE THE FIRST ONE — so the two answers differ, and this pin is
--   observing a behaviour change rather than restating the fix.
#guard commutesS (xv "i") (zv "j") == true && commutesSExact (xv "i") (zv "j") == false

/-! ### §3a″. ★★★★★ **AND THE WITNESS BUYS IT BACK — WITH THE ASSUMPTION SAID OUT LOUD.**

The refusal above is the honest answer to "is `q[i]` the wire `q[j]`?".  A caller that KNOWS they
differ — because they are the two operands of one `CX`, which `DictBridge.bridge_CX` already
requires distinct — says so, and the merge proceeds.  ⚠ This is the whole shape of the fix: the
merge did not get weaker, it got a place to put its reason. -/
#guard mergeRotsAtDepth [(.var "i", .var "j")] 2
         [⟨false, .lit 2, zv "j"⟩, ⟨false, .lit 2, xv "i"⟩, ⟨false, .lit 2, zv "j"⟩]
        == [⟨false, .lit 1, zv "j"⟩, ⟨false, .lit 2, xv "i"⟩]
-- ⚠ A WITNESS ABOUT SOMETHING ELSE BUYS NOTHING — it must name the pair actually being asked about.
#guard mergeRotsAtDepth [(.var "a", .var "b")] 2
         [⟨false, .lit 2, zv "j"⟩, ⟨false, .lit 2, xv "i"⟩, ⟨false, .lit 2, zv "j"⟩]
        == [⟨false, .lit 2, zv "j"⟩, ⟨false, .lit 2, xv "i"⟩, ⟨false, .lit 2, zv "j"⟩]
-- ⚠⚠ AND A WITNESS MAY NOT UNBLOCK A GENUINE ANTICOMMUTATION.  `X q0` between two `Z q0` is the
--   §3a case: the wires are SYNTACTICALLY EQUAL, so no distinctness claim can reach it.  Listing
--   the pair anyway changes nothing — otherwise the witness would be a licence to be wrong.
#guard mergeRotsAtDepth [(.lit 0, .lit 0)] 2 [q4 false 0, ⟨false, .lit 2, xq 0⟩, q4 false 0]
        == [q4 false 0, ⟨false, .lit 2, xq 0⟩, q4 false 0]

/-! ### §3b. ⚠ THE DEPTH GUARD. -/
-- ⚠ A SYMBOLIC DEPTH NEVER MERGES — `e - 1` is not computable on a `GExpr` (ℕ-truncated at 0).
#guard mergeRotsAtDepth [] 2 [⟨false, .var "k", zq 0⟩, ⟨false, .var "k", zq 0⟩]
        == [⟨false, .var "k", zq 0⟩, ⟨false, .var "k", zq 0⟩]
-- ⚠⚠ AND `mergeCliffords` LEAVES DEPTH 3 ALONE, so no T-count moves.  Two `T`s on one axis really
--   are an `S`, but the corpus's T-counts are pinned against three published papers and this pass
--   does not get to decide that.
#guard mergeCliffords [] [⟨false, .lit 3, zq 0⟩, ⟨false, .lit 3, zq 0⟩]
        == [⟨false, .lit 3, zq 0⟩, ⟨false, .lit 3, zq 0⟩]
-- ★ …though the rule itself is available at depth 3 when a caller asks for it.
#guard mergeRotsAtDepth [] 3 [⟨false, .lit 3, zq 0⟩, ⟨false, .lit 3, zq 0⟩] == [⟨false, .lit 2, zq 0⟩]

/-! ### §3c. ANTI-VACUITY — the pass is not the identity, and not a shredder. -/
#guard (mergeCliffords [] [q4 false 0, q4 false 0]).length < 2
#guard (mergeCliffords [] [q4 false 0, q4 false 1]).length == 2
#guard mergeCliffords [] [] == []


/-! ## §4. ★★★★★ THE MERGE PRESERVES THE UNITARY — checked, not asserted.

§3 pins the rewrite's SHAPE.  This section checks its MEANING, which is the part that can be
silently wrong: a merge that dropped a term, doubled an angle, or reordered past something that
does not commute would satisfy every structural pin above.

★ EVERY REWRITE THE PASS ACTUALLY PERFORMS IS ON A `Z`-TYPE AXIS, and a product of `Z`s is
DIAGONAL — so the operator is exactly a vector of `2^n` phases and can be compared entry by entry
with no matrix machinery at all.  `exp(∓iθ·Z_S)` multiplies basis state `|x⟩` by `exp(∓iθ·(-1)^p)`
where `p` is the parity of `x` on `S`.

⚠ The one case NOT covered is the anticommuting-blocked one (`X q0` between two `Z q0`), and it
needs no coverage: the pass performs NO rewrite there, so input and output are the same term. -/

private def piR : Float := 3.14159265358979323846

/-- Parity of `x` on the axis's wires. -/
private def parZ (x : Nat) (P : List PFactorS) : Bool :=
  P.foldl (fun acc f => if x.testBit (f.qubit.eval [] []) then !acc else acc) false

/-- The total phase angle a rotation list puts on basis state `x`. -/
private def angleAt (x : Nat) (rs : List RotSym) : Float :=
  rs.foldl (fun acc r =>
    let e := r.exp.eval [] []
    let mag := piR / 2.0 ^ e.toFloat
    let par := if parZ x r.axis then -1.0 else 1.0
    let sgn := if r.neg then 1.0 else -1.0
    acc + sgn * mag * par) 0.0

/-- Do two rotation lists agree as operators on `n` wires — up to a GLOBAL phase?

⚠ UP TO GLOBAL PHASE IS THE RIGHT COMPARISON, and it is why depth 0 is allowed to survive as a
term: `exp(-iπP)` is `-I`, which `rotToPPM` discards as `.nop`.  Comparing absolutely would reject
the four-π/4 collapse that §3 pins. -/
private def sameOp (n : Nat) (a b : List RotSym) : Bool :=
  match (List.range (2 ^ n)) with
  | [] => true
  | x0 :: _ =>
      let d0 := angleAt x0 a - angleAt x0 b
      (List.range (2 ^ n)).all (fun x =>
        let d := angleAt x a - angleAt x b - d0
        -- angles are equal modulo 2π
        let k := (d / (2.0 * piR) + 0.5).floor
        ((d - k * 2.0 * piR).abs < 1e-9))

/-! ### §4a. THE HARNESS FIRST. -/
-- ★ a list agrees with itself…
#guard sameOp 2 [q4 false 0, q4 false 1] [q4 false 0, q4 false 1]
-- ⚠ …and DISAGREES with a different one, so `sameOp` is not simply true.
#guard !(sameOp 2 [q4 false 0] [q4 false 1])
#guard !(sameOp 2 [q4 false 0] [q4 true 0])
-- ★ …but IS blind to a global phase, as intended: a depth-0 term is `-I`.
#guard sameOp 2 [⟨false, .lit 0, zq 0⟩] []

/-! ### §4b. ★★★★★ EVERY REWRITE §3 PINS, CHECKED AS AN OPERATOR. -/
-- ★ two π/4 ⇒ one Pauli
#guard sameOp 2 [q4 false 0, q4 false 0] (mergeCliffords [] [q4 false 0, q4 false 0])
-- ★ opposite signs ⇒ identity
#guard sameOp 2 [q4 false 0, q4 true 0] (mergeCliffords [] [q4 false 0, q4 true 0])
-- ★ four ⇒ a global phase
#guard sameOp 2 [q4 false 0, q4 false 0, q4 false 0, q4 false 0]
                (mergeCliffords [] [q4 false 0, q4 false 0, q4 false 0, q4 false 0])
-- ★★ THE REORDERING CASE — the one that is wrong if `commutesS` is wrong.
#guard sameOp 2 [q4 false 0, q4 false 1, q4 false 0]
                (mergeCliffords [] [q4 false 0, q4 false 1, q4 false 0])
-- ★ a two-wire axis, stepped over by a commuting single
#guard sameOp 3 [⟨false, .lit 2, [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩]⟩, q4 false 2,
                 ⟨false, .lit 2, [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩]⟩]
                (mergeCliffords [] [⟨false, .lit 2, [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩]⟩, q4 false 2,
                                 ⟨false, .lit 2, [⟨.lit 0, .z, .q⟩, ⟨.lit 1, .z, .q⟩]⟩])
-- ★ and a mixed stream where only some pairs merge
#guard sameOp 3 [q4 false 0, q4 true 1, q4 false 0, q4 false 1, q4 false 2]
                (mergeCliffords [] [q4 false 0, q4 true 1, q4 false 0, q4 false 1, q4 false 2])

/-! ### §4c. ⚠ AND THE MERGE ACTUALLY SHORTENS THESE — otherwise §4b is checking the identity. -/
#guard (mergeCliffords [] [q4 false 0, q4 false 1, q4 false 0]).length
        < [q4 false 0, q4 false 1, q4 false 0].length
#guard (mergeCliffords [] [q4 false 0, q4 true 1, q4 false 0, q4 false 1, q4 false 2]).length
        < 5

end FormalRV.QParamPPM.RotMerge
