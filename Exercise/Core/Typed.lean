/-
  Exercise.Core.Typed — LANE FinW: PROTOTYPE OF LEVEL 1 (DEPENDENT WIDTHS), AND ITS VERDICT.
  ═══════════════════════════════════════════════════════════════════════════════════════════════
  THE CLAIM UNDER TEST (owner's L1): "if a gadget of width `w` indexes wires by `Fin w`, then
  out-of-range is unrepresentable, and we never worry about wiring while proving semantics."

  ⚠⚠ THE VERDICT IS: **THE CLAIM IS TRUE AND WORTHLESS, BECAUSE `Fin` DOES NOT REJECT AN
  OUT-OF-RANGE INDEX — IT ALIASES IT ONTO AN IN-RANGE ONE.**  Every failure mode L1 was supposed
  to remove is still present; it has been converted from a LOUD failure (an index ≥ w, which a
  checker can name) into a SILENT one (a different, perfectly legal wire).  And the silent form is
  precisely defect (b) of the core lane — `ctrl q (X q)`, which is proved not reversible and which
  all five shipped guards accept.  Three theorems below (`fin_literal_wraps`, `fin_add_wraps`,
  `fin_sub_wraps`) are the whole argument, and they close by `rfl`.

  WHAT IS IN THIS FILE — every claim is a theorem, none is a comment.
    §1  the L1 type itself: `TCirc w`, wires `Fin w`, loop HOAS over `Fin n`; `swap[2]`, an
        H-layer of width `n`, and `erase` (so that terms can be compared by `rfl`)
    §2  FINDING 1 — `Fin`'s `OfNat` is MODULAR: `(3 : Fin 2) = 1`.  A `TCirc 2` written with two
        distinct-looking wires IS the self-controlled `CX`, definitionally
    §3  FINDING 2 — `Fin`'s `Add`/`Sub` are MODULAR: `anc + j` that overflows becomes an INPUT
        wire; `anc + j - 1` at `j = 0` becomes the TOP wire.  Contrast: `Nat` truncates instead.
        Both are wrong; `Fin` is wrong DIFFERENTLY, not less
    §4  the DISCIPLINED L1 that does work (ban `Fin`'s arithmetic; every wire is `⟨e, by omega⟩`),
        the AND chain written in it, and the ANNOTATION COUNT — the honest cost
    §5  what L1 does NOT give at any price: DISJOINTNESS.  A fully well-typed `TCirc 8` that is
        `CX 2 2`; and `place` — the map's TYPE `Fin w → Fin W` says nothing about injectivity
    §6  the CHEAPER ALTERNATIVE: `Nat` wires + a checker that discharges `i < w` from the loop
        bound.  `localWire_discharge` does it in ten lines, with ZERO annotation in the program
        text, and `affineOf_declines_truncating_sub` shows it DECLINES rather than lying
    §7  the reduction: the first-order dependent wire `TWire` IS `GExpr` + the checker's `Prop`.
        `TWire.ofAffine` builds it FROM the checker.  So dependent types and the checker are the
        same theorem — the only difference is whether an undischarged obligation BLOCKS
    §8  why blocking is the wrong default HERE: `overread_untypable`.  An audit tool must be able
        to WRITE DOWN the defective circuit it is exposing

  SCOPE.  A prototype, deliberately: `TCirc` has no `measure`/`when`/`ite`/`call`.  Adding them
  changes none of §2–§8 (they are facts about `Fin`, not about the constructor set).
-/
import Exercise.Core.Syntax
import FormalRV.Verifier.ProofGate

namespace Exercise.Core.Typed

open FormalRV.Shor.Program.GateLang
open Exercise.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1. THE L1 TYPE — width in the type, wires in `Fin w`

The width is a TYPE PARAMETER, so a term of type `TCirc w` cannot mention a wire outside
`[0, w)`: `Fin w` has no such inhabitant.  That much of the owner's claim is simply true, and it
is the whole of what L1 buys.  §2 and §3 are about what it does NOT buy. -/

/-- The one-qubit alphabet, as in `Exercise/LANGUAGE.md` §1 row 3. -/
inductive TGate where
  | X | H | Rz (k : Nat)
deriving Repr, DecidableEq

def TGate.name : TGate → String
  | .X => "X" | .H => "H" | .Rz _ => "Rz"

/-- **Level 1.**  A circuit of width `w`.  Wire positions are `Fin w`; the loop is HOAS over
    `Fin n`, which is what puts `i.isLt` in scope inside the body (§4 — that is the mechanism
    that answers "where does the bound proof come from").

    ⚠ THE PRICE IS VISIBLE IN THIS DECLARATION.  `for_`'s body is a FUNCTION, so `TCirc` is not
    first-order data: `deriving Repr` on it fails with
      `failed to synthesize  Repr (Fin n → TCirc w)`
    and `DecidableEq` fails the same way.  No printer, no parser target, no structural checker,
    no `#guard`-pinned AST — the entire apparatus of `Exercise/Core/{Syntax,Elab}.lean` is
    predicated on the circuit being data, and this constructor takes that away. -/
inductive TCirc (w : Nat) : Type where
  | skip : TCirc w
  | seq  : TCirc w → TCirc w → TCirc w
  | gate : TGate → Fin w → TCirc w
  | ctrl : Fin w → TCirc w → TCirc w
  | for_ (n : Nat) (body : Fin n → TCirc w) : TCirc w

/-- Sequential composition, at a fixed width. -/
infixr:25 " ⨟ᵗ " => TCirc.seq

/-- A flat gate listing: the ONLY observation of a `TCirc` that survives the loss of the AST.
    A `ctrl` prefixes its wire onto every gate underneath it, so `ctrl a (ctrl b (X c))` is
    `("ccX", [a, b, c])`. -/
abbrev Listing := List (String × List Nat)

/-- Erase a typed circuit to its gate listing.  Loops are UNROLLED — there is no loop left to
    print, which is the §1 price made concrete. -/
def TCirc.erase {w : Nat} : TCirc w → Listing
  | .skip        => []
  | .seq a b     => a.erase ++ b.erase
  | .gate g q    => [(g.name, [q.val])]
  | .ctrl c b    => b.erase.map (fun p => ("c" ++ p.1, c.val :: p.2))
  | .for_ _n body => (List.ofFn (fun i => (body i).erase)).flatten

/-- `CX a b = ctrl a (X b)` — derived, as LANGUAGE.md §2 requires. -/
def cx {w : Nat} (a b : Fin w) : TCirc w := .ctrl a (.gate .X b)

/-- `CCX a b c = ctrl a (ctrl b (X c))`. -/
def ccx {w : Nat} (a b c : Fin w) : TCirc w := .ctrl a (.ctrl b (.gate .X c))

/-! ### The three gadgets the task asks for -/

/-- `gadget swap[2]` — LANGUAGE.md §3 verbatim, at L1.  The width is in the TYPE. -/
def swap2 : TCirc 2 := cx 0 1 ⨟ᵗ cx 1 0 ⨟ᵗ cx 0 1

theorem swap2_erase :
    swap2.erase = [("cX", [0,1]), ("cX", [1,0]), ("cX", [0,1])] := rfl

/-- `gadget hLayer[n]: for i < n: H(i)`, placed in a width-`w` gadget.

    ★ THIS IS THE ANSWER TO QUESTION (a), AND IT IS A GOOD ONE.  The bound proof for the wire
    is NOT written per iteration: the user supplies ONE inequality `n ≤ w` at the loop, and
    `Fin.castLE` turns the binder's own `i.isLt` into the wire's bound.  No `Fin.mk _ h` appears.
    That works because `for_` is HOAS — the binder is a real `Fin n`, so its bound is in scope. -/
def hLayerT (n w : Nat) (h : n ≤ w) : TCirc w :=
  .for_ n (fun i => .gate .H (Fin.castLE h i))

theorem hLayerT_erase : (hLayerT 3 3 (by omega)).erase = [("H",[0]), ("H",[1]), ("H",[2])] := rfl

/-- Placed at an offset the cast alone cannot express, the H-layer needs `Fin.mk`: see §4. -/
def hLayerAtT (n w base : Nat) (h : base + n ≤ w) : TCirc w :=
  .for_ n (fun i => .gate .H ⟨base + i.val, by omega⟩)

theorem hLayerAtT_erase :
    (hLayerAtT 3 8 5 (by omega)).erase = [("H",[5]), ("H",[6]), ("H",[7])] := rfl

/-- **`n = 0`, part 1 — the benign half.**  `Fin 0` is uninhabited, so a zero-trip loop's body is
    never applied and the circuit is empty.  No `Nat`-truncation edge case, and no wire is
    demanded of an empty range.  This IS a genuine L1 win over `for i < n` on `Nat`. -/
theorem hLayerT_zero : (hLayerT 0 5 (by omega)).erase = [] := rfl

/-- **`n = 0`, part 2 — the trap.**  The loop's own obligation `n ≤ w` is DISCHARGED BY `n = 0`
    for every `w`, so at a degenerate instantiation the type system asks for nothing at all.  The
    project already knows this failure shape: four of the six Gidney-2025 loops "succeed" at
    length 0.  L1 does not detect it; it is satisfied by it. -/
theorem zeroTrip_bound_is_free (w : Nat) : 0 ≤ w := Nat.zero_le w

/-! ## §2. FINDING 1 — `Fin`'s numeral instance is MODULAR, so out-of-range is ALIASED, not rejected

The owner's claim, precisely: "out-of-range is unrepresentable".  It is unrepresentable in exactly
the sense that `3` is unrepresentable in `Fin 2` — writing `3` produces `1`.  The index is not
rejected.  It is silently replaced by a DIFFERENT LEGAL WIRE.  For a wiring bug that is the worst
possible outcome: the error class is not eliminated, it is laundered into the aliasing class. -/

/-- An out-of-range LITERAL is accepted and wrapped. -/
theorem fin_literal_wraps : (3 : Fin 2) = 1 := rfl

/-- …and it wraps at any width. -/
theorem fin_literal_wraps' : (9 : Fin 8) = 1 := rfl

/-- **THE HEADLINE.**  A `TCirc 2` in which the programmer wrote a control `3` and a target `1` —
    two indices that are not equal as numerals — IS, definitionally, the self-controlled `CX`.
    `Fin`-indexing MANUFACTURED defect (b) out of what would have been a range error. -/
theorem fin_typing_manufactures_aliasing :
    (cx 3 1 : TCirc 2) = cx 1 1 := rfl

/-- …and the erased circuit is the pathology the core lane names: `CX q q`, which is not
    reversible and which all five shipped guards accept. -/
theorem fin_typing_manufactures_aliasing' :
    (cx 3 1 : TCirc 2).erase = [("cX", [1,1])] := rfl

/-- The pathology needs no out-of-range index at all, of course: `ctrl q (X q)` is a well-typed
    `TCirc w` for every `w ≥ 1`.  L1 addresses defect (b) not at all. -/
theorem selfControl_is_welltyped (w : Nat) (q : Fin (w+1)) :
    (cx q q).erase = [("cX", [q.val, q.val])] := rfl

/-! ## §3. FINDING 2 — `Fin`'s ARITHMETIC is modular too, and this is where real gadgets break

The task names the AND chain, whose body indexes `anc + j - 1` and `j + 1`.  Doing that arithmetic
in `Fin w` is the obvious way to keep the result in range without proofs.  It is also wrong. -/

/-- An ancilla offset that OVERFLOWS the register becomes an INPUT wire.  `anc = 4`, `j = 5`,
    `w = 8`: the intended wire 9 is out of range — exactly the bug the programmer wants caught —
    and `Fin` reports it as wire 1, which is in the input band. -/
theorem fin_add_wraps : ((4 : Fin 8) + 5) = 1 := rfl

/-- `anc + j - 1` at `anc = 0, j = 0` becomes the TOP wire of the register. -/
theorem fin_sub_wraps : ((0 : Fin 8) - 1) = 7 := rfl

/-- The `Nat` alternative is wrong too — it TRUNCATES.  The point of putting the two side by side
    is that `Fin` is not *safer* here, it is *differently wrong*: `Nat` gives wire 0, `Fin 8`
    gives wire 7, the programmer meant "no such wire", and neither says so. -/
theorem nat_sub_truncates : (0 : Nat) - 1 = 0 := rfl

/-- The same divergence, stated as one proposition: at the first cell of the AND chain the two
    index disciplines disagree about which wire is read, and both answers are legal wires. -/
theorem fin_and_nat_disagree_on_the_same_expression :
    ((0 : Fin 8) - 1).val ≠ (0 - 1 : Nat) := by
  have hf : ((0 : Fin 8) - 1).val = 7 := rfl
  have hn : (0 - 1 : Nat) = 0 := rfl
  omega

/-- An AND-chain cell whose "previous ancilla" is computed with `Fin` arithmetic at the first
    iteration.  Every wire is in range by construction; the cell nevertheless reads wire 7, which
    belongs to no band the programmer declared. -/
def andCellWrapped : TCirc 8 := ccx (0 + 2) (0 - 1) (0 + 0)

theorem andCellWrapped_reads_the_top_wire :
    andCellWrapped.erase = [("ccX", [2, 7, 0])] := rfl

/-- And when the overflow lands on a wire the cell already uses, the cell becomes self-controlled.
    `w = 8`, control `4 + 5 = 1`, target `1`: a `TCirc 8` term that is `ccX 1 1 1`. -/
def andCellCollided : TCirc 8 := ccx (4 + 5) 1 1

theorem andCellCollided_is_self_controlled :
    andCellCollided.erase = [("ccX", [1, 1, 1])] := rfl

/-! ## §4. THE DISCIPLINED L1 — the version that actually works, and what it costs

The repair is forced: **do not use `Fin`'s `OfNat`, `Add`, `Sub` or `Mul` on wires.**  Compute the
index in `Nat` and attach the bound with `Fin.mk`.  Then out-of-range really is unrepresentable,
because there is no wrapping operation left to hide it.

★ QUESTION (a), FULL ANSWER.  The proof `h : i < w` comes from the binder: HOAS gives `i : Fin n`,
so `i.isLt : i.val < n` is in scope, and `by omega` closes `base + i.val < w` from `i.isLt` plus
ONE width hypothesis in the gadget's signature.  The user never writes an arithmetic proof by
hand.  But there is one `by omega` per DISTINCT WIRE EXPRESSION, not one per loop — `castLE`
suffices only for the bare index. -/

/-- `gadget andChain[w]` — the 0-based rebase of `Exercise/Oracles.lean:47`'s `andChain`:
    inputs at `[0, n)`, ancillas at `[anc, anc + n - 2)`, cell `j` is
    `CCX (j+2) (anc+j) (anc+j+1)`.

    ★ THE COST, COUNTED.  Signature: 2 hypotheses (`h`, `hn`) that the untyped gadget does not
    have.  Body: 6 `by omega` (three head wires, three loop wires).  The untyped gadget in
    `Oracles.lean` is 5 lines and carries none of them.  The proof burden did not vanish — it
    moved from the theorem into the program text, which is question (c)'s answer. -/
def andChainT (n anc w : Nat) (h : anc + n ≤ w) (hn : 2 ≤ n) : TCirc w :=
  ccx ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨anc, by omega⟩
  ⨟ᵗ .for_ (n - 3) (fun j =>
        ccx ⟨j.val + 2, by have := j.isLt; omega⟩
            ⟨anc + j.val, by have := j.isLt; omega⟩
            ⟨anc + j.val + 1, by have := j.isLt; omega⟩)

/-- The disciplined gadget is the RIGHT circuit, not merely a well-typed one: at `n = 5`,
    `anc = 5`, `w = 10` it is exactly what `Oracles.andChain` produces.  Without this, the six
    `omega`s would be evidence only that something type-checks. -/
theorem andChainT_erase :
    (andChainT 5 5 10 (by omega) (by omega)).erase
      = [("ccX", [0,1,5]), ("ccX", [2,5,6]), ("ccX", [3,6,7])] := rfl

/-- **`n = 0` under the discipline (question (b)).**  `n - 3` truncates to `0`, so the loop is
    empty — but the HEAD cell still fires, and its hypothesis `2 ≤ n` is what stops the gadget
    from being written at `n = 0` at all.  ⚠ NOTE WHAT DID THE WORK: not `Fin`, but the
    hand-written side condition `hn`.  `Fin` had nothing to say about `n - 3`. -/
theorem andChainT_smallest : (andChainT 2 2 4 (by omega) (by omega)).erase
      = [("ccX", [0,1,2])] := rfl

/-! ## §5. WHAT L1 DOES NOT GIVE AT ANY PRICE — DISJOINTNESS

Every wire below is `< w` and every term below type-checks.  The circuits are still wrong.  This
is the formal content of core-lane refutation (b): range and disjointness are different
properties, and `Fin` is a range property. -/

/-- Band A = `[0,4)`, band B = `[2,6)`, both inside `TCirc 8`.  Every wire type-checks. -/
def bandA (i : Nat) (h : i < 4) : Fin 8 := ⟨i, by omega⟩
def bandB (k : Nat) (h : k < 4) : Fin 8 := ⟨2 + k, by omega⟩

/-- `CX A[2] B[0]` — two wires from two DIFFERENT declared registers, both well-typed, and the
    gate is `CX 2 2`.  A fully L1-typed term that is the non-reversible pathology. -/
def bandOverlapT : TCirc 8 := cx (bandA 2 (by omega)) (bandB 0 (by omega))

theorem bandOverlapT_is_self_controlled : bandOverlapT.erase = [("cX", [2,2])] := rfl

/-- And the width obligation L1 *does* ask for is satisfied at the same time — indeed it is free,
    because a gadget's width is normally DEFINED as the sum of its bands.  `n ≤ anc + n` holds by
    `Nat.le_add_left` no matter how badly `anc` overlaps the input band.  **The obligation L1
    makes mandatory is the weak one; the property that matters is not expressible in it.** -/
theorem l1_obligation_is_free (n anc : Nat) : n ≤ anc + n := Nat.le_add_left n anc

theorem l1_obligation_holds_while_bands_overlap :
    (4 ≤ 2 + 4) ∧ ∃ q, q < 4 ∧ 2 ≤ q ∧ q < 2 + 4 := ⟨by omega, 2, by omega, by omega, by omega⟩

/-- Placement at L1: a gadget of width `w` is placed into a circuit of width `W` by a map.  The
    map's TYPE is `Fin w → Fin W`. -/
def place {w W : Nat} (m : Fin w → Fin W) : TCirc w → TCirc W
  | .skip        => .skip
  | .seq a b     => .seq (place m a) (place m b)
  | .gate g q    => .gate g (m q)
  | .ctrl c b    => .ctrl (m c) (place m b)
  | .for_ n body => .for_ n (fun i => place m (body i))

/-- **The map's type says nothing about injectivity.**  `fun _ => 0` is a perfectly good
    `Fin 2 → Fin 8`, and placing `swap[2]` through it collapses all three CNOTs onto one wire.
    LANGUAGE.md §3's table claims "wire disjointness ← injectivity of the map"; at L1 the map is
    a Lean function and its type is not the injectivity statement.  Injectivity remains a
    SEPARATE obligation, exactly as in the untyped design. -/
theorem place_collapses_the_gadget :
    (place (fun _ => (0 : Fin 8)) swap2).erase
      = [("cX", [0,0]), ("cX", [0,0]), ("cX", [0,0])] := rfl

/-! ## §6. THE CHEAPER ALTERNATIVE — `Nat` wires, and a CHECKER that discharges `i < w`

Keep the first-order AST.  A wire is a `GExpr`; the checker sees the loop binder's bound and the
gadget's width and discharges `∀ i < n, wire < w` itself.  The analysis already exists in this
lane (`Exercise.Core.affineOf`, proved sound by `affineOf_eval`) and it was already applied to
CALL sites (`fitsDischarge`); what was missing is the LOCAL-WIRE direction, which is the lemma
below.  Ten lines, and it discharges the whole AND chain with no annotation in the program. -/

/-- **The checker discharges the loop-bound obligation.**  If the wire expression is affine in the
    loop binder — `c·i + k` — and its maximum `c·(n-1) + k` is below the width, then every
    iteration's wire is in range.  `affineOf_eval` supplies the first half, `affine_image_lt` the
    second; both are already `#verify_clean` in `Core/Smoke.lean`. -/
theorem localWire_discharge {e : GExpr} {c : Nat} {k : GExpr}
    (hc : affineOf e = some (c, k)) (env : VarEnv) (aenv : ArrEnv) (n w : Nat)
    (hmax : c * (n - 1) + k.eval env aenv < w) :
    ∀ i, i < n → e.eval ((idxVar, i) :: env) aenv < w := by
  intro i hi
  rw [affineOf_eval e c k hc env aenv i]
  exact affine_image_lt hi hmax

/-! ### The AND chain's three wires, as the untyped checker sees them.
`#i` is the loop binder (`Exercise.Core.idxVar`); `anc` is a gadget parameter. -/

/-- cell control: `#i + 2`. -/
def acW1 : GExpr := .add (.var idxVar) (.lit 2)
/-- previous ancilla: `anc + #i`. -/
def acW2 : GExpr := .add (.var "anc") (.var idxVar)
/-- next ancilla: `anc + #i + 1`. -/
def acW3 : GExpr := .add (.add (.var "anc") (.var idxVar)) (.lit 1)

theorem acW1_affine : affineOf acW1 = some (1, .add (.lit 0) (.lit 2)) := rfl
theorem acW2_affine : affineOf acW2 = some (1, .add (.var "anc") (.lit 0)) := rfl
theorem acW3_affine :
    affineOf acW3 = some (1, .add (.add (.var "anc") (.lit 0)) (.lit 1)) := rfl

/-- **The whole AND-chain body, discharged by the checker, with ZERO annotation in the program
    text.**  Compare `andChainT` (§4): 2 hypotheses and 6 `by omega` written by the programmer.
    Here the programmer writes the gadget exactly as `Oracles.lean:47` already does, and the
    checker produces the same three facts from the loop bound and the width. -/
theorem andChain_wires_discharged (n anc w : Nat) (h : anc + n ≤ w) (hn : 3 ≤ n) :
    (∀ i, i < n - 3 → acW1.eval [(idxVar, i), ("anc", anc)] [] < w) ∧
    (∀ i, i < n - 3 → acW2.eval [(idxVar, i), ("anc", anc)] [] < w) ∧
    (∀ i, i < n - 3 → acW3.eval [(idxVar, i), ("anc", anc)] [] < w) := by
  refine ⟨?_, ?_, ?_⟩
  · refine localWire_discharge acW1_affine [("anc", anc)] [] (n - 3) w ?_
    rw [show (GExpr.add (.lit 0) (.lit 2)).eval [("anc", anc)] [] = 2 from rfl]
    omega
  · refine localWire_discharge acW2_affine [("anc", anc)] [] (n - 3) w ?_
    rw [show (GExpr.add (.var "anc") (.lit 0)).eval [("anc", anc)] [] = anc from rfl]
    omega
  · refine localWire_discharge acW3_affine [("anc", anc)] [] (n - 3) w ?_
    rw [show (GExpr.add (.add (.var "anc") (.lit 0)) (.lit 1)).eval [("anc", anc)] []
              = anc + 1 from rfl]
    omega

/-- **And the checker DECLINES where `Fin` LIED.**  `anc + #i - 1` is the expression of §3 — the
    one `Fin` silently answered with wire 7.  `affineOf` refuses it (`Nat` subtraction does not
    commute with the affine form), so the condition comes back as a RESIDUAL OBLIGATION
    (`Obligation.localWire`, carrying its own `Prop`) instead of a wrong answer.

    That asymmetry is the whole cost/benefit case: an analysis may be incomplete, and says so; a
    type whose arithmetic is total cannot say so, because there is no failure value. -/
theorem affineOf_declines_truncating_sub :
    affineOf (.sub (.add (.var "anc") (.var idxVar)) (.lit 1)) = none := rfl

/-! ## §7. THE REDUCTION — the first-order dependent wire IS the checker's obligation

L1 as prototyped is HOAS, and HOAS costs the AST (§1).  The alternative is a FIRST-ORDER L1: keep
`GExpr` wires but make the type carry the bound.  Doing so forces the wire to be a subtype of
`GExpr` whose property is stated relative to the binders in scope — and that property is,
character for character, what `Exercise.Core.Elab.inRangeProp` already computes.  So the two
designs are not alternatives at the level of mathematics; they are the same theorem with the
proof stored in two different places. -/

/-- A first-order, bound-carrying wire: an index expression plus the checker's proposition. -/
structure TWire (bound w : Nat) (env : VarEnv) where
  e  : GExpr
  ok : ∀ i, i < bound → e.eval ((idxVar, i) :: env) [] < w

/-- **The checker is the constructor.**  `TWire.ofAffine` inhabits the dependent type using
    nothing but the affine analysis — the programmer supplies no proof.  Hence: making the bound
    intrinsic buys no NEW guarantee; it only decides whether a wire that the analysis cannot
    handle blocks the program from existing (§8). -/
def TWire.ofAffine {e : GExpr} {c : Nat} {k : GExpr} (hc : affineOf e = some (c, k))
    (env : VarEnv) (bound w : Nat) (hmax : c * (bound - 1) + k.eval env [] < w) :
    TWire bound w env :=
  ⟨e, localWire_discharge hc env [] bound w hmax⟩

/-- The converse direction is a projection: a dependent wire yields the checker's fact. -/
theorem TWire.gives_the_obligation {bound w : Nat} {env : VarEnv} (t : TWire bound w env) :
    ∀ i, i < bound → t.e.eval ((idxVar, i) :: env) [] < w := t.ok

/-- The AND chain's third wire, as a dependent wire, built by the checker at concrete parameters
    (`n = 8`, `anc = 8`, `w = 16`): the term exists and nobody wrote a proof about wires. -/
def acW3Wire : TWire 5 16 [("anc", 8)] :=
  TWire.ofAffine acW3_affine [("anc", 8)] 5 16
    (by rw [show (GExpr.add (.add (.var "anc") (.lit 0)) (.lit 1)).eval [("anc", 8)] [] = 9 from rfl]
        omega)

/-! ## §8. WHY "ILL-FORMED ⟹ DOES NOT TYPECHECK" IS THE WRONG DEFAULT FOR **THIS** REPO

The owner's question asks for a design that makes an ill-formed circuit fail to typecheck.  L1
delivers a weak version of that.  But this project's product is AUDITS OF OTHER PEOPLE'S CIRCUITS,
and several of its highest-value findings ARE index-range defects in published constructions — a
loop that over-reads its register, a lookup that drops a table slice.  A language in which those
circuits cannot be written is a language in which those defects cannot be EXHIBITED, and the
audit's conclusion silently becomes "no such program". -/

/-- **An over-reading loop has no L1 typing.**  If a loop of `n` iterations reads wire `i` of a
    register of width `w < n`, there is no function `Fin n → Fin w` realising it — the defect is
    not merely rejected, it is INEXPRESSIBLE.  The auditor cannot write the paper's circuit down,
    and therefore cannot state what is wrong with it. -/
theorem overread_untypable {n w : Nat} (h : w < n) :
    ¬ ∃ f : Fin n → Fin w, ∀ i : Fin n, (f i).val = i.val := by
  rintro ⟨f, hf⟩
  have hval : (f ⟨w, h⟩).val = w := hf ⟨w, h⟩
  have hlt : (f ⟨w, h⟩).val < w := (f ⟨w, h⟩).isLt
  omega

/-- The same defect in the untyped design is an ordinary term plus a FALSE obligation — which is
    exactly what an audit wants to produce: the circuit, and the statement it violates. -/
theorem overread_obligation_is_false {n w : Nat} (h : w < n) :
    ¬ (∀ i, i < n → (GExpr.var idxVar).eval [(idxVar, i)] [] < w) := by
  intro hall
  have h1 := hall w h
  rw [show (GExpr.var idxVar).eval [(idxVar, w)] [] = w from rfl] at h1
  omega

/-! ## §9. THE LEDGER — what L1 costs and what it buys, as a table of the theorems above

| claim of L1 | status | evidence |
|---|---|---|
| out-of-range wire is unrepresentable | ⚠ TRUE BUT LAUNDERED | `fin_literal_wraps`, `fin_add_wraps` |
| …so we stop worrying about wiring | ✗ FALSE | `fin_typing_manufactures_aliasing`, `bandOverlapT_is_self_controlled` |
| loop bodies type without hand proofs | ✓ TRUE for the bare index | `hLayerT` (`Fin.castLE`, no `Fin.mk`) |
| …including index arithmetic | ✗ FALSE — one `omega` per wire expression | `andChainT` (2 hyps + 6 `omega`) |
| `n = 0` is handled | ✓ half — empty body; ✗ half — obligation vacuous | `hLayerT_zero`, `zeroTrip_bound_is_free` |
| the map's injectivity is a typing fact | ✗ FALSE | `place_collapses_the_gadget` |
| the AST survives | ✗ FALSE — `deriving Repr` fails on HOAS | §1 docstring |
| the alternative is weaker | ✗ FALSE — same theorem, different storage | `localWire_discharge`, `TWire.ofAffine` |
| ill-formed ⟹ no typecheck is desirable | ⚠ NOT HERE | `overread_untypable` |
-/

/-! ## §10. THE GATE -/

#verify_clean Exercise.Core.Typed.swap2_erase
#verify_clean Exercise.Core.Typed.hLayerT_erase
#verify_clean Exercise.Core.Typed.hLayerAtT_erase
#verify_clean Exercise.Core.Typed.hLayerT_zero
#verify_clean Exercise.Core.Typed.zeroTrip_bound_is_free
#verify_clean Exercise.Core.Typed.fin_literal_wraps
#verify_clean Exercise.Core.Typed.fin_literal_wraps'
#verify_clean Exercise.Core.Typed.fin_typing_manufactures_aliasing
#verify_clean Exercise.Core.Typed.fin_typing_manufactures_aliasing'
#verify_clean Exercise.Core.Typed.selfControl_is_welltyped
#verify_clean Exercise.Core.Typed.fin_add_wraps
#verify_clean Exercise.Core.Typed.fin_sub_wraps
#verify_clean Exercise.Core.Typed.nat_sub_truncates
#verify_clean Exercise.Core.Typed.fin_and_nat_disagree_on_the_same_expression
#verify_clean Exercise.Core.Typed.andCellWrapped_reads_the_top_wire
#verify_clean Exercise.Core.Typed.andCellCollided_is_self_controlled
#verify_clean Exercise.Core.Typed.andChainT_erase
#verify_clean Exercise.Core.Typed.andChainT_smallest
#verify_clean Exercise.Core.Typed.bandOverlapT_is_self_controlled
#verify_clean Exercise.Core.Typed.l1_obligation_is_free
#verify_clean Exercise.Core.Typed.l1_obligation_holds_while_bands_overlap
#verify_clean Exercise.Core.Typed.place_collapses_the_gadget
#verify_clean Exercise.Core.Typed.localWire_discharge
#verify_clean Exercise.Core.Typed.acW1_affine
#verify_clean Exercise.Core.Typed.acW2_affine
#verify_clean Exercise.Core.Typed.acW3_affine
#verify_clean Exercise.Core.Typed.andChain_wires_discharged
#verify_clean Exercise.Core.Typed.affineOf_declines_truncating_sub
#verify_clean Exercise.Core.Typed.TWire.gives_the_obligation
#verify_clean Exercise.Core.Typed.overread_untypable
#verify_clean Exercise.Core.Typed.overread_obligation_is_false

end Exercise.Core.Typed
