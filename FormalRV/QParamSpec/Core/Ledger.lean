/-
  FormalRV.QParamSpec.Core.Ledger — ★★★ THE ONE STRUCTURAL TRAVERSAL OF AN ELABORATED `Circ`.

  ⚠ WHY THIS FILE EXISTS.  The suite grew EIGHT structurally identical walks over the elaborated
  circuit, one per lane and per column:

    | carrier | file | what is transported |
    |---|---|---|
    | `PZ`/`KZ`     | `Spec/GroverAncilla`  | a `ZeroAt` projector fact (no value) |
    | `PSk`/`KSk`   | `Spec/GroverInit`     | a `superOf` amplitude-iterate COUNT   |
    | `StL`         | `Spec/MeasAdderState` | a basis-state map `(Nat→Bool) → (Nat→Bool)` |
    | `SupW`        | `Spec/MeasAdderDepth` | the `opSupports` support LIST |
    | `WirL`        | `Spec/MeasAdderSpace` | the `Circ.wires` LIST |
    | `QubL`        | `Spec/MeasAdderSpace` | the `Circ.qubitWires` LIST |
    | `SloL`        | `Spec/MeasAdderSpace` | the `Circ.measSlots` LIST |
    | `SupLen`      | `Spec/MeasAdderResource` | the `opSupports` operation COUNT |

  The CONTENT differs; the TRAVERSAL does not.  Every one of them is a fold: a UNIT at
  `Circ.skip`, a BINARY COMPOSE at `⨾`, and then the two `unrollAsc` rules DERIVED from those two
  facts alone.  That derivation is what lives here, ONCE.

  ★ WHAT A `Ledger M` IS.  `P : Circ → M → Prop` is the reading, `one`/`mul` the monoid-ish
  composition, `skip`/`seq` the two facts, `one_mul` the single law the head/rest peel needs.
  NOTHING about the carrier is assumed beyond that: `P` may be ∀-shaped over the lowering
  (`KZ`, `KSk`: refusal-satisfiable), ∃-shaped (`StL`, `SupW`, `SupLen`), or a bare equation
  (`WirL`, `QubL`, `SloL`).  The traversal never looks inside `P`.

  ⚠ THIS IS A REFACTOR, NOT A RE-PROOF.  Every per-lane rule keeps its EXACT prior statement and
  is now a one-line instance of `Ledger.unrollAsc` / `Ledger.unrollAsc_head_rest`.  No obligation
  changed shape; no headline changed type.

  ⚠ `mul` is NOT required to be associative, and `one` is NOT required to be a right unit.  Only
  `one_mul` is needed, and only by the head/rest peel.  Asking for a `Monoid` instance would
  EXCLUDE `StL` (whose `mul` is `flip (· ∘ ·)` on a non-`Monoid` function type, associative but
  not registered) and would buy nothing — the fold is left-nested and never re-associates.
-/
import FormalRV.QParam.Elab
import FormalRV.Verifier.ProofGate

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt unrollAsc unrollAsc_succ elab_ite_true elab_ite_false)

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.Core

universe u

/-! ## §1. THE CARRIER-GENERIC LEDGER -/

/-- **A LEDGER OVER `M`**: a `Prop`-valued reading of a circuit into `M`, plus exactly the two
    facts that make it a fold over the elaborated `Circ`'s `skip`/`⨾` skeleton.

    `one_mul` is the ONLY algebraic law required, and only §2's head/rest peel uses it. -/
structure Ledger (M : Type u) where
  /-- The reading: `P c x` says circuit `c` has ledger value `x`. -/
  P : Circ → M → Prop
  /-- The value of the empty circuit. -/
  one : M
  /-- How the values of two circuits compose in sequence. -/
  mul : M → M → M
  /-- `Circ.skip` reads as `one`. -/
  skip : P Circ.skip one
  /-- `⨾` reads as `mul`. -/
  seq : ∀ {a b : Circ} {x y : M}, P a x → P b y → P (a ⨾ b) (mul x y)
  /-- `one` is a LEFT unit.  Needed only to state the head/rest peel at `G 0 = x₀`. -/
  one_mul : ∀ x : M, mul one x = x

variable {M : Type u}

/-! ## §2. THE TWO LOOP RULES, DERIVED ONCE

`elabAt` turns `Circ.forRange` into `FormalRV.QParam.unrollAsc`, whose peel is at the TAIL
(`unrollAsc_succ`).  So a loop's ledger value is the left-nested fold `G`, given by its own
recursion `G 0 = one`, `G (m+1) = mul (G m) (F m)` — supplied by the caller as a CLOSED FORM plus
the two equations it satisfies, which is what lets every instance state its answer in the shape
its lane already uses (`m * c`, `wCas n`, `(l1Update n s)^[m]`, …) rather than as an opaque fold.
-/

/-- **THE LOOP RULE.**  Abstract trip count `m`: nothing is unrolled at a number. -/
theorem Ledger.unrollAsc (L : Ledger M) {g : Nat → Circ} (F G : Nat → M)
    (h0 : G 0 = L.one) (hs : ∀ m, G (m + 1) = L.mul (G m) (F m)) :
    ∀ m, (∀ k, k < m → L.P (g k) (F k)) → L.P (FormalRV.QParam.unrollAsc g m) (G m) := by
  intro m
  induction m with
  | zero => intro _; rw [h0]; exact L.skip
  | succ k ih =>
      intro hg
      rw [FormalRV.QParam.unrollAsc_succ, hs k]
      exact L.seq (ih (fun j hj => hg j (Nat.lt_succ_of_lt hj))) (hg k (Nat.lt_succ_self k))

/-- **THE HEAD/REST LOOP RULE.**  For the one loop shape in the suite whose FIRST cell differs
    from the rest (`measAdder`'s forward propagation: `gidneyFirst` at `i = 0`, `gidneyInterior`
    after).  `G 0 = x₀` rather than `one`, which is exactly where `one_mul` is spent. -/
theorem Ledger.unrollAsc_head_rest (L : Ledger M) {g : Nat → Circ} (x₀ : M) (F G : Nat → M)
    (hG0 : G 0 = x₀) (hGs : ∀ m, G (m + 1) = L.mul (G m) (F m)) :
    ∀ m, L.P (g 0) x₀ → (∀ k, k < m → L.P (g (k + 1)) (F k)) →
      L.P (FormalRV.QParam.unrollAsc g (m + 1)) (G m) := by
  intro m
  induction m with
  | zero =>
      intro h0 _
      rw [FormalRV.QParam.unrollAsc_succ, hG0]
      have h := L.seq L.skip h0
      rw [L.one_mul] at h
      exact h
  | succ k ih =>
      intro h0 hg
      rw [FormalRV.QParam.unrollAsc_succ, hGs k]
      exact L.seq (ih h0 (fun j hj => hg j (Nat.lt_succ_of_lt hj)))
        (hg k (Nat.lt_succ_self k))

/-! ## §3. THE COMPILE-TIME BRANCH, ONCE

`Circ.ite`'s predicate reads PARAMETERS only, so the branch is resolved during elaboration and
never reaches the circuit.  Both arms are therefore pure `elabAt` rewrites and are generic in an
ARBITRARY `Q : Circ → Prop` — no ledger, no carrier, no monoid.  Six private copies of these two
lemmas existed across `MeasAdder{Resource,Depth,Space,State}`.
-/

/-- A compile-time branch whose predicate is TRUE reads as its `then` arm. -/
theorem Ledger.elab_ite_pos {Q : Circ → Prop} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (eenv : VarEnv) {p : GPred} (a b : Circ) (hp : p.eval eenv aenv = true)
    (ha : Q (elabAt genv aenv f eenv a)) :
    Q (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) := by
  rw [FormalRV.QParam.elab_ite_true genv aenv f eenv hp]; exact ha

/-- …and a FALSE predicate as its `else` arm. -/
theorem Ledger.elab_ite_neg {Q : Circ → Prop} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (eenv : VarEnv) {p : GPred} (a b : Circ) (hp : p.eval eenv aenv = false)
    (hb : Q (elabAt genv aenv f eenv b)) :
    Q (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) := by
  rw [FormalRV.QParam.elab_ite_false genv aenv f eenv hp]; exact hb

/-- When BOTH arms read the same, the branch reads that way without deciding the predicate. -/
theorem Ledger.elab_ite_any {Q : Circ → Prop} (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat)
    (eenv : VarEnv) (p : GPred) (a b : Circ)
    (ha : Q (elabAt genv aenv f eenv a)) (hb : Q (elabAt genv aenv f eenv b)) :
    Q (elabAt genv aenv (f + 1) eenv (Circ.ite p a b)) := by
  by_cases h : p.eval eenv aenv = true
  · exact Ledger.elab_ite_pos genv aenv f eenv a b h ha
  · exact Ledger.elab_ite_neg genv aenv f eenv a b (by simpa using h) hb

/-! ## §4. THE TWO CARRIERS THE SUITE ACTUALLY USES, AS NAMED LEDGER CONSTRUCTORS

Six of the eight instances are one of these two monoids; naming them here keeps the instance
sites to a single line and makes the `one_mul` obligation impossible to forget.
-/

/-- The LIST-CONCATENATION ledger — `WirL`, `QubL`, `SloL`, `SupW`. -/
def Ledger.ofList {α : Type u} (P : Circ → List α → Prop) (hskip : P Circ.skip [])
    (hseq : ∀ {a b : Circ} {x y : List α}, P a x → P b y → P (a ⨾ b) (x ++ y)) :
    Ledger (List α) where
  P := P
  one := []
  mul := (· ++ ·)
  skip := hskip
  seq := hseq
  one_mul := List.nil_append

/-- The `Nat`-ADDITION ledger — `KSk` (iterate count), `SupLen` (operation count). -/
def Ledger.ofNat (P : Circ → Nat → Prop) (hskip : P Circ.skip 0)
    (hseq : ∀ {a b : Circ} {x y : Nat}, P a x → P b y → P (a ⨾ b) (x + y)) :
    Ledger Nat where
  P := P
  one := 0
  mul := (· + ·)
  skip := hskip
  seq := hseq
  one_mul := Nat.zero_add

/-- The TRIVIAL ledger — a property with no transported value (`KZ`).  The carrier is `Unit`: the
    walk still has to happen, there is just nothing to accumulate. -/
def Ledger.ofProp (P : Circ → Prop) (hskip : P Circ.skip)
    (hseq : ∀ {a b : Circ}, P a → P b → P (a ⨾ b)) : Ledger Unit where
  P := fun c _ => P c
  one := ()
  mul := fun _ _ => ()
  skip := hskip
  seq := hseq
  one_mul := fun _ => rfl

/-- The ENDOMORPHISM ledger — `StL`'s basis-state map.  `mul` is DIAGONAL-ORDER composition
    (`a` first, then `b`), matching the order `c_eval` applies a `⨾`. -/
def Ledger.ofEndo {α : Type u} (P : Circ → (α → α) → Prop) (hskip : P Circ.skip (fun x => x))
    (hseq : ∀ {a b : Circ} {F G : α → α}, P a F → P b G → P (a ⨾ b) (fun x => G (F x))) :
    Ledger (α → α) where
  P := P
  one := fun x => x
  mul := fun F G => fun x => G (F x)
  skip := hskip
  seq := hseq
  one_mul := fun _ => rfl

/-! ## §5. THE GATE -/

#verify_clean FormalRV.QParamSpec.Core.Ledger.unrollAsc
#verify_clean FormalRV.QParamSpec.Core.Ledger.unrollAsc_head_rest
#verify_clean FormalRV.QParamSpec.Core.Ledger.elab_ite_pos
#verify_clean FormalRV.QParamSpec.Core.Ledger.elab_ite_neg
#verify_clean FormalRV.QParamSpec.Core.Ledger.elab_ite_any

end FormalRV.QParamSpec.Core
