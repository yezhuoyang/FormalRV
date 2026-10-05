/-
  FormalRV.Contract.Instances.CircSyntax
  ──────────────────────────────────────
  The **SYNTAX tier** of the `Circ` instance: everything that is a property of
  the emitted TERM, and nothing that is a property of its ACTION.

  ## Why this file exists apart from `CircIR.lean`

  The hierarchy in `Contract/README.md` places the syntactic columns (layout,
  space, cost) strictly BELOW the semantic instances, on the grounds that
  "prove this gadget's layout" is a job needing no semantics at all — two
  people, two modules, no coordination.

  That was true of the *predicates* and false of the *import graph*: every
  layout and cost declaration below used to sit in `CircIR.lean` next to
  `interp`, so a layout certificate could not reach `confinedTo` without
  importing the `Circ` semantics. `scripts/checks/check_layering.py` R10 reported it
  as an upward edge from two certificate modules; this file is the repair.

  The rule that decides what belongs here is mechanical, and it is worth
  stating because it is the same rule that will decide the next IR's split:

      a declaration belongs to the SYNTAX tier iff its statement mentions
      neither `Interp`, nor a state space, nor any `Circ.applyNat` /
      `Circ.denote`.

  Everything below passes it. Note in particular that `Additive` is stated over
  `SeqOp` rather than over `Sequential` — that split is precisely what makes the
  cost column expressible here, since a cost fact used to carry an `inState` its
  proof never used.

  ## The namespace is deliberately SHARED with `CircIR`

  Both files declare `namespace FormalRV.Contract.CircIR`. A Lean namespace may
  span modules, and sharing it means the split is invisible to every consumer:
  `CircIR.confinedTo` still resolves, `CircIR.lean` imports this file so anyone
  who wants the whole instance still gets it by importing `CircIR` alone, and
  the only modules that change are the ones that WANT the lighter import — the
  layout and cost certificates. A rename would have touched every consumer to
  buy nothing.
-/
import FormalRV.Contract.Transfer
import FormalRV.QParam.GateLang
-- `max_le_iff`, for `foldl_max_succ_le`.  It used to arrive incidentally through
-- `GateIR -> Arithmetic.Correctness`; naming it directly is what lets this tier
-- drop the semantic import rather than inherit a lemma from one.
import Mathlib.Order.MinMax

namespace FormalRV.Contract.CircIR

open FormalRV.Shor.Program.GateLang

universe u

variable {Cfg : Type u}

/-- **The sequencing constructor** for `Circ`, with no interpretation attached.
This is what the resource and layout columns compose over — neither needs `env`,
`inState`, or any semantics.  `CircIR.sequential` attaches an action to it. -/
def seqOp : SeqOp Circ := { seq := Circ.seq }

/-! ## §1. Static well-formedness

`applyNatDefined` is the language's own guard: it says the program contains no
constructor outside the basis-state semantics' domain (no `H`, `measure`,
`cif`, `prim`, `inv` or un-inlined `call`) and no array symbol.  It is exactly
the honest `LayoutSafe` predicate for that interpretation — asserting anything
about `applyNat` of a program that fails it would be asserting a property of a
silent identity. -/

/-- **`wellFormed`** — the emitted program is inside `Circ.applyNat`'s domain. -/
def wellFormed : Cfg → Circ → Prop := fun _ c => c.applyNatDefined = true

/-- **`scoped params arrs`** — no free variable or array symbol outside the
declared parameter list, so no index expression silently reads as qubit 0. -/
def scopedIn (params arrNames : List String) : Cfg → Circ → Prop :=
  fun _ c => c.wellScoped params arrNames = true

/-! ### §1b. Layout predicates that mention NO semantics

★ `wellFormed` above is `applyNatDefined`, which is the honest `LayoutSafe`
predicate *for the `applyNat` interpretation* — and only for it.  It is FALSE for
most of a real program: `applyNatDefined = basisDefined && classicalFree &&
arrSyms.isEmpty`, so any gadget that reads a lookup table (`GExpr.idx "T"`) or
performs a measured uncompute (`Circ.mz = measure ; cif`) fails it.  In the
GE2021 program that is every gadget from the QROM upward.

Using it as *the* layout predicate would therefore make the layout column
inherit the bit-value semantics' domain restriction for no reason: whether a
circuit's wire indices are in range, whether a gate names one wire twice, and
whether every `measure` stores into its own slot are all facts about the emitted
term, true or false regardless of which denotation is being taken.  These four
predicates say exactly that and nothing more, and none of them mentions
`Circ.applyNat`, `Circ.denote`, or any state space. -/

/-- **`typedWithin dim`** — every wire index is below the declared width, and the
circuit is call-free.  The `Circ` mirror of `GateIR.wellTyped`. -/
def typedWithin (env : VarEnv) (aenv : ArrEnv) (dim : Cfg → Nat) : Cfg → Circ → Prop :=
  fun c p => p.wellTypedWithin (dim c) env aenv = true

/-- **`confinedTo lo hi`** — the circuit touches no wire outside the declared
window.  This is the layout-level statement of a footprint claim.

Stated as membership over `Circ.wires` rather than as `Circ.wiresOutside … = []`
because the membership form COMPOSES: `wires (seq a b) = wires a ++ wires b`, so
`confinedTo_seq` is `List.mem_append` and nothing else, whereas the list-equality
form would need `eraseDups` reasoning at every composition step.  It is still
decidable, so a leaf discharges by `decide`; `Circ.wiresOutside` remains the
right thing to print in a failing `#guard`, since it names the escaping wire. -/
def confinedTo (env : VarEnv) (aenv : ArrEnv) (lo hi : Cfg → Nat) : Cfg → Circ → Prop :=
  fun c p => ∀ w ∈ p.wires env aenv, lo c ≤ w ∧ w < hi c

/-- **`classicalSlotsOK`** — the record file is used legally: every slot is written
AT MOST ONCE, and every `cif` reads a slot something already wrote.

⚠ **This docstring used to say "every `measure q c` stores into the slot named by
its own wire".**  That was the ALIAS `q == c`, and it was forced by a lowering that
DISCARDED the record index, so an outcome survived only while it sat on its own
qubit.  `GateLangLower` now records for real (measure the qubit, flip the record
wire), so `Circ.classicalOK` is the two-clause discipline above instead.  The
predicate here is unchanged — `p.classicalOK = true` — but what it CLAIMS is
different, and strictly stronger: the alias made every read trivially follow its
write and made a double measurement of one qubit invisible.

Note `Circ.classicalOK` returns `false` on an un-inlined `call` (its `recReadOK`
arm is explicitly `false`), so this must be applied to an INSTANTIATED program —
which is exactly the honest reading, not a limitation. -/
def classicalSlotsOK : Cfg → Circ → Prop := fun _ p => p.classicalOK = true

/-- **The width function for `SpaceBound`** — one more than the largest wire
index touched.  A layout fact with no typing and no semantics attached. -/
def width (env : VarEnv) (aenv : ArrEnv) : Cfg → Circ → Nat :=
  fun _ p => p.wireBound env aenv

/-- The three layout predicates are decidable, so a concrete instance is
discharged by `decide` rather than by hand. -/
instance (env : VarEnv) (aenv : ArrEnv) (dim : Cfg → Nat) (c : Cfg) (p : Circ) :
    Decidable (typedWithin env aenv dim c p) := inferInstanceAs (Decidable (_ = true))

instance (env : VarEnv) (aenv : ArrEnv) (lo hi : Cfg → Nat) (c : Cfg) (p : Circ) :
    Decidable (confinedTo env aenv lo hi c p) :=
  inferInstanceAs (Decidable (∀ w ∈ _, _ ∧ _))

instance (c : Cfg) (p : Circ) : Decidable (classicalSlotsOK c p) :=
  inferInstanceAs (Decidable (_ = true))

/-! ### §1c. The layout column COMPOSES — at all parameters, with no `decide`

★ This is where Task 0 pays off, and it is the difference between a certificate
and a `#guard`.

A `#guard` on an instantiated program is a `Bool` at ONE parameter tuple.  So is
a `decide` proof of a layout predicate — and measurement shows the kernel can
only reach that far anyway: at the GE2021 toy parameters `gRunwayAdd` (112 wire
touches) and `gLaRunwayAt` (278) both `decide` at the default stack, but the
composed fold `gModExpRwLoaded` (2364) needs a ~1 GB kernel stack, and the
paper's own RSA-2048 instance is ~2.7·10⁹ gates — unreachable by any evaluation,
now or ever.

So composites must be ASSEMBLED, never evaluated.  The lemmas below do that: a
fold's layout certificate follows from its body's, for EVERY parameter value,
and none of them mentions `Interp`, `inState` or a state space — which is
precisely what splitting `SeqOp` out of `Sequential` bought. -/

theorem wires_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ) :
    (Circ.seq a b).wires env aenv = a.wires env aenv ++ b.wires env aenv := rfl

theorem hasCall_seq (a b : Circ) : (Circ.seq a b).hasCall = (a.hasCall || b.hasCall) := rfl

/-! ### ⚠ `classicalOK` NO LONGER SPLITS OVER `seq` — and that is not a proof gap

The claim that used to sit here was

    theorem classicalOK_seq (a b : Circ) :
        (Circ.seq a b).classicalOK = (a.classicalOK && b.classicalOK) := rfl

and it was `rfl` for a reason that has evaporated.  `Circ.classicalOK` was the per-`measure` ALIAS
test `q == c` — a POINTWISE structural predicate, and every pointwise predicate is a homomorphism
on `seq` for free.

It is now a WHOLE-PROGRAM discipline over a real record file (`recWrites` write-once, `recReadOK`
read-after-write in EXECUTION ORDER), and **neither clause splits — in either direction**:

* **`←` fails.**  `a` and `b` may each be write-once and still write the SAME slot, and a record
  write is an XOR, so the second one cancels the first.  `a.classicalOK && b.classicalOK` is then
  `true` and `(a ⨾ b).classicalOK` is `false`.
* **`→` fails.**  `Circ.recReadOK` threads the accumulated write set, so `b`'s `cif` may legally
  read a slot `a` wrote.  `(a ⨾ b).classicalOK` is then `true` while `b.classicalOK`, which checks
  `b` against the EMPTY write set, is `false` — a dead branch on an unwritten slot.

The claim is therefore restated to what is true: the exact unfolding.  The composition RULE that
survives is `classicalSlotsOK_seq` below, which now carries the two side conditions the merge
actually needs; nothing here is weakened to compile, the old equation was simply false. -/

/-- Record-slot writes are additive over `seq`. -/
theorem recWrites_seq (a b : Circ) :
    (Circ.seq a b).recWrites = a.recWrites ++ b.recWrites := rfl

/-- **The write set is THREADED, not reset.**  This one line is the whole reason `classicalOK` is
not a homomorphism on `seq`: `b` is checked against `wr ++ a.recWrites`, never against `wr`. -/
theorem recReadOK_seq (wr : List GExpr) (a b : Circ) :
    Circ.recReadOK wr (Circ.seq a b)
      = (Circ.recReadOK wr a && Circ.recReadOK (wr ++ a.recWrites) b) := rfl

/-- **`classicalOK` of a sequence, unfolded** — the honest replacement for the old homomorphism.
Note the asymmetry: `a` is checked at `[]`, `b` at `a.recWrites`. -/
theorem classicalOK_seq (a b : Circ) :
    (Circ.seq a b).classicalOK
      = (((a.recWrites ++ b.recWrites).eraseDups.length
            == (a.recWrites ++ b.recWrites).length)
          && (Circ.recReadOK [] a && Circ.recReadOK a.recWrites b)) := rfl

/-- The write-once half of `classicalOK`, projected. -/
theorem recWrites_writeOnce_of_classicalOK {x : Circ} (h : x.classicalOK = true) :
    (x.recWrites.eraseDups.length == x.recWrites.length) = true :=
  ((Bool.and_eq_true _ _).mp h).1

/-- The read-after-write half of `classicalOK`, projected — stated at the EMPTY write set, which is
all a standalone certificate can claim. -/
theorem recReadOK_nil_of_classicalOK {x : Circ} (h : x.classicalOK = true) :
    Circ.recReadOK [] x = true :=
  ((Bool.and_eq_true _ _).mp h).2

/-- `wireBound`'s fold, characterised: the bound is `≤ n` exactly when every wire
touched is `< n`.  Everything in this section reduces to this plus
`List.mem_append`. -/
theorem foldl_max_succ_le (n : Nat) : ∀ (ws : List Nat) (init : Nat),
    (ws.foldl (fun a w => max a (w + 1)) init ≤ n) ↔ (init ≤ n ∧ ∀ w ∈ ws, w < n) := by
  intro ws
  induction ws with
  | nil => intro init; simp
  | cons w ws ih =>
      intro init
      simp only [List.foldl_cons, ih, List.mem_cons, max_le_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, ?_⟩
        rintro x (rfl | hx)
        · exact h2
        · exact h3 x hx
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 w (Or.inl rfl)⟩, fun x hx => h2 x (Or.inr hx)⟩

theorem wireBound_le_iff (env : VarEnv) (aenv : ArrEnv) (c : Circ) (n : Nat) :
    c.wireBound env aenv ≤ n ↔ ∀ w ∈ c.wires env aenv, w < n := by
  unfold Circ.wireBound
  rw [foldl_max_succ_le]
  exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le n, h⟩⟩

theorem typedWithin_seq (env : VarEnv) (aenv : ArrEnv) (dim : Cfg → Nat)
    (c : Cfg) (a b : Circ)
    (ha : typedWithin env aenv dim c a) (hb : typedWithin env aenv dim c b) :
    typedWithin env aenv dim c (Circ.seq a b) := by
  unfold typedWithin Circ.wellTypedWithin at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at *
  refine ⟨?_, ?_⟩
  · rw [hasCall_seq, ha.1, hb.1]; rfl
  · rw [wireBound_le_iff, wires_seq]
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact (wireBound_le_iff env aenv a _).mp ha.2 w h
    · exact (wireBound_le_iff env aenv b _).mp hb.2 w h

theorem confinedTo_seq (env : VarEnv) (aenv : ArrEnv) (lo hi : Cfg → Nat)
    (c : Cfg) (a b : Circ)
    (ha : confinedTo env aenv lo hi c a) (hb : confinedTo env aenv lo hi c b) :
    confinedTo env aenv lo hi c (Circ.seq a b) := by
  intro w hw
  rw [wires_seq] at hw
  rcases List.mem_append.mp hw with h | h
  · exact ha w h
  · exact hb w h

/-- **The record discipline composes — with the two side conditions it actually needs.**

⚠ This used to be `(ha : classicalSlotsOK c a) (hb : classicalSlotsOK c b) → classicalSlotsOK c
(a ⨾ b)`, discharged from the old homomorphism.  That hypothesis pair is now BOTH too weak and the
wrong shape (see `classicalOK_seq`), so the rule is restated:

* `hdisj` — the merged write list is duplicate-free.  Per-half write-once does NOT give this: two
  halves recording into one slot XOR each other away, and that is precisely the bug the write-once
  clause exists to catch, so it cannot be assumed away here.
* `hb` is stated at `a.recWrites`, not at `[]`.  This is a WEAKENING of the old `classicalSlotsOK c
  b`, deliberately: it is what lets `b` read what `a` recorded, which is the entire point of the
  record file being a real, separate location.

`ha` is unchanged in strength — `classicalSlotsOK c a` is exactly right for the first half, since
nothing precedes it. -/
theorem classicalSlotsOK_seq (c : Cfg) (a b : Circ)
    (hdisj : ((a.recWrites ++ b.recWrites).eraseDups.length
                == (a.recWrites ++ b.recWrites).length) = true)
    (ha : classicalSlotsOK c a)
    (hb : Circ.recReadOK a.recWrites b = true) :
    classicalSlotsOK c (Circ.seq a b) := by
  unfold classicalSlotsOK at *
  rw [classicalOK_seq, hdisj, recReadOK_nil_of_classicalOK ha, hb]
  rfl

theorem width_seq_le (env : VarEnv) (aenv : ArrEnv) (a b : Circ) (q : Nat)
    (ha : Circ.wireBound env aenv a ≤ q) (hb : Circ.wireBound env aenv b ≤ q) :
    Circ.wireBound env aenv (Circ.seq a b) ≤ q := by
  rw [wireBound_le_iff, wires_seq]
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact (wireBound_le_iff env aenv a _).mp ha w h
  · exact (wireBound_le_iff env aenv b _).mp hb w h

/-! ### The loop rules — the ones that actually scale

`seq` composition alone still costs one application per emitted gate, because
`Circ.instantiate` unrolls every loop.  These descend through a loop on the
PARAMETRIC circuit instead: the certificate of a `forRange` follows from its
body's, quantified over the loop index, at every parameter value.  That is what
makes a claim about `gModExpRwLoaded` at RSA-2048 parameters expressible at all —
there is no evaluation anywhere near that scale. -/

/-- Membership in the accumulate-shaped fold `Circ.wires` builds for a loop. -/
theorem mem_foldl_append {α : Type} (f : Nat → List α) (x : α) :
    ∀ (ks : List Nat) (acc : List α),
      x ∈ ks.foldl (fun a k => a ++ f k) acc ↔ (x ∈ acc ∨ ∃ k ∈ ks, x ∈ f k) := by
  intro ks
  induction ks with
  | nil => intro acc; simp
  | cons k ks ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_append, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨j, hj, hx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inl rfl, h⟩
        · exact Or.inr ⟨j, Or.inr hj, hx⟩
      · rintro (h | ⟨j, (rfl | hj), hx⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨j, hj, hx⟩

theorem wires_forRange (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr) (b : Circ) :
    (Circ.forRange v lo hi b).wires env aenv
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => acc ++ b.wires ((v, lo.eval env aenv + k) :: env) aenv) [] := rfl

theorem hasCall_forRange (v : String) (lo hi : GExpr) (b : Circ) :
    (Circ.forRange v lo hi b).hasCall = b.hasCall := rfl

/-- **A loop's footprint is exactly the union of its body's.** -/
theorem mem_wires_forRange (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (w : Nat) :
    w ∈ (Circ.forRange v lo hi b).wires env aenv ↔
      ∃ k < hi.eval env aenv - lo.eval env aenv,
        w ∈ b.wires ((v, lo.eval env aenv + k) :: env) aenv := by
  rw [wires_forRange, mem_foldl_append]
  simp only [List.not_mem_nil, false_or, List.mem_range]

theorem wires_cifPar (env : VarEnv) (aenv : ArrEnv) (v : String) (n c : GExpr) (q : GPred)
    (b : Circ) :
    (Circ.cifPar v n c q b).wires env aenv
      = (List.range (n.eval env aenv)).foldl
          (fun acc k => acc ++ (if q.eval ((v, k) :: env) aenv
              then c.eval ((v, k) :: env) aenv :: b.wires ((v, k) :: env) aenv else []))
          (b.wires ((v, 0) :: env) aenv) := rfl

/-- **A record parity's footprint** — the body once at `v = 0` (where the cost and supports walks
charge it), and every selected trip's record slot and body wires. -/
theorem mem_wires_cifPar (env : VarEnv) (aenv : ArrEnv) (v : String) (n c : GExpr) (q : GPred)
    (b : Circ) (w : Nat) :
    w ∈ (Circ.cifPar v n c q b).wires env aenv ↔
      w ∈ b.wires ((v, 0) :: env) aenv ∨
      ∃ k < n.eval env aenv, q.eval ((v, k) :: env) aenv = true ∧
        (w = c.eval ((v, k) :: env) aenv ∨ w ∈ b.wires ((v, k) :: env) aenv) := by
  rw [wires_cifPar, mem_foldl_append]
  simp only [List.mem_range]
  constructor
  · rintro (hw | ⟨k, hk, hw⟩)
    · exact Or.inl hw
    · by_cases hq : q.eval ((v, k) :: env) aenv = true
      · rw [if_pos hq, List.mem_cons] at hw; exact Or.inr ⟨k, hk, hq, hw⟩
      · rw [if_neg hq] at hw; simp at hw
  · rintro (hw | ⟨k, hk, hq, hw⟩)
    · exact Or.inl hw
    · exact Or.inr ⟨k, hk, by rw [if_pos hq, List.mem_cons]; exact hw⟩

/-! ### `writeWires` — the same inversions, for the TARGET-only footprint

`Circ.wires` lists every wire a circuit MENTIONS, controls included; `Circ.writeWires` lists only
the ones it drives (`.CX _ b => [b]`, `.CCX _ _ c => [c]`).  That distinction is what a frame about a
register a circuit READS but never WRITES needs — an address register consulted as a CCX control is
in `wires` and not in `writeWires`.

The inversions below mirror the `wires` ones exactly; `mem_foldl_append` is shared. -/

theorem writeWires_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ) :
    (Circ.seq a b).writeWires env aenv
      = a.writeWires env aenv ++ b.writeWires env aenv := rfl

theorem writeWires_forRange (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) :
    (Circ.forRange v lo hi b).writeWires env aenv
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => acc ++ b.writeWires ((v, lo.eval env aenv + k) :: env) aenv) [] := rfl

theorem mem_writeWires_forRange (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (w : Nat) :
    w ∈ (Circ.forRange v lo hi b).writeWires env aenv ↔
      ∃ k < hi.eval env aenv - lo.eval env aenv,
        w ∈ b.writeWires ((v, lo.eval env aenv + k) :: env) aenv := by
  rw [writeWires_forRange, mem_foldl_append]
  simp only [List.not_mem_nil, false_or, List.mem_range]

theorem mem_writeWires_forRangeH (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (w : Nat) :
    w ∈ (Circ.forRangeH v lo hi b).writeWires env aenv ↔
      ∃ k < hi.eval env aenv - lo.eval env aenv,
        w ∈ b.writeWires ((v, lo.eval env aenv + k) :: env) aenv := by
  show w ∈ (List.range _).foldl _ [] ↔ _
  rw [mem_foldl_append]
  simp only [List.not_mem_nil, false_or, List.mem_range]

theorem mem_writeWires_forRangeDown (env : VarEnv) (aenv : ArrEnv) (v : String) (hi : GExpr)
    (b : Circ) (w : Nat) :
    w ∈ (Circ.forRangeDown v hi b).writeWires env aenv ↔
      ∃ k < hi.eval env aenv, w ∈ b.writeWires ((v, k) :: env) aenv := by
  show w ∈ ((List.range _).reverse).foldl _ [] ↔ _
  rw [mem_foldl_append]
  simp only [List.not_mem_nil, false_or, List.mem_reverse, List.mem_range]

theorem mem_writeWires_cifPar (env : VarEnv) (aenv : ArrEnv) (v : String) (n c : GExpr)
    (q : GPred) (b : Circ) (w : Nat) :
    w ∈ (Circ.cifPar v n c q b).writeWires env aenv ↔
      ∃ k < n.eval env aenv, q.eval ((v, k) :: env) aenv = true ∧
        w ∈ b.writeWires ((v, k) :: env) aenv := by
  show w ∈ (List.range _).foldl _ [] ↔ _
  rw [mem_foldl_append]
  simp only [List.not_mem_nil, false_or, List.mem_range]
  constructor
  · rintro ⟨k, hk, hw⟩
    by_cases hq : q.eval ((v, k) :: env) aenv = true
    · rw [if_pos hq] at hw; exact ⟨k, hk, hq, hw⟩
    · rw [if_neg hq] at hw; simp at hw
  · rintro ⟨k, hk, hq, hw⟩
    exact ⟨k, hk, by rw [if_pos hq]; exact hw⟩

/-! ### ★★★ `WritesAbove` — a HALF-SPACE bound on the DRIVEN wires

`confinedTo`/`confinedIn` bound `Circ.wires`, which cannot separate a CCX CONTROL from its TARGET.
That is fatal for the commonest frame question in this repo — *"does this gadget disturb the
register it READS?"* — because the read register is in `wires` by construction, so a `wires`-keyed
bound is provably too coarse to answer it, no matter how tight the set.

`WritesAbove` bounds `Circ.writeWires` instead, and it uses the simplest possible set: a half-space.
Two reasons that shape, rather than a general predicate:

* it is what the consumers actually need — a gadget owns a CONTIGUOUS block above its base, and the
  question is always whether something BELOW the base survives;
* every combinator below is then hypothesis-free in the bound, so the leaf obligations are pure
  arithmetic (`b ≤ ppBase + 2^i`) that `omega` closes, with no set-membership reasoning at all.

⚠ **Soundness note.** `writeWires` sends `.H` to `[]`, so `WritesAbove` does NOT bound a gadget's
influence on an arbitrary semantics.  It is exactly matched to `Circ.denote`, whose `.H` arm is also
the identity (`CircIR.denote_frame_qubit_of_writeWires` is the consumer, and it is the only
consumer).  Do not point it at `toBaseCom`, which is H-faithful. -/

/-- **Every wire this circuit DRIVES lies at or above `b`.** -/
def WritesAbove (env : VarEnv) (aenv : ArrEnv) (b : Nat) (c : Circ) : Prop :=
  ∀ p ∈ c.writeWires env aenv, b ≤ p

/-- The consumer's shape: anything strictly below the base is untouched. -/
theorem notMem_writeWires_of_writesAbove (env : VarEnv) (aenv : ArrEnv) (b : Nat) (c : Circ)
    (p : Nat) (h : WritesAbove env aenv b c) (hp : p < b) : p ∉ c.writeWires env aenv := by
  intro hmem; have := h p hmem; omega

/-! The leaf write sets, by `rfl`. -/

theorem writeWires_X (env : VarEnv) (aenv : ArrEnv) (q : GExpr) :
    (Circ.X q).writeWires env aenv = [q.eval env aenv] := rfl

theorem writeWires_CX (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    (Circ.CX a b).writeWires env aenv = [b.eval env aenv] := rfl

theorem writeWires_CCX (env : VarEnv) (aenv : ArrEnv) (a b c : GExpr) :
    (Circ.CCX a b c).writeWires env aenv = [c.eval env aenv] := rfl

theorem writeWires_measure (env : VarEnv) (aenv : ArrEnv) (q c : GExpr) :
    (Circ.measure q c).writeWires env aenv = [q.eval env aenv] := rfl

/-- ★ The phase gates drive NOTHING: `Circ.Z q = .Rz q 0` and `.Rz` is in `writeWires`' catch-all.
Stated so that a caller never has to unfold `Circ.Z` to see it. -/
theorem writeWires_Z (env : VarEnv) (aenv : ArrEnv) (q : GExpr) :
    (Circ.Z q).writeWires env aenv = [] := rfl

theorem writeWires_CZ (env : VarEnv) (aenv : ArrEnv) (a b : GExpr) :
    (Circ.CZ a b).writeWires env aenv = [] := rfl

theorem writeWires_H (env : VarEnv) (aenv : ArrEnv) (q : GExpr) :
    (Circ.H q).writeWires env aenv = [] := rfl

/-! The combinators.  Each is the obvious inversion; none needs a side condition. -/

theorem writesAbove_of_nil (env : VarEnv) (aenv : ArrEnv) (b : Nat) (c : Circ)
    (h : c.writeWires env aenv = []) : WritesAbove env aenv b c := by
  intro p hp; rw [h] at hp; cases hp

theorem writesAbove_X (env : VarEnv) (aenv : ArrEnv) (b : Nat) (q : GExpr)
    (h : b ≤ q.eval env aenv) : WritesAbove env aenv b (Circ.X q) := by
  intro p hp; rw [writeWires_X] at hp; cases List.mem_singleton.mp hp; exact h

theorem writesAbove_CX (env : VarEnv) (aenv : ArrEnv) (b : Nat) (x y : GExpr)
    (h : b ≤ y.eval env aenv) : WritesAbove env aenv b (Circ.CX x y) := by
  intro p hp; rw [writeWires_CX] at hp; cases List.mem_singleton.mp hp; exact h

theorem writesAbove_CCX (env : VarEnv) (aenv : ArrEnv) (b : Nat) (x y z : GExpr)
    (h : b ≤ z.eval env aenv) : WritesAbove env aenv b (Circ.CCX x y z) := by
  intro p hp; rw [writeWires_CCX] at hp; cases List.mem_singleton.mp hp; exact h

theorem writesAbove_measure (env : VarEnv) (aenv : ArrEnv) (b : Nat) (q c : GExpr)
    (h : b ≤ q.eval env aenv) : WritesAbove env aenv b (Circ.measure q c) := by
  intro p hp; rw [writeWires_measure] at hp; cases List.mem_singleton.mp hp; exact h

theorem writesAbove_seq (env : VarEnv) (aenv : ArrEnv) (b : Nat) (x y : Circ)
    (hx : WritesAbove env aenv b x) (hy : WritesAbove env aenv b y) :
    WritesAbove env aenv b (Circ.seq x y) := by
  intro p hp
  rw [writeWires_seq] at hp
  rcases List.mem_append.mp hp with h | h
  · exact hx p h
  · exact hy p h

theorem writesAbove_cif (env : VarEnv) (aenv : ArrEnv) (b : Nat) (c : GExpr) (x : Circ)
    (h : WritesAbove env aenv b x) : WritesAbove env aenv b (Circ.cif c x) := h

theorem writesAbove_ctrl (env : VarEnv) (aenv : ArrEnv) (b : Nat) (c : GExpr) (x : Circ)
    (h : WritesAbove env aenv b x) : WritesAbove env aenv b (Circ.ctrl c x) := h

theorem writesAbove_ite (env : VarEnv) (aenv : ArrEnv) (b : Nat) (q : GPred) (x y : Circ)
    (hx : WritesAbove env aenv b x) (hy : WritesAbove env aenv b y) :
    WritesAbove env aenv b (Circ.ite q x y) := by
  intro p hp
  have hp' : p ∈ (if GPred.eval env aenv q = true then x.writeWires env aenv
                                                  else y.writeWires env aenv) := hp
  split at hp'
  · exact hx p hp'
  · exact hy p hp'

theorem writesAbove_forRange (env : VarEnv) (aenv : ArrEnv) (b : Nat) (v : String)
    (lo hi : GExpr) (body : Circ)
    (hb : ∀ k, WritesAbove ((v, lo.eval env aenv + k) :: env) aenv b body) :
    WritesAbove env aenv b (Circ.forRange v lo hi body) := by
  intro p hp
  obtain ⟨k, _, hk⟩ := (mem_writeWires_forRange env aenv v lo hi body p).mp hp
  exact hb k p hk

theorem writesAbove_forRangeH (env : VarEnv) (aenv : ArrEnv) (b : Nat) (v : String)
    (lo hi : GExpr) (body : Circ)
    (hb : ∀ k, WritesAbove ((v, lo.eval env aenv + k) :: env) aenv b body) :
    WritesAbove env aenv b (Circ.forRangeH v lo hi body) := by
  intro p hp
  obtain ⟨k, _, hk⟩ := (mem_writeWires_forRangeH env aenv v lo hi body p).mp hp
  exact hb k p hk

theorem writesAbove_forRangeDown (env : VarEnv) (aenv : ArrEnv) (b : Nat) (v : String)
    (hi : GExpr) (body : Circ)
    (hb : ∀ k, WritesAbove ((v, k) :: env) aenv b body) :
    WritesAbove env aenv b (Circ.forRangeDown v hi body) := by
  intro p hp
  obtain ⟨k, _, hk⟩ := (mem_writeWires_forRangeDown env aenv v hi body p).mp hp
  exact hb k p hk

theorem confinedTo_forRange (env : VarEnv) (aenv : ArrEnv) (lo hi : Cfg → Nat)
    (c : Cfg) (v : String) (elo ehi : GExpr) (b : Circ)
    (hb : ∀ k < ehi.eval env aenv - elo.eval env aenv,
      confinedTo ((v, elo.eval env aenv + k) :: env) aenv lo hi c b) :
    confinedTo env aenv lo hi c (Circ.forRange v elo ehi b) := by
  intro w hw
  obtain ⟨k, hk, hwk⟩ := (mem_wires_forRange env aenv v elo ehi b w).mp hw
  exact hb k hk w hwk

/-- **Well-typedness descends through a loop.**

⚠ `hcall` is a SEPARATE hypothesis, and it has to be.  `Circ.wires` of a loop is
a fold over the range, so an EMPTY range contributes no wires and the bound holds
vacuously — but `Circ.hasCall (forRange v lo hi b) = b.hasCall` inspects the body
regardless of the range.  So an empty-range loop over a body containing an
un-inlined `call` emits nothing and is still not call-free.  Deriving `hcall`
from the per-iteration hypotheses would silently require the range to be
non-empty, which is exactly the kind of zero-cost degeneracy this layer exists to
refuse; it is stated instead. -/
theorem typedWithin_forRange (env : VarEnv) (aenv : ArrEnv) (dim : Cfg → Nat)
    (c : Cfg) (v : String) (elo ehi : GExpr) (b : Circ)
    (hcall : b.hasCall = false)
    (hb : ∀ k < ehi.eval env aenv - elo.eval env aenv,
      typedWithin ((v, elo.eval env aenv + k) :: env) aenv dim c b) :
    typedWithin env aenv dim c (Circ.forRange v elo ehi b) := by
  unfold typedWithin Circ.wellTypedWithin at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at *
  refine ⟨by rw [hasCall_forRange]; exact hcall, ?_⟩
  rw [wireBound_le_iff]
  intro w hw
  obtain ⟨k, hk, hwk⟩ := (mem_wires_forRange env aenv v elo ehi b w).mp hw
  exact (wireBound_le_iff _ aenv b _).mp (hb k hk).2 w hwk

/-! The same rules for the other two loop constructors.  `Circ.wires` shares one match arm between
`forRange` and `forRangeH`, so the first pair is `rfl`; `forRangeDown` folds over the REVERSED
range and needs its own.  All three are required in practice: the Cuccaro adder is
`forRangeH ⨾ forRangeDown`. -/

theorem wires_forRangeH (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr) (b : Circ) :
    (Circ.forRangeH v lo hi b).wires env aenv
      = (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
          (fun acc k => acc ++ b.wires ((v, lo.eval env aenv + k) :: env) aenv) [] := rfl

theorem wires_forRangeDown (env : VarEnv) (aenv : ArrEnv) (v : String) (hi : GExpr) (b : Circ) :
    (Circ.forRangeDown v hi b).wires env aenv
      = ((List.range (hi.eval env aenv)).reverse).foldl
          (fun acc k => acc ++ b.wires ((v, k) :: env) aenv) [] := rfl

theorem mem_wires_forRangeH (env : VarEnv) (aenv : ArrEnv) (v : String) (lo hi : GExpr)
    (b : Circ) (w : Nat) :
    w ∈ (Circ.forRangeH v lo hi b).wires env aenv ↔
      ∃ k < hi.eval env aenv - lo.eval env aenv,
        w ∈ b.wires ((v, lo.eval env aenv + k) :: env) aenv := by
  rw [wires_forRangeH, mem_foldl_append]
  simp only [List.not_mem_nil, false_or, List.mem_range]

theorem mem_wires_forRangeDown (env : VarEnv) (aenv : ArrEnv) (v : String) (hi : GExpr)
    (b : Circ) (w : Nat) :
    w ∈ (Circ.forRangeDown v hi b).wires env aenv ↔
      ∃ k < hi.eval env aenv, w ∈ b.wires ((v, k) :: env) aenv := by
  rw [wires_forRangeDown, mem_foldl_append]
  simp only [List.not_mem_nil, false_or, List.mem_reverse, List.mem_range]

theorem confinedTo_forRangeH (env : VarEnv) (aenv : ArrEnv) (lo hi : Cfg → Nat)
    (c : Cfg) (v : String) (elo ehi : GExpr) (b : Circ)
    (hb : ∀ k < ehi.eval env aenv - elo.eval env aenv,
      confinedTo ((v, elo.eval env aenv + k) :: env) aenv lo hi c b) :
    confinedTo env aenv lo hi c (Circ.forRangeH v elo ehi b) := by
  intro w hw
  obtain ⟨k, hk, hwk⟩ := (mem_wires_forRangeH env aenv v elo ehi b w).mp hw
  exact hb k hk w hwk

theorem confinedTo_forRangeDown (env : VarEnv) (aenv : ArrEnv) (lo hi : Cfg → Nat)
    (c : Cfg) (v : String) (ehi : GExpr) (b : Circ)
    (hb : ∀ k < ehi.eval env aenv, confinedTo ((v, k) :: env) aenv lo hi c b) :
    confinedTo env aenv lo hi c (Circ.forRangeDown v ehi b) := by
  intro w hw
  obtain ⟨k, hk, hwk⟩ := (mem_wires_forRangeDown env aenv v ehi b w).mp hw
  exact hb k hk w hwk

theorem width_forRange_le (env : VarEnv) (aenv : ArrEnv) (v : String) (elo ehi : GExpr)
    (b : Circ) (q : Nat)
    (hb : ∀ k < ehi.eval env aenv - elo.eval env aenv,
      Circ.wireBound ((v, elo.eval env aenv + k) :: env) aenv b ≤ q) :
    Circ.wireBound env aenv (Circ.forRange v elo ehi b) ≤ q := by
  rw [wireBound_le_iff]
  intro w hw
  obtain ⟨k, hk, hwk⟩ := (mem_wires_forRange env aenv v elo ehi b w).mp hw
  exact (wireBound_le_iff _ aenv b _).mp (hb k hk) w hwk


/-! ### §1d. `GExpr.eval` NORMALISATION — structure only, variables left folded

⚠ `simp only [nexpr_eval]` unfolds `.add`/`.pow`/`.lit` **and** `.var`, turning a variable read into
a raw `List.find?` term.  That is almost never what a certificate wants: its hypotheses are stated
as `(GExpr.var "x").eval env aenv = v`, so unfolding the goal past `.var` leaves the two in
different shapes — `rw` finds no pattern and `omega` sees unrelated atoms.  Every layout and cost
certificate hits this, so the rules belong here once rather than as ad-hoc `simp` calls per side
goal.

Deliberately NOT `@[simp]`: they would fire repo-wide and change unrelated proofs.  Use them in an
explicit `simp only [...]` set. -/

theorem eval_lit (n : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.lit n).eval env aenv = n := rfl

theorem eval_add (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.add a b).eval env aenv = a.eval env aenv + b.eval env aenv := rfl

theorem eval_sub (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.sub a b).eval env aenv = a.eval env aenv - b.eval env aenv := rfl

theorem eval_mul (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.mul a b).eval env aenv = a.eval env aenv * b.eval env aenv := rfl

theorem eval_div (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.div a b).eval env aenv = a.eval env aenv / b.eval env aenv := rfl

theorem eval_mod (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.mod a b).eval env aenv = a.eval env aenv % b.eval env aenv := rfl

theorem eval_pow (a b : GExpr) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.pow a b).eval env aenv = (a.eval env aenv) ^ (b.eval env aenv) := rfl

/-- A variable read at its OWN binding. -/
theorem eval_var_here (s : String) (v : Nat) (env : VarEnv) (aenv : ArrEnv) :
    (GExpr.var s).eval ((s, v) :: env) aenv = v := by
  simp [nexpr_eval, List.find?]

/-- A variable read PAST an unrelated binding — what every loop rule leaves behind, since the loop
extends the environment with its own index variable. -/
theorem eval_var_skip (s t : String) (v : Nat) (env : VarEnv) (aenv : ArrEnv)
    (h : (t == s) = false) :
    (GExpr.var s).eval ((t, v) :: env) aenv = (GExpr.var s).eval env aenv := by
  simp [nexpr_eval, List.find?, h]

/-- The structural set to hand `simp only`.  Variables stay folded on purpose. -/
theorem eval_norm_note : True := trivial

/-! ### §1d-ter. SUBSTITUTION vs EVALUATION — the last piece of the composition layer

`Circ.instantiate` inlines a call by SUBSTITUTING the (already evaluated) arguments into the
gadget's body.  So a leaf theorem stated about the body — `ppBody` at an environment binding `"k"` —
does not literally apply to what the composite contains, which is `ppBody.substE σ`.

The bridge is that substituting and then evaluating is the same as evaluating in an extended
environment.  With it, every leaf certificate transfers to its use site inside a composite, which is
the whole point of proving leaves first. -/

/-- The variable case, by induction on the substitution. -/
theorem eval_subst_var (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv) (s : String) :
    ((GExpr.var s).subst σ).eval env aenv
      = (GExpr.var s).eval ((σ.map (fun p => (p.1, p.2.eval env aenv))) ++ env) aenv := by
  induction σ with
  | nil => rfl
  | cons p σ ih =>
      by_cases h : (p.1 == s) = true
      · -- `p` IS the binding: both sides return `p.2`'s value
        simp [FormalRV.Symbolic.NExpr.subst, nexpr_eval, List.find?, h]
      · -- `p` is not: both sides skip it and fall through to the tail
        have hsub : (GExpr.var s).subst (p :: σ) = (GExpr.var s).subst σ := by
          simp [FormalRV.Symbolic.NExpr.subst, List.find?, h]
        rw [hsub, ih]
        simp [nexpr_eval, List.find?, h]

/-- **★ SUBSTITUTE-THEN-EVALUATE = EVALUATE-IN-THE-EXTENDED-ENVIRONMENT.** -/
theorem eval_subst (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv) (e : GExpr) :
    (e.subst σ).eval env aenv
      = e.eval ((σ.map (fun p => (p.1, p.2.eval env aenv))) ++ env) aenv := by
  induction e with
  | var s => exact eval_subst_var σ env aenv s
  | lit n => rfl
  | add a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, eval_add, iha, ihb]
  | sub a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, eval_sub, iha, ihb]
  | mul a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, eval_mul, iha, ihb]
  | div a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, eval_div, iha, ihb]
  | pow a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, eval_pow, iha, ihb]
  | mod a b iha ihb => simp only [FormalRV.Symbolic.NExpr.subst, eval_mod, iha, ihb]
  | idx n i ih => simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ih]
  -- ★ The conditional transfers like every other node: substitution is a congruence and `eval`
  --   branches on the two SUBSTITUTED comparands, which the IHs already equate.
  | tableMax n i ih => simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ih]
  -- ★ The conditional transfers like every other node: substitution is a congruence and `eval`
  --   branches on the two SUBSTITUTED comparands, which the IHs already equate.
  | ifLt x y a b ihx ihy iha ihb =>
      simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ihx, ihy, iha, ihb]
  -- ★ And so does a record band (`GExpr.recBand`, `GRAMMAR.md` §7): `subst` rewrites its three
  --   index expressions and `eval` decodes from the SUBSTITUTED ones, which the IHs equate.
  | recBand lo hi st ihlo ihhi ihst =>
      simp only [FormalRV.Symbolic.NExpr.subst, nexpr_eval, ihlo, ihhi, ihst]

/-- The same for predicates, so an `ite` guard transfers too. -/
theorem eval_subst_pred (σ : List (String × GExpr)) (env : VarEnv) (aenv : ArrEnv) (q : GPred) :
    (q.subst σ).eval env aenv
      = q.eval ((σ.map (fun p => (p.1, p.2.eval env aenv))) ++ env) aenv := by
  cases q with
  | testBit c n => simp only [GPred.subst, GPred.eval, eval_subst]
  | isZero e => simp only [GPred.subst, GPred.eval, eval_subst]
  | nonzero e => simp only [GPred.subst, GPred.eval, eval_subst]

/-! ### §1d-bis. `Circ.instantiate` UNFOLDING — the enabling layer for composition

Every composite in the program layer is a `gc` call whose body is a `seq` of further calls, so ANY
statement about a composite has to reason through `Circ.instantiate`.  Each step of that is
definitional, but until the equations are NAMED, every proof re-derives them by `unfold`/`simp` and
the goals become unmanageable.  This is the same lesson as the `GExpr.eval` set above: name the
normalisation once.

All of these are `rfl`.  The fuel accounting is the content: a `.call` consumes one fuel and then
recurses on the SUBSTITUTED body, and every structural constructor consumes one and passes the
remainder to its children.  That is why a depth-`d` recursive gadget needs fuel linear in `d`, and
why the honest statement of such a cost theorem quantifies over sufficient fuel. -/

theorem instantiate_zero (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv) (c : Circ) :
    Circ.instantiate genv aenv 0 env c = c := rfl

theorem instantiate_call (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (n : String) (args : List GExpr) (g : GadgetDef) (hg : genv.find n = some g)
    (hr : isRev n = false := by rfl) :
    Circ.instantiate genv aenv (fuel + 1) env (.call n args MapExpr.idM)
      = Circ.instantiate genv aenv fuel env
          (g.body.substE (g.params.zip (args.map (fun (e : GExpr) => GExpr.lit (e.eval env aenv))))) := by
  simp only [Circ.instantiate, hr, Bool.false_eq_true, if_false, hg]
  rfl

theorem instantiate_seq (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (a b : Circ) :
    Circ.instantiate genv aenv (fuel + 1) env (.seq a b)
      = .seq (Circ.instantiate genv aenv fuel env a) (Circ.instantiate genv aenv fuel env b) := rfl

theorem instantiate_ite_pos (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (p : GPred) (a b : Circ) (h : p.eval env aenv = true) :
    Circ.instantiate genv aenv (fuel + 1) env (.ite p a b)
      = Circ.instantiate genv aenv fuel env a := by
  show (if p.eval env aenv then _ else _) = _
  rw [if_pos h]

theorem instantiate_ite_neg (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (p : GPred) (a b : Circ) (h : ¬ (p.eval env aenv = true)) :
    Circ.instantiate genv aenv (fuel + 1) env (.ite p a b)
      = Circ.instantiate genv aenv fuel env b := by
  show (if p.eval env aenv then _ else _) = _
  rw [if_neg h]

theorem instantiate_X (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (q : GExpr) :
    Circ.instantiate genv aenv (fuel + 1) env (.X q) = .X (.lit (q.eval env aenv)) := rfl

theorem instantiate_CX (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (a b : GExpr) :
    Circ.instantiate genv aenv (fuel + 1) env (.CX a b)
      = .CX (.lit (a.eval env aenv)) (.lit (b.eval env aenv)) := rfl

theorem instantiate_CCX (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (a b c : GExpr) :
    Circ.instantiate genv aenv (fuel + 1) env (.CCX a b c)
      = .CCX (.lit (a.eval env aenv)) (.lit (b.eval env aenv)) (.lit (c.eval env aenv)) := rfl

theorem instantiate_ctrl (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (q : GExpr) (b : Circ) :
    Circ.instantiate genv aenv (fuel + 1) env (.ctrl q b)
      = .ctrl (.lit (q.eval env aenv)) (Circ.instantiate genv aenv fuel env b) := rfl

/-- A record parity over a parity leaf that does not read the binder instantiates to ONE node
(literal count, literal record and selection tables, body instantiated once); any other record
parity instantiates to its per-record `cif` chain (`Circ.instantiate`'s `.cifPar` arm). -/
theorem instantiate_cifPar (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (v : String) (n c : GExpr) (q : GPred) (b : Circ) :
    Circ.instantiate genv aenv (fuel + 1) env (.cifPar v n c q b)
      = if Circ.parBody b && !((Circ.freeVars [] b).contains v) then
          .cifPar v (.lit (n.eval env aenv))
            (GExpr.parTable v 0 ((List.range (n.eval env aenv)).map fun k => c.eval ((v, k) :: env) aenv))
            (.nonzero (GExpr.parTable v 0 ((List.range (n.eval env aenv)).map fun k =>
              if q.eval ((v, k) :: env) aenv then 1 else 0)))
            (Circ.instantiate genv aenv fuel env b)
        else (List.range (n.eval env aenv)).foldl
          (fun acc k => .seq acc
            (if q.eval ((v, k) :: env) aenv
             then .cif (.lit (c.eval ((v, k) :: env) aenv))
                    (Circ.instantiate genv aenv fuel ((v, k) :: env) b)
             else .skip)) .skip := rfl

theorem instantiate_cif (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (c : GExpr) (b : Circ) :
    Circ.instantiate genv aenv (fuel + 1) env (.cif c b)
      = .cif (.lit (c.eval env aenv)) (Circ.instantiate genv aenv fuel env b) := rfl

/-! ### §1e. `confinedIn` — the SET form, for gadgets whose footprint is not an interval

`confinedTo` states containment in ONE interval `[lo, hi)`.  Right for a contiguous block like the
Cuccaro adder; wrong for a composite.  Measured at the GE2021 lookup-add's own parameters,
`gLaRunwayAt` touches **14** wires in FOUR disjoint blocks — the segment-major output, the address,
and the two power-product blocks — whose convex hull is 202 wires.  An interval certificate there
would be true and useless, and would not compose with a sibling placed inside the hull.

So the predicate takes an arbitrary SET, and `confinedTo` is the interval special case
(`confinedTo_of_confinedIn`) — a generalisation, not a fork.  Still SYNTAX: no `Interp`, no state
space, no `applyNat`/`denote`. -/

/-- **`confinedIn S`** — every wire the circuit touches lies in `S`. -/
def confinedIn (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) : Cfg → Circ → Prop :=
  fun c p => ∀ w ∈ p.wires env aenv, S c w

theorem confinedTo_of_confinedIn (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop)
    (lo hi : Cfg → Nat) (c : Cfg) (p : Circ)
    (hS : ∀ w, S c w → lo c ≤ w ∧ w < hi c) (h : confinedIn env aenv S c p) :
    confinedTo env aenv lo hi c p := fun w hw => hS w (h w hw)

/-- Monotone in the set — what widens a part's footprint to the composite's. -/
theorem confinedIn_mono (env : VarEnv) (aenv : ArrEnv) (S T : Cfg → Nat → Prop) (c : Cfg) (p : Circ)
    (hST : ∀ w, S c w → T c w) (h : confinedIn env aenv S c p) : confinedIn env aenv T c p :=
  fun w hw => hST w (h w hw)

theorem confinedIn_seq (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg) (a b : Circ)
    (ha : confinedIn env aenv S c a) (hb : confinedIn env aenv S c b) :
    confinedIn env aenv S c (Circ.seq a b) := by
  intro w hw
  rw [wires_seq] at hw
  rcases List.mem_append.mp hw with h | h
  · exact ha w h
  · exact hb w h

theorem confinedIn_forRange (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg)
    (v : String) (elo ehi : GExpr) (b : Circ)
    (hb : ∀ k < ehi.eval env aenv - elo.eval env aenv,
      confinedIn ((v, elo.eval env aenv + k) :: env) aenv S c b) :
    confinedIn env aenv S c (Circ.forRange v elo ehi b) := by
  intro w hw
  obtain ⟨k, hk, hwk⟩ := (mem_wires_forRange env aenv v elo ehi b w).mp hw
  exact hb k hk w hwk

theorem confinedIn_forRangeH (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg)
    (v : String) (elo ehi : GExpr) (b : Circ)
    (hb : ∀ k < ehi.eval env aenv - elo.eval env aenv,
      confinedIn ((v, elo.eval env aenv + k) :: env) aenv S c b) :
    confinedIn env aenv S c (Circ.forRangeH v elo ehi b) := by
  intro w hw
  obtain ⟨k, hk, hwk⟩ := (mem_wires_forRangeH env aenv v elo ehi b w).mp hw
  exact hb k hk w hwk

theorem confinedIn_forRangeDown (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg)
    (v : String) (ehi : GExpr) (b : Circ)
    (hb : ∀ k < ehi.eval env aenv, confinedIn ((v, k) :: env) aenv S c b) :
    confinedIn env aenv S c (Circ.forRangeDown v ehi b) := by
  intro w hw
  obtain ⟨k, hk, hwk⟩ := (mem_wires_forRangeDown env aenv v ehi b w).mp hw
  exact hb k hk w hwk

/-! The three below have no `confinedTo` counterpart either (grep `confinedTo_ite|_cif|_ctrl` → 0),
and the measured unlookup needs all three: it is a `forRange` of `cif`s over a body containing
`ctrl … (Circ.Z …)`. -/

theorem confinedIn_ite (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg)
    (pe : GPred) (a b : Circ)
    (ha : confinedIn env aenv S c a) (hb : confinedIn env aenv S c b) :
    confinedIn env aenv S c (Circ.ite pe a b) := by
  intro w hw
  by_cases h : pe.eval env aenv = true
  · rw [show (Circ.ite pe a b).wires env aenv = a.wires env aenv from by
          simp only [Circ.wires]; rw [if_pos h]] at hw
    exact ha w hw
  · rw [show (Circ.ite pe a b).wires env aenv = b.wires env aenv from by
          simp only [Circ.wires]; rw [if_neg h]] at hw
    exact hb w hw

theorem confinedIn_cif (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg)
    (ce : GExpr) (b : Circ) (hc : S c (ce.eval env aenv)) (hb : confinedIn env aenv S c b) :
    confinedIn env aenv S c (Circ.cif ce b) := by
  intro w hw
  rcases List.mem_cons.mp hw with h | h
  · exact h ▸ hc
  · exact hb w h

theorem confinedIn_ctrl (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg)
    (qe : GExpr) (b : Circ) (hq : S c (qe.eval env aenv)) (hb : confinedIn env aenv S c b) :
    confinedIn env aenv S c (Circ.ctrl qe b) := by
  intro w hw
  rcases List.mem_cons.mp hw with h | h
  · exact h ▸ hq
  · exact hb w h

/-! Leaves.  `Circ.Z q = .Rz q 0` and `Circ.CZ a b = .ctrl a (.Rz b 0)`, so those need no rule. -/

theorem confinedIn_skip (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg) :
    confinedIn env aenv S c Circ.skip := by intro w hw; simp [Circ.wires] at hw

theorem confinedIn_X (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg) (q : GExpr)
    (h : S c (q.eval env aenv)) : confinedIn env aenv S c (Circ.X q) := by
  intro w hw; simp only [Circ.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl; exact h

theorem confinedIn_H (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg) (q : GExpr)
    (h : S c (q.eval env aenv)) : confinedIn env aenv S c (Circ.H q) := by
  intro w hw; simp only [Circ.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl; exact h

theorem confinedIn_Rz (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg)
    (q k : GExpr) (h : S c (q.eval env aenv)) : confinedIn env aenv S c (Circ.Rz q k) := by
  intro w hw; simp only [Circ.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl; exact h

theorem confinedIn_CX (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg) (a b : GExpr)
    (ha : S c (a.eval env aenv)) (hb : S c (b.eval env aenv)) :
    confinedIn env aenv S c (Circ.CX a b) := by
  intro w hw; simp only [Circ.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ha
  · exact hb

theorem confinedIn_measure (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg)
    (q ce : GExpr) (hq : S c (q.eval env aenv)) (hc : S c (ce.eval env aenv)) :
    confinedIn env aenv S c (Circ.measure q ce) := by
  intro w hw; simp only [Circ.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact hq
  · exact hc

theorem confinedIn_CCX (env : VarEnv) (aenv : ArrEnv) (S : Cfg → Nat → Prop) (c : Cfg)
    (a b d : GExpr) (ha : S c (a.eval env aenv)) (hb : S c (b.eval env aenv))
    (hd : S c (d.eval env aenv)) : confinedIn env aenv S c (Circ.CCX a b d) := by
  intro w hw; simp only [Circ.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hd

/-! ### The three columns at the `Contract` level

Each takes two certificates and returns one, with no interpretation named.
`LayoutSafe`, `SpaceBound` and `CostBound` are exactly the obligations §6 of
`Contract/README.md` records as NOT descending along refinement — they are
properties of the emitted term.  That is the same reason they compose without
semantics, so these three and `costBound_seq` are the whole syntactic column. -/

theorem layoutSafe_seq_typed (env : VarEnv) (aenv : ArrEnv) (dim : Cfg → Nat)
    (Pre : Cfg → Prop) (i₁ i₂ : Cfg → Circ)
    (h₁ : LayoutSafe (typedWithin env aenv dim) Pre i₁)
    (h₂ : LayoutSafe (typedWithin env aenv dim) Pre i₂) :
    LayoutSafe (typedWithin env aenv dim) Pre (fun c => Circ.seq (i₁ c) (i₂ c)) :=
  fun c hc => typedWithin_seq env aenv dim c _ _ (h₁ c hc) (h₂ c hc)

theorem layoutSafe_seq_confined (env : VarEnv) (aenv : ArrEnv) (lo hi : Cfg → Nat)
    (Pre : Cfg → Prop) (i₁ i₂ : Cfg → Circ)
    (h₁ : LayoutSafe (confinedTo env aenv lo hi) Pre i₁)
    (h₂ : LayoutSafe (confinedTo env aenv lo hi) Pre i₂) :
    LayoutSafe (confinedTo env aenv lo hi) Pre (fun c => Circ.seq (i₁ c) (i₂ c)) :=
  fun c hc => confinedTo_seq env aenv lo hi c _ _ (h₁ c hc) (h₂ c hc)

/-- ⚠ **Restated with `classicalSlotsOK_seq`'s new side conditions.**  It used to take two plain
`LayoutSafe classicalSlotsOK` certificates; that is no longer sufficient (the two halves may collide
in the record file) nor necessary (the second half may legally read the first's records).  `h₂` is
correspondingly stated pointwise at `i₁ c`'s write set rather than as a standalone certificate. -/
theorem layoutSafe_seq_classical (Pre : Cfg → Prop) (i₁ i₂ : Cfg → Circ)
    (hdisj : ∀ c, Pre c →
      ((((i₁ c).recWrites ++ (i₂ c).recWrites).eraseDups.length
          == ((i₁ c).recWrites ++ (i₂ c).recWrites).length) = true))
    (h₁ : LayoutSafe classicalSlotsOK Pre i₁)
    (h₂ : ∀ c, Pre c → Circ.recReadOK ((i₁ c).recWrites) (i₂ c) = true) :
    LayoutSafe classicalSlotsOK Pre (fun c => Circ.seq (i₁ c) (i₂ c)) :=
  fun c hc => classicalSlotsOK_seq c _ _ (hdisj c hc) (h₁ c hc) (h₂ c hc)

theorem spaceBound_seq (env : VarEnv) (aenv : ArrEnv) (Pre : Cfg → Prop)
    (i₁ i₂ : Cfg → Circ) (q : Nat)
    (h₁ : SpaceBound (width env aenv) Pre i₁ q) (h₂ : SpaceBound (width env aenv) Pre i₂ q) :
    SpaceBound (width env aenv) Pre (fun c => Circ.seq (i₁ c) (i₂ c)) q :=
  fun c hc => width_seq_le env aenv _ _ q (h₁ c hc) (h₂ c hc)

/-! ## §2. The vector cost model

`Cost` is a four-component tally.  The order is componentwise, and the
partiality is carried by the `Option` order described in `CircIR.lean`'s header. -/

/-- Componentwise order on the cost vector. -/
instance : LE Cost where
  le a b := a.t ≤ b.t ∧ a.toff ≤ b.toff ∧ a.cliff ≤ b.cliff ∧ a.rot ≤ b.rot ∧ a.meas ≤ b.meas

/-! **Every component must appear above.**  This order is written field by field, so a field ADDED
to `Cost` upstream is silently ignored until someone notices — and that already happened once:
`toff` was added to `GateLang.Cost` after this instance was written, and until the `toff` conjunct
was inserted a cost with `10^12` Toffolis compared `≤` a budget declaring `toff = 0`.  Toffoli
count is the two Gidney papers' headline metric, so every `Circ`-IR `CostBound` was blind to the
one number that matters.

The `#guard`s below are the falsification tests that would have caught it: each asserts that a
cost exceeding a budget in EXACTLY ONE component is refused.  Add one whenever `Cost` grows. -/

/-- Decidability, so the falsification `#guard`s below are checkable by the kernel. -/
instance (a b : Cost) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.t ≤ b.t ∧ a.toff ≤ b.toff ∧ a.cliff ≤ b.cliff ∧
    a.rot ≤ b.rot ∧ a.meas ≤ b.meas))

#guard !(decide ((⟨1, 0, 0, 0, 0⟩ : Cost) ≤ ⟨0, 0, 0, 0, 0⟩))   -- t
#guard !(decide ((⟨0, 1, 0, 0, 0⟩ : Cost) ≤ ⟨0, 0, 0, 0, 0⟩))   -- toff  ← the one that was missing
#guard !(decide ((⟨0, 0, 1, 0, 0⟩ : Cost) ≤ ⟨0, 0, 0, 0, 0⟩))   -- cliff
#guard !(decide ((⟨0, 0, 0, 1, 0⟩ : Cost) ≤ ⟨0, 0, 0, 0, 0⟩))   -- rot
#guard !(decide ((⟨0, 0, 0, 0, 1⟩ : Cost) ≤ ⟨0, 0, 0, 0, 0⟩))   -- meas
#guard decide ((⟨0, 0, 0, 0, 0⟩ : Cost) ≤ ⟨1, 1, 1, 1, 1⟩)      -- and the order is not empty

/-- Order on a POSSIBLY-UNDEFINED cost: `none` is comparable to nothing, so a
bound can neither be claimed of an uncostable circuit nor stated as one. -/
instance : LE (Option Cost) where
  le a b := match a, b with
    | some x, some y => x ≤ y
    | _, _ => False

/-- Addition on a possibly-undefined cost: undefined anywhere is undefined. -/
instance : Add (Option Cost) where
  add a b := match a, b with
    | some x, some y => some (x + y)
    | _, _ => none

@[simp] theorem some_le_some (a b : Cost) : (some a : Option Cost) ≤ some b ↔ a ≤ b :=
  Iff.rfl

@[simp] theorem none_le (a : Option Cost) : ¬ ((none : Option Cost) ≤ a) := by
  cases a <;> exact id

@[simp] theorem le_none (a : Option Cost) : ¬ (a ≤ (none : Option Cost)) := by
  cases a <;> exact id

@[simp] theorem some_add_some (a b : Cost) :
    (some a : Option Cost) + some b = some (a + b) := rfl

/-- **The `Circ` cost model** — the program's own AST tally, vector-valued and
honestly partial. -/
def costModel (env : VarEnv) (aenv : ArrEnv) : CostModel Circ (Option Cost) where
  name := "circ-vector"
  eval := Circ.cost? env aenv

/-- The model is additive over `Circ.seq`, by the definition of `cost?`.

★ The `inState : Cfg → (Nat → Bool)` this used to take was never used by the
proof — `Additive` was stated over `Sequential φ`, so a purely syntactic cost
fact could not be named without first fixing an interpretation.  That coupling
is what would have forced the resource column to wait on the semantics column;
`Additive` is now over `SeqOp` and the parameter is gone. -/
theorem costAdditive (env : VarEnv) (aenv : ArrEnv) :
    Additive seqOp (costModel env aenv) := ⟨fun _ _ => rfl⟩

/-- Monotonicity of the componentwise order under `+`. -/
theorem costAddMono {a b d e : Cost} (h₁ : a ≤ b) (h₂ : d ≤ e) : a + d ≤ b + e :=
  ⟨Nat.add_le_add h₁.1 h₂.1, Nat.add_le_add h₁.2.1 h₂.2.1,
   Nat.add_le_add h₁.2.2.1 h₂.2.2.1, Nat.add_le_add h₁.2.2.2.1 h₂.2.2.2.1,
   Nat.add_le_add h₁.2.2.2.2 h₂.2.2.2.2⟩

/-- Monotonicity in the shape `CostBound.seq` wants, partiality included. -/
theorem optAddMono {a b d e : Option Cost} (h₁ : a ≤ b) (h₂ : d ≤ e) : a + d ≤ b + e := by
  cases a with
  | none => exact False.elim h₁
  | some _ =>
    cases b with
    | none => exact False.elim h₁
    | some _ =>
      cases d with
      | none => exact False.elim h₂
      | some _ =>
        cases e with
        | none => exact False.elim h₂
        | some _ => exact costAddMono h₁ h₂

/-- **Cost bounds compose for `Circ`**, vector-valued and partial — and with no
interpretation in sight, so a whole program's resource claim can be assembled
before one semantic fact is proved. -/
theorem costBound_seq {env : VarEnv} {aenv : ArrEnv}
    {Pre : Cfg → Prop} {i₁ i₂ : Cfg → Circ} {b₁ b₂ : Option Cost}
    (h₁ : CostBound (costModel env aenv) Pre i₁ b₁)
    (h₂ : CostBound (costModel env aenv) Pre i₂ b₂) :
    CostBound (costModel env aenv) Pre (fun c => Circ.seq (i₁ c) (i₂ c)) (b₁ + b₂) :=
  CostBound.seq (Sq := seqOp) (costAdditive env aenv)
    (fun h h' => optAddMono h h') h₁ h₂

/-- **Exact costs compose for `Circ`** — what a resource *claim* needs, as
opposed to what a resource *consumer* needs.  Same decoupling. -/
theorem exactCost_seq {env : VarEnv} {aenv : ArrEnv}
    {Pre : Cfg → Prop} {i₁ i₂ : Cfg → Circ} {p₁ p₂ : Option Cost}
    (h₁ : ExactCost (costModel env aenv) Pre i₁ p₁)
    (h₂ : ExactCost (costModel env aenv) Pre i₂ p₂) :
    ExactCost (costModel env aenv) Pre (fun c => Circ.seq (i₁ c) (i₂ c)) (p₁ + p₂) :=
  ExactCost.seq (Sq := seqOp) (costAdditive env aenv) h₁ h₂

/-- **Partiality is not swallowed.**  A cost bound cannot be claimed of a
program whose cost is undefined — so an opaque `prim` can never read as free.
The `#guard c.costDefined` discipline, as a theorem about the obligation. -/
theorem no_costBound_of_undefined {env : VarEnv} {aenv : ArrEnv} {Pre : Cfg → Prop}
    {impl : Cfg → Circ} {budget : Option Cost} {c : Cfg} (hc : Pre c)
    (hundef : (impl c).costDefined env aenv = false)
    (h : CostBound (costModel env aenv) Pre impl budget) : False := by
  have hb : Circ.cost? env aenv (impl c) ≤ budget := h c hc
  have hnone : Circ.cost? env aenv (impl c) = none := by
    unfold Circ.costDefined at hundef
    cases hcost : Circ.cost? env aenv (impl c) with
    | none => rfl
    | some _ => rw [hcost] at hundef; exact absurd hundef (by simp)
  rw [hnone] at hb
  exact (none_le budget) hb

end FormalRV.Contract.CircIR
