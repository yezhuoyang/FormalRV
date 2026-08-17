/-
  FormalRV.Lang.EmbedIsAMap — ★ MIGRATION THEOREM 1 OF 4: `Circ.embed` IS A WIRE MAP.

  The `Circ.call` node now carries a mandatory `place : MapExpr`, and `Circ.place` applies an
  arbitrary map to a circuit.  `Circ.embed o b` is then redundant: it is the SHIFT map applied to
  `b`.  Deleting a constructor from a frozen tree is only safe if that redundancy is a THEOREM, and
  this file is that theorem.

  ## ⚠ FIRST: THE PREMISE IS NOT UNIFORMLY TRUE.  READ §5 BEFORE USING THIS FILE.

  `Circ` carries three rails that read an `embed` differently, and they do NOT agree:

  | rail                        | wire under `embed o`  | CLASSICAL slot under `embed o` |
  |-----------------------------|-----------------------|--------------------------------|
  | `Circ.toBaseCom` (canonical)| `off + q`             | `off + c`  — SHIFTED           |
  | `Circ.runAt`                | `off + q`             | `c`        — NOT shifted       |
  | `Circ.denote`               | window at `o`         | `s.2`      — NOT shifted       |

  `Circ.place` maps a `cif`'s and a `measure`'s classical slot exactly as it maps a wire — and
  that is the whole reason the canonical rail agrees and the other two do not.  `toBaseCom`'s
  documented convention is that **a classical slot IS the wire it was measured from** (its header:
  "we lower under the convention that a classical slot is identified with the wire it was measured
  from … Programs must therefore use `measure q q`"), so it shifts `cif c` by `off` and drops
  `measure`'s slot argument entirely.  `place` treats the slot as a wire for exactly the same
  reason.  `runAt` and `denote` instead keep a SEPARATE classical array indexed by an unshifted
  address, and there `place`'s mapping of the slot is a change of meaning.  So

      `embed o b`  ≡  `place (shift o) b`

  is **TRUE on the canonical `toBaseCom` rail** (§4) and **FALSE on `runAt` and on `denote`** the
  moment `b` READS a classical slot it did not itself write (§5 exhibits a body on which the two
  differ in a QUBIT, not merely in a slot number).  §5 is a proved negative control, not a caveat:
  it names the rail on which the migration is unsound, so that a later lane cannot rediscover it as
  a "regression".

  ## The two halves, because correctness and RESOURCE are independent paths

    §3  RESOURCE.  `place m b` costs exactly what `b` costs — for EVERY map `m`, with NO side
        condition, and `embed` was already cost-transparent.  Unconditional.
    §4  CORRECTNESS.  `place m b` lowers to `b` lowered at the accumulated offset, under the
        capture-freedom side conditions §2 makes explicit.

  ## ⚠ HOW THIS AVOIDS LAUNDERING THE `wireShiftC` BUG

  `Exercise/Core/Programs2.wireShiftC`'s `.call` arm used to read `| .call n as => .call n as` —
  it DROPPED the offset, and `wireShiftC_drops_the_offset_on_a_call` was the `rfl` theorem pinning
  the loss.  A migration theorem stated over a normaliser with that arm would be an equivalence
  between two circuits that had BOTH forgotten where the callee goes.

  This file does not use `wireShiftC` at all.  It is stated over `Circ.place`, whose `call` arm
  COMPOSES the placement into the call's own `MapExpr` field (`(m.comp p).map …`).  And the
  `.call` case is never discharged by "both sides are equal because both are junk": `toBaseCom`
  REFUSES a `call` (`none`), so the `call` case of §4 is vacuous on the semantic side — which is
  why §3 (`.call` costs `none` on both sides) and §4 together still do not license migrating a
  program that CONTAINS an opaque call through the SEMANTIC half.  §6 states that boundary as the
  census it is.
-/
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Verifier.ProofGate

namespace FormalRV.Lang.EmbedMap

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework

/-! ## §1. Two `GExpr` facts about a variable that does not occur free

Both are ordinary structural inductions.  `FormalRV/Descent/CallInv.lean` proves the second of
them (`eval_cons_notFree`) for its own substitution calculus; that module is not in this file's
import closure, and when it is migrated the two should be unified rather than kept in parallel. -/

/-- `s` does not occur free ⇒ substituting for `s` is the IDENTITY, syntactically. -/
theorem subst_notFree : ∀ (e : GExpr) (s : String) (q : GExpr),
    s ∉ e.freeVars [] → e.subst [(s, q)] = e := by
  have split : ∀ (u w : List String) (s : String), s ∉ u ++ w → s ∉ u ∧ s ∉ w := by
    intro u w s h
    exact ⟨fun hu => h (List.mem_append_left _ hu), fun hw => h (List.mem_append_right _ hw)⟩
  intro e
  induction e with
  | var t =>
      intro s q h
      have hne : ¬ (s = t) := by intro hc; subst hc; exact h (by simp [GExpr.freeVars])
      have hb : (s == t) = false := by simp [hne]
      simp [GExpr.subst, List.find?, hb]
  | lit n => intro _ _ _; rfl
  | add a b iha ihb =>
      intro s q h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.subst, iha s q ha, ihb s q hb]
  | sub a b iha ihb =>
      intro s q h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.subst, iha s q ha, ihb s q hb]
  | mul a b iha ihb =>
      intro s q h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.subst, iha s q ha, ihb s q hb]
  | div a b iha ihb =>
      intro s q h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.subst, iha s q ha, ihb s q hb]
  | ifLt x y a b ihx ihy iha ihb =>
      intro s q h
      simp only [GExpr.freeVars, List.mem_append, not_or] at h
      simp only [GExpr.subst, ihx s q h.1.1.1, ihy s q h.1.1.2, iha s q h.1.2, ihb s q h.2]
  | pow a b iha ihb =>
      intro s q h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.subst, iha s q ha, ihb s q hb]
  | mod a b iha ihb =>
      intro s q h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.subst, iha s q ha, ihb s q hb]
  | idx n i ih => intro s q h; simp only [GExpr.subst, ih s q h]

/-- `s` does not occur free ⇒ BINDING `s` changes no value.  This is the loop-binder side
    condition: a `forRange v` extends the environment, and an `embed` offset mentioning `v` would
    mean something different inside the loop than outside it. -/
theorem eval_cons_notFree : ∀ (e : GExpr) (s : String) (k : Nat) (env : VarEnv) (aenv : ArrEnv),
    s ∉ e.freeVars [] → e.eval ((s, k) :: env) aenv = e.eval env aenv := by
  have split : ∀ (u w : List String) (s : String), s ∉ u ++ w → s ∉ u ∧ s ∉ w := by
    intro u w s h
    exact ⟨fun hu => h (List.mem_append_left _ hu), fun hw => h (List.mem_append_right _ hw)⟩
  intro e
  induction e with
  | var t =>
      intro s k env aenv h
      have hne : ¬ (s = t) := by intro hc; subst hc; exact h (by simp [GExpr.freeVars])
      have hb : (s == t) = false := by simp [hne]
      simp [GExpr.eval, List.find?, hb]
  | lit n => intro _ _ _ _ _; rfl
  | add a b iha ihb =>
      intro s k env aenv h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.eval, iha s k env aenv ha, ihb s k env aenv hb]
  | sub a b iha ihb =>
      intro s k env aenv h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.eval, iha s k env aenv ha, ihb s k env aenv hb]
  | mul a b iha ihb =>
      intro s k env aenv h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.eval, iha s k env aenv ha, ihb s k env aenv hb]
  | div a b iha ihb =>
      intro s k env aenv h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.eval, iha s k env aenv ha, ihb s k env aenv hb]
  | pow a b iha ihb =>
      intro s k env aenv h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.eval, iha s k env aenv ha, ihb s k env aenv hb]
  | mod a b iha ihb =>
      intro s k env aenv h
      obtain ⟨ha, hb⟩ := split _ _ s h
      simp only [GExpr.eval, iha s k env aenv ha, ihb s k env aenv hb]
  | ifLt x y a b ihx ihy iha ihb =>
      intro s k env aenv h
      simp only [GExpr.freeVars, List.mem_append, not_or] at h
      simp only [GExpr.eval, ihx s k env aenv h.1.1.1, ihy s k env aenv h.1.1.2,
                 iha s k env aenv h.1.2, ihb s k env aenv h.2]
  | idx n i ih =>
      intro s k env aenv h
      simp only [GExpr.eval, ih s k env aenv h]

/-- Composition of two substitutions for the SAME single variable. -/
theorem subst_subst_single : ∀ (e : GExpr) (s : String) (A q : GExpr),
    (e.subst [(s, A)]).subst [(s, q)] = e.subst [(s, A.subst [(s, q)])] := by
  intro e
  induction e with
  | var t =>
      intro s A q
      by_cases h : s = t
      · subst h; simp [GExpr.subst, List.find?]
      · have hb : (s == t) = false := by simp [h]
        simp [GExpr.subst, List.find?, hb]
  | lit n => intro _ _ _; rfl
  | add a b iha ihb => intro s A q; simp only [GExpr.subst, iha, ihb]
  | sub a b iha ihb => intro s A q; simp only [GExpr.subst, iha, ihb]
  | mul a b iha ihb => intro s A q; simp only [GExpr.subst, iha, ihb]
  | div a b iha ihb => intro s A q; simp only [GExpr.subst, iha, ihb]
  | pow a b iha ihb => intro s A q; simp only [GExpr.subst, iha, ihb]
  | mod a b iha ihb => intro s A q; simp only [GExpr.subst, iha, ihb]
  | ifLt x y a b ihx ihy iha ihb => intro s A q; simp only [GExpr.subst, ihx, ihy, iha, ihb]
  | idx n i ih => intro s A q; simp only [GExpr.subst, ih]

/-! ## §2. What it means for a map to BE a placement at an offset

`Circ.embed` can only express a TRANSLATION, so the class of maps for which an equivalence with
`embed` is even statable is the translations.  This is a SEMANTIC class (`o.eval`), not a syntactic
one, and it has to be: `place`'s `embed` arm composes maps, and `shift o ∘ shift o'` is
`i ↦ o + (o' + i)`, which is not syntactically `shift (o + o')`. -/

/-- **`m` places every local wire at `d env + ·`.**  `d : VarEnv → Nat` rather than a `GExpr`
    because composition accumulates a SUM of offsets whose syntactic form is not a `shift`. -/
def MapTranslatesBy (aenv : ArrEnv) (m : MapExpr) (d : VarEnv → Nat) : Prop :=
  ∀ (q : GExpr) (env : VarEnv),
    (m.apply q).map (fun e => e.eval env aenv) = some (d env + q.eval env aenv)

/-- `shift o` translates by `o`.  ⚠ The hypothesis is not decoration: `MapExpr.apply` is
    `GExpr.subst` at the map binder `#i`, so an `o` mentioning `#i` would be captured. -/
theorem shift_translates (aenv : ArrEnv) (o : GExpr) (ho : idxVar ∉ o.freeVars []) :
    MapTranslatesBy aenv (MapExpr.shift o) (fun env => o.eval env aenv) := by
  intro q env
  show Option.map _ (some ((GExpr.add o (GExpr.var idxVar)).subst [(idxVar, q)])) = _
  simp only [GExpr.subst, subst_notFree o idxVar q ho, Option.map_some]
  rfl

/-- ⚠ **ONLY A `gen` MAP CAN TRANSLATE.**  A `table` refuses a non-closed wire expression, so it
    fails the class at `q := var "z"`.  Stated because the composition lemma needs to case on the
    shape and must not simply assume it. -/
theorem translates_gen {aenv : ArrEnv} {m : MapExpr} {d : VarEnv → Nat}
    (h : MapTranslatesBy aenv m d) : ∃ e, m = MapExpr.gen e := by
  cases m with
  | gen e => exact ⟨e, rfl⟩
  | table es =>
      have := h (GExpr.var "z") []
      simp [MapExpr.apply, closedE] at this

/-- **COMPOSITION ACCUMULATES THE OFFSET** — the lemma that lets a NESTED `embed` be migrated in
    the same pass as the outer one, instead of innermost-first. -/
theorem comp_shift_translates {aenv : ArrEnv} {m : MapExpr} {d : VarEnv → Nat}
    (h : MapTranslatesBy aenv m d) (o : GExpr) (ho : idxVar ∉ o.freeVars []) :
    ∃ m', m.comp (MapExpr.shift o) = some m' ∧
          MapTranslatesBy aenv m' (fun env => d env + o.eval env aenv) := by
  obtain ⟨e, rfl⟩ := translates_gen h
  refine ⟨MapExpr.gen (e.subst [(idxVar, GExpr.add o (GExpr.var idxVar))]), rfl, ?_⟩
  intro q env
  show Option.map _ (some ((e.subst [(idxVar, GExpr.add o (GExpr.var idxVar))]).subst
        [(idxVar, q)])) = _
  rw [subst_subst_single e idxVar (GExpr.add o (GExpr.var idxVar)) q]
  have hA : (GExpr.add o (GExpr.var idxVar)).subst [(idxVar, q)] = GExpr.add o q := by
    simp only [GExpr.subst, subst_notFree o idxVar q ho]; rfl
  rw [hA]
  have hh := h (GExpr.add o q) env
  simp only [MapExpr.apply, Option.map_some] at hh
  rw [Option.map_some, hh]
  simp only [GExpr.eval]
  congr 1
  omega

/-! ## §3. The RESOURCE half — UNCONDITIONAL

Correctness and RESOURCE are independent paths, so the migration needs both.  This half is the
easy one and it is also the STRONGER one: it holds for EVERY map, not just a translation, and with
no capture-freedom side condition at all — because `Circ.costN?` reads no wire.  ⚠ The two slots
it DOES read are `Rz`'s index `k` and a loop's bounds, and `Circ.place` leaves both alone by
construction; a slot-blind traversal (`substE`) would break exactly here. -/

/-- Pointwise-equal step functions fold to the same value.  ⚠ Stated as a LEMMA rather than
    inlined: restating the `match` of `costN?`/`toBaseCom` in a `have` elaborates to a DIFFERENT
    auxiliary matcher, so a `rw` on the restated lambda does not fire. -/
theorem foldl_congr_fn {α β : Type} (f g : α → β → α) (h : ∀ a b, f a b = g a b) :
    ∀ (l : List β) (a : α), l.foldl f a = l.foldl g a := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x xs ih => intro a; simp only [List.foldl_cons, h, ih]

/-- The `foldr` companion, for `toBaseCom`'s head-first loop. -/
theorem foldr_congr_fn {α β : Type} (f g : β → α → α) (h : ∀ b a, f b a = g b a) :
    ∀ (l : List β) (a : α), l.foldr f a = l.foldr g a := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x xs ih => intro a; simp only [List.foldr_cons, h, ih]

/-- **PLACEMENT IS COST-TRANSPARENT.** -/
theorem place_costN (aenv : ArrEnv) :
    ∀ (b : Circ) (m : MapExpr) (c : Circ), Circ.place m b = some c →
      ∀ (n : Nat) (env : VarEnv), c.costN? n env aenv = b.costN? n env aenv := by
  intro b
  induction b with
  | skip =>
      intro m c h n env
      have h2 := Option.some.inj h; subst h2; rfl
  | X q =>
      intro m c h n env
      cases hq : m.apply q <;> rw [Circ.place, hq] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | H q =>
      intro m c h n env
      cases hq : m.apply q <;> rw [Circ.place, hq] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | Rz q k =>
      intro m c h n env
      cases hq : m.apply q <;> rw [Circ.place, hq] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | CX a b =>
      intro m c h n env
      cases ha : m.apply a <;> cases hb : m.apply b <;> rw [Circ.place, ha, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | CCX a b c0 =>
      intro m c h n env
      cases ha : m.apply a <;> cases hb : m.apply b <;> cases hc : m.apply c0 <;>
        rw [Circ.place, ha, hb, hc] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | measure q c0 =>
      intro m c h n env
      cases hq : m.apply q <;> cases hc : m.apply c0 <;> rw [Circ.place, hq, hc] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | prim nm as =>
      intro m c h _ _
      rw [Circ.place] at h; exact absurd h (by simp)
  | call nm as p =>
      intro m c h n env
      cases hp : m.comp p <;> rw [Circ.place, hp] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  -- ⚠ THIS ARM USED TO READ "`Circ.costN?` refuses every `.inv`, so both sides are `none`".  Since
  -- the 2026-08-17 widening it does not: the arm charges the body's tally under `revCostOk`.  So
  -- the case now needs the guard to SURVIVE PLACEMENT, which is exactly `Circ.revCostOk_place` —
  -- the obligation the widening creates, discharged once in `GateLang.lean` §8b rather than
  -- re-argued here.
  | inv b ih =>
      intro m c h n env
      cases hb : Circ.place m b with
      | none => rw [Circ.place, hb] at h; simp at h
      | some b' =>
          rw [Circ.place, hb] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [Circ.costN?, Circ.revCostOk_place b b' m hb]
          by_cases hr : b.revCostOk = true
          · simp only [if_pos hr]; exact ih m b' hb n env
          · simp only [if_neg hr]
  | cif c0 b ih =>
      intro m c h n env
      cases hc : m.apply c0 <;> cases hb : Circ.place m b <;> rw [Circ.place, hc, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; simp only [Circ.costN?, ih _ _ hb]))
  | ctrl c0 b ih =>
      intro m c h n env
      cases hc : m.apply c0 <;> cases hb : Circ.place m b <;> rw [Circ.place, hc, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; simp only [Circ.costN?, ih _ _ hb]))
  | embed o b ih =>
      intro m c h n env
      cases hm : m.comp (MapExpr.shift o) with
      | none => rw [Circ.place, hm] at h; exact absurd h (by simp)
      | some m' =>
          rw [Circ.place, hm] at h
          simp only [Circ.costN?]
          exact ih m' c h n env
  | ite p a b iha ihb =>
      intro m c h n env
      cases ha : Circ.place m a <;> cases hb : Circ.place m b <;> rw [Circ.place, ha, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; simp only [Circ.costN?, iha _ _ ha, ihb _ _ hb]))
  | seq a b iha ihb =>
      intro m c h n env
      cases ha : Circ.place m a <;> cases hb : Circ.place m b <;> rw [Circ.place, ha, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; simp only [Circ.costN?, iha _ _ ha, ihb _ _ hb]))
  | forRange v lo hi b ih =>
      intro m c h n env
      cases hb : Circ.place m b with
      | none => rw [Circ.place, hb] at h; exact absurd h (by simp)
      | some b' =>
          rw [Circ.place, hb] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [Circ.costN?]
          refine foldl_congr_fn _ _ ?_ _ _
          intro acc k
          rw [ih _ _ hb]
  | forRangeH v lo hi b ih =>
      intro m c h n env
      cases hb : Circ.place m b with
      | none => rw [Circ.place, hb] at h; exact absurd h (by simp)
      | some b' =>
          rw [Circ.place, hb] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [Circ.costN?]
          refine foldl_congr_fn _ _ ?_ _ _
          intro acc k
          rw [ih _ _ hb]
  | forRangeDown v hi b ih =>
      intro m c h n env
      cases hb : Circ.place m b with
      | none => rw [Circ.place, hb] at h; exact absurd h (by simp)
      | some b' =>
          rw [Circ.place, hb] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [Circ.costN?]
          refine foldl_congr_fn _ _ ?_ _ _
          intro acc k
          rw [ih _ _ hb]

/-- ★ **THE RESOURCE HALF OF THE MIGRATION, AT THE SHIFT MAP.**  `embed o b` and its placed form
    have the SAME cost, at every control depth and in every environment.  No side condition. -/
theorem embed_place_cost (aenv : ArrEnv) (o : GExpr) (b c : Circ)
    (h : Circ.place (MapExpr.shift o) b = some c) (n : Nat) (env : VarEnv) :
    c.costN? n env aenv = (Circ.embed o b).costN? n env aenv :=
  place_costN aenv b (MapExpr.shift o) c h n env

/-! ## §4. The CORRECTNESS half — through the canonical `toBaseCom` rail

### The three side conditions, and why each is REAL rather than proof plumbing

`place` pushes the map to the LEAVES; `embed` evaluates its offset ONCE at the node.  Three things
can make those disagree, and all three are exhibited by a real program shape:

  1. **Loop capture.**  `embed (var "j") (forRange "j" …)` evaluates `j` OUTSIDE the loop; the
     placed form evaluates it INSIDE, where `j` is the loop index.  `EmbedsCaptureFree` forbids it.
  2. **The map binder.**  `MapExpr.apply` is `GExpr.subst` at `#i`, so an offset mentioning `#i`
     would be captured by the map itself.  `#i` is unforgeable from surface text, which makes this
     condition free in practice and no less necessary in the statement.
  3. ⚠ **THE CONTROLLED-PHASE ARM.**  `toBaseCom` special-cases `ctrl q (Rz t k)` and emits the
     ABC-decomposed `CRz` directly; every other `ctrl` body goes through `Com.control?`.  `place`
     CONSUMES `embed`, so `ctrl q (embed o (Rz t k))` selects the GENERAL arm before placement and
     the SPECIAL arm after — two different `BaseCom` terms.  `CtrlArmStable` forbids exactly that
     shape and nothing else; in particular it ADMITS the frozen Shor stage 2,
     `ctrl j (embed m (call "modMulMCP" …))`, whose placed head is a `call`, not an `Rz`. -/

-- ⚠⚠ DE-DUPLICATED 2026-08-17.  This was one of TWO character-identical copies, and `Circ.costN?`
-- could see neither.  The canonical definition is `Circ.loopBinders` (`GateLang.lean` §8b) and
-- every use below now names it directly — an `abbrev` shim was tried first and REGRESSED four
-- proofs, because `simp [Circ.loopBinders]` no longer unfolds through it.

/-- Condition (1)+(2): every `embed` offset in the term is capture-free for its own body. -/
def EmbedsCaptureFree : Circ → Prop
  | .embed o b => idxVar ∉ o.freeVars []
                  ∧ (∀ v ∈ Circ.loopBinders b, v ∉ o.freeVars [])
                  ∧ EmbedsCaptureFree b
  | .cif _ b | .ctrl _ b | .inv b => EmbedsCaptureFree b
  | .ite _ a b | .seq a b => EmbedsCaptureFree a ∧ EmbedsCaptureFree b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => EmbedsCaptureFree b
  | _ => True

/-- Is this node syntactically an `Rz`?  (`toBaseCom`'s special controlled-phase arm fires on
    exactly this test applied to a `ctrl` BODY.) -/
def headIsRz : Circ → Bool
  | .Rz _ _ => true
  | _       => false

/-- Will the node become an `Rz` AFTER placement?  `Circ.place` preserves every head except
    `embed`, which it consumes — so this differs from `headIsRz` only on an `embed` chain. -/
def placedHeadIsRz : Circ → Bool
  | .Rz _ _    => true
  | .embed _ b => placedHeadIsRz b
  | _          => false

/-- Condition (3): no `ctrl` body crosses `toBaseCom`'s controlled-phase arm boundary. -/
def CtrlArmStable : Circ → Prop
  | .ctrl _ b => placedHeadIsRz b = headIsRz b ∧ CtrlArmStable b
  | .cif _ b | .embed _ b | .inv b => CtrlArmStable b
  | .ite _ a b | .seq a b => CtrlArmStable a ∧ CtrlArmStable b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => CtrlArmStable b
  | _ => True

/-! ### Small structural facts -/

theorem headIsRz_eq {b : Circ} (h : headIsRz b = true) : ∃ t k, b = Circ.Rz t k := by
  cases b <;> first | exact ⟨_, _, rfl⟩ | simp [headIsRz] at h

theorem headIsRz_ne {b : Circ} (h : headIsRz b = false) : ∀ t k, b ≠ Circ.Rz t k := by
  intro t k hc; subst hc; simp [headIsRz] at h

/-- `place` does not manufacture an `Rz` head unless `placedHeadIsRz` says so. -/
theorem place_not_Rz : ∀ (b : Circ) (m : MapExpr) (c : Circ), Circ.place m b = some c →
    placedHeadIsRz b = false → headIsRz c = false := by
  intro b
  induction b with
  | embed o b ih =>
      intro m c h hp
      cases hm : m.comp (MapExpr.shift o) with
      | none => rw [Circ.place, hm] at h; exact absurd h (by simp)
      | some m' => rw [Circ.place, hm] at h; exact ih m' c h hp
  | Rz q k => intro m c h hp; simp [placedHeadIsRz] at hp
  | skip => intro m c h _; have h2 := Option.some.inj h; subst h2; rfl
  | X q =>
      intro m c h _
      cases hq : m.apply q <;> rw [Circ.place, hq] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | H q =>
      intro m c h _
      cases hq : m.apply q <;> rw [Circ.place, hq] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | CX a b =>
      intro m c h _
      cases ha : m.apply a <;> cases hb : m.apply b <;> rw [Circ.place, ha, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | CCX a b c0 =>
      intro m c h _
      cases ha : m.apply a <;> cases hb : m.apply b <;> cases hc : m.apply c0 <;>
        rw [Circ.place, ha, hb, hc] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | measure q c0 =>
      intro m c h _
      cases hq : m.apply q <;> cases hc : m.apply c0 <;> rw [Circ.place, hq, hc] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | prim nm as => intro m c h _; rw [Circ.place] at h; exact absurd h (by simp)
  | call nm as p =>
      intro m c h _
      cases hp : m.comp p <;> rw [Circ.place, hp] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | inv b ih =>
      intro m c h _
      cases hb : Circ.place m b <;> rw [Circ.place, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | cif c0 b ih =>
      intro m c h _
      cases hc : m.apply c0 <;> cases hb : Circ.place m b <;> rw [Circ.place, hc, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | ctrl c0 b ih =>
      intro m c h _
      cases hc : m.apply c0 <;> cases hb : Circ.place m b <;> rw [Circ.place, hc, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | ite p a b iha ihb =>
      intro m c h _
      cases ha : Circ.place m a <;> cases hb : Circ.place m b <;> rw [Circ.place, ha, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | seq a b iha ihb =>
      intro m c h _
      cases ha : Circ.place m a <;> cases hb : Circ.place m b <;> rw [Circ.place, ha, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | forRange v lo hi b ih =>
      intro m c h _
      cases hb : Circ.place m b <;> rw [Circ.place, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | forRangeH v lo hi b ih =>
      intro m c h _
      cases hb : Circ.place m b <;> rw [Circ.place, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))
  | forRangeDown v hi b ih =>
      intro m c h _
      cases hb : Circ.place m b <;> rw [Circ.place, hb] at h <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq] at h <;>
        (first | (exact absurd h (by simp)) | (subst h; rfl))

/-- **`toBaseCom`'s GENERAL `ctrl` arm, as a usable equation.**  The special controlled-phase arm
    precedes it, so this is the only shape in which the general arm can be `rw`-ed. -/
theorem toBaseCom_ctrl_general (aenv : ArrEnv) (dim : Nat) (q : GExpr) (b : Circ)
    (hb : ∀ t k, b ≠ Circ.Rz t k) (env : VarEnv) (off : Nat) :
    (Circ.ctrl q b).toBaseCom aenv dim env off
      = match b.toBaseCom aenv dim env off with
        | some bc => Com.control? (off + q.eval env aenv) bc
        | none    => none := by
  cases b <;> first | (exact absurd rfl (hb _ _)) | rfl

/-- Reading a translation off a single successful `apply`. -/
theorem translate_eval {aenv : ArrEnv} {m : MapExpr} {d : VarEnv → Nat}
    (h : MapTranslatesBy aenv m d) {q q' : GExpr} (hq : m.apply q = some q') (env : VarEnv) :
    q'.eval env aenv = d env + q.eval env aenv := by
  have hh := h q env
  rw [hq] at hh
  simp only [Option.map_some, Option.some.injEq] at hh
  exact hh

/-! ### ★★★ THE THEOREM -/

/-! ## WIRE RENAMING — the operation `BaseCom` was missing, and why the transport needed it

⚠⚠ `place_toBaseCom` below is stated for `MapTranslatesBy` — a map that is a TRANSLATION by
`d : VarEnv → Nat` — and `translates_gen` PROVES a `table` map can never satisfy it (it refuses a
non-closed wire at `q := var "z"`).  So the placement transport covers `shift` and nothing else,
which is exactly the gap `Exercise/Spec/Placement.lean` records: for a `pair`/`table`/permutation
map there is no `toBaseCom` theorem, and those are the maps the placement field was introduced for.

The obstruction was never the induction; it was that the CONCLUSION had no shape.  For a
translation you can say "lowers at a shifted offset"; for a permutation you cannot, because
`BaseCom` had no wire-renaming operation to state the answer with.  It has one now. -/

namespace FormalRV.Framework

/-- Rename every wire of a unitary circuit.  `UCom` carries its wires as bare `Nat`s, so this is a
    congruence and nothing more. -/
def UCom.renameWires {U : Nat → Type} {dim : Nat} (f : Nat → Nat) : UCom U dim → UCom U dim
  | .seq a b      => .seq (UCom.renameWires f a) (UCom.renameWires f b)
  | .app1 u n     => .app1 u (f n)
  | .app2 u m n   => .app2 u (f m) (f n)
  | .app3 u m n p => .app3 u (f m) (f n) (f p)

/-- Rename every wire of a program, INCLUDING the measured wire of a `meas` node.
    ⚠ The `meas` wire is not decoration: `Com.meas c` re-measures wire `c`, so a rename that
    skipped it would silently condition feed-forward on the wrong wire — the same defect class
    `Circ.classicalOK` exists to exclude. -/
def Com.renameWires {U : Nat → Type} {dim : Nat} (f : Nat → Nat) : Com U dim → Com U dim
  | .cskip      => .cskip
  | .useq a b   => .useq (Com.renameWires f a) (Com.renameWires f b)
  | .embedU u   => .embedU (UCom.renameWires f u)
  | .meas c t e => .meas (f c) (Com.renameWires f t) (Com.renameWires f e)

theorem UCom.renameWires_id {U : Nat → Type} {dim : Nat} :
    ∀ (u : UCom U dim), UCom.renameWires (fun w => w) u = u := by
  intro u
  induction u with
  | seq a b iha ihb => simp only [UCom.renameWires, iha, ihb]
  | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ => rfl

theorem UCom.renameWires_comp {U : Nat → Type} {dim : Nat} (f g : Nat → Nat) :
    ∀ (u : UCom U dim),
      UCom.renameWires f (UCom.renameWires g u) = UCom.renameWires (fun w => f (g w)) u := by
  intro u
  induction u with
  | seq a b iha ihb => simp only [UCom.renameWires, iha, ihb]
  | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ => rfl

/-- ★ Renaming by the identity is the identity — the sanity check that the traversal visits every
    wire position and invents none. -/
theorem Com.renameWires_id {U : Nat → Type} {dim : Nat} :
    ∀ (c : Com U dim), Com.renameWires (fun w => w) c = c := by
  intro c
  induction c with
  | cskip => rfl
  | useq a b iha ihb => simp only [Com.renameWires, iha, ihb]
  | embedU u => simp only [Com.renameWires, UCom.renameWires_id]
  | meas c t e iht ihe => simp only [Com.renameWires, iht, ihe]

/-- ★ Renaming composes — what makes a NESTED placement collapse to one rename. -/
theorem Com.renameWires_comp {U : Nat → Type} {dim : Nat} (f g : Nat → Nat) :
    ∀ (c : Com U dim),
      Com.renameWires f (Com.renameWires g c) = Com.renameWires (fun w => f (g w)) c := by
  intro c
  induction c with
  | cskip => rfl
  | useq a b iha ihb => simp only [Com.renameWires, iha, ihb]
  | embedU u => simp only [Com.renameWires, UCom.renameWires_comp]
  | meas c t e iht ihe => simp only [Com.renameWires, iht, ihe]

end FormalRV.Framework

/-- **THE GENERAL PLACEMENT CLASS** — `m` realises the wire function `f`.  `MapTranslatesBy aenv m d`
    is the special case `f = (d env + ·)`, and unlike it this class is INHABITED BY A `table`. -/
def MapMapsBy (aenv : ArrEnv) (m : MapExpr) (f : VarEnv → Nat → Nat) : Prop :=
  ∀ (q : GExpr) (env : VarEnv),
    (m.apply q).map (fun e => e.eval env aenv) = some (f env (q.eval env aenv))

/-- ★ A TRANSLATION IS A WIRE FUNCTION — so the general class subsumes the shipped one and nothing
    proved against `MapTranslatesBy` is lost when a theorem moves to `MapMapsBy`. -/
theorem translatesBy_mapsBy {aenv : ArrEnv} {m : MapExpr} {d : VarEnv → Nat}
    (h : MapTranslatesBy aenv m d) : MapMapsBy aenv m (fun env w => d env + w) := h

/-- ★★★ **A PLACED CIRCUIT LOWERS TO THE ORIGINAL AT THE ACCUMULATED OFFSET.**

    Stated for an arbitrary TRANSLATION rather than for `shift o`, because `place`'s own `embed`
    arm composes maps and `shift o ∘ shift o'` is not syntactically a `shift`.  That generality is
    what lets a NESTED `embed` be migrated in the same pass as the outer one. -/
theorem place_toBaseCom (aenv : ArrEnv) (dim : Nat) :
    ∀ (b : Circ) (m : MapExpr) (d : VarEnv → Nat) (c : Circ),
      MapTranslatesBy aenv m d →
      EmbedsCaptureFree b →
      CtrlArmStable b →
      (∀ v ∈ Circ.loopBinders b, ∀ (k : Nat) (env : VarEnv), d ((v, k) :: env) = d env) →
      Circ.place m b = some c →
      ∀ (env : VarEnv) (off : Nat),
        c.toBaseCom aenv dim env off = b.toBaseCom aenv dim env (off + d env) := by
  intro b
  induction b with
  | skip =>
      intro m d c _ _ _ _ h env off
      have h2 := Option.some.inj h; subst h2; rfl
  | X q =>
      intro m d c hm _ _ _ h env off
      cases hq : m.apply q with
      | none => rw [Circ.place, hq] at h; exact absurd h (by simp)
      | some q' =>
          rw [Circ.place, hq] at h
          simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp only [Circ.toBaseCom, translate_eval hm hq env, Nat.add_assoc]
  | H q =>
      intro m d c hm _ _ _ h env off
      cases hq : m.apply q with
      | none => rw [Circ.place, hq] at h; exact absurd h (by simp)
      | some q' =>
          rw [Circ.place, hq] at h
          simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp only [Circ.toBaseCom, translate_eval hm hq env, Nat.add_assoc]
  | Rz q k =>
      intro m d c hm _ _ _ h env off
      cases hq : m.apply q with
      | none => rw [Circ.place, hq] at h; exact absurd h (by simp)
      | some q' =>
          rw [Circ.place, hq] at h
          simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp only [Circ.toBaseCom, translate_eval hm hq env, Nat.add_assoc]
  | CX a b =>
      intro m d c hm _ _ _ h env off
      cases ha : m.apply a with
      | none => rw [Circ.place, ha] at h; exact absurd h (by simp)
      | some a' =>
        cases hb : m.apply b with
        | none => rw [Circ.place, ha, hb] at h; exact absurd h (by simp)
        | some b' =>
            rw [Circ.place, ha, hb] at h
            simp only [Option.some.injEq] at h; subst h
            simp only [Circ.toBaseCom, translate_eval hm ha env, translate_eval hm hb env,
              Nat.add_assoc]
  | CCX a b c0 =>
      intro m d c hm _ _ _ h env off
      cases ha : m.apply a with
      | none => rw [Circ.place, ha] at h; exact absurd h (by simp)
      | some a' =>
        cases hb : m.apply b with
        | none => rw [Circ.place, ha, hb] at h; exact absurd h (by simp)
        | some b' =>
          cases hc : m.apply c0 with
          | none => rw [Circ.place, ha, hb, hc] at h; exact absurd h (by simp)
          | some c0' =>
              rw [Circ.place, ha, hb, hc] at h
              simp only [Option.some.injEq] at h; subst h
              simp only [Circ.toBaseCom, translate_eval hm ha env, translate_eval hm hb env,
                translate_eval hm hc env, Nat.add_assoc]
  | measure q c0 =>
      intro m d c hm _ _ _ h env off
      cases hq : m.apply q with
      | none => rw [Circ.place, hq] at h; exact absurd h (by simp)
      | some q' =>
        cases hc : m.apply c0 with
        | none => rw [Circ.place, hq, hc] at h; exact absurd h (by simp)
        | some c0' =>
            rw [Circ.place, hq, hc] at h
            simp only [Option.some.injEq] at h; subst h
            simp only [Circ.toBaseCom, translate_eval hm hq env, Nat.add_assoc]
  | prim nm as =>
      intro m d c _ _ _ _ h env off
      rw [Circ.place] at h; exact absurd h (by simp)
  | call nm as p =>
      intro m d c _ _ _ _ h env off
      cases hp : m.comp p with
      | none => rw [Circ.place, hp] at h; exact absurd h (by simp)
      | some p' =>
          rw [Circ.place, hp] at h
          simp only [Option.map_some, Option.some.injEq] at h; subst h
          rfl
  | inv b ih =>
      intro m d c _ _ _ _ h env off
      cases hb : Circ.place m b with
      | none => rw [Circ.place, hb] at h; exact absurd h (by simp)
      | some b' =>
          rw [Circ.place, hb] at h
          simp only [Option.map_some, Option.some.injEq] at h; subst h
          rfl
  | cif c0 b ih =>
      intro m d c hm hcf hst hd h env off
      cases hc : m.apply c0 with
      | none => rw [Circ.place, hc] at h; exact absurd h (by simp)
      | some c0' =>
        cases hb : Circ.place m b with
        | none => rw [Circ.place, hc, hb] at h; exact absurd h (by simp)
        | some b' =>
            rw [Circ.place, hc, hb] at h
            simp only [Option.some.injEq] at h; subst h
            simp only [Circ.toBaseCom, ih m d b' hm hcf hst hd hb env off,
              translate_eval hm hc env, Nat.add_assoc]
  | ctrl c0 b ih =>
      intro m d c hm hcf hst hd h env off
      cases hc : m.apply c0 with
      | none => rw [Circ.place, hc] at h; exact absurd h (by simp)
      | some c0' =>
        cases hb : Circ.place m b with
        | none => rw [Circ.place, hc, hb] at h; exact absurd h (by simp)
        | some b' =>
            rw [Circ.place, hc, hb] at h
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨harm, hst'⟩ := hst
            by_cases hrz : headIsRz b = true
            · -- SPECIAL ARM on both sides: the body is an `Rz`, and placement keeps it one.
              obtain ⟨t, k, rfl⟩ := headIsRz_eq hrz
              cases ht : m.apply t with
              | none => rw [Circ.place, ht] at hb; exact absurd hb (by simp)
              | some t' =>
                  rw [Circ.place, ht] at hb
                  simp only [Option.map_some, Option.some.injEq] at hb; subst hb
                  simp only [Circ.toBaseCom, translate_eval hm hc env, translate_eval hm ht env,
                    Nat.add_assoc]
            · -- GENERAL ARM on both sides.
              have hbf : headIsRz b = false := by
                cases hh : headIsRz b with
                | false => rfl
                | true  => exact absurd hh hrz
              have hpf : placedHeadIsRz b = false := by rw [harm, hbf]
              rw [toBaseCom_ctrl_general aenv dim c0' b'
                    (headIsRz_ne (place_not_Rz b m b' hb hpf)) env off,
                  toBaseCom_ctrl_general aenv dim c0 b (headIsRz_ne hbf) env (off + d env),
                  ih m d b' hm hcf hst' hd hb env off, translate_eval hm hc env, Nat.add_assoc]
  | embed o b ih =>
      intro m d c hm hcf hst hd h env off
      obtain ⟨hidx, hbind, hcf'⟩ := hcf
      cases hmc : m.comp (MapExpr.shift o) with
      | none => rw [Circ.place, hmc] at h; exact absurd h (by simp)
      | some m' =>
          rw [Circ.place, hmc] at h
          obtain ⟨m'', hc2, ht2⟩ := comp_shift_translates hm o hidx
          rw [hmc] at hc2
          have hm'' : m'' = m' := (Option.some.inj hc2).symm
          subst hm''
          have hd' : ∀ v ∈ Circ.loopBinders b, ∀ (k : Nat) (env : VarEnv),
              (fun env => d env + o.eval env aenv) ((v, k) :: env)
                = (fun env => d env + o.eval env aenv) env := by
            intro v hv k env0
            simp only []
            rw [hd v hv k env0, eval_cons_notFree o v k env0 aenv (hbind v hv)]
          have := ih m'' (fun env => d env + o.eval env aenv) c ht2 hcf' hst hd' h env off
          rw [this]
          show _ = Circ.toBaseCom aenv dim b env (off + d env + o.eval env aenv)
          rw [Nat.add_assoc]
  | ite p a b iha ihb =>
      intro m d c hm hcf hst hd h env off
      obtain ⟨hcfa, hcfb⟩ := hcf
      obtain ⟨hsta, hstb⟩ := hst
      have hda : ∀ v ∈ Circ.loopBinders a, ∀ (k : Nat) (env : VarEnv), d ((v, k) :: env) = d env :=
        fun v hv => hd v (by simp only [Circ.loopBinders]; exact List.mem_append_left _ hv)
      have hdb : ∀ v ∈ Circ.loopBinders b, ∀ (k : Nat) (env : VarEnv), d ((v, k) :: env) = d env :=
        fun v hv => hd v (by simp only [Circ.loopBinders]; exact List.mem_append_right _ hv)
      cases ha : Circ.place m a with
      | none => rw [Circ.place, ha] at h; exact absurd h (by simp)
      | some a' =>
        cases hb : Circ.place m b with
        | none => rw [Circ.place, ha, hb] at h; exact absurd h (by simp)
        | some b' =>
            rw [Circ.place, ha, hb] at h
            simp only [Option.some.injEq] at h; subst h
            simp only [Circ.toBaseCom, iha m d a' hm hcfa hsta hda ha env off,
              ihb m d b' hm hcfb hstb hdb hb env off]
  | seq a b iha ihb =>
      intro m d c hm hcf hst hd h env off
      obtain ⟨hcfa, hcfb⟩ := hcf
      obtain ⟨hsta, hstb⟩ := hst
      have hda : ∀ v ∈ Circ.loopBinders a, ∀ (k : Nat) (env : VarEnv), d ((v, k) :: env) = d env :=
        fun v hv => hd v (by simp only [Circ.loopBinders]; exact List.mem_append_left _ hv)
      have hdb : ∀ v ∈ Circ.loopBinders b, ∀ (k : Nat) (env : VarEnv), d ((v, k) :: env) = d env :=
        fun v hv => hd v (by simp only [Circ.loopBinders]; exact List.mem_append_right _ hv)
      cases ha : Circ.place m a with
      | none => rw [Circ.place, ha] at h; exact absurd h (by simp)
      | some a' =>
        cases hb : Circ.place m b with
        | none => rw [Circ.place, ha, hb] at h; exact absurd h (by simp)
        | some b' =>
            rw [Circ.place, ha, hb] at h
            simp only [Option.some.injEq] at h; subst h
            simp only [Circ.toBaseCom, iha m d a' hm hcfa hsta hda ha env off,
              ihb m d b' hm hcfb hstb hdb hb env off]
  | forRange v lo hi b ih =>
      intro m d c hm hcf hst hd h env off
      have hdb : ∀ w ∈ Circ.loopBinders b, ∀ (k : Nat) (env : VarEnv), d ((w, k) :: env) = d env :=
        fun w hw => hd w (by simp only [Circ.loopBinders]; exact List.mem_cons_of_mem _ hw)
      cases hb : Circ.place m b with
      | none => rw [Circ.place, hb] at h; exact absurd h (by simp)
      | some b' =>
          rw [Circ.place, hb] at h
          simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp only [Circ.toBaseCom]
          refine foldl_congr_fn _ _ ?_ _ _
          intro acc k
          rw [ih m d b' hm hcf hst hdb hb ((v, lo.eval env aenv + k) :: env) off,
              hd v (by simp only [Circ.loopBinders]; exact List.mem_cons_self) _ env]
  | forRangeH v lo hi b ih =>
      intro m d c hm hcf hst hd h env off
      have hdb : ∀ w ∈ Circ.loopBinders b, ∀ (k : Nat) (env : VarEnv), d ((w, k) :: env) = d env :=
        fun w hw => hd w (by simp only [Circ.loopBinders]; exact List.mem_cons_of_mem _ hw)
      cases hb : Circ.place m b with
      | none => rw [Circ.place, hb] at h; exact absurd h (by simp)
      | some b' =>
          rw [Circ.place, hb] at h
          simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp only [Circ.toBaseCom]
          refine foldr_congr_fn _ _ ?_ _ _
          intro k acc
          rw [ih m d b' hm hcf hst hdb hb ((v, lo.eval env aenv + k) :: env) off,
              hd v (by simp only [Circ.loopBinders]; exact List.mem_cons_self) _ env]
  | forRangeDown v hi b ih =>
      intro m d c hm hcf hst hd h env off
      have hdb : ∀ w ∈ Circ.loopBinders b, ∀ (k : Nat) (env : VarEnv), d ((w, k) :: env) = d env :=
        fun w hw => hd w (by simp only [Circ.loopBinders]; exact List.mem_cons_of_mem _ hw)
      cases hb : Circ.place m b with
      | none => rw [Circ.place, hb] at h; exact absurd h (by simp)
      | some b' =>
          rw [Circ.place, hb] at h
          simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp only [Circ.toBaseCom]
          refine foldl_congr_fn _ _ ?_ _ _
          intro acc k
          rw [ih m d b' hm hcf hst hdb hb ((v, k) :: env) off,
              hd v (by simp only [Circ.loopBinders]; exact List.mem_cons_self) _ env]

/-- ★★★ **`embed` IS A WIRE MAP — the migration theorem, at the shift map.**

    `embed o b` and `b` placed under `shift(o)` lower to THE SAME `BaseCom`, in every environment
    and at every accumulated offset.  Both `Option`s, so a `none` on one side forces a `none` on
    the other: this is not "they agree where both are defined". -/
theorem embed_is_a_wire_map (aenv : ArrEnv) (dim : Nat) (o : GExpr) (b c : Circ)
    (hidx : idxVar ∉ o.freeVars [])
    (hbind : ∀ v ∈ Circ.loopBinders b, v ∉ o.freeVars [])
    (hcf : EmbedsCaptureFree b) (hst : CtrlArmStable b)
    (h : Circ.place (MapExpr.shift o) b = some c) (env : VarEnv) (off : Nat) :
    c.toBaseCom aenv dim env off = (Circ.embed o b).toBaseCom aenv dim env off := by
  have hd : ∀ v ∈ Circ.loopBinders b, ∀ (k : Nat) (env : VarEnv),
      (fun env => o.eval env aenv) ((v, k) :: env) = (fun env => o.eval env aenv) env := by
    intro v hv k env0
    exact eval_cons_notFree o v k env0 aenv (hbind v hv)
  have := place_toBaseCom aenv dim b (MapExpr.shift o) (fun env => o.eval env aenv) c
    (shift_translates aenv o hidx) hcf hst hd h env off
  rw [this]
  rfl


/-! ## §5. ANTI-VACUITY AND THE NEGATIVE CONTROLS

§4 is an `Option`-valued equation, so it would be satisfied by a placement that never succeeds or a
lowering that is always `none`.  It would also be satisfied "for the wrong reason" if the placement
happened to be the identity.  This section pins all three, on ONE concrete program, and then shows
the same program refuting the migration on the two NON-canonical rails. -/

/-- Reads classical slot 0 — written by an EARLIER measurement, not by this body — and flips local
    wire 1.  The one shape on which `embed` and a wire map genuinely differ. -/
def rdBody : Circ := Circ.cif (GExpr.lit 0) (Circ.X (GExpr.lit 1))

/-- `slot 0 := wire 3`, run BEFORE the embedded body, so slot 0 already carries a value. -/
def preM : Circ := Circ.measure (GExpr.lit 3) (GExpr.lit 0)

/-- The placed body, written out.  ⚠ NOT the identity: both the wire AND the classical slot moved. -/
def plcRdBody : Circ :=
  Circ.cif (GExpr.add (GExpr.lit 5) (GExpr.lit 0)) (Circ.X (GExpr.add (GExpr.lit 5) (GExpr.lit 1)))

def embRd : Circ := Circ.seq preM (Circ.embed (GExpr.lit 5) rdBody)
def plcRd : Circ := Circ.seq preM plcRdBody

/-- ANTI-VACUITY 1 — the placement SUCCEEDS, and this is the term it produces. -/
theorem place_rdBody : Circ.place (MapExpr.shift (GExpr.lit 5)) rdBody = some plcRdBody := rfl

/-- ANTI-VACUITY 2 — the placement is NOT the identity: it moved the classical slot as well as the
    wire, which is precisely the step the `runAt` rail refuses (below). -/
theorem place_rdBody_moves_the_slot : plcRdBody ≠ rdBody := by
  intro h
  have h1 : Circ.cif (GExpr.add (GExpr.lit 5) (GExpr.lit 0))
              (Circ.X (GExpr.add (GExpr.lit 5) (GExpr.lit 1)))
            = Circ.cif (GExpr.lit 0) (Circ.X (GExpr.lit 1)) := h
  injection h1 with hc _
  exact GExpr.noConfusion hc

/-- ANTI-VACUITY 3 — the lowering is DEFINED on both sides, so §4's equation is not `none = none`. -/
theorem embRd_lowers : ∃ x, embRd.toBaseCom [] 8 [] 0 = some x := ⟨_, rfl⟩

theorem plcRd_lowers : ∃ x, plcRd.toBaseCom [] 8 [] 0 = some x := ⟨_, rfl⟩

/-- ★ **THE CANONICAL RAIL ACCEPTS THE MIGRATION**, on the nose, at this instance. -/
theorem canonical_rail_accepts :
    plcRd.toBaseCom [] 8 [] 0 = embRd.toBaseCom [] 8 [] 0 := rfl

/-- …and it is §4's theorem that says so, not a coincidence of this instance: every side condition
    discharges. -/
theorem migration_theorem_applies :
    plcRdBody.toBaseCom [] 8 [] 0 = (Circ.embed (GExpr.lit 5) rdBody).toBaseCom [] 8 [] 0 :=
  embed_is_a_wire_map [] 8 (GExpr.lit 5) rdBody plcRdBody
    (by simp [GExpr.freeVars]) (by intro v hv; simp [rdBody, Circ.loopBinders] at hv)
    (by trivial) (by trivial) place_rdBody [] 0

/-! ### ANTI-VACUITY 4 — the LOOP case, which is the only one that is not `rfl`-shaped

Every leaf case of §4 is a definitional unfolding; the three loop cases go through
`foldl_congr_fn` / `foldr_congr_fn` and are the only place a real induction happens.  So the
migration is exercised there too, and on a body whose wire MOVES while the loop BOUND does not —
the slot/parameter distinction `Circ.place` exists to respect. -/

def loopBody : Circ := Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 3) (Circ.X (GExpr.var "i"))

/-- The bound `3` is untouched; only the wire is mapped. -/
theorem place_loopBody :
    Circ.place (MapExpr.shift (GExpr.lit 5)) loopBody
      = some (Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 3)
                (Circ.X (GExpr.add (GExpr.lit 5) (GExpr.var "i")))) := rfl

theorem loopBody_lowers :
    ∃ x, (Circ.embed (GExpr.lit 5) loopBody).toBaseCom [] 16 [] 0 = some x := ⟨_, rfl⟩

theorem loop_migration_holds :
    (Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 3)
        (Circ.X (GExpr.add (GExpr.lit 5) (GExpr.var "i")))).toBaseCom [] 16 [] 0
      = (Circ.embed (GExpr.lit 5) loopBody).toBaseCom [] 16 [] 0 :=
  embed_is_a_wire_map [] 16 (GExpr.lit 5) loopBody _
    (by simp [GExpr.freeVars]) (by intro v _; simp [GExpr.freeVars])
    (by trivial) (by trivial) place_loopBody [] 0

/-! ### ⚠ THE TWO RAILS THAT REFUTE IT -/

/-- ⚠⚠ **`runAt` REFUTES THE MIGRATION — IN A QUBIT, NOT A SLOT NUMBER.**

    `runAt`'s `embed` arm shifts the QUBIT index and leaves the CLASSICAL index alone
    (`GateLang.lean`, `.measure q c` writes `c.eval` and `.cif c` reads `c.eval`, both offset-free,
    while the qubit side uses `off + q.eval`).  `Circ.place` maps both.  So on `runAt` the embedded
    body reads slot 0 — which `preM` filled — and the placed body reads slot 5, which is empty.
    Wire 6 is flipped on one side and not the other.

    ⇒ **The migration must NOT be applied to any result proved on the `runAt` rail.**  The recorded
    finding `embed-slot-convention-splits-three-rails` records the disagreement as a transfer
    barrier between rails; this strengthens it to a barrier for the `embed` DELETION itself. -/
theorem runAt_rail_refutes_the_migration :
    Circ.runOn [] [] 8 8 embRd ≠ Circ.runOn [] [] 8 8 plcRd := by
  intro h
  have hl : Circ.runOn [] [] 8 8 embRd
      = [false, false, false, true, false, false, true, false] := rfl
  have hr : Circ.runOn [] [] 8 8 plcRd
      = [false, false, false, true, false, false, false, false] := rfl
  rw [hl, hr] at h
  simp at h

/-- ⚠ **`denote` REFUTES IT TOO**, and for the same reason: its `embed` arm slides the QUBIT window
    by `o` and passes the classical component `s.2` through untouched. -/
theorem denote_rail_refutes_the_migration :
    (Circ.denote [] [] embRd (fun j => j == 3, fun _ => false)).1 6
      ≠ (Circ.denote [] [] plcRd (fun j => j == 3, fun _ => false)).1 6 := by
  intro h
  have hl : (Circ.denote [] [] embRd (fun j => j == 3, fun _ => false)).1 6 = true := rfl
  have hr : (Circ.denote [] [] plcRd (fun j => j == 3, fun _ => false)).1 6 = false := rfl
  rw [hl, hr] at h
  exact Bool.noConfusion h

/-- ⚠ CONTROL FOR THE CONTROL: with a body that reads NO classical slot, `runAt` agrees.  So the
    refutation above is attributable to the classical-slot convention and to nothing else. -/
theorem runAt_rail_agrees_without_a_classical_read :
    Circ.runOn [] [] 8 8 (Circ.embed (GExpr.lit 5) (Circ.X (GExpr.lit 1)))
      = Circ.runOn [] [] 8 8
          ((Circ.place (MapExpr.shift (GExpr.lit 5)) (Circ.X (GExpr.lit 1))).getD Circ.skip) := rfl

/-! ### ⚠ THE CONTROLLED-PHASE ARM — the one syntactic shape §4 must refuse -/

/-- ⚠ `ctrl q (embed o (Rz t k))` is REJECTED by `CtrlArmStable`.  This is not conservatism: the
    unplaced body is an `embed`, so `toBaseCom` takes the GENERAL `ctrl` arm and emits
    `Com.control? …`; the placed body is an `Rz`, so it takes the hand-written ABC-decomposed
    controlled-phase arm.  Two different `BaseCom` terms for one program. -/
theorem ctrlArm_rejects_embed_over_Rz :
    ¬ CtrlArmStable (Circ.ctrl (GExpr.lit 0)
        (Circ.embed (GExpr.lit 5) (Circ.Rz (GExpr.lit 1) (GExpr.lit 3)))) := by
  intro h
  have h1 : placedHeadIsRz (Circ.embed (GExpr.lit 5) (Circ.Rz (GExpr.lit 1) (GExpr.lit 3)))
          = headIsRz (Circ.embed (GExpr.lit 5) (Circ.Rz (GExpr.lit 1) (GExpr.lit 3))) := h.1
  exact Bool.noConfusion h1

/-- ★ …and the shape the whole refactor exists for — the FROZEN Shor stage 2,
    `ctrl j (embed m (call "modMulMCP" …))` — is ADMITTED.  The placed head is a `call`, not an
    `Rz`, so both sides take the general arm.  ⚠ Its lowering is `none` (see §6): `toBaseCom`
    refuses an opaque call, so §4 covers stage 2's SHAPE but says nothing about its VALUE until the
    callee is inlined.  §3, the RESOURCE half, covers it unconditionally. -/
theorem ctrlArm_admits_frozen_stage_two :
    CtrlArmStable (Circ.ctrl (GExpr.var "j")
      (Circ.embed (GExpr.var "m")
        (Circ.call "modMulMCP" [GExpr.var "bits", GExpr.var "N"] MapExpr.idM))) :=
  ⟨rfl, trivial⟩

theorem embedsCaptureFree_frozen_stage_two :
    EmbedsCaptureFree (Circ.ctrl (GExpr.var "j")
      (Circ.embed (GExpr.var "m")
        (Circ.call "modMulMCP" [GExpr.var "bits", GExpr.var "N"] MapExpr.idM))) := by
  refine ⟨?_, ?_, trivial⟩
  · simp [GExpr.freeVars, idxVar]
  · intro v hv; simp [Circ.loopBinders] at hv

/-- ⚠ AND THE CAPTURE CONDITION IS LOAD-BEARING: `embed j (forRange j …)` is REJECTED.  Under
    `embed` the offset `j` is the OUTER `j`; under a placement it is the loop index. -/
theorem embedsCaptureFree_rejects_loop_capture :
    ¬ EmbedsCaptureFree (Circ.embed (GExpr.var "j")
        (Circ.forRange "j" (GExpr.lit 0) (GExpr.lit 4) (Circ.X (GExpr.var "j")))) := by
  intro h
  have h2 := h.2.1 "j" (by simp [Circ.loopBinders])
  exact h2 (by simp [GExpr.freeVars])

/-! ## §6. WHAT THIS LICENSES — the `embed` census, MEASURED

⚠ THE HEADLINE NUMBER IS NOT THE WORKLOAD, and I could not reproduce the figure 2199 by any
counting rule.  What I measured myself (tracked `.lean` files, `.lake/` excluded, 2026-08-14):

  | what                                        | count | note                                   |
  |---------------------------------------------|-------|----------------------------------------|
  | whole-word `embed` occurrences              |  1192 | `grep -ow embed`                       |
  | `embedU` occurrences                        |  2701 | the TARGET IR's `Com.embedU` — UNAFFECTED |
  | `Circ.embed` (qualified construction)       |   257 | across  59 files                       |
  | `\| … .embed …` pattern-arm lines            |   274 | across 100 files                       |
  | `pushEmbed` / `hasEmbed` / `embedOpaqueFree` | 132/12/17 | analyses built ONLY to reason about `embed` |
  | `embed` in `.md` / `.py` prose              |   114 | documentation                          |

Lines containing the substring `embed` at all: 4748.  Almost three quarters of every "embed" in
the tree is `Com.embedU`, a constructor of the target IR that this refactor does not touch.

### What §4 licenses outright

  (a) The **257 `Circ.embed` constructions**, replaced by `Circ.place (MapExpr.shift o) b` with the
      `Option` discharged at the definition site — WHEN the surrounding result lives on the
      `toBaseCom` rail and the three side conditions hold.  §5 shows all three are syntactic.
  (b) The **274 pattern-arm lines**, which disappear WITH the constructor and need no theorem: a
      traversal that no longer has an `embed` case is not an equivalence claim.
  (c) The **161 `pushEmbed`/`hasEmbed`/`embedOpaqueFree` mentions**, which exist only to REASON
      about `embed` and are deleted rather than migrated.

### The honest remainder, by class and by size

  1. ⚠ **33 of the 59 files that construct a `Circ.embed` also mention `runAt` or `denote`.**  §5
     REFUTES the equivalence on both of those rails, in a qubit and not merely in a slot number.
     Nothing in those files may be migrated on this theorem's authority; each result has to be
     re-derived on `toBaseCom` first, or shown to be classical-slot-free.  This is the largest
     residue and the dangerous one.
  2. ⚠ **`ctrl _ (embed _ … (Rz _ _))`.**  `CtrlArmStable` rejects it and §5 says why.  There are
     161 lines in which `ctrl` and `embed` co-occur; they need a targeted search, not an assumption
     that the shape is absent.
  3. **An `embed` over an OPAQUE `call`** — the frozen Shor stage 2.  §4 relates the two lowerings,
     but BOTH are `none`, because `toBaseCom` refuses a `call`.  So the semantic half is
     `none = none` there: real, checkable, and empty.  What carries content for stage 2 is §3, the
     RESOURCE half, which is unconditional and does cover it.
  4. **22 files mention both `Circ.embed` and `toBaseCom`** — the class §4 is actually about.
     **20 files mention `Circ.embed` and NEITHER a value rail nor `toBaseCom`**: pure syntax and
     resource, covered by §3 with no side condition at all.
  5. `Circ.pushEmbed` and `Exercise/Core/Programs2.wireShiftC` are hand-rolled special cases of
     `Circ.place`.  They should be DELETED and repointed, not migrated — migration theorem 2. -/


/-! ## §7. THE GATE — every theorem above, axiom-checked -/

#verify_clean FormalRV.Lang.EmbedMap.subst_notFree
#verify_clean FormalRV.Lang.EmbedMap.eval_cons_notFree
#verify_clean FormalRV.Lang.EmbedMap.subst_subst_single
#verify_clean FormalRV.Lang.EmbedMap.shift_translates
#verify_clean FormalRV.Lang.EmbedMap.translates_gen
#verify_clean FormalRV.Lang.EmbedMap.comp_shift_translates
#verify_clean FormalRV.Lang.EmbedMap.foldl_congr_fn
#verify_clean FormalRV.Lang.EmbedMap.foldr_congr_fn
#verify_clean FormalRV.Lang.EmbedMap.place_costN
#verify_clean FormalRV.Lang.EmbedMap.embed_place_cost
#verify_clean FormalRV.Lang.EmbedMap.headIsRz_eq
#verify_clean FormalRV.Lang.EmbedMap.headIsRz_ne
#verify_clean FormalRV.Lang.EmbedMap.place_not_Rz
#verify_clean FormalRV.Lang.EmbedMap.toBaseCom_ctrl_general
#verify_clean FormalRV.Lang.EmbedMap.translate_eval
#verify_clean FormalRV.Lang.EmbedMap.place_toBaseCom
#verify_clean FormalRV.Lang.EmbedMap.embed_is_a_wire_map
#verify_clean FormalRV.Lang.EmbedMap.place_rdBody
#verify_clean FormalRV.Lang.EmbedMap.place_rdBody_moves_the_slot
#verify_clean FormalRV.Lang.EmbedMap.embRd_lowers
#verify_clean FormalRV.Lang.EmbedMap.plcRd_lowers
#verify_clean FormalRV.Lang.EmbedMap.canonical_rail_accepts
#verify_clean FormalRV.Lang.EmbedMap.migration_theorem_applies
#verify_clean FormalRV.Lang.EmbedMap.place_loopBody
#verify_clean FormalRV.Lang.EmbedMap.loopBody_lowers
#verify_clean FormalRV.Lang.EmbedMap.loop_migration_holds
#verify_clean FormalRV.Lang.EmbedMap.runAt_rail_refutes_the_migration
#verify_clean FormalRV.Lang.EmbedMap.denote_rail_refutes_the_migration
#verify_clean FormalRV.Lang.EmbedMap.runAt_rail_agrees_without_a_classical_read
#verify_clean FormalRV.Lang.EmbedMap.ctrlArm_rejects_embed_over_Rz
#verify_clean FormalRV.Lang.EmbedMap.ctrlArm_admits_frozen_stage_two
#verify_clean FormalRV.Lang.EmbedMap.embedsCaptureFree_frozen_stage_two
#verify_clean FormalRV.Lang.EmbedMap.embedsCaptureFree_rejects_loop_capture

end FormalRV.Lang.EmbedMap
