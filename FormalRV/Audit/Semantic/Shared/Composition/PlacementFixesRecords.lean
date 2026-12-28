import FormalRV.QParam.GateLang
import FormalRV.QParamSpec.Parser
import FormalRV.Verifier.ProofGate

/-!
# A placement moves qubit wires and never record slots

This module enforces, at an arbitrary map, that `Circ.place` leaves record indices untouched: a
placed measurement keeps its record slot (`place_measure_fixes_record`,
`placed_measure_slot_is_unchanged`), a placed `when c[…]` keeps its slot (`place_cif_fixes_slot`,
`placed_cif_slot_is_unchanged`), while a `ctrl` index is a qubit wire and still moves
(`place_ctrl_still_maps_its_wire`). `shift7_fixes_the_slot` and `shift7_fixes_the_cif_slot` are a
concrete regression control at numerals. `place_preserves_recWrites` and `place_preserves_recReads`
state the invariant over every map and every circuit, and `the_invariant_is_not_vacuous` shows on
one term that the wires move while the slots do not. The rule itself is implemented in `GateLang`;
this module is its build-gated enforcement.

## Why record slots must not move

- A record slot is not a wire, just as the rotation index of the `Rz` arm is a parameter slot and
  not a wire; mapping it is the same corruption a slot-blind traversal produces.
- The record namespace is global. `Circ.toBaseCom`, `Circ.runAt` and `Circ.denote` all leave the
  record unshifted under an `embed` (see `EmbedIsAMap`); a placement that moved records would need a
  `RecordFree` side condition for `embed o b ≡ place (shift o) b`.
- A gadget's record base is a parameter supplied by the caller, so it arrives already in the
  caller's absolute frame; shifting it again double-counts. A measuring gadget placed under
  `@ shift(helpBase)` declares its record band as `cb + …`; moving its records would land them at
  `helpBase + cb + …`.

## The invariant

`recWrites` and `recReads` are the parser's own traversals (`QParamSpec/Parser.lean`), the ones
`checkFile` uses to enforce single-assignment slot numbering. The invariant is stated over them
rather than over a private copy, so it constrains the function the checker trusts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.PlacementFixesRecords

open FormalRV.QParam.GateLang

/-! ## §1  The two arms, at an arbitrary map. -/

/-- **A placed measurement keeps its record slot.**  Only the measured wire moves. -/
theorem place_measure_fixes_record (m : MapExpr) (q c : GExpr) :
    Circ.place m (.measure q c) = (m.apply q).map (fun q' => .measure q' c) := rfl

/-- **A placed `when c[…]` keeps its slot.**  Only the body is placed. -/
theorem place_cif_fixes_slot (m : MapExpr) (c : GExpr) (b : Circ) :
    Circ.place m (.cif c b) = (Circ.place m b).map (fun b' => .cif c b') := rfl

/-- …and a `ctrl` is not the same case: its index is a qubit wire, so it still moves. -/
theorem place_ctrl_still_maps_its_wire (m : MapExpr) (c : GExpr) (b : Circ) :
    Circ.place m (.ctrl c b)
      = match m.apply c, Circ.place m b with
        | some c', some b' => some (.ctrl c' b')
        | _,       _       => none := rfl

/-! ## §2  The record index is literally the one that was written.

Stated as an extraction rather than an equation on the whole node, so it cannot be satisfied by a
map that happens to be the identity at that point. -/

theorem placed_measure_slot_is_unchanged (m : MapExpr) (q c : GExpr) (r : Circ)
    (h : Circ.place m (.measure q c) = some r) :
    ∃ q', r = .measure q' c := by
  rw [place_measure_fixes_record] at h
  cases hq : m.apply q with
  | none => rw [hq] at h; exact absurd h (by simp)
  | some q' =>
      rw [hq] at h
      exact ⟨q', by simpa using h.symm⟩

theorem placed_cif_slot_is_unchanged (m : MapExpr) (c : GExpr) (b r : Circ)
    (h : Circ.place m (.cif c b) = some r) :
    ∃ b', r = .cif c b' := by
  rw [place_cif_fixes_slot] at h
  cases hb : Circ.place m b with
  | none => rw [hb] at h; exact absurd h (by simp)
  | some b' =>
      rw [hb] at h
      exact ⟨b', by simpa using h.symm⟩

/-! ## §3  The regression control, at numerals.

If the old arms ever come back, this goes red: under `shift 7` the measured wire moves from `2` to
`9` and the record slot stays at `3`.  The old code produced `c[10]`. -/

/-- the `@ shift(7)` map.  `MapExpr.apply` substitutes symbolically — it returns a `GExpr`, not a
numeral — so a control must not guess the arithmetic normal form; it must pin the slot. -/
def shift7 : MapExpr := .gen ((GExpr.lit 7).add (GExpr.var idxVar))

/-- **The slot survives a real shift.**  Whatever the wire becomes, the record index is still
the `GExpr.lit 3` that was written. -/
theorem shift7_fixes_the_slot :
    ∃ q', Circ.place shift7 (.measure (.lit 2) (.lit 3)) = some (.measure q' (.lit 3)) :=
  ⟨_, rfl⟩

/-- and the same for a `when c[…]`: the guard is untouched, only the body is placed. -/
theorem shift7_fixes_the_cif_slot :
    ∃ b', Circ.place shift7 (.cif (.lit 3) (.X (.lit 2))) = some (.cif (.lit 3) b') :=
  ⟨_, rfl⟩

/-! ## §4  The project-wide invariant — ∀ maps, ∀ circuits.

§1–§3 are about one node and one shift.  A defect that returns in a different arm — a new
constructor, a loop body, a placed `call` — would slip past all of them.  This section states the
rule once, over every map and every circuit in the language, so there is no arm left to hide in.

`recWrites` and `recReads` are the PARSER's own traversals (`QParamSpec/Parser.lean`), the ones
`checkFile` uses to enforce single-assignment slot numbering.  They are used here rather than a
private copy, so this invariant constrains the very function the checker trusts.  Both had to
lose `partial` to be inducted on; nothing about what they return changed. -/

open FormalRV.QParamSpec.ProgParser (recWrites recReads)

/-- **No placement, anywhere, changes the slots a circuit writes.**

Universally quantified over the map and the circuit — so this covers every `@ shift(…)`, every
`@ map(…)`, and every gadget in every `.prog` in the tree at once, including the ones not yet
written.  The `measure` arm is the fix; every other arm is structural. -/
theorem place_preserves_recWrites :
    ∀ (b : Circ) (m : MapExpr) (b' : Circ), Circ.place m b = some b' → recWrites b' = recWrites b := by
  intro b
  induction b with
  | skip => intro m b' h; rw [Circ.place] at h; cases h; rfl
  | X q => intro m b' h; rw [Circ.place] at h
           cases hq : m.apply q with
           | none => rw [hq] at h; exact absurd h (by simp)
           | some q' => rw [hq] at h; simp only [Option.map, Option.some.injEq] at h; subst h; rfl
  | H q => intro m b' h; rw [Circ.place] at h
           cases hq : m.apply q with
           | none => rw [hq] at h; exact absurd h (by simp)
           | some q' => rw [hq] at h; simp only [Option.map, Option.some.injEq] at h; subst h; rfl
  | Rz q k => intro m b' h; rw [Circ.place] at h
              cases hq : m.apply q with
              | none => rw [hq] at h; exact absurd h (by simp)
              | some q' => rw [hq] at h; simp only [Option.map, Option.some.injEq] at h; subst h; rfl
  | CX a c => intro m b' h; rw [Circ.place] at h
              cases ha : m.apply a with
              | none => rw [ha] at h; exact absurd h (by simp)
              | some a' => cases hc : m.apply c with
                           | none => rw [ha, hc] at h; exact absurd h (by simp)
                           | some c' => rw [ha, hc] at h
                                        simp only [Option.some.injEq] at h; subst h; rfl
  | CCX a c d => intro m b' h; rw [Circ.place] at h
                 cases ha : m.apply a with
                 | none => rw [ha] at h; exact absurd h (by simp)
                 | some a' => cases hc : m.apply c with
                              | none => rw [ha, hc] at h; exact absurd h (by simp)
                              | some c' => cases hd : m.apply d with
                                           | none => rw [ha, hc, hd] at h; exact absurd h (by simp)
                                           | some d' => rw [ha, hc, hd] at h
                                                        simp only [Option.some.injEq] at h
                                                        subst h; rfl
  -- The arm the fix is about: the slot `c` is carried through unmapped, so both sides are `[c]`.
  | measure q c => intro m b' h; rw [Circ.place] at h
                   cases hq : m.apply q with
                   | none => rw [hq] at h; exact absurd h (by simp)
                   | some q' => rw [hq] at h
                                simp only [Option.map, Option.some.injEq] at h; subst h; rfl
  | prim n as => intro m b' h; rw [Circ.place] at h; exact absurd h (by simp)
  | call n as p => intro m b' h; rw [Circ.place] at h
                   cases hp : m.comp p with
                   | none => rw [hp] at h; exact absurd h (by simp)
                   | some p' => rw [hp] at h
                                simp only [Option.map, Option.some.injEq] at h; subst h; rfl
  | cif c bd ih => intro m b' h; rw [Circ.place] at h
                   cases hb : Circ.place m bd with
                   | none => rw [hb] at h; exact absurd h (by simp)
                   | some bd' => rw [hb] at h
                                 simp only [Option.map, Option.some.injEq] at h; subst h
                                 show recWrites bd' = recWrites bd
                                 exact ih m bd' hb
  | cifPar v n c q bd ih =>
      intro m b' h; rw [Circ.place] at h
      cases hb : Circ.place m bd with
      | none => rw [hb] at h; exact absurd h (by simp)
      | some bd' =>
          rw [hb] at h
          simp only [Option.map, Option.some.injEq] at h; subst h
          show recWrites bd' = recWrites bd
          exact ih m bd' hb
  | ctrl c bd ih => intro m b' h; rw [Circ.place] at h
                    cases hc : m.apply c with
                    | none => rw [hc] at h; exact absurd h (by simp)
                    | some c' => cases hb : Circ.place m bd with
                                 | none => rw [hc, hb] at h; exact absurd h (by simp)
                                 | some bd' => rw [hc, hb] at h
                                               simp only [Option.some.injEq] at h; subst h
                                               exact ih m bd' hb
  -- `place` consumes an `embed`, so the placed term has no `embed` node — but `recWrites` sees
  --   through one anyway, so the two sides still agree.  The IH is at the composed map.
  | embed o bd ih => intro m b' h; rw [Circ.place] at h
                     cases hm : m.comp (MapExpr.shift o) with
                     | none => rw [hm] at h; exact absurd h (by simp)
                     | some m' => rw [hm] at h; exact ih m' b' h
  | ite p a c iha ihc => intro m b' h; rw [Circ.place] at h
                         cases ha : Circ.place m a with
                         | none => rw [ha] at h; exact absurd h (by simp)
                         | some a' => cases hc : Circ.place m c with
                                      | none => rw [ha, hc] at h; exact absurd h (by simp)
                                      | some c' => rw [ha, hc] at h
                                                   simp only [Option.some.injEq] at h; subst h
                                                   show recWrites a' ++ recWrites c' = _
                                                   rw [iha m a' ha, ihc m c' hc]; rfl
  | seq a c iha ihc => intro m b' h; rw [Circ.place] at h
                       cases ha : Circ.place m a with
                       | none => rw [ha] at h; exact absurd h (by simp)
                       | some a' => cases hc : Circ.place m c with
                                    | none => rw [ha, hc] at h; exact absurd h (by simp)
                                    | some c' => rw [ha, hc] at h
                                                 simp only [Option.some.injEq] at h; subst h
                                                 show recWrites a' ++ recWrites c' = _
                                                 rw [iha m a' ha, ihc m c' hc]; rfl
  | forRange v lo hi bd ih => intro m b' h; rw [Circ.place] at h
                              cases hb : Circ.place m bd with
                              | none => rw [hb] at h; exact absurd h (by simp)
                              | some bd' => rw [hb] at h
                                            simp only [Option.map, Option.some.injEq] at h; subst h
                                            exact ih m bd' hb
  | forRangeH v lo hi bd ih => intro m b' h; rw [Circ.place] at h
                               cases hb : Circ.place m bd with
                               | none => rw [hb] at h; exact absurd h (by simp)
                               | some bd' => rw [hb] at h
                                             simp only [Option.map, Option.some.injEq] at h; subst h
                                             exact ih m bd' hb
  | forRangeDown v hi bd ih => intro m b' h; rw [Circ.place] at h
                               cases hb : Circ.place m bd with
                               | none => rw [hb] at h; exact absurd h (by simp)
                               | some bd' => rw [hb] at h
                                             simp only [Option.map, Option.some.injEq] at h; subst h
                                             exact ih m bd' hb

/-- **…and none changes the slots it reads.**  The `cif` twin of the theorem above: every
`when c[k]:` in a placed circuit guards on the same `k` it guarded on before. -/
theorem place_preserves_recReads :
    ∀ (b : Circ) (m : MapExpr) (b' : Circ), Circ.place m b = some b' → recReads b' = recReads b := by
  intro b
  induction b with
  | skip => intro m b' h; rw [Circ.place] at h; cases h; rfl
  | X q => intro m b' h; rw [Circ.place] at h
           cases hq : m.apply q with
           | none => rw [hq] at h; exact absurd h (by simp)
           | some q' => rw [hq] at h; simp only [Option.map, Option.some.injEq] at h; subst h; rfl
  | H q => intro m b' h; rw [Circ.place] at h
           cases hq : m.apply q with
           | none => rw [hq] at h; exact absurd h (by simp)
           | some q' => rw [hq] at h; simp only [Option.map, Option.some.injEq] at h; subst h; rfl
  | Rz q k => intro m b' h; rw [Circ.place] at h
              cases hq : m.apply q with
              | none => rw [hq] at h; exact absurd h (by simp)
              | some q' => rw [hq] at h; simp only [Option.map, Option.some.injEq] at h; subst h; rfl
  | CX a c => intro m b' h; rw [Circ.place] at h
              cases ha : m.apply a with
              | none => rw [ha] at h; exact absurd h (by simp)
              | some a' => cases hc : m.apply c with
                           | none => rw [ha, hc] at h; exact absurd h (by simp)
                           | some c' => rw [ha, hc] at h
                                        simp only [Option.some.injEq] at h; subst h; rfl
  | CCX a c d => intro m b' h; rw [Circ.place] at h
                 cases ha : m.apply a with
                 | none => rw [ha] at h; exact absurd h (by simp)
                 | some a' => cases hc : m.apply c with
                              | none => rw [ha, hc] at h; exact absurd h (by simp)
                              | some c' => cases hd : m.apply d with
                                           | none => rw [ha, hc, hd] at h; exact absurd h (by simp)
                                           | some d' => rw [ha, hc, hd] at h
                                                        simp only [Option.some.injEq] at h
                                                        subst h; rfl
  | measure q c => intro m b' h; rw [Circ.place] at h
                   cases hq : m.apply q with
                   | none => rw [hq] at h; exact absurd h (by simp)
                   | some q' => rw [hq] at h
                                simp only [Option.map, Option.some.injEq] at h; subst h; rfl
  | prim n as => intro m b' h; rw [Circ.place] at h; exact absurd h (by simp)
  | call n as p => intro m b' h; rw [Circ.place] at h
                   cases hp : m.comp p with
                   | none => rw [hp] at h; exact absurd h (by simp)
                   | some p' => rw [hp] at h
                                simp only [Option.map, Option.some.injEq] at h; subst h; rfl
  -- The arm the fix is about on the read side: the guard `c` is carried through unmapped.
  | cif c bd ih => intro m b' h; rw [Circ.place] at h
                   cases hb : Circ.place m bd with
                   | none => rw [hb] at h; exact absurd h (by simp)
                   | some bd' => rw [hb] at h
                                 simp only [Option.map, Option.some.injEq] at h; subst h
                                 show c :: recReads bd' = c :: recReads bd
                                 rw [ih m bd' hb]
  -- a record parity's guard is carried through unmapped, like `cif`'s.
  | cifPar v n c q bd ih =>
      intro m b' h; rw [Circ.place] at h
      cases hb : Circ.place m bd with
      | none => rw [hb] at h; exact absurd h (by simp)
      | some bd' =>
          rw [hb] at h
          simp only [Option.map, Option.some.injEq] at h; subst h
          show c :: recReads bd' = c :: recReads bd
          rw [ih m bd' hb]
  | ctrl c bd ih => intro m b' h; rw [Circ.place] at h
                    cases hc : m.apply c with
                    | none => rw [hc] at h; exact absurd h (by simp)
                    | some c' => cases hb : Circ.place m bd with
                                 | none => rw [hc, hb] at h; exact absurd h (by simp)
                                 | some bd' => rw [hc, hb] at h
                                               simp only [Option.some.injEq] at h; subst h
                                               exact ih m bd' hb
  | embed o bd ih => intro m b' h; rw [Circ.place] at h
                     cases hm : m.comp (MapExpr.shift o) with
                     | none => rw [hm] at h; exact absurd h (by simp)
                     | some m' => rw [hm] at h; exact ih m' b' h
  | ite p a c iha ihc => intro m b' h; rw [Circ.place] at h
                         cases ha : Circ.place m a with
                         | none => rw [ha] at h; exact absurd h (by simp)
                         | some a' => cases hc : Circ.place m c with
                                      | none => rw [ha, hc] at h; exact absurd h (by simp)
                                      | some c' => rw [ha, hc] at h
                                                   simp only [Option.some.injEq] at h; subst h
                                                   show recReads a' ++ recReads c' = _
                                                   rw [iha m a' ha, ihc m c' hc]; rfl
  | seq a c iha ihc => intro m b' h; rw [Circ.place] at h
                       cases ha : Circ.place m a with
                       | none => rw [ha] at h; exact absurd h (by simp)
                       | some a' => cases hc : Circ.place m c with
                                    | none => rw [ha, hc] at h; exact absurd h (by simp)
                                    | some c' => rw [ha, hc] at h
                                                 simp only [Option.some.injEq] at h; subst h
                                                 show recReads a' ++ recReads c' = _
                                                 rw [iha m a' ha, ihc m c' hc]; rfl
  | forRange v lo hi bd ih => intro m b' h; rw [Circ.place] at h
                              cases hb : Circ.place m bd with
                              | none => rw [hb] at h; exact absurd h (by simp)
                              | some bd' => rw [hb] at h
                                            simp only [Option.map, Option.some.injEq] at h; subst h
                                            exact ih m bd' hb
  | forRangeH v lo hi bd ih => intro m b' h; rw [Circ.place] at h
                               cases hb : Circ.place m bd with
                               | none => rw [hb] at h; exact absurd h (by simp)
                               | some bd' => rw [hb] at h
                                             simp only [Option.map, Option.some.injEq] at h; subst h
                                             exact ih m bd' hb
  | forRangeDown v hi bd ih => intro m b' h; rw [Circ.place] at h
                               cases hb : Circ.place m bd with
                               | none => rw [hb] at h; exact absurd h (by simp)
                               | some bd' => rw [hb] at h
                                             simp only [Option.map, Option.some.injEq] at h; subst h
                                             exact ih m bd' hb

/-! ### Anti-vacuity for §4 — the invariant is not "placement does nothing".

Both theorems above would hold trivially if `Circ.place` were the identity, or if it always failed.
It is neither: on the same term the wires move while the slots do not. -/

/-- **The slots are fixed *and* the circuit changed.**  One term, both halves. -/
theorem the_invariant_is_not_vacuous :
    ∃ b', Circ.place shift7 (.measure (.lit 2) (.lit 3)) = some b'
        ∧ recWrites b' = recWrites (.measure (.lit 2) (.lit 3))
        ∧ b' ≠ (.measure (.lit 2) (.lit 3)) := by
  refine ⟨_, rfl, rfl, ?_⟩
  intro h
  have h1 : Circ.measure ((GExpr.lit 7).add (GExpr.lit 2)) (GExpr.lit 3)
          = Circ.measure (GExpr.lit 2) (GExpr.lit 3) := h
  injection h1 with hq _
  exact GExpr.noConfusion hq

#verify_clean FormalRV.Audit.PlacementFixesRecords.place_preserves_recWrites
#verify_clean FormalRV.Audit.PlacementFixesRecords.place_preserves_recReads
#verify_clean FormalRV.Audit.PlacementFixesRecords.the_invariant_is_not_vacuous
#verify_clean FormalRV.Audit.PlacementFixesRecords.place_measure_fixes_record
#verify_clean FormalRV.Audit.PlacementFixesRecords.place_cif_fixes_slot
#verify_clean FormalRV.Audit.PlacementFixesRecords.place_ctrl_still_maps_its_wire
#verify_clean FormalRV.Audit.PlacementFixesRecords.placed_measure_slot_is_unchanged
#verify_clean FormalRV.Audit.PlacementFixesRecords.placed_cif_slot_is_unchanged
#verify_clean FormalRV.Audit.PlacementFixesRecords.shift7_fixes_the_slot
#verify_clean FormalRV.Audit.PlacementFixesRecords.shift7_fixes_the_cif_slot

end FormalRV.Audit.PlacementFixesRecords
